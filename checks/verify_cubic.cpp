// Exact minimum odd-input budget for the cubic gap test, m = 1, 2, 3.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <limits>
#include <vector>

#ifdef NDEBUG
#error Assertions must be enabled.
#endif

using U = std::uint64_t;
using B = std::uint16_t;

U step(U n) {
    if (!(n & 1)) return n / 2;
    assert(n <= (std::numeric_limits<U>::max() - 1) / 3);
    return (3*n + 1) / 2;
}

// Dynamic programming. All positive values below the current start
// have already been checked. Return to that table after finitely many steps.
std::vector<B> visits(U end) {
    std::vector<B> cost(end+1);
    for (U n = 2; n <= end; ++n) {
        U x = n, count = 0, t = 0;
        while (x >= n) {
            ++t;
            assert(t <= 10000);
            count += x & 1;
            x = step(x);
        }
        assert(x > 0);
        count += cost[x];
        assert(count <= std::numeric_limits<B>::max());
        cost[n] = B(count);
    }
    return cost;
}

// Second count directly from the sorted hit positions and both sentinels.
U excess_gaps(const std::vector<B>& cost, U width, int j) {
    U miss = 0, last = 0;
    for (U n = 1; n <= cost.size(); ++n) {
        if (n < cost.size() && cost[n] > j) continue;
        if (n > last + width) miss += n - last - width;
        last = n;
    }
    return miss;
}

void check(int m) {
    const U X = U(1) << (m*m*m), D = U(1) << (m*m);
    const auto cost = visits(X+D-1);
    std::vector<U> hist(*std::max_element(cost.begin(), cost.end()) + 1);
    std::deque<U> q;
    for (U n = 1; n < cost.size(); ++n) {
        if (!q.empty() && q.front() + D <= n) q.pop_front();
        while (!q.empty() && cost[q.back()] >= cost[n]) q.pop_back();
        q.push_back(n);
        if (n >= D) ++hist[cost[q.front()]];
        if (n % 8191 == 1 || m <= 2) {
            U x = n, odds = 0;
            while (x > 1) {
                odds += x & 1;
                x = step(x);
            }
            assert(odds == cost[n]);
        }
    }
    U total = 0;
    for (auto v : hist) total += v;
    assert(total == X);
    std::cout << "m=" << m << " X=" << X << " D=" << D << '\n';
    for (int a = 1; a <= m; ++a) {
        U factor = U(1) << (a*m), misses = X;
        for (int j = 0; j < int(hist.size()); ++j) {
            U before = misses;
            misses -= hist[j];
            if (factor*misses >= X) continue;
            assert(factor*before >= X);
            assert(excess_gaps(cost, D, j) == misses);
            if (j) assert(excess_gaps(cost, D, j-1) == before);
            std::cout << "  a=" << a << " least j=" << j
                      << " misses=" << misses << " previous=" << before
                      << " threshold=" << X/factor << " (strict)\n";
            break;
        }
        assert(factor*misses < X);
    }
}

int main() {
    for (int m = 1; m <= 3; ++m) check(m);
}
