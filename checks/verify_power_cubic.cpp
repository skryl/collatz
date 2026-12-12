// The least ordinary deadlines for both versions of the cubic power-list test.
// Exact integer arithmetic throughout. All searches have checked finite limits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

#ifdef NDEBUG
#error Assertions must be enabled.
#endif

using U = std::uint64_t;
constexpr U maximum = std::numeric_limits<U>::max();
constexpr U cap = 10000;
constexpr unsigned chunk = 12;
constexpr U period = U{1} << chunk;
constexpr U cutoff = U{1} << 23;

U ordinary(U n) {
    if (!(n & 1)) return n / 2;
    assert(n <= (maximum-1)/3);
    return 3*n+1;
}

struct Jump {
    U slope, offset, time;
};

struct Clock {
    std::array<Jump, period> jumps{};
    std::vector<std::uint16_t> lookup;

    Clock() : lookup(cutoff) {
        // A complete table of ordinary first arrivals below the cutoff.
        for (U n = 2; n < cutoff; ++n) {
            U z = n, steps = 0;
            while (z >= n) {
                assert(++steps <= cap);
                z = ordinary(z);
            }
            assert(z && steps + lookup[z] <= cap);
            lookup[n] = steps + lookup[z];
        }
        for (U r = 0; r < period; ++r) {
            U z = r, slope = 1, steps = 0;
            for (unsigned i = 0; i < chunk; ++i) {
                if (z & 1) {
                    slope *= 3;
                    z = ordinary(z);
                    ++steps;
                }
                z /= 2;
                ++steps;
            }
            jumps[r] = {slope, z, steps};
        }
    }

    U visit(U y) const {
        U z = y, time = 0;
        while (z >= cutoff) {
            // The first chunk cannot pass through 1 since z > 2^chunk.
            const auto &jump = jumps[z % period];
            const U k = z >> chunk;
            U product;
            assert(!__builtin_mul_overflow(k, jump.slope, &product));
            assert(product <= maximum - jump.offset);
            z = product + jump.offset;
            time += jump.time;
            assert(z > 0 && time <= cap);
        }
        time += lookup[z];
        assert(time <= cap);
        return time;
    }
};

void test(unsigned m, const Clock &clock) {
    const U N = U{1} << (m*m*m);
    const unsigned J = m*m;
    assert(J <= 9);
    std::array<U, 10> powers{}, ranks{};
    powers[0] = 1;
    for (unsigned j = 1; j <= J; ++j) {
        powers[j] = powers[j-1]*3;
        while ((U{2} << ranks[j]) <= powers[j]) ++ranks[j];
        assert((U{1} << ranks[j]) <= powers[j]);
    }
    assert(4*N <= maximum/powers[J]);
    std::vector<U> counts(cap+1);
    U largest = 0, last = 0;
    for (U b = 1; b <= N; ++b) {
        U first = cap;
        for (unsigned j = 0; j <= J; ++j) {
            const U q = 4*b*powers[j] >> ranks[j];
            const U y = q + (q % 3 == 1 ? 3 : 2);
            assert(y % 3 && 4*b+2 <= y && y <= 8*b+3);
            const U time = clock.visit(y);
            if (b < 257 || b % 4093 == 0 || b == N) {
                U z = y;
                for (U i = 0; i < time; ++i) {
                    assert(z != 1);
                    z = ordinary(z);
                }
                assert(z == 1);
            }
            first = std::min(first, time);
        }
        ++counts[first];
        if (first > largest) {
            largest = first;
            last = b;
        }
    }
    std::cout << "m=" << m << " anchors=" << N << " probes=" << J+1
              << " final_deadline=" << largest << " first_last_anchor=" << last << '\n';
    std::cout << "a minimum_k misses_at_k_minus_1 misses_at_k strict_cutoff\n";
    for (unsigned a = 1; a <= m; ++a) {
        const U threshold = N >> (a*m);
        U misses = N, k = 0;
        while (k <= cap && misses - counts[k] >= threshold) misses -= counts[k++];
        assert(k > 0 && k <= cap && misses >= threshold && counts[k] <= misses);
        std::cout << a << ' ' << k << ' ' << misses << ' ' << misses-counts[k]
                  << ' ' << threshold << '\n';
    }
}

int main() {
    const Clock clock;
    for (unsigned m = 1; m <= 3; ++m) test(m, clock);
}
