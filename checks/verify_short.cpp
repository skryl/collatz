// Finite checks for ShortWindows and ThreeSurvivors.
// No assumption on whether a particular Collatz orbit reaches 1.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>

#ifdef NDEBUG
#error Keep assertions enabled
#endif

using U = std::uint64_t;
constexpr int width = 16;
constexpr int depth = 21;
constexpr U pow3(int t) { return t ? 3 * pow3(t-1) : 1; }
static_assert(depth + 2 < 32 && pow3(depth) < (1ULL << 48));

struct State {
    int q;
    U b;
    bool operator==(const State& r) const { return b == r.b && q == r.q; }
};

State run(U n, int t) {
    int q = 0;
    while (t--) {
        q += (n & 1);
        n = (n & 1) ? (3*n+1)/2 : n/2;
    }
    return {q, n};
}

State child(State p, int bit) {
    U n = p.b + bit * pow3(p.q);
    return {p.q + int(n & 1), (n & 1) ? (3*n+1)/2 : n/2};
}

struct Totals {
    U range = 0, cubic = 0, active = 0, triples = 0, triple_range = 0;
    std::vector<U> split;
    explicit Totals(int d) : split(1 << (d-1)) {}
};

U product(int x, int y, int z) {
    if (x > y) std::swap(x,y);
    if (y > z) std::swap(y,z);
    if (x > y) std::swap(x,y);
    return (y-x)*(z-y);
}

// The i-th bit gives the value at position i. Keep the first label zero.
void add_compatible(const State* row, std::vector<std::vector<bool>>& may) {
    int group[width]{};
    int classes = 0;
    for (int i = 0; i < width; ++i) {
        int j = 0;
        while (j < i && !(row[i] == row[j])) ++j;
        group[i] = (j == i ? classes++ : group[j]);
    }
    for (int cut = 1; cut < 1 << (classes-1); ++cut) {
        int mask = 0;
        for (int i = 1; i < width; ++i) {
            if (((2*cut) >> group[i]) & 1) mask |= 1 << (i-1);
            if (mask) may[i+1][mask] = true;
        }
    }
}

std::vector<Totals> blank() {
    std::vector<Totals> out;
    for (int d = 0; d <= width; ++d) out.emplace_back(std::max(d,1));
    return out;
}

int main() {
    std::vector<Totals> prev = blank();
    std::vector<std::vector<bool>> may(width+1);
    for (int d = 2; d <= width; ++d) may[d].resize(1 << (d-1));
    U products = 0, strict = 0, children = 0, rows = 0;
    for (int t = 0; t <= depth; ++t) {
        int count = 1 << t;
        std::vector<State> states(count + width);
        for (int n = 0; n < count + width; ++n) states[n] = run(n,t);
        auto now = blank();
        for (int n = 0; n < count; ++n) {
            const State* a = states.data() + n;
            if (t == 10) add_compatible(a,may);
            ++rows;

            if (t <= 12) {
                State c[2][width];
                for (int i = 0; i < width; ++i) {
                    for (int b = 0; b < 2; ++b) {
                        c[b][i] = child(a[i], b);
                        assert(c[b][i] == run(n+i+b*count,t+1));
                        ++children;
                    }
                }
                for (int i = 0; i < width; ++i)
                for (int j = i+1; j < width; ++j)
                for (int k = j+1; k < width; ++k) {
                    ++products;
                    auto p = [&](const State* y) {
                        return product(y[i].q,y[j].q,y[k].q);
                    };
                    U init = p(a);
                    U future = p(c[0])+p(c[1]);
                    if (init) {
                        ++strict;
                        assert(future <= 2*init);
                    } else if (a[i]==a[j] || a[i]==a[k] || a[j]==a[k]) {
                        assert(future == 0);
                    } else {
                        int hi = std::max({a[i].q, a[j].q, a[k].q});
                        int lo = std::min({a[i].q, a[j].q, a[k].q});
                        assert(future <= U(2*(hi-lo+1)));
                    }
                }
            }
            int lo = a->q, hi = lo, second = 0, mask = 0;
            bool three = false;
            for (int i = 1; i < width; ++i) {
                lo = std::min(lo,a[i].q);
                hi = std::max(hi,a[i].q);
                U g = hi-lo;
                if (!three && !(a[0]==a[i])) {
                    mask |= 1 << (i-1);
                    if (!second) second = i;
                    else if (!(a[second]==a[i])) three = true;
                }

                auto& T = now[i+1];
                T.range += g;
                T.cubic += g*g*g;
                if (second) ++T.active;
                if (three) {
                    T.triples++;
                    T.triple_range += g;
                } else if (second) {
                    T.split[mask] += g;
                }
            }
        }
        for (int d = 2; d <= width; ++d) {
            const auto& T = now[d];
            const auto& Q = prev[d];
            assert(T.range >= 2*Q.range && T.cubic >= 2*Q.cubic);
            if (t) assert(T.active <= 2*Q.active && T.triples <= 2*Q.triples);
            U mass = 0;
            int found = 0;
            for (std::size_t mask = 1; mask < T.split.size(); ++mask) {
                assert(T.split[mask] >= 2*Q.split[mask]);
                if (!T.split[mask]) continue;
                if (t >= 10) assert(may[d][mask]);
                mass += T.split[mask];
                ++found;
            }
            assert(mass + T.triple_range == T.range);
            if (t == depth) {
                int allowed = std::count(may[d].begin(),may[d].end(),true);
                std::cout << "D=" << d << " span=" << T.range << " active=" << T.active
                          << " triples=" << T.triples << " split_mass=" << mass
                          << " witnessed=" << found << " allowed10=" << allowed
                          << " total=" << T.split.size()-1 << '\n';
            }
        }
        prev = std::move(now);
    }
    std::cout << "depth=" << depth << " denominator=" << (1 << depth) << '\n';
    std::cout << "rows=" << rows << " child states=" << children
              << " drift tests=" << products << " strict=" << strict << '\n';
}
