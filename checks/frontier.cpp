// Compute first coefficient-deficit records for every input width through L.
// The trie contracts both input bits while they are free. After that the
// zero continuation is deterministic. A lookup contracts 12 more steps.
// Build and usage are in checks/README.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr int block = 12, max_bits = 40, cap = 4096;
constexpr U empty = std::numeric_limits<U>::max();
constexpr Wide top = ~Wide(0);
using Row = std::array<U, cap+1>;
static std::array<int, cap+1> need;
static std::array<Wide, max_bits+1> power;

[[noreturn]] static void fail(const char *why) {
    std::cerr << "No result: " << why << '\n';
    std::exit(1);
}

static Wide step(Wide x) {
    if (!(x & 1)) return x >> 1;
    if (x > (top-1)/3) fail("step exceeded 128 bits");
    return (3*x+1) >> 1;
}

struct Jump {
    U carry{}, scale{};
    int low{}, count{};
    std::array<int,block+1> ones{};
};
static std::array<Jump,1 << block> jump;

static void initialize() {
    power[0] = 1;
    for (int i=1; i<=max_bits; ++i) power[i] = 3*power[i-1];
    // ceil(k log_3 2), using exact integer powers, even far beyond 128 bits.
    mpz_class p = 1;
    int s = 0;
    for (int k=0; k<=cap; ++k) {
        while (mpz_sizeinbase(p.get_mpz_t(), 2) <= unsigned(k)) {
            p *= 3;
            ++s;
        }
        need[k] = s;
    }
    for (unsigned r=0; r<jump.size(); ++r) {
        Jump &j = jump[r];
        U x = r;
        // Find the minimum relative slope, including the empty prefix.
        for (int t=1; t<=block; ++t) {
            j.ones[t] = j.ones[t-1] + int(x&1);
            x = U(step(x));
            if ((power[j.ones[t]] << j.low) < (power[j.ones[j.low]] << t))
                j.low = t;
        }
        j.count = j.ones[block];
        j.scale = U(power[j.count]);
        j.carry = x;
    }
}

struct Node {
    U r;        // least input with this prefix
    Wide b;     // its actual endpoint
    int k, s;   // prefix length and number of odd steps
};

struct Stats {
    std::array<Row, max_bits+1> least;
    std::array<Row, max_bits+1> hist{};
    std::array<U, max_bits+1> safe{};
    Stats() { for (auto &row : least) row.fill(empty); }

    void record(U n, int t, Wide end) {
        // A live start is guaranteed up to t-1. Test actual descent at t.
        if (n >= 2 && end >= n) fail("a delayed descent needs investigation");
        if (n < 2) return;
        auto &lo = least[std::bit_width(n)][t];
        lo = std::min(lo, n);
        ++hist[std::bit_width(n)][t];
    }

    void add(const Stats &other, int L) {
        for (int d=0; d<=L; ++d) {
            safe[d] += other.safe[d];
            for (int t=0; t<=cap; ++t) least[d][t] = std::min(least[d][t], other.least[d][t]);
            for (int t=0; t<=cap; ++t) hist[d][t] += other.hist[d][t];
        }
    }
};

static void finish(Stats &a, Node v) {
    // Only zero input bits remain. An entire jump is safe precisely when
    // its minimum-slope prefix clears the current absolute threshold.
    while (v.k+block <= cap) {
        const auto &j = jump[unsigned(v.b & (jump.size()-1))];
        if (v.s+j.ones[j.low] < need[v.k+j.low]) {
            for (int t=1; t<=j.low; ++t) {
                v.b = step(v.b);
                if (v.s+j.ones[t] < need[v.k+t]) {
                    a.record(v.r, v.k+t, v.b);
                    return;
                }
            }
            fail("inconsistent jump table");
        }
        const Wide q = v.b >> block;
        Wide high;
        if (__builtin_mul_overflow(q, Wide(j.scale), &high) ||
            __builtin_add_overflow(high, Wide(j.carry), &v.b))
            fail("jump exceeded 128 bits");
        v.k += block;
        v.s += j.count;
    }
    while (v.k < cap) {
        v.s += int(v.b&1);
        v.b = step(v.b);
        if (v.s < need[++v.k]) {
            a.record(v.r, v.k, v.b);
            return;
        }
    }
    fail("a start was still safe at the configured horizon");
}

// Nodes beyond the first deficit are pruned, as are all their high-bit lifts.
// The surviving frontier can either be split for work sharing or closed.
static void visit(Stats &a, Node v, int limit, std::vector<Node> *split) {
    if (v.k == limit) {
        if (split) split->push_back(v);
        else finish(a, v);
        return;
    }
    const int k = v.k+1;
    for (int d=0; d<2; ++d) {
        const U r = v.r + (U(d)<<v.k);
        const Wide lift = v.b + d*power[v.s];
        const int s = v.s + int(lift&1);
        const Wide b = step(lift);
        if (s < need[k]) {
            a.record(r,k,b);
        } else {
            ++a.safe[k];
            visit(a, {r,b,k,s}, limit, split);
        }
    }
}

static void report(const Stats &a, int L) {
    // For a d-bit input at any horizon t >= d there are no nonzero
    // unread bits. Thus records later than d are counted exactly once.
    std::cout << "bits,safe_words,live_at_width,last_deficit,least_witness,"
                 "live_2x,live_4x,live_8x,live_16x\n";
    for (int d=2; d<=L; ++d) {
        int last = cap;
        while (last>d && !a.hist[d][last]) --last;
        if (last<=d) fail("missing all-ones witness");
        U alive[5]{};
        for (int t=d+1; t<=cap; ++t)
            for (int i=0; i<=4; ++i)
                if (t > (d << i)) alive[i] += a.hist[d][t];
        std::cout << d << ',' << a.safe[d] << ',' << alive[0] << ',' << last
                  << ',' << a.least[d][last];
        for (int i=1; i<=4; ++i) std::cout << ',' << alive[i];
        std::cout << '\n';
    }
}

int main(int argc, char **argv) {
    if (argc != 2) fail("pass a maximum width between 2 and 40");
    char *end = nullptr;
    const long L = std::strtol(argv[1], &end, 10);
    if (*end || L<2 || L>max_bits) fail("width must be between 2 and 40");
    initialize();
    Stats all;
    std::vector<Node> roots;
    visit(all, {0,0,0,0}, std::min<int>(L, 14), &roots);
    int threads = 1;
#ifdef _OPENMP
    threads = omp_get_max_threads();
#endif
    std::vector<Stats> stats(threads);
#ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic,1)
#endif
    for (std::size_t i=0; i<roots.size(); ++i) {
        int id = 0;
#ifdef _OPENMP
        id = omp_get_thread_num();
#endif
        visit(stats[id], roots[i], int(L), nullptr);
    }
    for (const auto &x : stats) all.add(x, int(L));
    report(all, int(L));
}
