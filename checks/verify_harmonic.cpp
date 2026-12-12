// Rigorous fixed-point enclosures of H_m for 1 <= m <= 26.
// The table stores one half-period of the signed parity after m steps.
// Lifting by 2^m flips that sign because the endpoint displacement is odd.
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <vector>

#ifdef NDEBUG
#error Assertions must be enabled.
#endif

using U = std::uint64_t;
using S = std::int64_t;
using Signs = std::vector<std::int8_t>;

constexpr unsigned last = 26;
constexpr S scale = 100000000000000000LL;
// Over each block [2^j,2^(j+1)), sum |floor(scale/n)| <= scale.
// Even including the final endpoint the signed accumulator fits.
static_assert((last + 1) * scale < std::numeric_limits<S>::max() - (1LL << last));

U step(U n) {
    if (!(n & 1)) return n / 2;
    assert(n <= (std::numeric_limits<U>::max() - 1) / 3);
    return (3 * n + 1) / 2;
}

int lookup(const Signs& table, U n) {
    const U s = table.size();
    return (n & s ? -1 : 1) * table[n & (s - 1)];
}

int direct(U x, unsigned m) {
    for (unsigned j = 0; j < m; ++j) x = step(x);
    return x % 2 ? 1 : -1;
}

int main() {
    Signs old(1, -1);
    std::cout << "m lower_numerator upper_numerator denominator approx_Hm\n";
    for (unsigned m = 1; m <= last; ++m) {
        const U N = U(1) << m;
        Signs current(N);
        S acc = 0;
        for (U n = 1; n <= N; ++n) {
            const int sign = lookup(old, step(n));
            current[n & (N - 1)] = n == N ? -sign : sign;
            acc += sign * (scale / static_cast<S>(n));
            if (n <= 16384 || n % 1009 == 0 || n == N) {
                assert(sign == direct(n, m));
                assert(-sign == direct(n + N, m));
            }
        }
        assert(current[0] == -1);
        const S lo = acc - static_cast<S>(N), hi = acc + static_cast<S>(N);
        assert(hi < 0 || 0 < lo);
        std::cout << m << " " << lo << " " << hi << " " << m * scale << " "
                  << std::fixed << std::setprecision(10)
                  << static_cast<long double>(acc) / (m * scale) << "\n";
        old.swap(current);
    }
}
