// Every start in [2^20,2^20+2^35) reaches <= 15/16 of itself in <= 1024
// shortcut steps. C++17, no external dependencies.
#include <cstdint>
#include <cstdlib>
#include <iostream>

using U = std::uint64_t;
constexpr unsigned K = 35, stride = 12, limit = 1024;
constexpr U base = U{1} << 20, period = U{1} << stride;
U intercept[period], slope[period];
U nodes = 0, leaves = 0, checked = 0;
unsigned maximum = 0;

void verify(bool ok) {
    if (!ok) std::abort();
}

// The shortcut formula for one input x represented as hi * 2^60 + lo.
unsigned finish(U start, U x, unsigned elapsed) {
    constexpr U mask = (U{1} << 60) - 1;
    U hi = x >> 60, lo = x & mask;
    while (hi || 16*lo > 15*start) {
        verify(elapsed < limit && hi <= mask);
        if (lo & 1) {
            const U y = 3*lo + 1;
            lo = y & mask;
            hi = 3*hi + (y >> 60);
        }
        lo = (lo >> 1) + ((hi & 1) << 59);
        hi >>= 1;
        ++elapsed;
    }
    return elapsed;
}

// Check all starts n + 2^t * j with 0 <= j < 2^(K-t).
// Their states at time t are z + a * j.
void check_class(U n, U z, U a, unsigned t) {
    ++nodes;
    if (16*z <= 15*n) {
        verify(16*a <= (U{15} << t));
        checked += U{1} << (K-t);
        return;
    }
    if (t < K) {
        U r = z + a;
        if (z & 1) {
            check_class(n, (3*z+1)/2, 3*a, t+1);
            check_class(n+(U{1} << t), r/2, a, t+1);
        } else {
            check_class(n, z/2, a, t+1);
            check_class(n+(U{1} << t), (3*r+1)/2, 3*a, t+1);
        }
        return;
    }
    ++leaves;
    while (z < (U{1} << 56) && 16*z > 15*n && t+stride <= limit) {
        const U r = z % period;
        z = (z/period)*slope[r] + intercept[r];
        t += stride;
    }
    const unsigned elapsed = finish(n,z,t);
    if (maximum < elapsed) maximum = elapsed;
    ++checked;
}

int main() {
    for (U r=0; r<period; ++r) {
        U z=r,a=1;
        for (unsigned j=0;j<stride;++j) {
            if (z & 1) {
                z=(3*z+1)/2;
                a*=3;
            } else z/=2;
        }
        intercept[r]=z;
        slope[r]=a;
    }
    check_class(base,base,1,0);
    verify(checked==(U{1} << K));
    std::cout << "classes " << nodes << ", leaves " << leaves << ", starts "
              << checked << ", largest tested time " << maximum << '\n';
}
