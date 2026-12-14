// Integer Fourier-moment certificates for notes/Parallel.md.
// g++ -O3 -std=c++20 checks/fourth.cpp -lgmpxx -lgmp -o /tmp/fourth
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
using Law = std::vector<U>;
static constexpr U scale = U{1} << 55;
static_assert(sizeof(Wide) == 16 && sizeof(U) == 8);

void check(bool ok, const char* message) {
    if (!ok) {
        std::cerr << "Failure in " << message << '\n';
        std::exit(1);
    }
}

std::vector<Wide> square(const Law& law) {
    const size_t n = law.size();
    std::vector<Wide> data(2*n);
    Wide mass = 0;
    for (size_t i = 0; i < n; ++i) {
        data[i] = law[i];
        mass += law[i];
    }
    // No coefficient of the square can exceed mass^2 < 2^128.
    check(mass < (Wide{1} << 64), "packing bound");
    mpz_class z;
    mpz_import(z.get_mpz_t(), n, -1, sizeof(Wide), 0, 0, data.data());
    z *= z;
    check(mpz_sizeinbase(z.get_mpz_t(), 2) <= 256*n, "export length");
    std::fill(data.begin(), data.end(), 0);
    mpz_export(data.data(), nullptr, -1, sizeof(Wide), 0, 0, z.get_mpz_t());
    Wide sum = 0;
    for (size_t i = 0; i < n; ++i) {
        data[i] += data[i+n];
        sum += data[i];
    }
    check(sum == mass*mass, "cyclic convolution");
    data.resize(n);
    return data;
}

// Denominator scale^4. Parseval on the convolution square.
mpz_class fourth(const Law& law) {
    auto x = square(law);
    mpz_class num, v;
    for (Wide t : x) {
        mpz_import(v.get_mpz_t(), 1, -1, sizeof(Wide), 0, 0, &t);
        mpz_addmul(num.get_mpz_t(), v.get_mpz_t(), v.get_mpz_t());
    }
    return num*x.size();
}

// Binary law of the decoded residue. It is a reflection of X in
// HighMoments.md, which has the same fourth moment.
Law binary(const Law& previous) {
    const U n = previous.size();
    Law out(2*n);
    for (U i = 0; i < n; ++i) {
        check(previous[i] % 8 == 0, "dyadic precision");
        out[2*i] = 3*previous[i]/8;
        out[2*i+1] = 5*previous[(3*i+2)%n]/8;
    }
    return out;
}

// Ternary law of geometric gaps with parameter 5/8. Nonunits have
// mass zero. To visit the units use t <- 2^(-1)t starting at one.
struct Enclosure { Law lower, upper; };

Enclosure ternary(const Enclosure& previous) {
    const U n = 3*previous.upper.size();
    const U count = 2*n/3;
    Enclosure out{Law(n), Law(n)};
    U t = 1, lo = 0, hi = scale;
    // Warm up at least 128 steps, then record one complete lap.
    const U laps = (128 + count - 1)/count + 1;
    for (U lap = 0; lap < laps; ++lap) {
        for (U i = 0; i < count; ++i) {
            t = (t + (t%2)*n)/2;
            U a = 0, b = 0;
            if (t%3 == 2) {
                const U j = ((2*t-1)/3)%(n/3);
                a = previous.lower[j];
                b = previous.upper[j];
            }
            lo = (5*a+3*lo)/8;
            hi = (5*b+3*hi+7)/8;
            if (lap+1 == laps) {
                out.lower[t] = lo;
                out.upper[t] = hi;
            }
            check((t == 1) == (i+1 == count), "unit cycle");
        }
    }
    Wide low = 0, high = 0;
    for (U i = 0; i < n; ++i) {
        check(out.lower[i] <= out.upper[i] && out.upper[i] <= out.lower[i]+64, "rounding");
        low += out.lower[i];
        high += out.upper[i];
    }
    check(low <= scale && high >= scale, "mass");
    return out;
}

int main() {
    const mpz_class den = mpz_class(1) << 220;
    const Law trial{1, 0, 2, 257, 11, 5};
    auto sq = square(trial);
    for (size_t j = 0; j < trial.size(); ++j) {
        Wide direct = 0;
        for (size_t i = 0; i < trial.size(); ++i)
            direct += trial[i]*trial[(j+trial.size()-i)%trial.size()];
        check(direct == sq[j], "direct square test");
    }
    Law x{scale};
    for (unsigned j = 1; j <= 11; ++j) x = binary(x);
    const mpz_class d2 = fourth(binary(x))-fourth(x);
    std::cout << "Binary D_12 numerator " << d2 << " over 2^220" << std::endl;
    check(d2 >= 0 && 20000*d2 < den, "binary bound");

    Enclosure gap{{scale}, {scale}};
    for (U j = 1; j <= 14; ++j) gap = ternary(gap);
    const mpz_class sub = fourth(gap.lower);
    gap = ternary(gap);
    const mpz_class d3 = fourth(gap.upper)-sub;
    std::cout << "Ternary D_15 upper numerator " << d3 << " over 2^220" << std::endl;
    check(d3 >= 0 && 10000*d3 < 43*den, "ternary bound");
}
