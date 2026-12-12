#!/usr/bin/env python3
"""Extra binary certificates for CollatzBarrierShifts.md.
Requires verify_binary_barrier.py, Python 3.9+, C++17 and GMP.
Run python3 verify_barrier_shifts.py. All comparisons use exact arithmetic.
"""

import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

import verify_binary_barrier as binary

# Use the same integer packing as in verify_binary_barrier.py.
# GMP does the large multiplications at depths 20 and 22.
CPP = r"""
#include <gmp.h>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
int main(int argc,char** argv) {
    if (argc!=2) return 1;
    const size_t n=std::strtoul(argv[1],nullptr,10);
    std::vector<unsigned char> buf(2*n);
    if (std::fread(buf.data(),1,2*n,stdin)!=2*n) return 1;
    mpz_t x,y;
    mpz_inits(x,y,nullptr);
    mpz_import(x,n,-1,1,0,0,buf.data());
    mpz_import(y,n,-1,1,0,0,buf.data()+n);
    mpz_mul(x,x,y);
    std::memset(buf.data(),0,2*n);
    mpz_export(buf.data(),nullptr,-1,1,0,0,x);
    mpz_clears(x,y,nullptr);
    return std::fwrite(buf.data(),1,2*n,stdout)!=2*n;
}
"""
check = binary.check


def differences(w):
    n = len(w)
    norm = sum(w) ** 2
    k = (norm.bit_length() + 7) // 8

    def pack(indices):
        return b"".join(w[i].to_bytes(k, "little") for i in indices)

    data = subprocess.check_output(
        [exe, str(n * k)], input=pack(range(n)) + pack(range(0, -n, -1))
    )
    check(len(data) == 2 * n * k)

    def coeff(i):
        return int.from_bytes(data[i * k : (i + 1) * k], "little")

    d = [coeff(i) + coeff(i + n) for i in range(n)]
    check(sum(d) == norm and d[0] == sum(x * x for x in w))
    return d


def rates():
    logs = binary.logs
    l, L = logs(2)
    r, R = logs(3)
    check(l > F(693147, 10**6))
    A, B = F(63092975357, 10**11), F(63092975358, 10**11)
    check(A < l / R and L / r < B)
    hmin = (A * logs(1 / B)[0] + (1 - B) * logs(1 / (1 - A))[0]) / L
    hmax = (B * logs(1 / A)[1] + (1 - A) * logs(1 / (1 - B))[1]) / l
    kappa = F(5004447, 10**8)
    check(1 - hmax > kappa)
    p = F(115, 189)
    cE, c1, c2 = map(F, [".001540", ".001236", ".001550"])
    w, W = F(63, 200), F(137, 400)
    check(w + 2 * W == 1)

    def cost(t):
        return (B * logs(1 / t)[1] + (1 - A) * logs(1 / (1 - t))[1]) / l - hmin

    def slope(t):
        u, v = logs(t / (1 - t))
        return u / R, v / r

    def row(name, x, a, b, g, e):
        c = (1 - x) * (cost(a) + F(g, 4 * 10**6)) + x * (cost(b) + F(e, 2 * 10**6))
        lo = (1 - x) * slope(a)[0] + x * slope(b)[0] - slope(p)[1]
        hi = (1 - x) * slope(a)[1] + x * slope(b)[1] - slope(p)[0]
        print(name, "cost", float(c), "increment", float(lo), flush=True)
        check(c <= (c1 if x == w else c2))
        return lo, hi

    check(cost(p) < cE)
    for j, x in enumerate((w, W)):
        lo, hi = row("U" + str(j + 1), x, F(11, 18), F(8, 13), 750, 82)
        check(0 < lo and hi < x / 12)
        if x == w:
            ls = hi
    for j, x, v, e in ((1, w, F(43, 67), 414), (2, W, F(13, 20), 840)):
        lo, hi = row("M" + str(j), x, F(9, 14), v, 4375, e)
        check(
            lo > 5 * x / 12 + (1 - x) * F(4375, 4 * 10**6) + (cE - c1 if x == w else 0)
        )
    lo, hi = row("UB", W, p, p, 10, 47)
    lo, hi = row("MB", W, F(9, 14), F(9, 14), 160, 1070)
    check(lo > W / 3)
    eps = F(1, 10**7)
    z = kappa + 2 * cE - c1 - 2 * c2 - F(10, 12 * 10**6) - 11 * eps
    gain = kappa + F(3, 7) * z - cE
    check(gain > F(69412, 10**6))
    check(slope(p)[1] + ls + F(3, 7) * z < F(438, 1000))
    print("Certified gain", gain, flush=True)
    print("Upper bound for barrier penalty .438", flush=True)

    # Four-check variant. The row closure uses the new reference p and c2.
    p = F(95, 156)
    cE, c2 = F(".001471"), F(".001482")
    check(cost(p) < cE)
    x = F(1, 3)
    lo, hi = row("U2*", x, F(11, 18), F(8, 13), 750, 82)
    check(0 < lo and hi < x / 12)
    lo, hi = row("M2*", x, F(9, 14), F(85, 131), 4375, 716)
    check(lo > 5 * x / 12 + (1 - x) * F(4375, 4 * 10**6))
    lo, hi = row("UB*", x, p, p, 10, 49)
    lo, hi = row("MB*", x, F(9, 14), F(9, 14), 160, 1070)
    check(lo > x / 3)
    z = kappa + 2 * cE - 3 * c2 - F(10, 12 * 10**6) - 10 * eps
    check(F(3, 7) * z < F(".020803"))
    check(1 - kappa + cE - F(3, 7) * z < F(".930625"))
    check(slope(p)[1] + F(3, 7) * z < F(".424042"))
    print("Four-check coefficients .930625 and .424042", flush=True)


if __name__ == "__main__":
    rates()
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "mul"
        subprocess.run(
            ["c++", "-std=c++17", "-O2", "-x", "c++", "-", "-lgmp", "-o", exe],
            check=True,
            text=True,
            input=CPP,
        )
        binary.differences = differences
        for a, b, g, e, m in [
            (115, 189, 10, 47, 16),
            (11, 18, 750, 10000, 12),
            (8, 13, None, 82, 16),
            (9, 14, 160, 1070, 16),
            (43, 67, None, 414, 20),
            (13, 20, None, 840, 22),
            (95, 156, 10, 49, 16),
            (85, 131, None, 716, 22),
        ]:
            binary.certificate(a, b, F(e, 10**6), None if g is None else F(g, 10**6), m)
