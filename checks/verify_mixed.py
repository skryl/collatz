#!/usr/bin/env python3
"""Certificates for the seven-part barrier. Run with Python 3.9 and C++17.
Keep verify_binary_barrier.py (the existing binary moment checker) alongside.
The floating-point code proposes positive integer entries only. The proof
checks their defining inequalities from scratch in Python integer arithmetic.
"""

import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

from verify_binary_barrier import certificate, check, logs

CPP = r"""
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>

constexpr int R=512, K=128, n=R*K;
double seventh(double x) { double y=x*x; return y*y*y*x; }
int main(int argc, char** argv) {
    if(argc!=4) return 1;
    const int q=std::atoi(argv[3]);
    auto power=[q](double x){ double z=seventh(x); return q==7 ? z : z*z; };
    const double p=std::atoi(argv[1])/double(std::atoi(argv[2]));
    std::vector<double> v(n,1), u(n);
    std::vector<int> i0(n), i1(n);
    int z=1;
    for(int k=0; k<K; ++k) {
        for(int x=0; x<R; ++x) {
            int a=x%2, b=1-a;
            i0[k*R+x]=(k+a)%K*R+(((1+2*a)*x-a)/2)%R;
            i1[k*R+x]=(k+K+b-1)%K*R+
                (((1+2*b)*(x+683*z)-b)/2)%R;
        }
        z=3*z%(2*R);
    }
    for(int j=0; j<505; ++j) {
        for(int i=0; i<n; ++i) {
            double a=(i%2 ? p : 1-p);
            double x=2*(1-p)*a, y=2*p*(1-a);
            double l=x*v[i0[i]], r=x*v[i0[i]^(R/2)];
            double s=y*v[i1[i]], t=y*v[i1[i]^(R/2)];
            double best=std::max(power(l+s)+power(r+t),
                                 power(l+t)+power(r+s));
            u[i]=std::pow(best/2, 1./q);
        }
        v.swap(u);
    }
    for(double x:v) std::printf("%.0f\n",x*1e12);
}
"""


def certify(exe, a, b, q, loss):
    R, K = 512, 128
    # loss in millionths, 1+D <= exp(D) < 2^eta.
    gamma = 10**12 + 693147 * loss
    weights = list(
        map(int, subprocess.check_output([exe, str(a), str(b), str(q)]).split())
    )
    check(len(weights) == R * K and min(weights) > 0)
    check(pow(3, K, R) == 1)
    inverse = pow(3, -1, 2 * R)
    for k in range(K):
        for z in [pow(3, k, 2 * R), (pow(3, k, 2 * R) + R) % (2 * R)]:
            for x in range(R):
                total = 0
                for t in (x, x + R):
                    sm = 0
                    for j in (0, 1):
                        i = (t + j) % 2
                        s = 3**i * (t + j * z * inverse) - i
                        check(s % 2 == 0)
                        child = weights[((k + i - j) % K) * R + s // 2 % R]
                        sm += 2 * (a if i else b - a) * (a if j else b - a) * child
                    total += sm**q
                check(
                    total * (10**12) ** q
                    <= 2 * (b * b * gamma * weights[k * R + x]) ** q
                )
    print("power", q, "p", a, b, "eta", loss, flush=True)


def moments():
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "search"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
            check=True,
            input=CPP,
            text=True,
        )
        for a, b, q, loss in [
            (61085, 100000, 7, 85),
            (65891, 100000, 7, 990),
            (6089, 10000, 14, 195),
            (613, 1000, 14, 665),
        ]:
            certify(exe, a, b, q, loss)
    # The primitive fourth moment for row UB.
    certificate(76, 125, F(1), F(10, 10**6), 16)


def rates():
    l, L = logs(2)
    r, R = logs(3)
    check(l > F(".693147"))
    A, B = F(".63092975357"), F(".63092975358")
    check(A < l / R and L / r < B)
    hmin = (A * logs(1 / B)[0] + (1 - B) * logs(1 / (1 - A))[0]) / L
    hmax = (B * logs(1 / A)[1] + (1 - A) * logs(1 / (1 - B))[1]) / l
    k = F(".05004447")
    check(k < 1 - hmax)

    def cost(t):
        return (B * logs(1 / t)[1] + (1 - A) * logs(1 / (1 - t))[1]) / l - hmin

    def slope(t):
        lo, hi = logs(t / (1 - t))
        return lo / R, hi / r

    p = F(".6089")
    cE, c1, cH = F(".001481"), F(".001552"), F(".008748")
    check(cost(p) < cE and cE < c1)

    def row(name, po, p7, p14, g, e, f):
        c = (
            F(2, 3) * (cost(po) + F(g, 4 * 10**6))
            + F(2, 7) * (cost(p7) + F(e, 2 * 10**6))
            + F(1, 21) * (cost(p14) + F(f, 2 * 10**6))
        )

        def mix(i):
            return (
                F(2, 3) * slope(po)[i]
                + F(2, 7) * slope(p7)[i]
                + F(1, 21) * slope(p14)[i]
                - slope(p)[1 - i]
            )

        lo, hi = mix(0), mix(1)
        print(name, "cost", float(c), "slope", float(lo), flush=True)
        check(c < (cH if name == "H" else c1))
        return lo, hi

    usual = (F(".61085"), p)
    marked = (F(".65891"), F(".613"))
    check(row("U", F(14, 23), *usual, 642, 85, 195)[1] < F(1, 588))
    check(row("UB", F(".608"), *usual, 10, 85, 195)[1] < 0)
    lo, _ = row("M", F(9, 14), *marked, 1980, 990, 665)
    check(lo > F(85, 588) + F(".00198") / 6)
    lo, _ = row("H", F(".675"), *marked, 22000, 990, 665)
    check(logs(1 + F(".35") ** 4)[1] < F(".022") * l)
    check(sum(1 - 1 / (i * (1 - A)) for i in range(3, 7)) < F("1.43"))
    check(lo > F(84, 588) + 7 * (cH - c1) + F(13, 588) * F("1.43"))

    eps = F(1, 10**9)
    z = k + 2 * cE - 3 * c1 - F(".000195") / 14 - 100 * eps
    gain = k + 7 * z / 15 - cE
    penalty = slope(p)[1] + 7 * z / 15
    print("gain", gain, float(gain), "penalty", float(penalty))
    check(gain > F(".07112") and penalty < F(".426") and 7 * z / 15 < F(".022558"))


if __name__ == "__main__":
    rates()
    moments()
