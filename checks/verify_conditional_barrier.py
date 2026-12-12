#!/usr/bin/env python3
"""Conditional barrier. Python 3.9+, C++17, alongside verify_binary_barrier.py.

Floating point proposes integer tables and positive rational multipliers.
Every certificate inequality is verified independently by integer arithmetic.
"""

import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

from verify_binary_barrier import certificate, check, logs

CPP = r"""
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 6) return 1;
    const double p = std::atoi(argv[1])/double(std::atoi(argv[2]));
    int R = std::atoi(argv[3]), K = R/4, rounds = std::atoi(argv[4]);
    double q = std::atoi(argv[5]) ? 14.0 : 98.0/13;
    int n = K*R, inv = 1;
    while (3*inv%(2*R) != 1) ++inv;
    std::vector<int> lo(n), hi(n);
    int z = 1;
    for (int k = 0; k<K; ++k) {
        for (int x = 0; x<R; ++x) {
            int i=x%2, j=1-i;
            lo[k*R+x]=(k+i)%K*R+(((1+2*i)*x-i)/2)%R;
            hi[k*R+x]=(k+K+j-1)%K*R+
                (((1+2*j)*(x+inv*z)-j)/2)%R;
        }
        z=3*z%(2*R);
    }
    std::vector<double> v(n,1), w(n);
    for (int t=0; t<rounds; ++t) {
        for (int i=0; i<n; ++i) {
            double a=(i%2 ? p : 1-p);
            double x=2*(1-p)*a, y=2*p*(1-a);
            double l=x*v[lo[i]], r=x*v[lo[i]^(R/2)];
            double s=y*v[hi[i]], u=y*v[hi[i]^(R/2)];
            // The same order maximizes the sum of convex powers.
            if (s < u) std::swap(s,u);
            if (l < r) std::swap(l,r);
            w[i] = std::pow((std::pow(l+s,q)+std::pow(r+u,q))/2, 1/q);
        }
        w.swap(v);
    }
    for (double a:v) std::printf("%.0f\n",a*1e12);
}
"""


def fraction_power(a, b):
    """Upper rational bound (numerator, denominator) on (a/b)^(98/13)."""
    d = 10**8
    c = round(d * (a / b) ** (1 / 13))
    check(c > 0)
    # Weighted AM-GM at z=c/d: y^(7/13) <= (6*z^7+7*y/z^6)/13.
    return a**7 * (6 * c**13 * b + 7 * d**13 * a), 13 * b**8 * c**6 * d**7


def certify(exe, a, b, loss, depth, rounds, integral=False):
    R = 1 << depth
    K = R // 4
    args = [str(v) for v in (a, b, R, rounds, int(integral))]
    f = list(map(int, subprocess.check_output([exe] + args).split()))
    check(len(f) == R * K and min(f) > 0)
    check(pow(3, K, R) == 1)
    mul = b * b * (10**12 + 693147 * loss)
    for k in range(K):
        for z in [pow(3, k - 1, 2 * R), (pow(3, k - 1, 2 * R) + R) % (2 * R)]:
            for x in range(R):
                den = mul * f[k * R + x]
                tops = []
                for t in (x, x + R):
                    s = 0
                    for j in (0, 1):
                        i = (t + j) % 2
                        num = 3**i * (t + j * z) - i
                        check(num % 2 == 0)
                        child = ((k + i - j) % K) * R + num // 2 % R
                        s += 2 * (a if i else b - a) * (a if j else b - a) * f[child]
                    tops.append(s * 10**12)
                if integral:
                    check(tops[0] ** 14 + tops[1] ** 14 <= 2 * den**14)
                else:
                    u, v = fraction_power(tops[0], den)
                    w, h = fraction_power(tops[1], den)
                    check(u * h + v * w <= 2 * v * h)
    print(
        "table",
        a,
        b,
        "q",
        14 if integral else "98/13",
        "depth",
        depth,
        "loss",
        loss,
        flush=True,
    )


def tables():
    certificate(105, 172, F(1), F(13, 10**6), 16)
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "search")
        subprocess.run(
            ["c++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
            input=CPP,
            text=True,
            check=True,
        )
        certify(exe, 309, 500, 196, 9, 150)
        certify(exe, 105, 172, 61, 10, 200)
        certify(exe, 64867, 100000, 432, 10, 245)
        certify(exe, 105, 172, 150, 10, 365, True)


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

    p = F(105, 172)
    cE, c1, cH = F(".001279"), F(".001297"), F(".00825")
    check(cost(p) < cE < c1)

    def row(label, t, b, g, e):
        c = (2 * cost(t) + cost(b)) / 3 + F(g + e, 6 * 10**6)
        sl = [(2 * slope(t)[i] + slope(b)[i]) / 3 - slope(p)[1 - i] for i in (0, 1)]
        print(label, "cost", float(c), "increment", float(sl[0]))
        check(c < (cH if label == "H" else c1))
        return sl

    check(row("U", F(14, 23), F(309, 500), 108, 196)[1] < F(7, 588))
    row("UB", p, p, 13, 61)  # exact increment zero
    w = F(64867, 100000)
    check(row("M", F(11, 17), w, 2100, 432)[0] > F(85, 588) + F(".00210") / 6)
    check(row("MB", F(9, 14), w, 160, 432)[0] > F(78, 588))
    check(logs(1 + F(".35") ** 4)[1] < F(".022") * l)
    check(sum(1 - 1 / (i * (1 - A)) for i in range(3, 7)) < F("1.43"))
    check(
        row("H", F(".675"), w, 22000, 432)[0]
        > F(78, 588) + 7 * (cH - c1) + F("1.43") * F(13, 588)
    )
    z = k + 2 * cE - 3 * c1 - F(".00015") / 14 - F(".0000001")
    gain = k + 7 * z / 15 - cE
    penalty = slope(p)[1] + 7 * z / 15
    print(
        "gain",
        gain,
        float(gain),
        "penalty",
        float(penalty),
        "slope loss",
        float(7 * z / 15),
    )
    check(gain > F(".07149") and penalty < F(".432") and 7 * z / 15 < F(".02273"))


if __name__ == "__main__":
    rates()
    tables()
