#!/usr/bin/env python3
"""Fractional barrier. Python 3.9+, C++17, alongside verify_binary_barrier.py.

Floating point proposes integer tables.
Every certificate inequality is verified independently by integer arithmetic.
"""

import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

from verify_binary_barrier import check, logs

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
    int q = std::atoi(argv[5]);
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
            w[i] = std::pow((std::pow(l+s,q)+std::pow(r+u,q))/2, 1./q);
        }
        w.swap(v);
    }
    for (double a:v) std::printf("%.0f\n",a*1e12);
}
"""


def certify(exe, a, b, loss, depth, rounds, q):
    R = 1 << depth
    K = R // 4
    args = [str(v) for v in (a, b, R, rounds, q)]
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
                check(tops[0] ** q + tops[1] ** q <= 2 * den**q)
    print("table", a, b, "q", q, "depth", depth, "loss", loss, flush=True)


rows = [
    # 1e4*f_min, 1000*t, q, eta in millionths, 1e5*z
    (0, 555, 49, 91, 19916),
    (1542, 565, 36, 135, 28366),
    (2000, 568, 33, 165, 30909),
    (2210, 570, 32, 172, 32607),
    (2390, 571, 31, 175, 33457),
    (2490, 572, 30, 178, 34307),
    (2590, 573, 29, 182, 35158),
    (2670, 574, 29, 196, 36009),
    (2790, 575, 28, 200, 36861),
    (2900, 576, 27, 203, 37713),
    (3020, 577, 27, 220, 38566),
    (3130, 578, 26, 220, 39419),
    (3250, 579, 25, 230, 40273),
    (3350, 580, 25, 240, 41127),
    (3550, 582, 24, 260, 42837),
    (3870, 585, 22, 278, 45407),
    (4350, 590, 20, 385, 49703),
    (5400, 596, 18, 440, 54879),
    (8000, 599, 16, 500, 57476),
]


def rates():
    l, L2 = logs(2)
    r, R = logs(3)
    check(l > F(".693147"))
    A, B = F(".63092975357"), F(".63092975358")
    check(A < l / R and L2 / r < B)
    hmin = (A * logs(1 / B)[0] + (1 - B) * logs(1 / (1 - A))[0]) / L2
    hmax = (B * logs(1 / A)[1] + (1 - A) * logs(1 / (1 - B))[1]) / l
    k = F(".05004447")
    check(k < 1 - hmax)

    def cost(t):
        return (B * logs(1 / t)[1] + (1 - A) * logs(1 / (1 - t))[1]) / l - hmin

    def slope(t):
        lo, hi = logs(t / (1 - t))
        return lo / R, hi / r

    p = F(647, 1000)
    o = F(11, 17)
    cp = cost(p) + F(450, 2 * 10**6)
    co = cost(o) + F(2100, 4 * 10**6)
    sp = slope(p)[0] - F(7, 16)
    so = slope(o)[0] - F(2100, 4 * 10**6)
    target = F(3574, 10**6)
    check(rows[0][0] == 0 and so > slope(p)[1] - F(7, 16))
    for i, (f, v, q, eta, zt) in enumerate(rows):
        t = F(v, 1000)
        ct = cost(t) + F(eta, 2 * 10**6)
        st = slope(t)[1]
        z = F(zt, 100000)
        f1 = F(f, 10000)
        f2 = F(rows[i + 1][0], 10000) if i + 1 < len(rows) else F(1)
        check(f1 < f2 and 0 < z < 1)
        budget = max(x / q + (1 - x) * ((1 - z) / 8 + z / 2) for x in [f1, f2])
        price = max(x * ct + (1 - x) * ((1 - z) * cp + z * co) for x in [f1, f2])
        gain = (1 - z) * sp + z * so - st
        pen = F(7745, 100000) - k + cost(t) + st
        print(
            v,
            "budget",
            float(budget),
            "price",
            float(price),
            "slope gain",
            float(gain),
            "penalty",
            float(pen),
        )
        check(budget < F(1, 5) and price < target and gain > 0 and pen < F(".396"))
    check(F(5, 3) * (k - target) > F(".07745"))
    print("gain", float(F(5, 3) * (k - target)))


def tables():
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "search")
        subprocess.run(
            ["c++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
            input=CPP,
            text=True,
            check=True,
        )
        certify(exe, 647, 1000, 450, 10, 360, 8)
        for _, v, q, eta, _ in rows:
            certify(exe, v, 1000, eta, 7, 560, q)


if __name__ == "__main__":
    rates()
    tables()
