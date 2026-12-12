#!/usr/bin/env python3
"""Sorted fragments. Python 3.9+, C++17, alongside verify_binary_barrier.py.

Floating point proposes integer tables.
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
    if (argc != 5) return 1;
    const double p = std::atoi(argv[1])/double(std::atoi(argv[2]));
    int R = std::atoi(argv[3]), K = R/4, rounds = std::atoi(argv[4]);
    auto pow11 = [](double u) { double v = u*u, w = v*v; return w*w*v*u; };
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
            w[i] = std::pow((pow11(l+s)+pow11(r+u))/2, 1./11);
        }
        w.swap(v);
    }
    for (double a:v) std::printf("%.0f\n",a*1e12);
}
"""


def certify(exe, a, b, loss, depth, rounds):
    R = 1 << depth
    K = R // 4
    args = [str(v) for v in (a, b, R, rounds)]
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
                check(tops[0] ** 11 + tops[1] ** 11 <= 2 * den**11)
    print("table", a, b, "q", 11, "depth", depth, "loss", loss, flush=True)


rows = [
    (586, 43, 0),
    (593, 62, 68),
    (595, 69, 89),
    (596, 74, 99),
    (597, 77, 109),
    (598, 81, 118),
    (599, 86, 128),
    (600, 91, 137),
    (601, 96, 146),
    (602, 101, 155),
    (603, 107, 164),
    (604, 112, 172),
    (607, 132, 197),
    (612, 174, 235),
    (619, 260, 283),
]


def rates(gamma=515, pp=625, L=225):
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

    ta = F(11, 31)
    pA = F(pp, 1000)
    O = F(12, 19)
    so = slope(O)[0] - F(gamma, 4 * 10**6)
    sa = slope(pA)[0] - F(5, 11)
    pos = cost(pA) + F(L, 2 * 10**6)
    ordinary = cost(O) + F(gamma, 4 * 10**6)
    target = F(571, 10**6)
    for i, (u, e, f) in enumerate(rows):
        N = F(u, 1000)
        n = cost(N) + F(e, 2 * 10**6)
        sn = slope(N)[1]
        f = F(f, 1000)
        ff = F(rows[i + 1][2], 1000) if i + 1 < len(rows) else ta
        check(0 <= f < ff <= ta and so > sa and sn < so)
        slope_gap = (1 - ta) * so + (ta - f) * sa - (1 - f) * sn
        cmax = (1 - ta) * ordinary + max(
            n * f + pos * (ta - f), n * ff + pos * (ta - ff)
        )
        print(
            u,
            round(float(slope_gap) * 10**6, 3),
            round(float(cmax) * 10**6, 3),
            float(sn + cost(N) + F(73032, 1000000) - k),
        )
        check(
            slope_gap > 0
            and cmax < target
            and sn + cost(N) + F(73032, 1000000) - k < F(".466")
        )
    check(max(n, ordinary, cost(N) + F(400, 4 * 10**6)) < target)
    check(F(31, 21) * (k - target) > F(".073032"))
    print("last", float(n), float(cost(N)), float(sn))
    print("gain", float(F(31, 21) * (k - target)))


def tables():
    certificate(619, 1000, F(1), F(400, 10**6), 13)
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "search")
        subprocess.run(
            ["c++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
            input=CPP,
            text=True,
            check=True,
        )
        certify(exe, 5, 8, 225, 10, 400)
        for a, e, _ in rows:
            certify(exe, a, 1000, e, 9, 235)


if __name__ == "__main__":
    rates()
    tables()
