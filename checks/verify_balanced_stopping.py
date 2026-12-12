#!/usr/bin/env python3
"""Balanced stopping. Run beside verify_conditional_barrier.py and its dependency."""

import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

from verify_conditional_barrier import CPP, certificate, certify, check, logs


def tables():
    certificate(74, 121, F(1), F(13, 10**6), 16)
    certificate(11, 17, F(1), F(21, 10**4), 12)
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "search")
        subprocess.run(
            ["c++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
            input=CPP,
            text=True,
            check=True,
        )
        certify(exe, 74, 121, 60, 10, 280)
        certify(exe, 61973, 100000, 90, 10, 480)
        certify(exe, 64528, 100000, 326, 10, 520)
        certify(exe, 74, 121, 185, 10, 520, True)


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

    p = F(74, 121)
    cE, c1 = F(".001146"), F(".001167")
    check(cost(p) < cE < c1)
    D = F(".00875")

    def row(label, t, b, g, e):
        c = (2 * cost(t) + cost(b)) / 3 + F(g + e, 6 * 10**6)
        sl = [(2 * slope(t)[i] + slope(b)[i]) / 3 - slope(p)[1 - i] for i in (0, 1)]
        print(label, "cost", float(c), "increment", float(sl[0]))
        check(c < c1)
        return sl

    U = row("U", F(14, 23), F(61973, 100000), 108, 90)
    M = row("M", F(11, 17), F(64528, 100000), 2100, 326)
    row("UB", p, p, 13, 60)
    print(
        "U margin",
        float(F(7, 588) - D - U[1]),
        "M margin",
        float(M[0] - F(85, 588) - F(".0021") / 6 + D),
    )
    check(U[1] < F(7, 588) - D)
    check(M[0] > F(85, 588) + F(".00210") / 6 - D)
    check(M[0] > F(78, 588))
    z = k + 2 * cE - 3 * c1 - F(".000185") / 14 - F(".0000001")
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
    zstar = k + 2 * F(".001279") - 3 * F(".001297") - F(".00015") / 14 - F(".0000001")
    check(k + F(".471") * zstar - F(".001279") > F(".071682"))
    check(slope(F(105, 172))[1] < F(".437"))
    check(D * 7 * (1 - A) < 7 * z / 15)
    check(gain > F(".0716821") and penalty < F(".437"))


if __name__ == "__main__":
    rates()
    tables()
