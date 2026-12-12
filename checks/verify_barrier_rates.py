"""Constants for the modulated four-date shift bound. Requires verify_barrier_shifts.py."""

import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

import verify_barrier_shifts as sh
import verify_binary_barrier as binary

check = binary.check


def rates():
    l, L = binary.logs(2)
    r, R = binary.logs(3)
    a, b = F(".63092975357"), F(".63092975358")
    check(a < l / R and L / r < b)
    hmin = (a * binary.logs(1 / b)[0] + (1 - b) * binary.logs(1 / (1 - a))[0]) / L
    hmax = (b * binary.logs(1 / a)[1] + (1 - a) * binary.logs(1 / (1 - b))[1]) / l
    k = F(".05004447")
    check(k < 1 - hmax)

    def cost(p):
        return (
            b * binary.logs(1 / p)[1] + (1 - a) * binary.logs(1 / (1 - p))[1]
        ) / l - hmin

    def slope(p):
        u, v = binary.logs(p / (1 - p))
        return u / R, v / r

    p = F(119, 195)

    def row(p1, p2, g, e):
        c = (2 * cost(p1) + cost(p2)) / 3 + F(g + e, 6 * 10**6)
        s = (
            (2 * slope(p1)[0] + slope(p2)[0]) / 3 - slope(p)[1],
            (2 * slope(p1)[1] + slope(p2)[1]) / 3 - slope(p)[0],
        )
        print("Cost", float(c), "slope gap", float(s[0]), flush=True)
        check(c < F(".001314"))
        return s

    print("Exterior", float(cost(p)))
    check(cost(p) < F(".001305"))
    check(row(F(11, 18), F(8, 13), 750, 82)[1] < F(1, 36))
    check(row(F(9, 14), F(15, 23), 1980, 1270)[0] > F(5, 36) + F(".00198") / 6)
    row(p, p, 10, 32)
    check(row(F(9, 14), F(9, 14), 160, 1070)[0] > F(1, 9))
    z = k + 2 * F(".001305") - 3 * F(".001314") - F(".000010") / 12 - F(".000001")
    print(
        "Gain and penalty",
        float(k + F(3, 7) * z - F(".001305")),
        float(slope(p)[1] + F(3, 7) * z),
    )
    check(k + F(3, 7) * z - F(".001305") > F(".069615"))
    check(slope(p)[1] + F(3, 7) * z < F(".429019"))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        sh.exe = Path(directory) / "mul"
        subprocess.run(
            ["c++", "-std=c++17", "-O2", "-x", "c++", "-", "-lgmp", "-o", sh.exe],
            check=True,
            text=True,
            input=sh.CPP,
        )
        binary.differences = sh.differences
        binary.certificate(119, 195, F(".000032"), F(".000010"), 18)
        binary.certificate(15, 23, F(".001270"), None, 22)
    rates()
