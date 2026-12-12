#!/usr/bin/env python3
"""Weighted budget certificate, using verify_endpoint.py.
Run with standard Python 3.9+ after checking the underlying moment tables.
"""

from fractions import Fraction as F
from itertools import combinations

from verify_endpoint import a, check, kappa, logs, neg, pos


def clip(rows, t):
    # Convex hull intersected with the constraint row[2] <= t.
    for c, b, v in rows:
        if v <= t:
            yield c, b
    for (c, b, v), (d, g, w) in combinations(rows, 2):
        if (v - t) * (w - t) < 0:
            z = (t - v) / (w - v)
            yield c + (d - c) * z, b + (g - b) * z


def prove(L, gain, cap):
    budget = 2 / L - 1
    price = kappa - gain / L
    check(max(b for _, b, _ in neg) < budget)
    x = F(0)
    for i in range(5000):
        # All these negative mixes keep cost acceptable at every theta >= x.
        s = max(
            F(".20"),
            min(
                v
                for v, _ in clip(
                    [(v, b, c + (b - budget) * x) for c, b, v in neg], price
                )
            ),
        )
        if s > cap:
            raise ArithmeticError(("slope cap", float(s), float(x)))
        # Positive slopes only increase at theta >= x.
        h = x
        for c, b in clip([(c, b, -v - x * (1 - b)) for c, b, v in pos], -s):
            if b <= budget:
                if c + (b - budget) * x <= price:
                    print("L", L, "gain", gain, "penalty", cap, "intervals", i + 1)
                    return
            else:
                h = max(h, (price - c) / (b - budget))
        prev, x = x, F(int(h * 10**9), 10**9)
        if x <= prev:
            raise ArithmeticError(("gap", float(prev), float(s)))
    raise ArithmeticError("too many intervals")


rows = [
    (F(19, 11), F(".07887"), F(".343")),
    (F(5, 3), F(".07842"), F(".369")),
    (F(3, 2), F(".07402"), F(".437")),
]
b = F(".03461555")


def schedule(L, gain, B, target):
    x, z = F(1), target - F(".00000001")
    t, count = F(0), 0
    while x - z > b * x:
        g = min(x - z, (z - (1 - gain) * x) / B)
        w = (x - z + B * g) / gain
        check(0 < g <= F(".07") * w <= F(".07") * x)
        check(x - gain * w + B * g <= z)
        t += L * w
        count += 1
        x -= g
    w = (x - z) / b
    check(0 <= w <= x and x - b * w <= z and F(".585") * w < z)
    return t + w, count


if __name__ == "__main__":
    for R in rows:
        prove(*R)
    v = a * (1 - b)
    check(F(1, 2) < v < 1)
    check(1 - (v * logs(1 / v)[1] + (1 - v) * logs(1 / (1 - v))[1]) / logs(2)[0] > b)
    check(logs(3)[1] / logs(2)[0] < F("1.585"))
    for time, target in [
        (2, ".93887"),
        (3, ".93023"),
        (4, ".92518"),
        (5, ".92291"),
        (6, ".92205"),
        (7, ".92151"),
        (8, ".92134"),
        (9, ".92122"),
        (10, ".92118"),
        (12, ".921139"),
        (15, ".9211311"),
        (18, ".92113012"),
        (20, ".92113004"),
    ]:
        t, count = schedule(*rows[0], F(target))
        check(t < time)
        print("time", time, "target", target, "stages", count)
