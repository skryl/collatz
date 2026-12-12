#!/usr/bin/env python3
"""Rational interpolation and schedule checks for the endpoint count.
Python 3.9+. Run with the existing FB, SF and binary checkers on the path.
"""

from fractions import Fraction as F
from itertools import combinations

from verify_binary_barrier import check, logs
from verify_fractional_barrier import rows as fb
from verify_sorted_fragments import rows as sf

l, L = logs(2)
r, R = logs(3)
a, A = F(".63092975357"), F(".63092975358")
check(a < l / R and L / r < A)
lo = (a * logs(1 / A)[0] + (1 - A) * logs(1 / (1 - a))[0]) / L
hi = (A * logs(1 / a)[1] + (1 - a) * logs(1 / (1 - A))[1]) / l
kappa = F(".05004447")
check(1 - hi > kappa)


def up(t):
    return F(int(t * 10**9) + 1, 10**9)


def row(t, q, toll, sign, reduction=0):
    check(F(".555") <= t < 1)
    cost = (A * logs(1 / t)[1] + (1 - a) * logs(1 / (1 - t))[1]) / l - lo
    lower, upper = logs(t / (1 - t))
    slope = lower / R if sign > 0 else upper / r
    slope = slope - reduction
    return up(cost + toll), F(1, q), -sign * up(-sign * slope)


neg = [row(F(t, 1000), q, F(e, 2 * 10**6), -1) for _, t, q, e, _ in fb]
neg += [row(F(t, 1000), 11, F(e, 2 * 10**6), -1) for t, e, _ in sf]
pos = [
    row(F(5, 8), 11, F(225, 2 * 10**6), 1, F(5, 11)),
    row(F(647, 1000), 8, F(450, 2 * 10**6), 1, F(7, 16)),
]
for t, gamma in [(F(12, 19), 515), (F(9, 14), 1550), (F(11, 17), 2100)]:
    loss = F(gamma, 4 * 10**6)
    pos.append(row(t, 2, loss, 1, loss))


def mixtures(rows, sign, s):
    for c, b, v in rows:
        if sign * (v - s) >= 0:
            yield c, b
    for (c, b, v), (d, g, w) in combinations(rows, 2):
        if (v - s) * (w - s) < 0:
            u = (s - v) / (w - v)
            yield c + (d - c) * u, b + (g - b) * u


def intervals(s, budget, price):
    low = min((c - price) / (budget - b) for c, b in mixtures(neg, -1, s))
    for c, b in mixtures(pos, 1, s):
        if b == budget:
            if c <= price:
                yield low, None
        elif b < budget:
            yield max(low, (c - price) / (budget - b)), None
        else:
            h = (price - c) / (b - budget)
            if h >= low:
                yield low, h


def prove(H, gain, last, granularity):
    budget = 2 / H - 1
    price = kappa - F(gain) / H
    check(max(b for _, b, _ in neg) < budget)
    check(min(v for _, _, v in neg) < F(".202"))
    I = []
    for j in range(201 * granularity + 1, last * granularity + 1):
        s = F(j, 1000 * granularity)
        for low, high in intervals(s, budget, price):
            if low <= 0 and high is None:
                print("single mixture", H, gain, j)
                return
            I.append((low, high, s))
    right = F(0)
    for low, high, s in sorted(I, key=lambda y: y[0]):
        if low > right:
            print("gap between", float(right), float(low), "at", float(s))
            break
        if high is None:
            print("verified", H, "gain", gain, "mixtures", len(I))
            return
        right = max(right, high)
    raise ArithmeticError("coverage not verified")


if __name__ == "__main__":
    prove(F(5, 3), ".07763", 370, 5)
    prove(F(3, 2), ".07395", 450, 5)


def schedules():
    barrier, penalty, b = F(".92237"), F(".37"), F(".03461555")
    v = a * (1 - b)
    check(F(1, 2) < v < 1)
    check(1 - (v * logs(1 / v)[1] + (1 - v) * logs(1 / (1 - v))[1]) / l > b)
    check(R / l < F("1.585"))
    for time, target in [
        (2, ".94022"),
        (3, ".93110"),
        (4, ".92648"),
        (5, ".92403"),
        (6, ".92330"),
        (7, ".92278"),
        (8, ".92257"),
        (9, ".922465"),
        (10, ".922409"),
        (12, ".92238"),
        (15, ".922371"),
        (18, ".92237012"),
        (20, ".92237004"),
    ]:
        x, z = F(1), F(target) - F(".00000001")
        t, count = F(0), 0
        while x - z > b * x:
            g = min(x - z, (z - barrier * x) / penalty)
            w = (x - z + penalty * g) / (1 - barrier)
            check(0 < g <= F(".07") * w <= F(".07") * x)
            check(x - (1 - barrier) * w + penalty * g <= z)
            t += F(5, 3) * w
            count += 1
            x -= g
        w = (x - z) / b
        check(0 <= w <= x and x - b * w <= z and F(".585") * w < z)
        check(t + w < time)
        print("time", time, "target", target, "stages", count)


if __name__ == "__main__":
    schedules()
