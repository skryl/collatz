#!/usr/bin/env python3
"""Projected ternary fourth moments. Keep verify_modulation.py and its
dependency verify_ternary_fourth.py alongside. Python 3.9+, C++17.
"""

from fractions import Fraction as F
from math import isqrt

from verify_modulation import check, evaluate


def root(x, n):
    scale = 10**14
    v = x * scale**n
    r = v.numerator // v.denominator
    while n > 1:
        r = isqrt(r)
        n //= 2
    return F(r + 1, scale)


def proj(a, b, depth, values, total, scale, weights, loss):
    m = depth - 1
    h = [F(3**m * x, 3 * scale**4) for x in values]
    check(max(h) == h[0] and h[0] > 0)
    U = root(h[0], 4)
    E = root(F(3**m * (total - scale) ** 4, scale**4), 4)
    D = (U + E) ** 4
    check(h[0] <= U**4 and 3**m * (total - scale) ** 4 <= scale**4 * E**4)
    err = 2 * U * E + E * E

    def bound(L):
        if L == -1:
            return F(1)
        c = b - a
        # Negative binomial probabilities, rounded down to 96 bits.
        e = []
        x, y = a**L, b**L
        unit = 2**96
        for t in range(2 * L + 120):
            e.append((x * unit) // y)
            x, y = x * c * (L + t), y * b * (t + 1)
        check(sum(e) <= unit)
        V = h[0] + sum(
            (v - h[0]) * 2 * F(sum(x * y for x, y in zip(e, e[d:])), unit**2)
            for d, v in enumerate(h[1:], 1)
        )
        q = (root(V, 2) + err) ** 2 / D
        check(0 <= q <= 1)
        return q

    log3 = sum(F(1, 4**j * (2 * j + 1)) for j in range(20))
    check(log3 > F("1.09861"))
    lam = 1 + F(loss, 10**6) * F("1.09861")
    ns = [0, 3, 7, 12, 20, 32, 45, 65, 85, 110, 140, 160, 190, 240, 310, 400, 500, 650]
    J, K, value = F(0), F(1), F(0)
    for r, (i, weight) in enumerate(zip(ns, weights)):
        check(weight > 0)
        q = bound(i - 1)
        J += weight
        K += weight * q
        y = lam ** (-i) - (lam ** (-ns[r + 1]) if r + 1 < len(weights) else 0)
        value += y * (K * K / (4 * J))
    check(1 <= len(weights) <= len(ns))
    goal = (lam - 1) * lam ** (m - 1) / D
    print(
        "parameter",
        a,
        b,
        "D",
        float(D),
        "multiplier",
        float(value),
        "<",
        float(goal),
        "loss",
        loss,
        flush=True,
    )
    check(value < goal)


def params(a):
    data = {
        9: (
            14,
            18,
            56,
            40,
            [1128, 780, 1236, 1509, 2193, 2692, 3359, 4247, 5349, 9066, 15309, 19255],
            1550,
        ),
        14: (
            23,
            17,
            55,
            96,
            [
                410,
                254,
                386,
                464,
                657,
                782,
                946,
                1119,
                1186,
                1393,
                1252,
                1181,
                1836,
                2746,
                4054,
                7014,
                31768,
                40623,
            ],
            108,
        ),
        11: (
            17,
            18,
            56,
            96,
            [
                1298,
                919,
                1472,
                1807,
                2641,
                3253,
                4035,
                4852,
                5145,
                5981,
                5267,
                4815,
                7129,
                9703,
                11497,
                12419,
                15031,
                18000,
            ],
            2100,
        ),
    }
    b, depth, prec, maxd, weights, loss = data[a]
    return (a, b, depth, prec, maxd), [F(v, 10000) for v in weights], loss


if __name__ == "__main__":
    for a in [9, 14, 11]:
        args, weights, loss = params(a)
        proj(*args[:3], *evaluate(*args), weights, loss)
