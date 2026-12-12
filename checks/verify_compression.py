"""Exact rational comparisons for adaptive shortcut compression (Python 3.9+)."""

from fractions import Fraction as F


def check(ok):
    if not ok:
        raise ArithmeticError("failed comparison")


def logs(x):
    """Natural log interval using the first 50 terms and a positive tail."""
    x = F(x)
    check(x >= 1)
    u = (x - 1) / (x + 1)
    v = sum(2 * u**j / j for j in range(1, 100, 2))
    return v, v + 2 * u**101 / (101 * (1 - u * u))


l2, u2 = logs(2)
l3, u3 = logs(3)
a = F("0.63092975357")
check(a < l2 / u3 and u2 / l3 < F("0.63092975358"))
check(u3 / l2 < F("1.585"))


def entropy(x):
    """Upper bound on binary entropy at x >= 1/2."""
    check(F(1, 2) <= x < 1)
    return (x * logs(1 / x)[1] + (1 - x) * logs(1 / (1 - x))[1]) / l2


# Input pair certified independently by verify_arcs_extension2.py.
A, B = F(".930385"), F(".429019")
check(F(".840") > F(".585") * F(10, 7))
binary = F(".03461555")
check(1 - entropy(a * (1 - binary)) > binary)
print("intercept and final binary comparison passed")


def schedule(target, deadline, stages):
    z, rank = F(target) - F("0.00000001"), F(1)
    t = F(0)
    check(A < z < 1)
    for _ in range(stages):
        check(rank - z > binary * rank)
        g = min(rank - z, (z - A * rank) / B)
        w = (rank - z + B * g) / (1 - A)
        check(0 < g <= F(".07") * w and w <= rank)
        check(rank - (1 - A) * w + B * g <= z)
        check(F(".84") * w < rank - g)
        t += w + 3 * (w - g) / 7
        rank -= g
    u = (rank - z) / binary
    check(0 <= u <= rank and rank - binary * u <= z)
    check(F(".585") * u < z)
    t += u
    check(t < F(deadline))
    print(
        "target",
        target,
        "stages",
        stages,
        "binary",
        bool(u),
        "time",
        float(t),
        "<",
        deadline,
    )


for row in [
    (".965385", "1", 0),
    (".945193", "2", 1),
    (".936277", "3", 2),
    (".933125", "4", 3),
    (".932", "4.655", 3),
    (".931661", "5", 3),
    (".930918", "6", 4),
    (".93061", "7", 5),
    (".9305", "7.972", 5),
    (".930434", "9", 6),
    (".930405", "10", 7),
    (".9304", "10.463", 7),
    (".930395", "11", 8),
    (".93039", "11.806", 8),
    (".930387", "13", 9),
    (".930386", "13.842", 10),
    (".9303855", "15", 10),
    (".9303852", "16", 11),
    (".93038508", "17", 12),
    (".93038505", "17.834", 12),
]:
    schedule(*row)


def fourth_increment(m, num, den):
    # Integer Bernoulli V_m law and autocorrelation. These small convolutions
    # can be performed directly, with no transform or integer packing.
    w = [1]
    for _ in range(m):
        n = 2 * len(w)
        inv = pow(3, -1, n)
        a = [0] * n
        for i, value in enumerate(w):
            a[2 * i] += value * (den - num)
            a[(2 * i + 1) * inv % n] += value * num
        w = a
    check(sum(w) == den**m)
    d = [sum(w[j] * w[(j + i) % n] for j in range(n)) for i in range(n)]
    check(sum(d) == den ** (2 * m))
    return F(n * sum((x - y) ** 2 for x, y in zip(d, d[n // 2 :])), 2 * den ** (4 * m))


def candidates():
    target = F(".930487")
    g = F(".01339")
    s = (1 - g) / 7
    e = (1 - g) * entropy(a / (1 - g))
    check(e < F(".930476") < target)
    print("suffix entropy exponent at most", float(e))
    c, gamma = F(".000002"), F(".000165")
    p = F(12, 19)
    amax = F(".63092975358")
    hmin = (a * logs(1 / amax)[0] + (1 - amax) * logs(1 / (1 - a))[0]) / u2
    check((amax * logs(1 / p)[1] + (1 - a) * logs(1 / (1 - p))[1]) / l2 - hmin <= c)
    check(fourth_increment(10, 12, 19) < gamma * l2)
    delta = F(".001305") + F(".000010") / 4 - c - gamma / 4
    z = (
        F(".05004447")
        + 2 * F(".001305")
        - 3 * F(".001314")
        - F(".000010") / 12
        - F(".000001")
    )
    check(3 * z / 7 <= F(".020877"))
    check(1 - F(".05004447") + F(".001305") - 3 * z / 7 <= A)
    x = A + F(".020877") * g - delta * s
    check(x < target)
    print("refined candidate barrier exponent", float(x), "<", float(target))


candidates()
