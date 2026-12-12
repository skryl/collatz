#!/usr/bin/env python3
"""Check the conditional-barrier compression schedules and suffix entropy.
Place beside verify_binary_barrier.py. Standard Python 3.9+.
"""

from fractions import Fraction as F

from verify_binary_barrier import check, logs

A, B, b = F(".92851"), F(".432"), F(".03461555")
l, L = logs(2)
r, R = logs(3)
a = F(".63092975357")
check(a < l / R < F(".631") and R / l < F("1.585"))
check(F(".585") * F(22, 15) == F(".858"))
check(F(".858") + F(".07") < A)


def entropy(x):
    check(F(1, 2) < x < 1)
    return (x * logs(1 / x)[1] + (1 - x) * logs(1 / (1 - x))[1]) / l


def schedule(target, deadline):
    z = F(target) - F(".00000001")
    x = F(1)
    t = 0
    stages = 0
    check(A < z < x)
    while x - z > b * x:
        g = min(x - z, (z - A * x) / B)
        w = (x - z + B * g) / (1 - A)
        check(0 < g <= F(".07") * w and w <= x)
        check(x - (1 - A) * w + B * g <= z)
        check(F(".858") * w < x - g)
        t += w + 7 * (w - g) / 15
        x -= g
        stages += 1
    u = (x - z) / b
    check(0 <= u <= x and x - b * u <= z)
    check(F(".585") * u < z)
    t += u
    check(t < F(deadline))
    print(
        "exponent",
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


def main():
    check(1 - entropy(a * (1 - b)) > b)
    for row in [
        (".944329", 2),
        (".934871", 3),
        (".931691", 4),
        (".93", 5),
        (".929119", 6),
        (".928805", 7),
        (".92865", 8),
        (".92857", 9),
        (".928538", 10),
        (".928516", 12),
        (".928511", 15),
        (".92851007", 18),
    ]:
        schedule(*row)
    g = F(".01450031")
    e = (1 - g) * entropy(a / (1 - g))
    y = A + F(".02273") * g
    check(max(e, y) < F(".92884"))
    print("candidate exponents", float(e), float(y), "both below .92884")


if __name__ == "__main__":
    main()
