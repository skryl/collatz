#!/usr/bin/env python3
"""Additional trit row. Requires the separate integer cubic certificate."""

from fractions import Fraction as F

from verify_endpoint import row
from verify_weighted_budget import check, logs, pos, prove, schedule

if __name__ == "__main__":
    eta = F(".00520")
    p = F(63, 100)
    check(F(1017220, 10**6) < (1 + F("1.09861") * eta) ** 3)
    check(F("1.09861") < logs(3)[0])
    pos.append(row(p, 3, eta / 2, 1, eta / 2))
    L, gain, penalty = F(7, 4), F(".08028"), F(".347")
    prove(L, gain, penalty)
    for time, target in [
        (2, ".93818"),
        (3, ".92944"),
        (4, ".92405"),
        (5, ".92173"),
        (6, ".92073"),
        (7, ".92013"),
        (8, ".91996"),
        (9, ".91982"),
        (10, ".91978"),
        (12, ".919732"),
        (15, ".9197214"),
        (18, ".91972015"),
        (20, ".91972005"),
    ]:
        t, count = schedule(L, gain, penalty, F(target))
        check(t < time)
        print("time", time, "target", target, "stages", count)
