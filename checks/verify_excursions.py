#!/usr/bin/env python3
"""Rational exponents for CollatzExcursions after verify_trit_rates.py."""
from fractions import Fraction as F
from verify_endpoint import check, kappa, row
from verify_weighted_budget import pos, prove, schedule


def verify():
    # Trit cubic option with the loss certified by verify_trit_cubic.cpp.
    pos.append(row(F(63,100), 3, F(".00260"), 1, F(".00260")))
    p = F(".749")
    t = F(".1277")
    a, b = p, 1-t
    check(a+b+t == 1+p)
    check(t < p and F(".46") < a/(a+b) < b/(a+b) < F(".54"))
    check(F("1.585")*F(".54") < 1)
    # The entropy bound for the smaller boxes uses 1/.54 > 11/6.
    check(1/F(".54") > F(11,6))
    check((4*F(".555")**2)**6 < 3**11 * (1-4*F(".445")**2)**6)
    bs = F(1,11)
    cs, b0, slope = row(F(5,8), 11, F(".000225")/2, 1, F(5,11))
    check(bs == b0 and cs <= F(".000221") and slope > F(".0104"))
    check(5**200 < 3**293 and F(93,200)+F(5,11) < F(".92"))
    total = t * (kappa-F(".000221"))
    for length, cap, benefit in [
        (a, p-(1-bs)*t, F(".080231")), (b, p, F(".080286"))
    ]:
        budget = 1-cap/length
        ell = 2/(1+budget)
        check(F(1,8) < budget)
        prove(ell, benefit, F(".355"))
        total += benefit*length/ell
    # Small total length above the running minimum.
    c1, _, s1 = row(F(".596"), 11, F(".000074")/2, -1)
    c2, _, s2 = row(F(".597"), 11, F(".000077")/2, -1)
    check((3*c1+c2)/4 < F(".00368"))
    check((3*s1+s2)/4 < F(".355"))
    cp, _, sp = row(F(12,19), 2, F(".000515")/4, 1, F(".000515")/4)
    check(cp < F(".00368") and sp > F(".355"))
    check(t < (1+p)/10 and F(9,110)+F(1,20) < 2/(1+p)-1)
    check((kappa-F(".00368"))*(1+p) > F(".081032"))
    print("certified gain", total, ">", F(".081032"))
    check(total > F(".081032"))

    for time, target in [
        (2,'.93793'),(3,'.92900'),(4,'.92349'),(5,'.92108'),
        (6,'.92005'),(7,'.91941'),(8,'.91923'),(9,'.91908'),
        (10,'.919026'),(12,'.918981'),(15,'.9189696'),
        (18,'.91896818'),(20,'.91896805')
    ]:
        elapsed, count = schedule(1+p, F(".081032"), F(".355"), F(target))
        check(elapsed < time)
        print("time", time, "target", target, "stages", count)



if __name__ == "__main__":
    verify()
