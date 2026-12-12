#!/usr/bin/env python3
"""Exact corrections for adaptive excursions. Run alongside the existing checkers.
Python 3.9+, C++17 with __uint128_t, ~3 GiB of memory. --rates-only skips tables.
"""
import argparse
from fractions import Fraction as F
from pathlib import Path
import subprocess
import tempfile

import verify_fractional_barrier as fb
import verify_weighted_budget as wb
from verify_endpoint import check, kappa, logs, row

ETA = F(".00332")
MULTIPLIER = 1010980


def cubic():
    source = Path(__file__).with_name("verify_trit_cubic.cpp").read_text()
    # Preserve the complete integer verification loop. Only the depth, threshold
    # and parameters of the floating search for a candidate table change.
    for old, new in [
        ("R = 6561, N = 3 * R", "R = 19683, N = 3 * R"),
        ("1017220;", f"{MULTIPLIER};"),
        ("150, 70, 60, 170", "150, 70, 60, 75, 122"),
        ("i < 4; ++i)", "i < 5; ++i)"),
        ("i < 3, std::move(v)", "i < 4, std::move(v)"),
        ("depth 8", "depth 9"),
    ]:
        check(source.count(old) == 1)
        source = source.replace(old, new)
    return source


def tables():
    with tempfile.TemporaryDirectory() as temp:
        exe = str(Path(temp) / "verify")
        for label, source in [("binary", fb.CPP), ("ternary", cubic())]:
            subprocess.run(
                ["c++", "-O3", "-march=native", "-std=c++17", "-x", "c++", "-", "-o", exe],
                input=source, text=True, check=True,
            )
            if label == "binary":
                fb.certify(exe, 639, 1000, 420, 10, 240, 9)
                print("binary order 9 passed", flush=True)
            else:
                subprocess.run([exe], check=True)


def rates():
    check(logs(3)[0] > F("1.09861"))
    check(F(MULTIPLIER, 10**6) < (1 + F("1.09861") * ETA)**3)
    check(10**6 * 3 * (3 * 10**10)**3 < 2**128)
    check(3 * MULTIPLIER * (10**10)**3 < 2**128)
    options = wb.pos + [
        row(F(".63"), 3, ETA/2, 1, ETA/2),
        row(F(".639"), 9, F(".000420")/2, 1, F(4, 9)),
    ]
    p, tau, Q = F(".74"), F(".14"), F(".0151")
    cap = F(".39")
    gain = F(".081712")
    cheap_cap, cheap_gain = F(".366"), F(".08160")
    check(F("1.585") * F(".55") < 1)
    check(1/F(".55") > F(9, 5))
    check((4 * F(".555")**2)**5 < 3**9 * (1 - 4 * F(".445")**2)**5)
    special = F(".000221")
    cs, bs, slope = row(F(5,8), 11, F(".000225")/2, 1, F(5,11))
    check(cs < special and bs == F(1,11) and slope > F(".0104"))

    def verify_choice(t, A, lower, surcharge, bound, goals):
        B = 1 + p - t - A
        check(A * (1 + lower) >= p)
        check(F(".45") < A / (A+B) < B / (A+B) < F(".55"))
        check(0 < t < p and (p - (1-bs)*t) / (F("1.585") * A) > F(".5"))
        total = t * (kappa - special) - surcharge * Q * (A+B)
        # Same convex test as WB with a common surcharge applied to z_+ afterwards.
        wb.pos = [(c, b, s+surcharge) for c, b, s in options]
        for length, need, goal in zip((A,B), (p - (1-bs)*t, p), goals):
            budget = 1 - need/length
            check(F(1,8) < budget)
            model = 2/(1+budget)
            wb.prove(model, goal, bound)
            total += length * goal/model
        print("gain", total, float(total))
        return total

    original = wb.pos
    try:
        check(verify_choice(tau, F(".729"), Q, 0, cap,
                            (F(".080901"), F(".080929"))) > gain)
        check(verify_choice(tau, p, 0, F(".04"), cap,
                            (F(".081677"), F(".082229"))) > gain)
        # Unmodified slopes and a single common price in both families.
        t = F(".125")
        b0 = min((1-bs)*t/p, 1 - p/(1-t))
        price = kappa - (cheap_gain + F(".00000001") - t*(kappa-special))/(1+p-t)
        wb.pos = options
        model = 2/(1+b0)
        wb.prove(model, model*(kappa-price), cheap_cap)
        # Unrestricted single-date estimates.
        wb.prove(F('1.74'), F('.08092'), F('.358'))
        wb.prove(F('1.75'), F('.08088'), F('.354'))
        wb.prove(F('1.77'), F('.08070'), F('.343'))
        check(F(1,8) < b0)
        check(p < 1-t and F(".45") < p/(1+p-t))
        check((p - (1-bs)*t)/(F("1.585")*p) > F(".5"))
    finally:
        wb.pos = original

    # Paths with little time above their running minimum.
    c1, _, s1 = row(F(".599"), 11, F(".000086")/2, -1)
    cp, _, sp = row(F(12,19), 2, F(".000515")/4, 1, F(".000515")/4)
    check(s1 < cheap_cap < cap < sp and cp < c1)
    check((kappa - c1)*(1+p) > cheap_gain)
    c2, _, s2 = row(F(".600"), 11, F(".000091")/2, -1)
    check(s2 < cap and cp < c2 and (kappa-c2)*(1+p) > gain)
    check(tau < (1+p)/10 and F(9,110)+F(1,20) < 2/(1+p)-1)
    check(gain - cap * F(".000001") > F(".081711"))
    for time, target in [
        (2, ".93786"), (3, ".92868"), (4, ".92312"), (5, ".92059"),
        (6, ".91955"), (7, ".91886"), (8, ".91862"), (9, ".91844"),
        (10, ".918368"), (12, ".918307"), (15, ".9182906"),
        (18, ".91828832"), (20, ".91828809"),
    ]:
        g, B = (cheap_gain, cheap_cap) if time <= 6 else (gain, cap)
        elapsed, count = wb.schedule(1+p, g, B, F(target))
        check(elapsed < time)
        print("time", time, "target", target, "stages", count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rates-only", action="store_true")
    args = parser.parse_args()
    rates()
    if not args.rates_only:
        tables()
