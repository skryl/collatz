#!/usr/bin/env python3
"""Check packed rows of formal/Collatz/TritTable.lean with Python integers.

Optional --generate OUT uses NumPy to search for the tables and emits a
fresh copy of the supplied Lean template with the three row tables replaced.
Verification alone needs only the Python standard library.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import re

R = 81
N = 243
P = 1_709_000_051
B = 1_000_000_000
D = P + B
COLUMNS = dict(A=R, U=N, W=N)
DEFAULT = Path(__file__).resolve().parents[1] / "formal/Collatz/TritTable.lean"


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def verify(rows):
    def get(key, c, x):
        width = COLUMNS[key]
        index = (2 * (c % width) - 1) // 3
        return rows[key][index][x % width]

    for key, width in COLUMNS.items():
        check(len(rows[key]) == 2 * width // 3, key)
        for row in rows[key]:
            check(len(row) == width and 1 <= min(row) <= max(row) <= 2**28, key)

    peak = Fraction(0)
    steps = lifts = 0
    for c in range(N):
        if c % 3 == 0:
            continue
        prev = (c + N * (c % 2)) // 2
        for x in range(N):
            extra = 0
            if (x + prev) % 3 == 1:
                extra = 3 * P * get("A", prev, (x + prev - 1) // 3)
            check(B * get("U", prev, x) + extra <= D * get("U", c, x), "U", c, x)
            rhs = P * get("U", 2*c, 2*x) + B * get("W", 2*c, 2*x)
            check(rhs <= D * get("W", c, x), "W", c, x)
            steps += 1
            if x < R:
                sq = sum(get("W", c, x + j*R)**2 for j in range(3))
                base = 3 * get("A", c, x)**2
                check(100000 * sq <= 103026 * base, "lift", c, x)
                peak = max(peak, Fraction(sq, base))
                lifts += 1
    print(f"{steps} U inequalities, {steps} W inequalities, {lifts} quadratic bounds")
    print(f"maximum ratio {peak} <= 103026/100000")


def packed_tree(rows, indent="  ", index=0):
    if len(rows) == 1:
        return "0x" + "".join(f"{x-1:07x}" for x in reversed(rows[0]))
    mid = len(rows) // 2
    child = indent + "  "
    left = packed_tree(rows[:mid], child, index)
    right = packed_tree(rows[mid:], child, index + mid)
    return f"if h < {index + mid} then\n{child}{left}\n{indent}else\n{child}{right}"


def table(source, replacement=None):
    rows = {}
    for key, width in COLUMNS.items():
        start = source.index(f"private def {key}Row (h : ℕ) : ℕ :=\n  ")
        start = source.index("\n", start) + 3
        stop = source.index(f"\n\ndef {key} (", start)
        if replacement is None:
            values = re.findall(r"0x([0-9a-f]+)", source[start:stop])
            rows[key] = [[1 + int(s[i-7:i], 16) for i in range(len(s), 0, -7)]
                         for s in values]
            check(all(len(s) == width * 7 for s in values), key)
            check(packed_tree(rows[key]) == source[start:stop], "index tree", key)
        else:
            source = source[:start] + packed_tree(replacement[key]) + source[stop:]
    return rows if replacement is None else source


def search():
    import numpy as np

    c = np.array([i for i in range(N) if i % 3], dtype=np.int64)[:, None]
    x = np.arange(N, dtype=np.int64)[None, :]
    prev = (122*c) % N
    prev_idx = ((2*prev-1)//3).ravel()
    next_idx = (2*((2*c) % N)-1)//3
    next_x = 2*x % N
    prev_a = (2*(prev % R)-1)//3
    cond = (x + prev) % 3 == 1
    col = ((x + prev)//3) % R

    # Approximate power iteration. Eighty-one ternary target classes
    # and three possible lifts of each unit coefficient.
    a = np.ones((54, R))
    for _ in range(400):
        q = np.where(cond, 3*P*a[prev_a, col], 0) / D
        u = q
        for _ in range(23):
            u = q + (B/D)*u[prev_idx]
        g = (P/D)*u[next_idx, next_x]
        w = g
        for _ in range(23):
            w = g + (B/D)*w[next_idx, next_x]
        score = (w**2).reshape(3, 54, 3, R).mean(axis=2).max(axis=0)
        a = np.sqrt(score / score.max())

    # Round the eigenvector, then take integer supersolutions.
    a = np.rint(a * 10**8).astype(np.int64)
    q = np.where(cond, 3*P*a[prev_a, col], 0)
    u = np.ones_like(q)
    for _ in range(81):
        u = (D-1+q+B*u[prev_idx])//D
    g = P*u[next_idx, next_x]
    w = np.ones_like(q)
    for _ in range(81):
        w = (D-1+g+B*w[next_idx, next_x])//D
    return dict(A=a.tolist(), U=u.tolist(), W=w.tolist())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=DEFAULT)
    parser.add_argument("--generate", type=Path, metavar="OUT")
    args = parser.parse_args()
    text = args.table.read_text(encoding="utf-8")
    if args.generate is not None:
        rows = search()
        text = table(text, rows)
        check(table(text) == rows, "pack/unpack")
    verify(table(text))
    if args.generate is not None:
        args.generate.write_text(text, encoding="utf-8")
