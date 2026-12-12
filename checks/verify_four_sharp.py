#!/usr/bin/env python3
"""Independent table audit for Collatz/BarrierFourSharpTable.lean.

Usage: python3 checks/verify_four_sharp.py [path/to/BarrierFourSharpTable.lean]
"""

import sys
from fractions import Fraction
from itertools import product
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("four-copy table audit failed")


def certify(path):
    packed = int(path.read_text().split("def packed : ℕ := ")[1].splitlines()[0], 0)
    lanes = {}
    for i in range(4**5):
        key = tuple(1 + 2 * (i // (4**j) % 4) for j in range(4)) + (i // 256,)
        lanes[key] = packed % 65536
        packed //= 65536
    check(not packed and min(lanes.values()) >= 50000 and max(lanes.values()) <= 100000)
    a, b = 1709000051, 1000000000
    ratios = []
    for coeff in product((1, 3, 5, 7), repeat=4):
        for target in range(8):
            # For X' = T(X), 3X = 2 * (3 if even else 1) * X' - parity.
            row = 0
            for bits in product(range(2), repeat=4):
                carry = 3 * target + sum(c * t for c, t in zip(coeff, bits))
                if carry % 2:
                    continue
                new = tuple((c if t else 3 * c) % 8 for c, t in zip(coeff, bits))
                weight = a ** sum(bits) * b ** (4 - sum(bits))
                row += weight * lanes[new + ((carry // 2) % 4,)]
            ratios.append(Fraction(row, (a + b) ** 4 * lanes[coeff + (target % 4,)]))
    check(max(ratios) <= Fraction(5005, 10000))
    print("lane bounds", min(lanes.values()), max(lanes.values()))
    print("rows checked", len(ratios))
    print("maximum", max(ratios), float(max(ratios)))


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    default = root / "formal" / "Collatz" / "BarrierFourSharpTable.lean"
    certify(Path(sys.argv[1]) if len(sys.argv) > 1 else default)
