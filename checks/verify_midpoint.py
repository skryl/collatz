#!/usr/bin/env python3
"""Ternary primitive projection at p=12/19, alongside verify_projection.py."""

from fractions import Fraction as F

from verify_projection import evaluate, proj

weights = [
    773,
    505,
    782,
    945,
    1358,
    1649,
    2032,
    2443,
    2621,
    3110,
    2806,
    2658,
    4098,
    5984,
    7990,
    10734,
    20400,
    36826,
]


def midpoint(values, total, scale):
    proj(12, 19, 18, values, total, scale, [F(v, 10000) for v in weights], 515)


if __name__ == "__main__":
    midpoint(*evaluate(12, 19, 18, 55, 96))
