"""Finite lower certificates for expected charged departures of t and 3t-1."""
def update(gap, offset, bit):
    left = bit
    right = 3**gap * bit + offset
    new_gap = gap + right % 2 - left % 2
    x = (3**bit * left + bit) // 2
    y = (3**(right % 2) * right + right % 2) // 2
    if new_gap >= 0:
        return new_gap, y - 3**new_gap * x
    return -new_gap, x - 3**(-new_gap) * y


def certificate(depth=200, max_gap=7, offset_limit=40):
    weights = {(1, -1): 1}
    total = 1
    graph = {}
    for step in range(depth):
        total = 2 * (total + sum(value for (g, c), value in weights.items() if g == 0 and c % 2))
        next_weights = {}
        for state, value in weights.items():
            if state not in graph:
                targets = [update(*state, bit) for bit in (0, 1)]
                graph[state] = [(g, c) for g, c in targets if (g, c) != (0, 0)
                                and g <= max_gap and abs(c) <= offset_limit * 3**g]
            for target in graph[state]:
                next_weights[target] = next_weights.get(target, 0) + value
        weights = next_weights
        if step+1 in [12,20,40,80,120,200,400,800]:
            print(step+1, len(graph), (total*1000000) // (1 << (step+1)))
    return total, 1 << depth


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    numerator, denominator = certificate()
    print(numerator, denominator)
    assert numerator * 1000000 >= 3935937 * denominator
