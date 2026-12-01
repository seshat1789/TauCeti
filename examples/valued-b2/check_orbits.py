"""Independently enumerate all two-by-two matrix orbits over F3 inside F9."""
from collections import Counter, deque
import argparse
from itertools import product
import json
from pathlib import Path

# a + b*i is represented by a + 3*b, with i*i = -1.
def add(x, y):
    return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)


def multiply(x, y):
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return (a*c - b*d) % 3 + 3 * ((a*d + b*c) % 3)


def moves(m):
    a, b, c, d = m
    # Row operations over F9. Scaling by 1+i gives every nonzero scalar.
    yield c, d, a, b
    yield add(a, c), add(b, d), c, d
    yield multiply(4, a), multiply(4, b), c, d
    # Column operations over F3, the source field.
    yield b, a, d, c
    yield add(a, b), b, add(c, d), d
    yield multiply(2, a), b, multiply(2, c), d


def ranks(m):
    a, b, c, d = m
    base_image = {(add(multiply(x, a), multiply(y, b)), add(multiply(x, c), multiply(y, d)))
                  for x, y in product(range(3), repeat=2)}
    base_rank = {1: 0, 3: 1, 9: 2}[len(base_image)]
    extension_rank = 0 if not any(m) else 1 + (multiply(a, d) != multiply(b, c))
    return base_rank, extension_rank


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path, help="write the orbit counts as JSON")
    args = parser.parse_args()
    generator_powers = {1}
    x = 4
    while x not in generator_powers:
        generator_powers.add(x)
        x = multiply(x, 4)
    assert generator_powers == set(range(1, 9))
    remaining = set(product(range(9), repeat=4))
    orbit_sizes = {}
    while remaining:
        seed = min(remaining)
        orbit = {seed}
        queue = deque([seed])
        while queue:
            for other in moves(queue.popleft()):
                if other not in orbit:
                    orbit.add(other)
                    queue.append(other)
        assert orbit <= remaining
        remaining.difference_update(orbit)
        signature = ranks(seed)
        assert signature not in orbit_sizes
        assert Counter(map(ranks, orbit)) == {signature: len(orbit)}
        orbit_sizes[signature] = len(orbit)
    assert set(orbit_sizes) == {(0, 0), (1, 1), (2, 1), (2, 2)}
    result = {f"{r},{c}": count for (r, c), count in sorted(orbit_sizes.items())}
    assert sum(result.values()) == 9**4
    print(result)
    if args.record:
        args.record.write_text(json.dumps(result, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
