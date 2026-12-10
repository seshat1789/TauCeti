"""Compare every certificate and witness with an independent global-minimum oracle."""

from fractions import Fraction as F
from itertools import product

from certify import improving_transfer


def splits(total, size):
    if size == 0:
        if total == 0:
            yield ()
        return
    for first in range(total + 1):
        for tail in splits(total - first, size - 1):
            yield (first, *tail)


checked = optimal = witnesses = 0
for size in range(4):
    for q in product((0, F(1, 4), 1, 2), repeat=size):
        for lower in product(range(3), repeat=size):
            floor = tuple(max(bound, int(weight > 0)) for weight, bound in zip(q, lower))
            for extra in range(5):
                costs = {}
                for e in splits(extra, size):
                    n = tuple(x + y for x, y in zip(floor, e))
                    costs[n] = sum(F(x, y) for x, y in zip(q, n) if y)
                if not costs:
                    continue
                best = min(costs.values())
                for n, value in costs.items():
                    answer = improving_transfer(q, lower, sum(floor) + extra, n)
                    checked += 1
                    assert (answer is None) == (value == best)
                    if answer is None:
                        optimal += 1
                        continue
                    donor, recipient, reduction = answer
                    assert donor != recipient and reduction > 0
                    m = list(n)
                    m[donor] -= 1
                    m[recipient] += 1
                    assert costs[tuple(m)] == value - reduction
                    witnesses += 1

# These coefficients round to the same binary64 number.
h = 2**80
assert improving_transfer((h, h+1), (1, 1), 3, (2, 1)) == (0, 1, F(1, 2))
for bad in [((1,), (0,), 0, (0,)), ((), (), 1, ()), ((1,), (2,), 1, (1,))]:
    try:
        improving_transfer(*bad)
    except ValueError:
        pass
    else:
        raise AssertionError(bad)
print(f"{checked} allocations, {optimal} optimal certificates, {witnesses} improving witnesses")
