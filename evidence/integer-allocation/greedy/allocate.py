"""Exact integer allocation for stratified sampling with equal per-draw costs."""

from fractions import Fraction
from heapq import heapify, heappop, heappush


def allocate(amplitudes, lower_bounds, budget):
    """Return one minimum-variance allocation, resolving equal gains by index.

    Amplitudes are exact rational weighted standard deviations. A stratum with
    nonzero amplitude needs at least one draw. The budget counts all draws.
    """
    a = tuple(map(Fraction, amplitudes))
    lower = tuple(lower_bounds)
    if len(a) != len(lower) or any(x < 0 for x in a):
        raise ValueError("supply one nonnegative amplitude per lower bound")
    if type(budget) is not int or any(type(x) is not int or x < 0 for x in lower):
        raise ValueError("use an integer budget and nonnegative integer lower bounds")
    counts = [max(bound, int(x != 0)) for bound, x in zip(lower, a)]
    extra = budget - sum(counts)
    if extra < 0 or (extra and not counts):
        raise ValueError("infeasible total budget")

    def priority(i):
        n = counts[i]
        gain = a[i] ** 2 / (n * (n + 1)) if n else Fraction(0)
        return -gain, i

    queue = [priority(i) for i in range(len(counts))]
    heapify(queue)
    for _ in range(extra):
        _, i = heappop(queue)
        counts[i] += 1
        heappush(queue, priority(i))
    return tuple(counts)
