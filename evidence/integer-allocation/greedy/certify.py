"""Verify a proposed fixed-budget stratified allocation from its final counts."""

from fractions import Fraction


def improving_transfer(squared_amplitudes, lower_bounds, budget, counts):
    """Return (donor, recipient, variance reduction), or None for a global optimum.

    The objective is sum(q[i] / counts[i]), with q[i] equal to squared stratum
    mass times within-stratum variance. Pass q as integers or Fractions.
    Infeasible counts and invalid input raise ValueError.
    """
    q, floor, n = tuple(squared_amplitudes), tuple(lower_bounds), tuple(counts)
    if len(q) != len(n) or len(n) != len(floor):
        raise ValueError("supply one coefficient and lower bound per count")
    if type(budget) is not int or any(type(c) is not int or c < 0 for c in n):
        raise ValueError("budget and counts must be integers, and counts nonnegative")
    if sum(n) != budget:
        raise ValueError("the proposed counts do not sum to the requested budget")

    recipient = donor = None
    max_gain = min_cost = Fraction(0)
    for i, (weight, bound, draws) in enumerate(zip(q, floor, n)):
        if type(weight) not in (int, Fraction) or weight < 0:
            raise ValueError("coefficients must be nonnegative integers or Fractions")
        if type(bound) is not int or bound < 0 or draws < max(bound, int(weight > 0)):
            raise ValueError("count is below its effective floor, or floor is invalid")
        gain = Fraction(weight, draws * (draws + 1)) if weight else Fraction(0)
        if recipient is None or gain > max_gain:
            recipient, max_gain = i, gain
        if draws > max(bound, int(weight > 0)):
            cost = Fraction(weight, draws * (draws - 1)) if weight else Fraction(0)
            if donor is None or cost < min_cost:
                donor, min_cost = i, cost

    # Within a single eligible stratum the addition gain never exceeds removal cost.
    # A strict cross-stratum improvement therefore has distinct endpoints automatically.
    if donor is not None and max_gain > min_cost:
        return donor, recipient, max_gain - min_cost
    return None
