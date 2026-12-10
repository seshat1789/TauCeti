# Checking a proposed allocation

`improving_transfer(q, lower_bounds, budget, counts)` in `certify.py` checks the final counts directly. For a feasible allocation it returns either `None` (globally optimal) or a donor index, a recipient index, and the exact reduction in variance obtained by moving one draw. Invalid or infeasible inputs raise `ValueError`.

The coefficient for each stratum is its squared probability mass times its within-stratum variance. Pass nonnegative integers or Python Fractions. This accepts rational variances even when their square roots are irrational. The certificate uses one pass over the strata after checking the budget. It applies to equal draw costs and the specified lower bounds.

The [Lean exchange theorem](../OptimalIntegerAllocation.lean) certifies global optimality exactly when each feasible donor's removal cost is at least every distinct recipient's addition gain. The same file proves the within-stratum inequality. It is therefore sufficient to compare the largest gain with the smallest eligible removal cost. A strict improvement always has distinct endpoints. Equality, no eligible donors, and an empty allocation at budget zero all certify optimality.

```python
from certify import improving_transfer

assert improving_transfer((1, 1), (1, 1), 3, (2, 1)) is None
# Moving one draw from the first stratum to the second saves exactly 1/12.
from fractions import Fraction
assert improving_transfer((1, 1), (1, 1), 6, (4, 2)) == (0, 1, Fraction(1, 12))
```

Run `python verify_certificate.py` from this directory. The regression checks every returned answer against the independently evaluated objective, including a strict improvement missed when the input coefficients are rounded to binary64. The Python implementation was tested by enumeration; the mathematical criterion was proved in Lean. Prepared and verified with OpenAI Codex.
