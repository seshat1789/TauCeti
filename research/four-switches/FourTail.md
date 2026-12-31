# Four strict reversals by direct conditional count cells

Use fitted-minus-plain MSE and the zero-slope convention on constant designs.
For p=1/4, q=3/4, squared mean difference 5, and conditional variances
s₀=8, s₁=12, the signs starting at n=1 are:

| n | 1 | 2 | 3 | 4–5 | 6–16 | ≥17 |
|---|---|---|---|---|---|---|
| sign | 0 | − | + | − | + | − |

The endpoint tie is excluded. Four strict changes occur. A concrete population
takes X Bernoulli(p), an independent fair sign U, and
Y=√5 X + U√(8+4X). Shifting or rescaling Y changes neither sign pattern
(nonzero scale) nor the fitted-slope zero convention.

## Exact finite computation

The ordinary risk is V/n with V=159/16. For K active observations the fitted
conditional risk is 5p²+8/n for K=0, 5q²+12/n for K=n, and
12p²/K+8q²/(n−K) otherwise. In the interior the fitted estimator is a
population-weighted average of the two group means. On a constant design it
is the observed group's unadjusted mean. This gives a direct independent sum:

```python
from fractions import Fraction as F
from math import comb
p, q = F(1,4), F(3,4)
for n in range(1,65):
    fit = F(0)
    for k in range(n+1):
        if k == 0:
            risk = 5*p*p + F(8,n)
        elif k == n:
            risk = 5*q*q + F(12,n)
        else:
            risk = 12*p*p/k + 8*q*q/(n-k)
        fit += comb(n,k)*p**k*q**(n-k)*risk
    gap = fit - F(159,16*n)
    expected = 0 if n == 1 else 1 if n == 3 or 6 <= n <= 16 else -1
    assert (gap > 0) - (gap < 0) == expected
```

Boundary differences (exact, in the unscaled response units):

- n=2: -3/128
- n=3: 1/512
- n=4: -9/2048
- n=5: -69/16384
- n=6: 527/327680
- n=16: 428443667409/343940981063680
- n=17: -120816321671757/93551946849320960

## Tail certificate without a recurrence

Write Hₙ(r)=E[1/K; K>0] for K~Bin(n,r). For k≥1,
1/k ≤ 1/(k+1)+3/((k+1)(k+2)), since 3k≥k+2.
Including the nonnegative k=0 terms on the right, then shifting the binomial
coefficients and bounding the resulting probability sums by one, yields

    Hₙ(r) ≤ 1/((n+1)r) + 3/((n+1)(n+2)r²).

The two interior variance terms have coefficients 12p² and 8q². Correcting
the endpoint cells already counted by those harmonic expectations gives

    n·gap ≤ −15/16 + 60/(n+2)
             + (5nq²+12(1−p²))pⁿ + (5np²+8(1−q²))qⁿ.

Here 15/16=5pq is the variance of the conditional mean. Each positive
term decreases for n≥64: for (An+B)rⁿ, A,B≥0 and A>0, the successive
ratio is at most r(1+1/n) ≤ (3/4)(65/64)<1. At n=64 the two endpoint
coefficients sum to 859/4 (765/4 and 47/2). Since p≤q and
q⁸=6561/65536<1/9, their total contribution is at most (859/4)/9⁸.
Finally (859/4)/9⁸ < 15/16−60/66=5/176. This proves strict negativity
for all n≥64; the exact finite check covers n=17,…,63.

This example establishes a lower bound of four reversals for the class. [SharpCount.md](SharpCount.md) gives the upper bound.
