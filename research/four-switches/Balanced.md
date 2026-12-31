# Exact reversal count for balanced Bernoulli controls

For p=q=1/2, let s=(s₀+s₁)/2 be the average conditional variance, d the difference of the two conditional means, and Dₙ the fitted-minus-plain MSE. Retain the iid and finite-variance hypotheses and the zero-slope convention of Noisy.md. The maximum number of strict reversals, ignoring zero differences, is **one**, and it is attained. Equal group variances are unnecessary.

| Parameters | Strict risk signs from n=3 onward |
|---|---|
| 0 < d² < 3s/2 | Positive initially, negative eventually, exactly one strict reversal |
| d² = 3s/2 > 0 | Tie at n=3, strictly negative thereafter |
| d² > 3s/2 | Strictly negative throughout |
| d=0, s>0 | Strictly positive throughout |
| d=0, s=0 | Identically zero |

Both estimators agree for n=1,2. They also agree on an empty sample under the Lean conventions.

**One difference suffices.** With Hₙ=E[1/K; K>0] for K~Binomial(n,1/2), the general risk identity in Noisy.md simplifies exactly to

    Dₙ = (s/2)Hₙ + 2⁻ⁿ[d²/2 + 3s/(2n)] − (s+d²/4)/n.

The two interior noise terms have identical binomial weights by symmetry, so only their average s appears. Using Hₙ₊₁=Hₙ/2+(1−2⁻⁽ⁿ⁺¹⁾)/(n+1) cancels the inverse moment:

    2n(n+1)(Dₙ₊₁ − Dₙ/2)
        = s f(n) − (d²/4)(n−1),       f(n)=1−(n+3)/2ⁿ⁺¹.

Here f(1)=0, and f(n+1)−f(n)=(n+2)/2ⁿ⁺² is positive and strictly decreasing. Thus f(n)/(n−1) is the arithmetic mean of the first n−1 strictly decreasing increments. For n≥2 it decreases strictly from 3/8 to zero. Consequently, if s>0 the sign of the recurrence residual is the sign of 4s f(n)/(n−1)−d², whose threshold strictly decreases from 3s/2 to zero. If s=0 the residual has the sign of −d² for n≥2.

Starting from D₂=0, positive residuals give positive D until the residual becomes nonpositive. After it has become strictly negative, any nonpositive D is followed by a strictly negative D. For d≠0, eventual negativity follows independently from nDₙ→−d²/4 (GeneralReversal.md). These facts give the table and allow at most one isolated zero between the positive and negative phases. The boundary d²=3s/2 gives an initial zero because the n=2 residual is zero. For d=0 all residuals are positive when s>0. A concrete witness to sharpness is the bounded model X~Bernoulli(1/2), Y=1/4+X/4+ε, with independent symmetric ε=±1/4: d²=s=1/16 lies strictly inside the one-reversal range.

The general result is in [SharpCount.md](SharpCount.md).
