# How often can fitting a binary control switch between helping and hurting?

**At most four times, and four are possible.** This is a paper proof for independent identically distributed observation pairs with binary control, known control mean and finite conditional response variances. Use ordinary sample covariance divided by sample variance for the fitted slope, taking zero on constant samples. Compare mean squared error for estimating the population response mean against the unadjusted sample mean. Delete ties before counting sign changes over positive integer sample sizes. The conclusion concerns this estimator and these assumptions only.

## Eliminate two terms by taking differences

Relabel so the control has probability p of being one with p ≤ q = 1−p. For p=0 the estimators agree. Otherwise set s₁ and s₀ to the conditional variances, d to the difference in conditional means and V = p q d² + p s₁ + q s₀. Let Dₙ denote fitted minus plain risk. Conditioning on the number of ones as in Noisy.md gives

    Dₙ = p²s₁ Hₙ(p) + q²s₀ Hₙ(q) − V/n
          + pⁿ[q²d² + (1−p²)s₁/n] + qⁿ[p²d² + (1−q²)s₀/n].

Here Hₙ(p) is the binomial expectation of 1/K on K>0, assigning zero at zero. It has a convenient integral form

    Hₙ(p) = ∫[q,1] (tⁿ−qⁿ)/(t−q) dt.

Indeed, integrate the binomial generating polynomial ((q+px)ⁿ−qⁿ)/x from 0 to 1 term by term and substitute t=q+px. The quotient has a removable singularity.

Write E for forward shift and L=(E−p)(E−q). Each pure pⁿ or qⁿ term vanishes. Applying L under the integral cancels its subtraction term and multiplies tⁿ by (t−p)(t−q). Also rⁿ/n is the integral of tⁿ⁻¹ from 0 to r. Hence

    (LD)ₙ = ∫[0,1] tⁿ⁻¹ f(t) dt,
    f(t) = (t−p)(t−q) [
       −V + (1−p²)s₁ 𝟙(t<p) + (1−q²)s₀ 𝟙(t<q)
          + p²s₁ t/(t−q) 𝟙(t>q) + q²s₀ t/(t−p) 𝟙(t>p) ].

Values at the breakpoints are immaterial. Multiplication cancels both denominators on each open interval, leaving an integrable piecewise polynomial.

## Count the signs

On (0,p) the bracket is constant. On each of (p,q) and (q,1) it is nonincreasing because t/(t−r) decreases for t>r>0 and its weights are nonnegative. The outside factor is negative in the middle interval and positive on the last one. Thus, ignoring zeros, the signs of f follow a subsequence of

    [one optional initial sign], −, +, +, −.

There are at most three changes, even when intervals are empty or coefficients vanish.

For a real sequence a write v(a) for its strict sign changes after deleting zeros. For any r>0, v(a) ≤ v((E−r)a)+1. Indeed, divide aₙ by rⁿ. Between any two selected terms of opposite signs there must be an increment with the sign of the latter. Successive such intervals provide alternating increment signs. If a₁=0 one extra increment is available before the first selected nonzero term, removing the +1. This reasoning on arbitrary finite selections also covers infinite sequences.

Taking (E−r) of a moment sequence multiplies its density by t−r. Choose r at a sign change of that density, or within a separating zero interval. This removes one sign change. Repeating leaves a one-signed density whose moments cannot alternate. Thus v(LD) ≤ 3. Since D₁=0, undoing the two differences costs at most one change in total. **Consequently v(D) ≤ 4.**

## Attainment

For p=1/4, (d²,s₀,s₁)=(5,8,12), the signs at n=2,3,4,6,17 are −,+,−,+,−. FourPop.py checks the fitted formula directly on a finite population. FourTail.md gives another argument checking every sample size. These five signs alone prove sharpness. Balanced.md independently improves the balanced maximum to one.

Cells.py was used for discovery. At each selected probability and finite horizon it partitions the normalized nonnegative parameter triangle by homogeneous risk-sign lines using exact integer arithmetic. A point on a tied face can be perturbed into an adjacent open cell preserving all its strict signs. Inserting extra signs cannot remove earlier alternations. The probability grid and horizon 40 are finite and supply no universal upper bound. The proof above is independent of that search. No claim of literature priority or Lean verification.
