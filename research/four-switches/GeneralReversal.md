# Eventual risk improvement and the absence of a common crossover time

Use the iid binary-control model, zero slope on constant designs, and notation of Noisy.md. Write d for the difference between conditional response means, and s₀,s₁ for the finite conditional variances. Suppose 0<p<1 and q=1−p.

For K distributed as Bin(n,p), put Hₙ(p)=E[1/K; K>0] and Tₙ=nHₙ(p). The exact recurrence in DoubleReversalRecurrence.py gives

    Tₙ₊₁ = q(1+1/n)Tₙ + 1−qⁿ⁺¹.

Consequently Tₙ→1/p. Indeed, after subtracting 1/p, the affine residual is q/(np)−qⁿ⁺¹, tending to zero. Eventually the coefficient is bounded above by a fixed r<1. Iterating from any sufficiently late index bounds the limiting absolute error by the supremum of later absolute residuals divided by 1−r. The same argument applies after interchanging p and q.

In the conditional-risk formula the two interior noise terms, multiplied by n, are p²s₁[Tₙ(p)−pⁿ] and q²s₀[Tₙ(q)−qⁿ]. Each homogeneous-design contribution times n tends to zero. Subtracting n times the plain risk gives

    lim n (R_fit−R_plain) = −d²pq .

Thus every fixed population with nonzero covariance eventually has strictly smaller fitted MSE. Each such population has finitely many sign changes. No common last crossover time exists, even for p=q=1/2 and bounded responses with positive covariance.

To see this last assertion, fix n and take equal conditional variances s>0. For a mixed design of count k, the conditional fitted-minus-plain MSE at p=1/2 is exactly

    (k/n−1/2)² [s(1/k+1/(n−k))−d²].

This follows by subtracting the plain conditional variance s/n and squared bias d²(k/n−1/2)² from the fitted conditional variance s[1/k+1/(n−k)]/4. Constant designs cancel. Since 1/k+1/(n−k)≥4/n, any d>0 with d²<4s/N gives strictly positive unconditional excess risk simultaneously for n=3,…,N (the mixed count k=1 has positive probability and k/n≠1/2). At n=2 both estimators coincide. To keep Y in [0,1] take Y=1/4+dX+ε with independent symmetric ε=±1/4 and 0<d<min(1/2,1/(2√N)). Cov(X,Y)=d/4>0. Eventual strict improvement then forces a sign reversal after N. The vanishing signal-to-noise ratio across this family is essential to this construction.

This does not bound the number of reversals uniformly over populations. Away from p=1/2, both harmonic recurrences generally enter with different multipliers, so the fixed-example one-step sign argument does not directly transfer.
