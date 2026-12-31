# Second-order risk of fitting a Bernoulli control

Take iid observation pairs, with X Bernoulli(p), q=1−p, and 0<p<1 fixed. Write d=E[Y|X=1]−E[Y|X=0] and s₀,s₁ for the finite conditional variances. Both estimators target E[Y]. Use the empirical fitted slope, equal to zero on a sample with constant controls. Write Δₙ for fitted MSE minus plain MSE at sample size n≥1. Then

    Δₙ = −d²pq/n + (q s₁ + p s₀)/n² + o(n⁻²).

The remainder is for a fixed population. The expansion asserts no uniform control as p approaches an endpoint or d approaches zero across populations.

## Reciprocal-count expansion

For K distributed as Bin(n,p), put Hₙ=E[1/K; K>0] and Tₙ=nHₙ. Splitting the binomial probabilities by Pascal's identity, the positive counts from the failure increment contribute qHₙ. The success increment contributes p E[1/(K+1)]=(1−qⁿ⁺¹)/(n+1), by shifting the binomial coefficient. Thus for n≥1,

    Tₙ₊₁ = q(1+1/n)Tₙ + 1−qⁿ⁺¹.

Set Uₙ=n(Tₙ−1/p). Direct subtraction gives

    Uₙ₊₁ = aₙ Uₙ + bₙ,
    aₙ = q(1+1/n)²,
    bₙ = (n+1)[q/(np)−qⁿ⁺¹].

Here aₙ→q<1 and bₙ→q/p, since an exponential with base q dominates the linear factor. The limiting fixed point is u=q/p². To justify convergence without assuming Uₙ bounded, let eₙ=Uₙ−u and rₙ=aₙu+bₙ−u. Choose q<ρ<1. For all sufficiently large N and every t≥1, direct iteration bounds

    |e_{N+t}| ≤ ρᵗ|e_N| + sup_{j≥N}|r_j|/(1−ρ).

First take the upper limit as t→∞ with N fixed, then send N→∞. Because rₙ→0, the bound tends to zero. Consequently Tₙ=1/p+q/(np²)+o(1/n). Interchanging p and q gives the corresponding expansion for the zero-count group.

## Substitution in the risk

On a mixed design of k ones, the fitted estimate gives the two group means their population weights q and p. It has zero conditional bias and variance q²s₀/(n−k)+p²s₁/k. Subtract the homogeneous cells from the reciprocal moments and add their actual MSEs. This gives

    n R_fit = p²s₁[Tₙ(p)−pⁿ] + q²s₀[Tₙ(q)−qⁿ]
              + pⁿ[n q²d²+s₁] + qⁿ[n p²d²+s₀].

Even after multiplying this identity by one further factor n, all terms containing pⁿ or qⁿ tend to zero. Using n R_plain = p s₁+q s₀ + d²pq now gives the claimed expansion. In particular, if d=0 and at least one group has positive conditional variance, fitting eventually has strictly larger MSE. If d=s₀=s₁=0 the response is constant almost surely and both estimators coincide. At p=0 or 1 the control is constant almost surely and the estimators coincide for every positive n; the reciprocal-count expansion is inapplicable there. In the noiseless interior case s₀=s₁=0, only the two exponentially rare homogeneous designs contribute fitted risk, consistent with the vanishing second-order coefficient.

## What the delayed crossover establishes

The construction in GeneralReversal.md has Δₙ>0 for 3≤n≤N and Δₙ<0 eventually. There is a first strictly negative value after N, but there may be intervening zero values. The proof establishes a reversal of the strict risk ordering at later sample sizes; an adjacent pair of strictly opposite signs would require a separate argument excluding intervening ties. At p=q=1/2, n=2 already gives an exact tie for every d,s₀,s₁. These observations neither count all later crossings nor furnish a bound uniform over populations.

This is a paper proof. No Lean compilation was performed.
