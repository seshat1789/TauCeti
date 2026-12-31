# Finite-sample risk of fitting a Bernoulli control

Let the control bits be independent Bernoulli(p), q = 1−p, and let Y = a+bX+ε. Conditional on the full bit vector, suppose the errors are independent, centered and have finite variances s₀ or s₁ according to their respective bit. This holds for independent observation pairs with the specified conditional moments. The target is μ = a+bp. Risk below is mean squared error about μ. In particular it includes any bias.

The fitted slope equals the empirical covariance divided by the empirical variance on mixed samples. Set the slope to zero when the control is constant.

**Condition on K, the count of ones, with n ≥ 1.** If 0 < K < n, the fitted slope is the difference of the two group means, since the empirical covariance is (K/n)(1−K/n) times that difference. Substitution in the actual estimator gives q times the zero-group mean plus p times the one-group mean. Its conditional bias is zero and its conditional variance is q²s₀/(n−K)+p²s₁/K. At K=0 or n both estimators are the ordinary sample mean. Their conditional biases are respectively −bp and bq, and their conditional variances are s₀/n and s₁/n.

Thus fitted bias is b(qpⁿ−pqⁿ), independent of the noise. Plain bias is zero. With Pₖ = binom(n,k)pᵏqⁿ⁻ᵏ, their exact risks are

    fitted = qⁿ[(bp)²+s₀/n] + pⁿ[(bq)²+s₁/n]
             + sum_{k=1}^{n−1} Pₖ [q²s₀/(n−k)+p²s₁/k]
    plain  = [b²pq+qs₀+ps₁]/n.

The plain expression follows from independence across observations and total variance. For p=0 or 1 only the observed group's variance enters and the estimators coincide. At n=1 they always coincide. The empty-prefix Lean conventions give both estimators zero at n=0, with bias −μ and risk μ². These cases do not require defining a conditional mean in an impossible group.

**Two observations.** On the only mixed design K=1, plain bias conditional on K equals b(1/2−p), with variance (s₀+s₁)/4. Homogeneous designs cancel from the risk difference. Therefore fitted minus plain risk is

    2pq[(q²−1/4)s₀ + (p²−1/4)s₁ − b²(1/2−p)²].

Fitted bias is bpq(p−q). At p=1/2 both estimators agree observation by observation for n=2. At p=1/4 and b=0 both remain unbiased, yet the risk ordering changes sign with the group bearing the noise. At (s₀,s₁)=(1,0) the fitted and plain risks are 63/128 and 3/8. At (0,1) they are 7/128 and 1/8. Thus an improvement for the noiseless signal does not ensure a smaller risk for the noisy response. The direction is stable under sufficiently small positive perturbations of the zero variances by continuity.
