# Signs of the individual conditional-variance coefficients

For a group of probability p∈(0,1), q=1−p, its conditional variance has coefficient Cₙ=p²Hₙ(p)+(1−p²)pⁿ/n−p/n in fitted-minus-plain MSE. The other group has the same formula with p and q exchanged. At n=1 both coefficients vanish.

**Majority and balanced groups.** Given the count K, let T be the total fitted weight of the group: p at mixed counts, 0 at K=0, 1 at K=n. The plain weight is K/n. Expanding the conditional difference of squared weights gives

    Cₙ = E[(T−K/n)²/K; K>0] + (2/n)(q pⁿ−p qⁿ).

Indeed the group observations receive equal weights, and E[T−K/n]=q pⁿ−p qⁿ. For p>1/2 and n≥2 the second term is positive. For p=1/2 it vanishes; the first term is zero at n=2 but positive for every n≥3, as seen at K=1.

**Minority group.** For p<1/2 the coefficient starts strictly negative at n=2 (it equals 2pq(p²−1/4)). It crosses to positive exactly once, allowing one intervening zero. Here is a signed-recurrence proof. Set Fₙ=nCₙ. From Hₙ₊₁=qHₙ+(1−qⁿ⁺¹)/(n+1),

    Fₙ₊₁ = q(1+1/n)Fₙ + (pq/n) Bₙ,
    Bₙ = 1 − n p qⁿ − (1−p²)pⁿ⁻¹[1+n(q−p)/q].

For n=2, B₂=1−5p+6p²+3p³>0. The quadratic equals (1−2p)(1−3p) for p≤1/3 and is nonnegative there. On [1/3,1/2] its minimum is −1/24 and 3p³≥1/9.

For n≥3, n p qⁿ≤(n/(n+1))ⁿ⁺¹<1/e<3/8, by maximizing in p. Write a=(q−p)/q∈(0,1). The positive term pⁿ⁻¹(1+na) decreases for n≥3 since its successive ratio is at most p(1+1/n)<1. Its value at n=3 is ≤4/9 if p≤1/3, and ≤5/8 otherwise, since in the latter case a≤1/2. This proves Bₙ>0. Consequently every nonnegative Fₙ with n≥2 has a strictly positive successor.

Finally Bₙ→1 and q(1+1/n)≤1 eventually. If F stayed negative thereafter, its successive increments would be at least pq/(2n) for all sufficiently large n, which is impossible by divergence of the harmonic series. This proves the claimed single transition. The crossing can occur arbitrarily late: for fixed n≥2, Hₙ(p)≤1, and Fₙ/p→−1 as p↓0. Choosing p small therefore keeps any prescribed finite range n=2,…,N negative.

This classifies the two noise coefficients individually. See [SharpCount.md](SharpCount.md) for the combined count.
