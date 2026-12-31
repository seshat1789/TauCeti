"""Exact recurrence certificate for the fixed three-outcome control.

No sample histories, multinomial probabilities, or numerical tail truncation are used.
For K binomial(n,p), H_n = E[1/K; K>0]. Integrating the finite geometric
identity for ((q+p*t)^n-q^n)/t, or subtracting q times the preceding integrand,
gives H_n = q H_(n-1) + (1-q^n)/n.

In Z=4Y-1 units the ordinary mean has MSE 14/(9n). Conditioning the fitted
mean on K gives p^2 bias squared when K=0, conditional MSE 4p^2/K on
interior counts, and (1-p)^2+4/n at K=n. Correct the K=n contribution
already present in H_n. Thus D_n = 144 n (MSE_fit(Y)-MSE_plain(Y))
= 4nH_n + n q^n + (4n+32)p^n - 14.

For n>=1, let a_n=q(n+1)/n. Substituting H_(n+1) and collecting coefficients,
  3n (D_(n+1)-a_n D_n)
    = -2(n-14) -12n q^(n+1) -3(4n^2+36n+64)p^(n+1).
The three coefficients have the displayed signs for every integer n>=14
and the q term is strictly negative. Since a_n>0, a nonpositive D_n can
never again become positive from that point onward. D_18<0 starts the tail.
"""
from fractions import Fraction as F

P = F(1, 3)
Q = 1 - P
BOUNDARIES = {
    6: F(-1441, 1574640),
    7: F(41, 5511240),
    17: F(624921047617, 28480612872872160),
    18: F(-169841516111, 5340114913663530),
}


def run():
    harmonic = F(0)
    previous = None
    for n in range(1, 19):
        harmonic = Q * harmonic + (1 - Q**n) / n
        scaled = 4*n*harmonic + n*Q**n + (4*n+32)*P**n - 14
        if previous is not None:
            m = n-1
            residual = 3*m*(scaled-Q*n/m*previous)
            # Compare the direct H recurrence to its signed closed residual.
            assert residual == -2*(m-14)-12*m*Q**n-3*(4*m*m+36*m+64)*P**n
        gap = scaled / (144*n)
        sign = (gap > 0) - (gap < 0)
        expected = 0 if n == 1 else (1 if 7 <= n <= 17 else -1)
        assert sign == expected, (n, gap)
        if n in BOUNDARIES:
            assert gap == BOUNDARIES[n]
            print(f"n={n}: fitted minus plain MSE = {gap}")
        previous = scaled
    print("All signs through n=18 pass. The signed residual proves negativity thereafter.")


if __name__ == "__main__":
    run()
