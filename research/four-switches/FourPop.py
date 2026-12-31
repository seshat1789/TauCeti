"""Exact independent multinomial audit of the proposed p=1/4 population.

Work in response units Z=sqrt(5)*Y to keep the four outcomes rational.
Multiplicities of (X,Z)=(0,-5),(0,8),(1,0),(1,17) are 408,255,156,65.
Draw iid with replacement. Divide squared errors of Z by five to recover Y.
"""
from fractions import Fraction as F
from math import comb


def audit(n):
    if n < 1:
        raise ValueError("use a positive sample size")
    total_mass = plain = 0
    fitted = F(0)
    for k in range(n+1):
        # k controls one; i counts zeros with Z=8, j counts ones with Z=17.
        denom = k*(n-k) or 1
        numerator_fit = 0
        for i in range(n-k+1):
            w0 = comb(n,k)*comb(n-k,i)*408**(n-k-i)*255**i
            for j in range(k+1):
                weight = w0*comb(k,j)*156**(k-j)*65**j
                total_mass += weight
                sy = -5*(n-k-i)+8*i+17*j
                sxy = 17*j
                # OLS covariance/variance from raw sums, with zero division totalized.
                slope_num = n*sxy-k*sy if 0 < k < n else 0
                # Multiply centered errors by 4n and, for the fit, by denom.
                raw = 4*sy-5*n
                adjusted = raw*denom-slope_num*(4*k-n)
                plain += weight*raw**2
                numerator_fit += weight*adjusted**2
        fitted += F(numerator_fit,denom**2)
    assert total_mass == 884**n
    norm = total_mass*(4*n)**2*5
    return fitted/norm, F(plain,norm)


if __name__ == "__main__":
    masses = (408,255,156,65)
    assert F(sum(masses[2:]),sum(masses)) == F(1,4)
    for multiplicities, outcomes, mean, var in (
        (masses[:2],(-5,8),0,40), (masses[2:],(0,17),5,60)
    ):
        assert sum(w*z for w,z in zip(multiplicities,outcomes)) == sum(multiplicities)*mean
        assert sum(w*(z-mean)**2 for w,z in zip(multiplicities,outcomes)) == sum(multiplicities)*var
    previous = None
    for n in range(1,41):
        fit, plain = audit(n)
        assert plain == F(159,16*n)
        delta = fit-plain
        sign = (delta>0)-(delta<0)
        if sign != previous:
            print("n =",n,"sign =",sign,"fitted minus plain =",delta)
        previous = sign
