"""Compare normalized filtering and conditioning by exact joint-atom enumeration."""
from fractions import Fraction as Q
from itertools import product

initial = (Q(1, 3), Q(2, 3))
transition = ((Q(1, 4), Q(3, 4)), (Q(2, 5), Q(3, 5)))
emission = ((Q(1, 7), Q(6, 7), Q(0)), (Q(4, 5), Q(1, 5), Q(0)))


def enumerate_terminal(word):
    masses = [Q(0), Q(0)]
    for path in product(range(2), repeat=len(word)):
        mass = initial[path[0]]
        for old, new in zip(path, path[1:]):
            mass *= transition[old][new]
        for state, symbol in zip(path, word):
            mass *= emission[state][symbol]
        masses[path[-1]] += mass
    return tuple(masses)


def recursion(word):
    weights = initial
    likelihood = Q(1)
    for t, symbol in enumerate(word):
        if t:
            weights = tuple(sum(weights[i] * transition[i][j] for i in range(2))
                            for j in range(2))
        weights = tuple(w * row[symbol] for w, row in zip(weights, emission))
        norm = sum(weights)
        likelihood *= norm
        weights = tuple(w / norm if norm else Q(0) for w in weights)
    return likelihood, weights


positive = null = 0
for length in range(1, 6):
    for word in product(range(3), repeat=length):
        masses = enumerate_terminal(word)
        atom = sum(masses)
        likelihood, filt = recursion(word)
        assert atom == likelihood
        if atom:
            assert filt == tuple(x / atom for x in masses) and sum(filt) == 1
            positive += 1
        else:
            assert 2 in word and masses == filt == (0, 0)
            null += 1
assert (positive, null) == (62, 301)
print(f"{positive} positive observation atoms and {null} null records checked.")
print("001 likelihood and posterior:", recursion((0, 0, 1)))
