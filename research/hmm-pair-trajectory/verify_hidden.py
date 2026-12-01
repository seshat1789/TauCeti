"""Check hidden marginals and emission laws by summing cylinders of the infinite pair chain."""
from fractions import Fraction as Q
from itertools import product
from math import prod

states = (0, 1)
symbols = (0, 1, 2)
initial = (Q(1, 3), Q(2, 3))
transition = ((Q(1, 4), Q(3, 4)), (Q(2, 5), Q(3, 5)))
emission = ((Q(1, 7), Q(6, 7), Q(0)), (Q(4, 5), Q(1, 5), Q(0)))


def pair_atom(path, word):
    mass = initial[path[0]] * emission[path[0]][word[0]]
    for t in range(1, len(path)):
        mass *= transition[path[t-1]][path[t]] * emission[path[t]][word[t]]
    return mass


checks = atoms = 0
for n in range(1, 5):
    marginal = [Q(0), Q(0)]
    for x in product(states, repeat=n):
        rows = {y: pair_atom(x, y) for y in product(symbols, repeat=n)}
        mass = sum(rows.values())
        assert mass == initial[x[0]] * prod(transition[a][b] for a, b in zip(x, x[1:]))
        marginal[x[-1]] += mass
        for y, m in rows.items():
            assert m / mass == prod(emission[s][o] for s, o in zip(x, y))
            checks += 1
        atoms += 1
    expected = initial
    for _ in range(n-1):
        expected = tuple(sum(expected[i]*transition[i][j] for i in states) for j in states)
    assert tuple(marginal) == expected
assert (atoms, checks) == (30, 1554)
print("30 hidden cylinders, 1554 conditional observation atoms, four state marginals passed.")
