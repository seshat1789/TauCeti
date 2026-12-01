"""Compare two-slice smoothing and predictive probabilities with direct pair-chain enumeration."""
from fractions import Fraction as Q
from itertools import product
from math import prod

states = (0, 1)
initial = (Q(1, 3), Q(2, 3))
trans = ((Q(1, 4), Q(3, 4)), (Q(2, 5), Q(3, 5)))
emit = ((Q(1, 7), Q(6, 7), Q(0)), (Q(4, 5), Q(1, 5), Q(0)))


def weight(path, word):
    return (initial[path[0]] * prod(trans[a][b] for a, b in zip(path, path[1:]))
            * prod(emit[s][o] for s, o in zip(path, word)))


def forward(word):
    rows = [tuple(initial[s] * emit[s][word[0]] for s in states)]
    for symbol in word[1:]:
        rows.append(tuple(sum(rows[-1][s]*trans[s][r] for s in states)*emit[r][symbol]
                          for r in states))
    return rows


def backward(word):
    rows = [(1, 1)]
    for symbol in reversed(word[1:]):
        rows.append(tuple(sum(trans[s][r]*emit[r][symbol]*rows[-1][r] for r in states)
                          for s in states))
    return list(reversed(rows))


checked = predictions = null = 0
for n in range(1, 6):
    for word in product(range(3), repeat=n):
        paths = {x: weight(x, word) for x in product(states, repeat=n)}
        evidence = sum(paths.values())
        fwd, back = forward(word), backward(word)
        for t in range(n):
            assert sum(a*b for a, b in zip(fwd[t], back[t])) == evidence
        if not evidence:
            null += 1
            continue
        for t in range(n-1):
            pairs = {(a,b): sum(p for x,p in paths.items() if x[t:t+2]==(a,b))/evidence
                     for a,b in product(states,repeat=2)}
            for (a,b), prob in pairs.items():
                assert prob == fwd[t][a]*trans[a][b]*emit[b][word[t+1]]*back[t+1][b]/evidence
                checked += 1
            for s in states:
                assert sum(pairs[s,r] for r in states)==fwd[t][s]*back[t][s]/evidence
        predicted = tuple(x/evidence for x in fwd[-1])
        for k in range(4):
            # Sum over future hidden continuations; integrate the independent emission
            # row at every future step, including the impossible third symbol.
            target = [Q(0), Q(0)]
            for path, mass in paths.items():
                for ext in product(states, repeat=k):
                    tail = (path[-1],) + ext
                    joint = mass * prod(trans[a][b]*sum(emit[b]) for a,b in zip(tail,tail[1:]))
                    target[tail[-1]] += joint/evidence
            assert tuple(target) == predicted
            predictions += 2
            predicted = tuple(sum(predicted[i]*trans[i][j] for i in states) for j in states)
sample=(0,0,1)
a,b=forward(sample),backward(sample)
smoothed=a[0][0]*b[0][0]/sum(a[-1])
filtered=a[0][0]/sum(a[0])
assert filtered != smoothed
print(f"{checked} positive-record pair entries, {predictions} predictions, {null} null records.")
print(f"State 0 at time zero: filtered {filtered}, smoothed after 001 {smoothed}.")
