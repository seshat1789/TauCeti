"""Exhaust all subspace representations in F8 squared under GL(2,8).

Any F2-linear arrow into F8 squared splits off its kernel. The remaining injective
arrow is classified up to change of bases by its image subspace. An L-linear
idempotent preserving that subspace restricts to the corresponding idempotent at
the source, so it detects a decomposition of the representation. All arithmetic
is exact and the enumeration uses only the Python standard library.
"""
from collections import Counter
from itertools import combinations_with_replacement, product


def multiply(x, y):
    """Multiply in the polynomial basis for F2[t]/(t^3+t+1)."""
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x & 8:
            x ^= 0b1011
        y >>= 1
    return out


mul = [[multiply(x, y) for y in range(8)] for x in range(8)]


def image_table(matrix):
    a, b, c, d = matrix
    return tuple((mul[a][v % 8] ^ mul[b][v // 8]) |
                 ((mul[c][v % 8] ^ mul[d][v // 8]) << 3) for v in range(64))


def extend(space, v):
    return space | frozenset(x ^ v for x in space)


def subspaces():
    spaces = {frozenset({0})}
    levels = [spaces]
    for _ in range(6):
        spaces = {extend(space, v) for space in spaces for v in range(1, 64) if v not in space}
        levels.append(spaces)
    assert [len(level) for level in levels] == [1, 63, 651, 1395, 651, 63, 1]
    return set.union(*levels)


def main():
    assert all(1 in row for row in mul[1:])
    tables = [image_table(m) for m in product(range(8), repeat=4)]
    invertibles = [t for t in tables if len(set(t)) == 64]
    projections = [t for t in tables if len(set(t)) == 8 and all(t[t[v]] == t[v] for v in range(64))]
    assert len(invertibles) == (64-1)*(64-8)
    # Each rank-one idempotent chooses its ordered pair of distinct kernel and image lines.
    assert len(projections) == 9*8
    spaces = subspaces()
    remaining = set(spaces)
    orbit_index, records = {}, []
    while remaining:
        example = min(remaining, key=lambda s: (len(s), sorted(s)))
        orbit = {frozenset(t[x] for x in example) for t in invertibles}
        assert orbit <= remaining
        i = len(records)
        orbit_index.update((s, i) for s in orbit)
        remaining.difference_update(orbit)
        decomposable = any(all(t[x] in example for x in example) for t in projections)
        records.append((len(example).bit_length()-1, len(orbit), decomposable))
    # Up to F8 scaling there is exactly one F2-subspace of each dimension in F8.
    sizes = [frozenset(range(1 << r)) for r in range(4)]
    for r, s in enumerate(sizes):
        orbit = {frozenset(mul[a][v] for v in s) for a in range(1,8)}
        line_spaces = {u for u in spaces if len(u) == 2**r and max(u) < 8}
        assert orbit == line_spaces
    pair_ids = set()
    for r,s in combinations_with_replacement(range(4),2):
        direct_sum = frozenset(x | (y << 3) for x in sizes[r] for y in sizes[s])
        i = orbit_index[direct_sum]
        assert records[i][2] and i not in pair_ids
        pair_ids.add(i)
    indecomposable = [r for i,r in enumerate(records) if i not in pair_ids]
    assert len(records) == 11 and len(indecomposable) == 1
    assert indecomposable[0][0] == 3 and not indecomposable[0][2]
    assert sum(count for _,count,_ in records) == 2825
    print("Subspaces 2825; invertible matrices 3528; nontrivial idempotents 72.")
    print("Orbit counts by source dimension:", dict(sorted(Counter(r for r,_,_ in records).items())))
    print("Ten unordered sums of one-dimensional target blocks; one indecomposable orbit.")
    print("Indecomposable orbit size:", indecomposable[0][1])


if __name__ == "__main__":
    main()
