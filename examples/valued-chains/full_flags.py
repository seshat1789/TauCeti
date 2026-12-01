"""Verify all full F2-flag orbits in F4^m by exact stabilizers and intersection invariants."""
from itertools import product
from math import prod


def pairings(times):
    if not times:
        yield ()
        return
    for i in range(1,len(times)):
        for rest in pairings(times[1:i]+times[i+1:]):
            yield ((times[0],times[i]),*rest)


def f4span(p,t):
    a,b = p
    return (0,) if t<a else (0,1) if t<b else (0,1,2,3)


def times_z(x):
    return (0,2,3,1)[x]  # z²=z+1


def fingerprint(pairs):
    # Intersections with zF_j are invariant under every F4-linear change of basis.
    # An interval basis vector first contributes 1, then z, at its two birth times.
    r = range(2*len(pairs)+1)
    return tuple(sum((len(set(f4span(p,i)) & {times_z(x) for x in f4span(p,j)})).bit_length()-1
                     for p in pairs) for i in r for j in r)


def stabilizer_size(pairs):
    # In the ordered binary basis adapted to the flag, a preserving map is triangular.
    # Over F2 its diagonal must be one. The diagonal entry between equal F4 axes must
    # therefore be 1 (the only nonzero scalar preserving the first F2 line on that axis).
    size = 1
    for i,p in enumerate(pairs):
        for j,(a,b) in enumerate(pairs):
            if i!=j:
                size *= sum(x in f4span(p,a) and times_z(x) in f4span(p,b) for x in range(4))
    return size


def direct_plane_orbits():
    # Independently enumerate all ordered 1<2<3-dimensional F2 subspaces of F4²,
    # then all changes of F4 basis on these flags.
    zero = frozenset([0])
    levels = [{zero}]
    for _ in range(3):
        levels.append({u | frozenset(x^y for y in u) for u in levels[-1] for x in range(1,16) if x not in u})
    flags = {(a,b,c) for a in levels[1] for b in levels[2] if a<b for c in levels[3] if b<c}
    def scalar(c,x):
        return (0,x,times_z(x),times_z(x)^x)[c]
    def image(a,b,x):
        return (scalar(x&3,a&3)^scalar(x>>2,b&3)) | ((scalar(x&3,a>>2)^scalar(x>>2,b>>2))<<2)
    group = []
    for a,b in product(range(16),repeat=2):
        perm = tuple(image(a,b,x) for x in range(16))
        if len(set(perm))==16:
            group.append(perm)
    assert len(group)==180 and len(flags)==315
    sizes = []
    while flags:
        flag = next(iter(flags))
        orbit = {tuple(frozenset(p[x] for x in u) for u in flag) for p in group}
        assert orbit<=flags
        sizes.append(len(orbit))
        flags.difference_update(orbit)
    return sorted(sizes)


def main():
    for m in range(1,6):
        signatures = set()
        orbit_sizes = []
        order = prod(4**m-4**i for i in range(m))
        for matching in pairings(tuple(range(1,2*m+1))):
            sig = fingerprint(matching)
            assert sig not in signatures
            signatures.add(sig)
            stabilizer = stabilizer_size(matching)
            size,remainder = divmod(order,stabilizer)
            assert not remainder
            orbit_sizes.append(size)
        total_flags = prod(2**j-1 for j in range(1,2*m+1))
        assert sum(orbit_sizes)==total_flags
        if m==2:
            assert direct_plane_orbits()==sorted(orbit_sizes)==[45,90,180]
        print(f"F4^{m}: {len(orbit_sizes)} full-flag orbits covering all {total_flags} binary flags.")


if __name__=="__main__":
    main()
