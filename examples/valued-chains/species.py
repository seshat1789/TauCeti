"""Construct valued Dynkin representations over F2, F4 and F8 by sink reflection.

An arrow i -> j is stored as a dim(j) by dim(i) matrix over the larger field.
Into the larger field it acts by ordinary matrix multiplication after scalar
extension. Into the smaller field it acts by the trace of the matrix product.
All extension edges in this catalogue have F2 as their smaller field.
"""
from dataclasses import dataclass
from itertools import product


def mul(degree, a, b):
    modulus = {1: 0b11, 2: 0b111, 3: 0b1011}[degree]
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> degree:
            a ^= modulus
    return result


def trace(degree, a):
    answer = 0
    for _ in range(degree):
        answer ^= a
        a = mul(degree,a,a)
    assert answer in (0,1)
    return answer


def dot(degree, left, right):
    answer = 0
    for a,b in zip(left,right,strict=True):
        answer ^= mul(degree,a,b)
    return answer


def kernel(degree, rows, width):
    """Return a basis of a matrix kernel, including when there are zero rows."""
    data = [list(row) for row in rows]
    assert all(len(row)==width for row in data)
    pivots = []
    for col in range(width):
        r = len(pivots)
        pivot = next((p for p in range(r,len(data)) if data[p][col]),None)
        if pivot is None:
            continue
        data[r],data[pivot] = data[pivot],data[r]
        inv = next(z for z in range(1,1<<degree) if mul(degree,z,data[r][col])==1)
        data[r] = [mul(degree,inv,c) for c in data[r]]
        for p,row in enumerate(data):
            if p!=r and row[col]:
                factor = row[col]
                data[p] = [a ^ mul(degree,factor,b) for a,b in zip(row,data[r])]
        pivots.append(col)
    result = []
    for free in sorted(set(range(width))-set(pivots)):
        vec = [0]*width
        vec[free] = 1
        for r,col in enumerate(pivots):
            vec[col] = data[r][free]
        assert not any(dot(degree,row,vec) for row in rows)
        result.append(tuple(vec))
    return result


@dataclass
class Representation:
    degrees: tuple
    dims: tuple
    arrows: dict

    @classmethod
    def simple(cls, degrees, edges, vertex):
        dims = tuple(int(i==vertex) for i in range(len(degrees)))
        return cls(degrees,dims,{(i,j):[[0]*dims[i] for _ in range(dims[j])] for i,j in edges})

    def reflect_sink(self, target):
        assert not any(i==target for i,j in self.arrows)
        deg = self.degrees[target]
        incident = [(i,a) for (i,j),a in self.arrows.items() if j==target]
        joint = [[] for _ in range(self.dims[target])]
        blocks = []
        width = 0
        for i,arrow in incident:
            src = self.degrees[i]
            stride = max(deg,src)//deg
            blocks.append((i,width,stride))
            for block,row in zip(joint,arrow,strict=True):
                if src<=deg:
                    block.extend(row)
                else:
                    assert deg==1
                    block.extend(trace(src,mul(src,b,1<<k)) for b in row for k in range(src))
            width += stride*self.dims[i]
        basis = kernel(deg,joint,width)
        dims = list(self.dims)
        dims[target] = len(basis)
        arrows = {e:a for e,a in self.arrows.items() if target not in e}
        for i,offset,stride in blocks:
            # The new edge is the projection of the kernel inclusion onto the old summand.
            # For a restricted scalar summand, pack its F2 coordinates back into the larger field.
            arrows[target,i] = [[sum(col[offset+stride*r+k] << k for k in range(stride))
                                  for col in basis] for r in range(self.dims[i])]
        return Representation(self.degrees,tuple(dims),arrows)


def source_order(n,edges):
    result = []
    while len(result)<n:
        source = next(j for j in range(n) if j not in result and
                      all(i in result for i,k in edges if k==j))
        result.append(source)
    return result


def models(degrees, edges, count):
    """Reflect simple representations back into the requested orientation."""
    order = source_order(len(degrees),edges)
    oriented = tuple(edges)
    previous = []
    answer = []
    for k in range(count):
        source = order[k%len(order)]
        assert all(j!=source for i,j in oriented)
        rep = Representation.simple(degrees,oriented,source)
        for i in reversed(previous):
            rep = rep.reflect_sink(i)
        assert set(rep.arrows)==set(edges)
        answer.append(rep)
        oriented = tuple((j,i) if i==source else (i,j) for i,j in oriented)
        previous.append(source)
    return answer


def positive_roots(degrees):
    """Compute the full reflection orbit of the simple roots of the valued chain."""
    rank = len(degrees)
    simple = {tuple(int(i==j) for i in range(rank)) for j in range(rank)}
    seen = set(simple)
    todo = list(simple)
    while todo:
        v = todo.pop()
        for i in range(rank):
            w = list(v)
            w[i] = -v[i]+sum(max(degrees[i],degrees[j])//degrees[i]*v[j]
                               for j in (i-1,i+1) if 0<=j<rank)
            w = tuple(w)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    positive = {v for v in seen if min(v)>=0}
    assert seen == positive | {tuple(-x for x in v) for v in positive}
    return positive
