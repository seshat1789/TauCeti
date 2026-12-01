# Finite representation type for a two-field species

Let $L/K$ be a finite field extension of degree $d$. One vertex carries a finite-dimensional $K$-space $V$, the other a finite-dimensional $L$-space $W$. The connecting bimodule is $L$. The arrows are $K$-linear, and an isomorphism changes coordinates over the field at each vertex. Write $a=\dim_K V$ and $b=\dim_L W$.

| Degree $d$ | Number of finite indecomposable isomorphism classes in either orientation | Dimension vectors $(a,b)$ |
|---|---:|---|
| 1 | 3 | (1,0), (0,1), (1,1) |
| 2 | 4 | (1,0), (0,1), (1,1), (2,1) |
| 3 | 6 | (1,0), (0,1), (1,1), (2,1), (3,1), (3,2) |
| At least 4 | Infinitely many | The extension-field dimension is unbounded in both orientations. |

In the first three rows every listed vector determines exactly one indecomposable isomorphism class. At degree four the proof gives a forward indecomposable of dimensions $(4n,2n+1)$ and a reverse indecomposable of dimensions $(4n+4,2n+1)$ for every natural number $n$. The constructions allow inseparable extensions.

The same counts and cutoff hold for the finite compatible left modules of the triangular algebra with diagonal fields $K,L$ and upper-right bimodule $L$. Its two diagonal idempotents give the vertex spaces. The upper-right matrix unit acts from the $L$-vertex to the $K$-vertex. The Lean proof tests actual module decompositions, constructs representatives of all six cubic classes, and identifies module isomorphism with a pair of vertex-space isomorphisms commuting with this action.

These are machine-checked cases of the classical valued-quiver classification. Ringel states the general hereditary Artin-algebra theorem on page 4 of his lecture notes. The original source for the reflection method is Dlab and Ringel, *Indecomposable representations of graphs and algebras*, Memoirs of the AMS 173 (1976). [Ringel’s lecture notes](https://www.math.uni-bielefeld.de/~ringel/dynkin/sanya1.pdf#page=4) · [Dlab–Ringel memoir](https://books.google.com/books?id=jiTc5G8899AC) · [Question in the Tau Ceti review registry](https://github.com/TauCetiProject/TauCetiReviewSite/issues/1261)

## Why the algebra is hereditary

For every field extension $L/K$, every left module over the triangular algebra has a projective resolution of length at most one. For a module with corner map $g:W_K \to V$, the proof gives the resolution explicitly and shows that the module is projective exactly when $g$ is injective. This also proves that every submodule of a projective left module is projective. These statements allow infinite-dimensional modules.

The simple module supported at the $L$-vertex has projective dimension one. It attains the upper bound, so the ring has left global dimension exactly one in the project's `TauCeti.globalDimension` definition. When $[L:K]$ is finite, the ring is also left Artinian. [Projective criterion and resolution](HereditaryTriangularModules.lean) · [Global dimension](TriangularGlobalDimension.lean)

## Reproduce the checks

From the root of this fork revision, with the pinned Lean and Mathlib build available, run

```sh
lake env python examples/valued-g2/replay.py
```

The default run checks the hereditary property as well as the classification. To also build the proof in Tau Ceti's global-dimension API, run

```sh
lake build TauCeti.RingTheory.GlobalDimension
lake env python examples/valued-g2/replay.py --global-dimension
```

The script compiles each support file into a fresh temporary directory with warnings treated as errors, then runs the independent finite-field enumeration. The enumeration constructs all 2,825 binary subspaces of $\mathbf F_8^2$, groups them under all 3,528 invertible matrices over $\mathbf F_8$, and tests decomposition using all 72 nontrivial idempotent matrices. Ten orbits are direct sums of blocks with one-dimensional targets. The eleventh is the indecomposable orbit of size 504 in dimensions (3,2).

| Lean file | Statements |
|---|---|
| [FieldSpeciesFiniteType.lean](FieldSpeciesFiniteType.lean) | The finite-type cutoff, the smaller degree counts, unbounded dimensions, and the explicit quartic families. |
| [FieldTriangularFiniteType.lean](FieldTriangularFiniteType.lean) | The cutoff and cardinalities for actual triangular-algebra modules. |
| [CubicSpeciesClassification.lean](CubicSpeciesClassification.lean) | A dimension-preserving bijection between cubic indecomposable classes and the six positive roots of $G_2$. |
| [CubicTriangularModules.lean](CubicTriangularModules.lean) | The equivalence on module classes, six representatives, and isomorphism detection by corner dimensions. |
| [SpeciesExtensionReflection.lean](SpeciesExtensionReflection.lean) | Reflection via Frobenius reciprocity for a nonzero linear functional on the extension field. |
| [SpeciesBaseReflection.lean](SpeciesBaseReflection.lean) · [SpeciesReflectionIndecomposables.lean](SpeciesReflectionIndecomposables.lean) | The base-vertex reflection and the proofs that reflections preserve indecomposability. |
| [CubicSpeciesChecks.lean](CubicSpeciesChecks.lean) · [FieldSpeciesChecks.lean](FieldSpeciesChecks.lean) | Finite-field examples and named axiom audits. |

Prepared with OpenAI Codex and GPT-6.2 Astra for the Tau Ceti review question.
