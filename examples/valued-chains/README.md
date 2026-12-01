# Indecomposable representations of a chain with a quadratic terminal vertex

Let $K\subset L$ be a quadratic field extension. Put $K$ at the first $m$ vertices of a chain, put $L$ at the last vertex and orient every arrow toward the last vertex. A representation has a $K$-space at each ordinary vertex, an $L$-space at the terminal vertex and $K$-linear arrows. An isomorphism changes basis independently at each vertex and is $L$-linear at the terminal vertex. For a finite-dimensional terminal space, there are exactly **$(m+1)^2$ isomorphism classes of indecomposable representations**. The field extension may be inseparable.

The Lean theorem `existsUnique_chainShape` sends every indecomposable to a unique model up to an actual representation isomorphism. Its companion `chainShape_realized` gives an indecomposable for every index, and `card_chain_shapes` counts them. Together they classify this orientation of the species usually denoted $C_{m+1}$ when the quadratic coefficient is at the terminal vertex. This is a direct proof of a classical finite-type result. [Classification](ChainSplittingShape.lean) · [Isomorphisms and count](RawChainIsomorphism.lean) · [Dlab and Ringel, *Indecomposable representations of graphs and algebras*](https://doi.org/10.1090/memo/0173) · [Ringel's account of the Dynkin classification](https://www.math.uni-bielefeld.de/~ringel/dynkin/sanya1.pdf#page=4)

### Reading the two model families

* **Zero terminal space.** Choose a nonempty interval $[a,b]$ among the $m$ ordinary vertices. Put one copy of $K$ at each vertex of the interval, identity arrows inside it and zero everywhere else. This gives $m(m+1)/2$ classes. The proof extracts a natural rank-one projector from the last nonzero vertex. An indecomposable forces its complementary summand to vanish. [Ordinary intervals](OrdinaryIntervals.lean) · [Realization and uniqueness](OrdinaryIntervalsModel.lean)
* **Nonzero terminal space.** Put $L$ at the terminal vertex and choose a weakly increasing sequence of $m$ dimensions in $\{0,1,2\}$. Use $0\subset K\cdot1\subset L$ with inclusion arrows at the ordinary vertices. The ends of the zero and one blocks determine the model, including empty blocks. This gives $(m+1)(m+2)/2$ classes. [Concrete cut models](ChainSplittingCuts.lean) · [Counting the profiles](FlagProfiles.lean)

For example, the chain $K\to K\to L$ has three ordinary intervals. Its six terminal-line models have ordinary dimension profiles $00,01,02,11,12,22$. For $m=0$ the only indecomposable is the terminal line.

An arbitrary chain splits into its eventual kernels, which die before the terminal vertex, and its images, which form a nested flag in the terminal space. In a nonzero quadratic flag, one can choose an $L$-linear rank-one projection preserving every flag member. This forces the terminal space of an indecomposable to be an $L$-line, and every composite into it must be injective. Once the terminal space is a line, multiplication by a nonzero scalar identifies any two $K$-lines in it. The sequence of ordinary dimensions then determines all arrows up to isomorphism. [Splitting](ChainSplitting.lean) · [Flag projection](FiniteFlagProjection.lean) · [Quadratic functional](QuadraticFlagFunctional.lean) · [Raw-chain criterion](ChainSplittingClassification.lean)

The companion proofs cover the fork orientation in rank three, ranks that recover multiplicities, and the associated matrix algebra. [Applications and replay](../valued-chain-applications/README.md)

### Reproducing the proofs

Use the Lean toolchain and Mathlib revision in the contributor fork's checkout. From the repository root, run

```sh
lake env python examples/valued-chains/replay.py --build-deps
```

The runner compiles the sibling quadratic-extension lemma and every Lean file in this directory into a fresh temporary directory with warnings as errors. It then runs the three finite-field checks below. Once dependencies have been built, the same command works without `--build-deps`. [Replay script](replay.py)

### Independent finite-field computations

The Python calculations use exact arithmetic in `F₂`, `F₄` and `F₈`. They also cover orientations and coefficient fields beyond the equioriented theorem above.

| Computation | What was checked |
| --- | --- |
| Sink reflections and endomorphisms | All orientations through rank eight of the standard $B_r,C_r$ examples, together with all orientations of $F_4,G_2$. The 26,308 displayed representations have division endomorphism rings. Their dimension vectors agree with a separately generated set of positive roots in every orientation. This count includes models from different orientations. [Construction](species.py) · [Certificate](certify.py) |
| Rank-three basis-change orbits | In the nine positive-root dimensions, for all four orientations of each rank-three species, a second algorithm enumerates all 18,224 labelled matrix representations. They form 248 basis-change orbits. Testing idempotents singles out one indecomposable orbit in each of the 72 cases, and that orbit contains the independently constructed model. [Orbit enumeration](orbit_check.py) |
| Full binary flags in an extension-field space | The program distinguishes `GL(n,4)` orbits by intersection dimensions, computes stabilizers and checks that the orbit sizes add up to the exact number of full binary flags for $1\le n\le5$. For $n=2$, explicit enumeration gives three orbits of sizes 45, 90 and 180. For $n=5$, orbit–stabilizer gives 945 orbits accounting for 10,414,855,105,976,475 flags. [Flag calculation](full_flags.py) |

To print the matrices and endomorphism-ring sizes of the nine forward (C_3) models, run `python examples/valued-chains/certify.py --example C3`. The finite checks exhibit examples in the additional orientations. The all-field Lean classification above covers chains oriented toward the quadratic vertex.

Prepared with OpenAI Codex (GPT-6.2), with independently checked proof components and finite examples.
