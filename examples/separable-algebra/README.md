# Hochschild lifting, perfect fields and Gabriel’s presentation

Let $A$ be a finite-dimensional associative unital algebra over a field $K$, and let $J$ be its Jacobson radical. If $A/J$ is separable over $K$, the quotient map has a unital $K$-algebra section. Its image is a subalgebra $T$ for which $A=T\oplus J$ as a vector space. Any two sections are conjugate by a unit congruent to one modulo $J$. The Lean proofs use the project's definition of a separability element. Hochschild states the classical splitting result as the corollary to Theorem 6.1 on page 67 of his 1945 paper. [Original paper](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Hochschild.pdf#page=11) · [Tau Ceti review question](https://github.com/TauCetiProject/TauCetiReviewSite/issues/1259)

| Hypothesis | What the proof supplies |
|---|---|
| An algebra surjection with nilpotent kernel over a field | Every homomorphism from a separable algebra into the quotient lifts through the surjection. [Lifting theorem](SeparableRadicalSection.lean) |
| A left Artinian algebra with separable radical quotient | A complementary subalgebra, its algebra isomorphism with the radical quotient, and compatibility with projection. [Complement](Complement.lean) · [Conjugacy of lifts](SeparableConjugacy.lean) |
| Any perfect field and any finite-dimensional algebra | The radical quotient is separable, so the projection has a section and a complement. The argument includes simple matrix blocks with noncommutative division-algebra coefficients. [Perfect field theorem](PerfectWedderburn.lean) · [Central simple case](PerfectCentralSimple.lean) · [Passage through the center](PerfectSimple.lean) |
| An algebraically closed field and a finite-dimensional algebra | Hochschild lifting supplies the vertex idempotents of the basic corner. The project's arrow-layer construction and full-corner equivalence give precisely its ordinary bound-quiver Morita conclusion. [Deduction](GabrielFromLifting.lean) · [Proof-term dependency check](GabrielDependencyCheck.lean) |
| A possibly noncommutative algebra complete and separated for powers of a two-sided ideal | A compatible sequence of lifts has a unique algebra-map representative. A separable residue algebra has a section. The hypotheses keep a fixed coefficient field. For commutative target rings, Mathlib's native `IsAdicComplete` supplies the completeness assumption. [Complete lifting](CompleteLifting.lean) · [Section](CompleteSeparable.lean) · [Commutative adic bridge](CompleteAdic.lean) |

The coefficient section also gives a tensor presentation by the first radical layer, with admissible relations over a perfect field. [Bound tensor presentation](../bound-species/README.md)

### The constructions

For a square-zero kernel, start with a linear lift $f$. Its multiplicative defect $f(a)f(b)-f(ab)$ lies in the kernel. Contracting that defect with the separability element gives a linear correction and hence a unital algebra homomorphism. The proof allows the initial lift to send $1$ to an element other than $1$. Lifting successively from $A/I^{n+1}$ to $A/I^{n+2}$ gives the nilpotent case. For conjugacy, if the separability element is $\sum x_i\otimes y_i$ and $s,t$ have the same image in the quotient, the unit $u=\sum s(x_i)t(y_i)$ satisfies $s(a)u=ut(a)$. [Square-zero correction](SquareZeroCorrection.lean) · [Quotient transitions](NilpotentLifting.lean) · [Conjugating unit](SeparableConjugacy.lean)

For a perfect base, each finite-dimensional simple block is central simple over its center, a finite separable field extension. A normalized linear functional and the inverse of the enveloping algebra action produce a separability element over that center. Composing separability elements down the field tower, and then taking finite products, gives the result for the whole semisimple quotient. The proof derives the algebraically closed case separately from the project's split Artin–Wedderburn presentation. [Enveloping algebra calculation](PerfectEnvelope.lean) · [Tower](SeparableTower.lean) · [Split specialization](SplitSemisimpleSection.lean)

### Regressions

* **An imperfect base.** Over $K=\mathbf F_2(t)$ put $p=X^2-t$. The quotient $K[X]/(p^2)\to K[X]/(p)$ has square-zero kernel. The source has dimension four and the residue field has dimension two. Every representative of its generator has nonzero square defect $p$. The kernel equals the Jacobson radical, and even the canonical projection onto the radical quotient admits no $K$-algebra section. This is Berg’s Example 3.13 after eliminating $z=y^2-t$. The independent arithmetic script also checks 256 lifts over the polynomial subring. [Berg, Example 3.13](https://arxiv.org/pdf/1102.1100#page=12) · [Lean counterexample](Counterexample.lean) · [Canonical projection](RadicalCounterexample.lean) · [Independent arithmetic](arithmetic.py)
* **Infinite ideal-adic depth.** The power-series ideal $(X)$ in $K[[X]]$ has nonzero powers of every order. The proof recovers a section of the constant-coefficient map. Two different maps from $K[Y]$, sending $Y$ to $0$ and to $X$, have the same first residue. The hypotheses for uniqueness specify every residue in the tower. [Power-series tests](CompletePowerSeries.lean)
* **A nonunital starting lift.** In the dual numbers over $\mathbf Q$, the linear lift $a\mapsto(a,a)$ sends $1$ to $(1,1)$. The corrected algebra lift sends every $a$ to $(a,0)$. [Dual-number test](SquareZeroChecks.lean)

### Replay

From the root of this fork revision with the pinned Lean toolchain installed, run

```sh
lake env python examples/separable-algebra/replay.py --build-deps
```

Once Lake has built the imports, the same command without `--build-deps` repeats the proof checks in a fresh temporary directory. The script treats Lean warnings as errors, runs the dependency check and the independent arithmetic calculation, and leaves the checkout clean. The fork uses Lean 4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Prepared with OpenAI Codex and GPT-6.2 Astra for the Tau Ceti review question.
