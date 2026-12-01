# Quadratic chains through their matrices, ranks and reflected models

The [equioriented classification](../valued-chains/README.md) lists the indecomposable species representations of $K\to\cdots\to K\to L$ over a quadratic extension. This directory connects those models with a finite-dimensional algebra, classifies a different orientation in rank three, and gives rank tests for recovering summand multiplicities.

### A matrix algebra and its left modules

Let $R$ be the lower triangular $(m+1)$-by-$(m+1)$ matrices over $L$ whose first $m$ rows have entries in $K$. Every $R$-module splits as a $K$-space into its diagonal corners. The last corner carries an $L$-action. A matrix unit from column $j$ to row $i$ gives the corresponding composite in the corner chain. These formulas work for infinite-dimensional modules as well. If $L/K$ is finite, then $R$ is finite-dimensional over $K$ and left Artinian. [Algebra](PathAlgebra.lean) · [Corner spaces and arrows](ModuleCorners.lean) · [Decomposition](CornerDecomposition.lean)

A family of maps on the corners gives a unique $R$-linear map when its ordinary components are $K$-linear, its terminal component is $L$-linear, and it commutes with the arrows. In particular two modules are $R$-linearly isomorphic exactly when their corner chains are isomorphic. Tau Ceti's `IsIndecomposableModule` for the matrix algebra is equivalent to indecomposability of the corner chain. The proof checks the action on every matrix by expanding into individual path entries. [Matrix generators](PathGenerators.lean) · [Lifting morphisms](FullCornerHom.lean) · [Module isomorphisms](CornerIso.lean) · [Module indecomposability](CornerIndecomposable.lean)

**The matrix algebra has exactly $(m+1)^2$ isomorphism classes of finitely generated indecomposable left modules.** The ring-only theorem takes an $R$-module as input and supplies its base-field vector space by restriction of scalars. Every shape gives an actual finitely generated indecomposable, and distinct shapes give nonisomorphic modules. Each cut model is a column of nested $K$-subspaces of $L$, with lower triangular matrix action. Truncating at an ordinary row realizes each interval. Evaluation at a diagonal corner recovers the original vertex and intertwines the arrows. [Ring-only theorem](FiniteType.lean) · [Realization and uniqueness](ModuleShapes.lean) · [Ordinary intervals](ColumnOrdinary.lean) · [Terminal cut models](ColumnCuts.lean)

**Why the matrix ring is left hereditary.** Here is an elementary argument for this family. Write $e_i$ for the diagonal matrix units and $P_i=Re_i$ for the projective columns. Given a left ideal $I$, left multiplication by the $e_i$ separates its rows. At an ordinary vertex $i$, the possible rows $V_i$ are $K$-subspaces of $K^{i+1}$. Pad on the right with zeros. Multiplication by the next path unit shows $V_0\subseteq\cdots\subseteq V_{m-1}$, and the allowed last rows form an $L$-subspace $W\subseteq L^{m+1}$ containing the padded $V_{m-1}$.

Choose a $K$-basis adapted to the nested $V_i$. Its vectors remain linearly independent over $L$ in $L^{m+1}$ because a nonzero maximal minor over $K$ remains nonzero over $L$. Extend them to an $L$-basis of $W$. For every ordinary basis vector $v$ first appearing at $i$, let $x_v$ be the matrix with row $i$ equal to $v$ and all other rows zero. Right multiplication by $x_v$ maps $P_i$ into $I$. Use the same construction at the last vertex for the extra $L$-basis vectors of $W$. Taking the sum of these maps is bijective on each row by the chosen bases and therefore is an $R$-module isomorphism onto $I$. Every left ideal is a direct sum of projective columns. For $m=0$ the ring is the field $L$. This argument for all ideals is given in prose. The accompanying Lean files verify projectivity of the columns and the successor-column inclusion. [Projective columns](SuccessorColumns.lean)

For each ordinary vertex, right multiplication by the next matrix unit identifies the next projective column with the unique maximal submodule of the current one. This gives a length-one projective resolution of its simple head. The terminal column has only the zero and full submodules and is nonzero. These statements are verified in Lean for arbitrary field extensions. [Exact projective resolutions](ProjectiveResolution.lean) · [Column radicals](ColumnRadicals.lean)

### The other rank-three orientation

For the fork $A_K\leftarrow B_K\to T_L$ with finite-dimensional terminal space, Lean constructs exactly nine isomorphism classes of indecomposables. Three have zero terminal space and come from the ordinary two-vertex intervals. For the other six, $T$ is an $L$-line, the left arrow is surjective, and the right arrow is injective. The possible pairs of ordinary dimensions are $(0,0),(0,1),(1,1),(0,2),(1,2),(2,2)$. The proof realizes every pair by actual maps, including the real-part example $\mathbb R\leftarrow\mathbb C\to\mathbb C$. [The nine representatives](ForkNine.lean) · [Reflection and the kernel](ForkReflection.lean) · [Isomorphism criterion](ForkIsomorphism.lean) · [Real and complex examples](ForkTests.lean)

### Reading multiplicities from the arrows

Write $U_i$ for the image of the $i$-th ordinary space in the terminal space and include $U_m=T$. Each terminal-line summand is indexed by two cuts $(a,b)$ specifying the first nonzero stage and the first full stage. In a direct sum of these models, the number of summands with $a\le i$ and $b\le j$ equals

$$
\dim_L\bigl(\operatorname{span}_L(U_i)\cap\operatorname{Core}_L(U_j)\bigr).
$$

Here the core is the largest $L$-subspace contained in $U_j$. For any basis $(1,z)$ of a quadratic extension it is $U_j\cap z U_j$, even for an inseparable extension. Taking differences in both indices recovers each cut multiplicity. For the ordinary intervals the same calculation uses ranks of the composites between ordinary vertices, with the terminal contributions cancelling out. The Lean proofs establish the core identity, the cumulative rank on actual finite products, and the two inversion formulas. [Scalar core](Core.lean) · [Coordinate rank](CoordinateRanks.lean) · [Inversion](RankDifferences.lean) · [Binary implementation](multiplicities.py)

### Independent finite calculations

* The rank program calculated multiplicities for $\mathbf F_2\to\mathbf F_2\to\mathbf F_4$. An independent change-of-basis enumeration found 194 orbits among 98,421 labelled representations spanning 46 dimension vectors. In every orbit the canonical direct sum reconstructed from the ranks was a member of that same orbit. Another check covered 840 direct sums with up to six ordinary vertices. [Basis-change audit](audit.py)
* A separate direct enumeration of subspaces checked the cumulative ranks on 10,290 labelled chains. It characterizes the core by closure under all four scalar multiples and uses powersets throughout. [Subspace audit](check_finite.py)
* The rank-three matrix algebra has 512 elements. All 2,359,296 matrix product actions across the nine models were checked. Of 2,532 candidate corner maps between ordered pairs of models, exactly 157 commuted with both arrows. The same 157 commuted with every algebra element. Enumeration by row subspaces found 76 left ideals, tested closure of each under all 512 left multipliers, and recovered only projective columns in each ideal's decomposition. [Matrix audit](matrix_audit.py)

From the repository root run `lake env python examples/valued-chain-applications/replay.py --build-deps`. The replay builds the imported Mathlib and Tau Ceti modules, compiles the example sources with warnings as errors in a temporary directory, and runs all three exact calculations. [Replay script](replay.py)

The generalization to arbitrary hereditary Artinian rings involves other division rings, bimodules and orientations. This package addresses the stated matrix algebras and species. The classical context is the finite-type theorem of Dlab and Ringel. [Primary source](https://doi.org/10.1090/memo/0173)

Prepared with OpenAI Codex (GPT-6.2).
