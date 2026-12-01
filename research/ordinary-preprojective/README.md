# Ordinary finite quivers and the preprojective algebra

For a finite connected quiver with finite arrow sets and any field k, the ordinary signed preprojective algebra is finite-dimensional over k if and only if the integral Tits form is positive definite. Loops, parallel arrows, and arrows in opposite directions are permitted in the input.

The proof of `OrdinaryPreprojective.finite_iff_posDef` uses the project's infinite-dimensional direction. For the converse, positive definiteness gives a bound of one on the total number of arrows between two vertices, counting both directions. The original arrow fibers then identify with a particular orientation of the underlying simple graph. The signed doubled-quiver relation is preserved under this identification, independently of the characteristic of k. The existing Dynkin finite-dimensionality theorem applies to that orientation.

The transport reuses Tau Ceti's `PathAlgebra.mapAlgEquiv` and the path-generator identities. The graph classification, Tits matrix comparison and finite-dimensionality for oriented ADE graphs come from the project. This fork example follows the additional ordinary-presentation question discussed in [research report 1258](https://github.com/TauCetiProject/TauCetiReviewSite/issues/1258).

## Replay

The commit builds on Tau Ceti main at `91605393c18907b1fc127e1cd437538ba3767ebd`. From the repository root with its pinned Lean toolchain and Lake dependencies, run the following in a POSIX shell.

```sh
lake build TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.FiniteDimensional TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map
export LEAN_PATH="$(pwd)/research/ordinary-preprojective${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -DwarningAsError=true -o research/ordinary-preprojective/OrdinaryQuiverPreprojective.olean research/ordinary-preprojective/OrdinaryQuiverPreprojective.lean
lake env lean -DwarningAsError=true research/ordinary-preprojective/OrdinaryQuiverPreprojectiveTests.lean
```

The tests use the project's raw one-arrow and two-arrow Kronecker presentations, and a one-vertex one-loop quiver over the field of two elements. The axiom audit prints only propositional extensionality, classical choice, and quotient soundness.
