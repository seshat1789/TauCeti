# A counterexample on the unit upper half-disc

The top-level theorem in `Counterexample.lean` proves that a function differentiable off zero can satisfy the half-disc theorem's order bound while having no Cauchy principal value whatsoever. The witness is the complex exponential of the reciprocal. The proof covers every finite set of points used to excise the contour.

Checked with Lean 4.37.0-rc1, Tau Ceti checkout `098651b097bf6fae485e1d2029f4a048eadd7fea` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. From a built checkout on this proof branch, the following shell commands replay the proof.

```sh
set -e
cd evidence/halfdisc
for m in Order Geometry Diameter Truncated ContourBounds NoPV Counterexample
do
  lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -o "$1.olean" "$1.lean"' sh "$m"
done
```

The final axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. Compared with Tau Ceti main `ab85a4eb`, the principal-value definitions and half-disc parameterization used here agree. The complete proof was checked on the checkout above. Prepared and verified with OpenAI Codex.
