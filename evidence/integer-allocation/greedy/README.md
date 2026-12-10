# Greedy Neyman allocation with ties

Starting at the effective floors (at least one observation for a positive amplitude), give each successive observation to any stratum maximizing the reduction a²/[n(n+1)]. For a zero-amplitude stratum the gain is zero even when n = 0. Each stratum offers a nonincreasing sequence of gains, so drawing a largest available gain selects a largest remaining marginal at every step. Equal gains can be ordered arbitrarily.

The test tracks every tied choice, accumulating path multiplicities when different histories reach the same allocation. At each budget an independent enumeration evaluates the original objective on every feasible fixed-budget allocation. The tested sets of greedy endpoints and global minimizers coincided at all 9,421 feasible budgets. This covered 17,908 path prefixes, 2,073 branching states and 62,701 candidate allocations. The test includes all-zero amplitudes, 1,885 zero-draw cases, and the empty index type (only budget zero feasible).

An arbitrary starting allocation acts as an additional lower bound. With amplitudes (1,1) and original floors (1,1), starting at (4,1) forces the next greedy allocation (4,2) with objective 3/4. The global optimum at budget six is (3,3) with objective 2/3. Greedy growth from this nonoptimal start cannot attain that allocation in one draw.

Lean proves both directions. Every sequence of maximizing choices gives a minimum at each attainable budget, and each optimal allocation can be reconstructed by suitable choices among ties. For the converse, remove a draw of least removal cost among eligible groups. The predecessor is optimal, adding the draw back is a valid greedy choice, and induction ends at the floors. For an empty family only budget zero is attainable.

From the root of a built checkout on this evidence branch, run the following commands in a POSIX shell:

```sh
set -e
lake env sh -ec '
  d="$PWD/evidence/integer-allocation"
  export LEAN_PATH="$d:$LEAN_PATH"
  for m in OptimalIntegerAllocation GreedyStep GreedyRun ReverseStep Reachability; do
    lean --root="$d" -o "$d/$m.olean" "$d/$m.lean"
  done
  lean "$d/greedy/audit.lean"
'
python evidence/integer-allocation/greedy/verify.py
```

The regression also tests the deterministic implementation in allocate.py against the independently enumerated optima at all 9,421 feasible test budgets. For H strata and E additional draws the algorithm needs O(H + E log(H+1)) heap operations, with exact rational arithmetic.

Checked using Lean 4.37.0-rc1, Mathlib 9a422c5b and the sampling module from PR #51286 at a2893a00. The [exact allocation method](https://www.census.gov/library/working-papers/2014/adrm/rrs2014-07.html) is classical. Prepared and verified with OpenAI Codex.
