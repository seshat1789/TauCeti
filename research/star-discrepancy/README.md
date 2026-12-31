# Star discrepancy under partial matching

**Research draft, 31 December 2026.** This archive preserves the proofs and reproducibility records for the December 19 version. It has not been built against the current Tau Ceti branch. The [earlier pull request](https://github.com/TauCetiProject/TauCeti/pull/58733) closed without merging.

For two equally long nonempty samples of size n, suppose m disjoint pairs can be matched within distance ε. The change in star discrepancy is at most ε + (n − m)/n. The archive includes the matching argument, a greedy algorithm and a four-point example that attains the bound.

## What is in the archive

[Matching-cost.zip](Matching-cost.zip) preserves the original files and their checksums. The range, permutation and perturbation proofs correspond to [roadmap §2.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/ProbabilisticAndMetricNumberTheory/README.md). The matching-cost argument in `Cost.lean` is a separate extension. OpenAI Codex prepared this draft.

The archive modifies the Apache 2.0 Tau Ceti sources `TauCeti/NumberTheory/Discrepancy/Star.lean` and `TauCeti/Data/Finset/Card.lean` and adds `TauCeti/NumberTheory/Discrepancy/Stability.lean`. It retains the upstream copyright headers. See [LICENSE](LICENSE). The revised modules include the perturbation references and use the finite-set density API. No upstream review approval is claimed.

## Reproduction and limits

Use the enclosed README in an isolated checkout of [0e9d92a3](https://github.com/TauCetiProject/TauCeti/tree/0e9d92a3853f25ee45d1b1d8c857c001e078f638) with Lean 4.37.0 and its pinned Mathlib. The archived files replace complete modules. Applying them over [9a5cc9cc](https://github.com/TauCetiProject/TauCeti/tree/9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632) would discard later changes. That revision requires Lean 4.38.0-rc2.

At archival time, all 14 file checksums matched the enclosed manifest. The three supplied module hashes and the other 20 modules from the pinned upstream commit matched `closure.json`. The two Python checks passed 5,904 exact grid comparisons and 517 sample pairs, including eight invalid receipts rejected. These are finite checks. The Lean logs are historical records from the pinned environment. No fresh Lean build was performed.

Archive SHA-256

    ccfe72aad8b69f82dcc31149f486ea90d0c4698416c39dc028bfc1680394709d
