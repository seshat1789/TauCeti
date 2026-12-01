# Infinite hidden Markov pair trajectories

This research companion is based on [Tau Ceti PR #50480 at 08ab840e](https://github.com/TauCetiProject/TauCeti/pull/50480/commits/08ab840e2e52ad5852d139f9cc26dfc1d493508c). The base supplies the independently constructed finite-record law, joint density and forward likelihood. The companion identifies those finite measures as the prefixes of an infinite probability law.

`TauCeti.HMM.jointLaw` applies the library’s Ionescu–Tulcea Markov trajectory construction to the pair process. Its initial law first samples a hidden state and then emits from that state. Its transition kernel first samples the next state and then emits from the new state. Hidden states range over any countable measurable space with measurable singletons. Observations range over an arbitrary measurable space.

* `jointLaw_map_prefix` identifies the law of each pair of finite records with `finiteRecordLaw` on all measurable events. Its proof uses the Markov prefix recursion on singleton hidden records and measurable observation boxes, followed by measure extensionality.
* `jointLaw_prefix_apply` gives the probability of a fixed state prefix and a measurable observation event. It integrates the joint density over that event.
* `jointLaw_map_obs` identifies the observation prefix density with the forward likelihood. The two density theorems assume a σ-finite emission reference.

These results address [HiddenMarkovModels §§1.2–1.3 and 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/ec3d042905f222db205d3ee3359c586652c1f511/TauCetiRoadmap/HiddenMarkovModels/README.md#L150-L339). Regular conditional-law identities are separate roadmap targets.

## Reproduction

From the repository root with its pinned Lean toolchain and Lake dependencies:

```sh
lake build TauCeti.Probability.HiddenMarkovModel.Trajectory
lake build TauCeti.Probability.HiddenMarkovModel.TrajectoryChecks
python research/hmm-pair-trajectory/verify_prefixes.py
```

[Trajectory.lean](../../TauCeti/Probability/HiddenMarkovModel/Trajectory.lean) contains the construction and proofs. [TrajectoryChecks.lean](../../TauCeti/Probability/HiddenMarkovModel/TrajectoryChecks.lean) calculates the three-time joint atom directly by the generic Markov singleton formula, independently of `jointLaw_map_prefix`. The joint atom is 81/2048, the observation atom is 15/128, and the next-state emission test distinguishes 1/16 from 3/16. Impossible emissions and forbidden transitions have probability zero. The [exact rational test](verify_prefixes.py) checks 340 histories of lengths one through four for a separate asymmetric model, including the sum of all one-step continuations of every history.

Verified with pinned Lean, warnings as errors, and the project’s fourteen scoped environment linters. The axiom audit on the three main theorems and independent Markov atom check reported only `propext`, `Classical.choice`, and `Quot.sound`.

Prepared with OpenAI Codex (gpt-6.2-astra).
