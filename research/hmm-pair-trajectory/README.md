# Infinite hidden Markov pair trajectories

This research companion is based on [Tau Ceti PR #50480 at 08ab840e](https://github.com/TauCetiProject/TauCeti/pull/50480/commits/08ab840e2e52ad5852d139f9cc26dfc1d493508c). The base supplies the independently constructed finite-record law, joint density and forward likelihood. The companion identifies those finite measures as the prefixes of an infinite probability law.

`TauCeti.HMM.jointLaw` applies the library’s Ionescu–Tulcea Markov trajectory construction to the pair process. Its initial law first samples a hidden state and then emits from that state. Its transition kernel first samples the next state and then emits from the new state. Hidden states range over any countable measurable space with measurable singletons. Observations range over an arbitrary measurable space.

* `jointLaw_map_prefix` identifies the law of each pair of finite records with `finiteRecordLaw` on all measurable events. Its proof uses the Markov prefix recursion on singleton hidden records and measurable observation boxes, followed by measure extensionality.
* `jointLaw_prefix_apply` gives the probability of a fixed state prefix and a measurable observation event. It integrates the joint density over that event.
* `jointLaw_map_obs` identifies the observation prefix density with the forward likelihood. The two density theorems assume a σ-finite emission reference.

These results address [HiddenMarkovModels §§1.2–1.3 and 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/ec3d042905f222db205d3ee3359c586652c1f511/TauCetiRoadmap/HiddenMarkovModels/README.md#L150-L339). The filter and posterior modules extend this construction to §§2.2–2.3.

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

## Filtering and conditional probabilities

For countably many hidden states with measurable singletons and a σ-finite emission reference, the normalized forward weight of state s agrees almost everywhere with the regular conditional probability of ending in s given the observed prefix. The observation space can be arbitrary measurable. The proof integrates over each measurable set of observation records and uses uniqueness of densities.

On a positive finite likelihood record the filter sums to one. The totalized filter is zero at a zero likelihood record, where the observations impose no value on a version of the regular conditional distribution. Infinite likelihood records also have zero filter by extended-real division and are null under the observation law. The predictive normalizers multiply to the likelihood.

Reproduce the formal checks and the independent hidden-path enumeration from the repository root:

```sh
lake build TauCeti.Probability.HiddenMarkovModel.PosteriorChecks
python research/hmm-pair-trajectory/verify_posterior.py
```

For the roadmap word 001 the observation atom has probability 15/128. Lean checks the actual conditional distribution at that atom is (2/5, 3/5). It also checks zero-filter propagation after an impossible emission. In a separate asymmetric two-state model with an impossible third symbol, exact path enumeration and normalized recursion agree on all 363 words of lengths one through five. At 001 the observation probability is 2459953/17150000 and the terminal probabilities are 1791530/2459953 and 668423/2459953.

## Hidden trajectories and conditionally independent emissions

`jointLaw_map_states` identifies the whole hidden sequence as the Markov chain with its initial PMF and transition kernel. `jointLaw_map_state` gives the n-step marginal. Both hold for arbitrary measurable observation spaces. The joint prefix factors as the hidden-prefix law composed with independent coordinate emissions. For a nonempty standard Borel observation space, `condDistrib_observations_given_states` identifies the actual regular conditional law of the whole observation record given its hidden prefix with this product kernel, almost everywhere under the hidden-prefix law. These results need no σ-finiteness assumption on the emission reference.

```sh
lake build TauCeti.Probability.HiddenMarkovModel.Hidden
python research/hmm-pair-trajectory/verify_hidden.py
```

The independent asymmetric example sums the pair-chain cylinders over all observation words, then conditions on each state word and compares with the product of emission rows. It checks 30 hidden cylinders, 1554 conditional observation atoms (including impossible emissions), and four time marginals.

## Prediction and smoothing

After observing through time t, `condDistrib_state_eq_predict` gives the conditional probability of a state k steps later by propagating the filter through the k-step transition kernel. Its one-step conditional propagation lemma works for an arbitrary emission reference. The theorem expressed using the filter assumes a σ-finite reference.

`condDistrib_state_eq_smooth` and `condDistrib_pair_eq_smoothPair` identify the actual regular conditional probabilities of a past state and of two consecutive states under the infinite pair law. Both use a σ-finite emission reference, countably many hidden states with measurable singletons, and a nonempty hidden state space. Observations can belong to any measurable space. The horizon is encoded by the number of future observations after the last state in the query: `smooth y t k a` conditions through t+k, and `smoothPair y t k a b` through t+1+k. The forward–backward likelihood identity holds for all weights, including zero and infinity.

For the roadmap word 001 the smoothed time-zero state-zero probability is 4/5, compared with 3/4 after the first observation. The joint conditional probabilities of the states at times 0 and 1 are 27/40, 1/8, 3/40 and 1/8 in row order. Given only 00, the predicted probability of state zero at time 2 is 2/3. Lean checks these values. In an independent asymmetric model with an impossible symbol, direct path enumeration checks 784 pair entries and 496 predictions up to three steps ahead, alongside 301 null records. There the time-zero state-zero probability changes from 5/61 to 237425/2459953 after observing 001.

```sh
lake build TauCeti.Probability.HiddenMarkovModel.SmoothingChecks
python research/hmm-pair-trajectory/verify_smoothing.py
```

These modules cover the state prediction and one- and two-slice smoothing identities in §§2.3 and 3.1–3.2 of the roadmap. The reduction from an arbitrary emission reference to its σ-finite active support and the conditional density of the next observation remain separate targets.
