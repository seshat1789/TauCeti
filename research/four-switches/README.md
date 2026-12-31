# Four switches in estimation accuracy

**Research draft for review.** OpenAI Codex prepared these mathematical notes and finite checks for [seshat1789](https://github.com/seshat1789) as a companion to [Tau Ceti #58618](https://github.com/TauCetiProject/TauCeti/pull/58618). The arguments are on paper. This draft has no Lean certification and makes no priority claim.

Imagine estimating the average wait time of customers in two groups. One group makes up a quarter of the population. Should you average all the observations, or give each group its known population share? When only one group appears in the sample, both methods use the ordinary sample mean.

In the example below, the method with lower mean squared error switches four times as the sample size increases. Each comparison averages over repeated independent samples of that size.

| Sample size | Lower mean squared error |
|---|---|
| 1 | Tie |
| 2 | Weighted average |
| 3 | Ordinary average |
| 4–5 | Weighted average |
| 6–16 | Ordinary average |
| 17 onward | Weighted average |

## Argument

[SharpCount.md](SharpCount.md) argues that four is the maximum after ties are removed. [Balanced.md](Balanced.md) gives a maximum of one when the two groups are equally likely. The model assumes independent, identically distributed observation pairs, correct known group shares and finite within-group variances. It uses a fitted slope of zero when the control is constant.

- [Risk formulas](Noisy.md) and [the four-switch example](FourTail.md) give the model and the calculation for the table.
- [Moment signs](MomentSigns.md) and [conditional variance coefficients](Coefficients.md) cover supporting arguments.
- [Eventual improvement](GeneralReversal.md) and [second-order risk](SecondOrder.md) describe what happens as the sample grows.

## Reproduce the finite checks

Run these commands from this directory using Python 3.10 or later with assertions enabled. They use the standard library.

```sh
python FourPop.py
python Cells.py 40
python DoubleReversalRecurrence.py
```

Compare the first two outputs with [FourPop.txt](FourPop.txt) and [Cells40.txt](Cells40.txt). The population check enumerates four types with replacement through sample size 40. The cell search checks a finite grid of group shares through size 40. Its output lists the share, open cell count, largest strict reversal count, initial and switching indices, and a witness ordered by squared signal, group-zero variance and group-one variance. The third script checks an earlier example with two switches.

[FourTail.md](FourTail.md) also contains an independent finite calculation through size 64. The arguments for all sample sizes are in the written proofs.

## Related work

The estimator is related to survey post-stratification. [Doss, Hartley and Somayajulu (1978)](https://www.asasrms.org/Proceedings/papers/1978_029.pdf) study small-sample ratio estimation with occupancy corrections. Their inclusion factors require separate comparison before transferring results.
