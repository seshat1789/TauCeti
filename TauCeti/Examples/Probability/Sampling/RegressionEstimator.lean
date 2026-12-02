/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Sampling.RegressionEstimator

/-!
# Examples of fitted control variates

For controls 0, 1, 2 and squared responses the fitted slope is 2. The regression correction
changes the mean from 5/3 to 2/3 when the known control mean is 1/2. For a response used as
its own control the scaled estimator has a point-mass Gaussian limit.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Real
open scoped Topology

namespace TauCeti.Examples

/-- Least squares and the corrected estimate for three distinct observed controls. -/
theorem regressionEstimator_three_observations :
    let X := fun (i : ℕ) (_ : Unit) ↦ (i : ℝ)
    cvCoeffHat (· ^ 2) id X 3 () = 2 ∧
      regressionEstimator (dirac (1 / 2 : ℝ)) (· ^ 2) id X 3 () = 2 / 3 := by
  dsimp only
  norm_num [regressionEstimator_def, cvCoeffHat_eq_centered_sums, Finset.sum_range_succ]

/-- A square-integrable response used as its own control has zero asymptotic residual variance. -/
theorem regressionEstimator_self_gaussian {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {Q : Measure α} {P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {f : α → ℝ} (hf : MemLp f 2 Q) (hX : ∀ i, HasLaw (X i) Q P)
    (hind : iIndepFun X P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (regressionEstimator Q f f X n ω - ∫ x, f x ∂Q))
      atTop id (fun _ ↦ P) (gaussianReal 0 0) := by
  apply tendstoInDistribution_regressionEstimator hf hf hX hind
  rw [covariance_self hf.aemeasurable]
  have he (v : ℝ) : v - v ^ 2 / v = 0 := by
    by_cases hz : v = 0
    · simp [hz]
    · field_simp
      ring
  simpa only [he, Real.toNNReal_zero] using (HasLaw.id (μ := gaussianReal 0 0))

end TauCeti.Examples
