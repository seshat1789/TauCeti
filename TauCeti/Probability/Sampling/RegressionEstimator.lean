/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StrongLaw
public import TauCeti.Probability.HasLaw
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Covariance

/-!
# Regression estimation with a fitted control variate

A scalar control with known mean is fitted by least squares on the observations used in the
estimate. The fitted coefficient is consistent even for constant controls under real division's
zero-denominator convention.

See Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 8, equation (8.34).
-/

public section

open MeasureTheory Measure Filter Real
open scoped Topology Function

namespace ProbabilityTheory

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {Q : Measure α} {P : Measure Ω} {X : ℕ → Ω → α}

private noncomputable def avg (g : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, g (X i ω)) / n

/-- Least-squares slope of the response against the control, computed from their empirical
mixed and second moments. A constant sample of controls gives slope zero. -/
noncomputable def cvCoeffHat (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (avg (f * h) X n ω - avg f X n ω * avg h X n ω) /
    (avg (h ^ 2) X n ω - (avg h X n ω) ^ 2)

/-- The sample mean corrected by the fitted slope times the control's sample-mean error. -/
noncomputable def regressionEstimator (Q : Measure α) (f h : α → ℝ) (X : ℕ → Ω → α)
    (n : ℕ) (ω : Ω) : ℝ :=
  avg f X n ω - cvCoeffHat f h X n ω * (avg h X n ω - ∫ x, h x ∂Q)

omit [MeasurableSpace α] [MeasurableSpace Ω] in
private theorem avg_centered_mul (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, (f (X i ω) - avg f X n ω) * (h (X i ω) - avg h X n ω)) / n =
      avg (f * h) X n ω - avg f X n ω * avg h X n ω := by
  by_cases hn : n = 0
  · simp [avg, hn]
  · simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, avg, Pi.mul_apply]
    field_simp
    ring

omit [MeasurableSpace α] [MeasurableSpace Ω] in
/-- The fitted slope is the centered cross-product sum divided by the centered sum of squares. -/
theorem cvCoeffHat_eq_centered_sums (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    let a := (∑ i ∈ Finset.range n, f (X i ω)) / n
    let b := (∑ i ∈ Finset.range n, h (X i ω)) / n
    cvCoeffHat f h X n ω = (∑ i ∈ Finset.range n, (f (X i ω) - a) * (h (X i ω) - b)) /
      ∑ i ∈ Finset.range n, (h (X i ω) - b) ^ 2 := by
  dsimp only
  by_cases hn : n = 0
  · simp [cvCoeffHat, avg, hn]
  · rw [cvCoeffHat, ← avg_centered_mul f h]
    simp only [pow_two]
    rw [← avg_centered_mul h h]
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0) _ _

omit [MeasurableSpace Ω] in
/-- The regression estimate equals the response mean less the fitted control correction. -/
theorem regressionEstimator_def (Q : Measure α) (f h : α → ℝ) (X : ℕ → Ω → α)
    (n : ℕ) (ω : Ω) : regressionEstimator Q f h X n ω =
      (∑ i ∈ Finset.range n, f (X i ω)) / n - cvCoeffHat f h X n ω *
        ((∑ i ∈ Finset.range n, h (X i ω)) / n - ∫ x, h x ∂Q) := by
  rw [regressionEstimator, avg, avg]

omit [MeasurableSpace α] [MeasurableSpace Ω] in
private theorem avg_const_of_forall {h : α → ℝ} {c : ℝ} {ω : Ω}
    (hc : ∀ i, h (X i ω) = c) {n : ℕ} (hn : n ≠ 0) : avg h X n ω = c := by
  simp [avg, hc, nsmul_eq_mul, hn]

/-- Under pairwise independence and square integrability, the empirical least-squares slope
converges almost surely to the population slope, including when the control has zero variance. -/
theorem ae_tendsto_cvCoeffHat [IsProbabilityMeasure Q] {f h : α → ℝ}
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q) (hX : ∀ i, HasLaw (X i) Q P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ cvCoeffHat f h X n ω) atTop
      (𝓝 (covariance f h Q / variance h Q)) := by
  by_cases hv : variance h Q = 0
  · have hc (i : ℕ) := (hX i).ae (ae_eq_integral_of_variance_eq_zero hh hv)
    filter_upwards [ae_all_iff.2 hc] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e := avg_const_of_forall hω hn.ne'
    have e₂ := avg_const_of_forall (h := h ^ 2) (fun i ↦ congrArg (· ^ 2) (hω i)) hn.ne'
    simp [cvCoeffHat, hv, e, e₂]
  · have law (g : α → ℝ) (hg : Integrable g Q) :=
      TauCeti.Probability.strong_law_ae_real_comp_of_hasLaw hX hind hg
    filter_upwards [law f (hf.integrable (by norm_num)), law h (hh.integrable (by norm_num)),
      law (f * h) (hf.integrable_mul hh), law (h ^ 2) hh.integrable_sq] with ω h₁ h₂ h₃ h₄
    rw [covariance_eq_sub hf hh, variance_eq_sub hh] at *
    exact (h₃.sub (h₁.mul h₂)).div (h₄.sub (h₂.pow 2)) hv

private theorem avg_aemeasurable {g : α → ℝ} (hg : AEMeasurable g Q)
    (hX : ∀ i, HasLaw (X i) Q P) (n : ℕ) : AEMeasurable (avg g X n) P := by
  apply AEMeasurable.div_const
  apply Finset.aemeasurable_fun_sum
  intro i _
  have hgi : AEMeasurable g (P.map (X i)) := (hX i).map_eq ▸ hg
  exact hgi.comp_aemeasurable' (hX i).aemeasurable

private theorem cvCoeffHat_aemeasurable {f h : α → ℝ} (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (n : ℕ) : AEMeasurable (cvCoeffHat f h X n) P := by
  have hf' := avg_aemeasurable hf.aemeasurable hX n
  have hh' := avg_aemeasurable hh.aemeasurable hX n
  have hfh : AEMeasurable (avg (f * h) X n) P :=
    avg_aemeasurable (hf.integrable_mul hh).aemeasurable hX n
  have hh₂ : AEMeasurable (avg (h ^ 2) X n) P :=
    avg_aemeasurable hh.integrable_sq.aemeasurable hX n
  exact (hfh.sub (hf'.mul hh')).div (hh₂.sub (hh'.pow_const (2 : ℕ)))

private theorem centered_avg_clt {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q]
    {g : α → ℝ} {Y : Ω' → ℝ} (hg : MemLp g 2 Q) (hX : ∀ i, HasLaw (X i) Q P)
    (hind : iIndepFun X P) (hY : HasLaw Y (gaussianReal 0 (variance g Q).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (avg g X n ω - ∫ x, g x ∂Q))
      atTop Y (fun _ ↦ P) P' := by
  have hm (i : ℕ) : AEMeasurable g (P.map (X i)) := (hX i).map_eq ▸ hg.aemeasurable
  have hv : variance (g ∘ X 0) P = variance g Q := by
    rw [← variance_map (hm 0) (hX 0).aemeasurable, (hX 0).map_eq]
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ↦ g ∘ X i)
    (hv ▸ hY) ((hX 0).memLp_comp hg)
    (hind.comp₀ (fun _ ↦ g) (fun i ↦ (hX i).aemeasurable) hm)
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hm i))
  refine h.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_eq_refl _)
  rw [(hX 0).integral_comp hg.aestronglyMeasurable]
  simp only [Function.comp_apply, avg]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    field_simp [Real.sqrt_ne_zero'.2 hn']
    rw [Real.sq_sqrt hn'.le]

private theorem inMeasure_of_zero_gaussian_limit {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} (h : TendstoInDistribution Z atTop (fun _ : Ω' ↦ (0 : ℝ))
      (fun _ ↦ P) P') : TendstoInMeasure P Z atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let F := {z : ℝ | ε ≤ ‖z‖}
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  change (limsup (fun n ↦ P.map (Z n) F) atTop) ≤ P'.map (fun _ ↦ (0 : ℝ)) F at hb
  simp only [Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ hF.measurableSet] at hb
  have hn : (0 : ℝ) ∉ F := by simpa [F] using hε
  simp only [Set.indicator_of_notMem hn] at hb
  simp only [sub_zero]
  have eq (n : ℕ) : P.map (Z n) F = P {ω | ε ≤ ‖Z n ω‖} :=
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hF.measurableSet
  simp_rw [eq] at hb
  exact tendsto_of_le_liminf_of_limsup_le bot_le hb

private theorem scaled_control_error {f h : α → ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hf : MemLp f 2 Q) (hh : MemLp h 2 Q) (hX : ∀ i, HasLaw (X i) Q P)
    (hind : iIndepFun X P) :
    let b := covariance f h Q / variance h Q
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√n * (avg h X n ω - ∫ x, h x ∂Q)) *
      (b - cvCoeffHat f h X n ω)) atTop (fun _ ↦ 0) := by
  intro b
  let G := gaussianReal 0 (variance h Q).toNNReal
  have hc := centered_avg_clt hh hX hind (P' := G) (Y := id) HasLaw.id
  have hB (n : ℕ) : AEMeasurable (fun ω ↦ b - cvCoeffHat f h X n ω) P :=
    (cvCoeffHat_aemeasurable hf hh hX n).const_sub b
  have hfit : TendstoInMeasure P (fun n ω ↦ b - cvCoeffHat f h X n ω) atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hB n).aestronglyMeasurable)
    filter_upwards [ae_tendsto_cvCoeffHat hf hh hX (fun _ _ hij ↦ hind.indepFun hij)] with ω hω
    simpa [b] using (tendsto_const_nhds (x := b)).sub hω
  have hp := hc.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) hfit hB
  apply inMeasure_of_zero_gaussian_limit (P' := G)
  simpa only [mul_zero] using hp

private theorem residual_variance [IsProbabilityMeasure Q] {f h : α → ℝ}
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q) :
    let b := covariance f h Q / variance h Q
    variance (fun x ↦ f x - b * h x) Q = variance f Q - covariance f h Q ^ 2 / variance h Q := by
  intro b
  rw [variance_fun_sub hf (hh.const_mul b), covariance_const_mul_right, variance_const_mul]
  dsimp only [b]
  by_cases hv : variance h Q = 0
  · simp [hv]
  · field_simp
    ring

/-- Fitting the scalar control coefficient on the observations preserves the optimal asymptotic
variance. This also covers controls of zero variance and samples with a constant control. -/
theorem tendstoInDistribution_regressionEstimator {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q]
    {f h : α → ℝ} {Y : Ω' → ℝ} (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : iIndepFun X P)
    (hY : HasLaw Y (gaussianReal 0
      (variance f Q - covariance f h Q ^ 2 / variance h Q).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q))
      atTop Y (fun _ ↦ P) P' := by
  let b := covariance f h Q / variance h Q
  let r := fun x ↦ f x - b * h x
  have hr : MemLp r 2 Q := hf.sub (hh.const_mul b)
  have hy : HasLaw Y (gaussianReal 0 (variance r Q).toNNReal) P' := by
    simpa only [r, b, residual_variance hf hh] using hY
  have hi := centered_avg_clt hr hX hind hy
  have hd := scaled_control_error hf hh hX hind
  have he (n : ℕ) (ω : Ω) : √n * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q) -
      √n * (avg r X n ω - ∫ x, r x ∂Q) =
      (√n * (avg h X n ω - ∫ x, h x ∂Q)) * (b - cvCoeffHat f h X n ω) := by
    simp only [regressionEstimator, r, avg, Finset.sum_sub_distrib, ← Finset.mul_sum,
      integral_sub (hf.integrable (by norm_num)) ((hh.const_mul b).integrable (by norm_num)),
      integral_const_mul]
    ring
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ hi
  · have eq : ((fun (n : ℕ) ω ↦ √n * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q)) -
        fun (n : ℕ) ω ↦ √n * (avg r X n ω - ∫ x, r x ∂Q)) =
        fun (n : ℕ) ω ↦ (√n * (avg h X n ω - ∫ x, h x ∂Q)) * (b - cvCoeffHat f h X n ω) :=
      funext fun n ↦ funext (he n)
    rw [eq]
    exact hd
  · intro n
    have hm := (avg_aemeasurable hf.aemeasurable hX n)
    have hm' := (avg_aemeasurable hh.aemeasurable hX n)
    have hb := cvCoeffHat_aemeasurable hf hh hX n
    exact ((hm.sub (hb.mul (hm'.sub_const _))).sub_const _).const_mul _

end ProbabilityTheory
