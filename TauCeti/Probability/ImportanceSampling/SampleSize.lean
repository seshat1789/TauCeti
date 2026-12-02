/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Estimator
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sample size thresholds for importance sampling

We truncate the Radon–Nikodym weight before using its first two moments. The upper-sample-size
bound needs only the indicated marginals. The mean absolute error bound uses pairwise
independence. See Sourav Chatterjee and Persi Diaconis, *The sample size required in importance
sampling*, Theorem 1.1 and §4.
-/

public section

open ProbabilityTheory MeasureTheory Measure Filter Real
open scoped ENNReal Function

namespace TauCeti.Probability

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {p q : Measure α}
  [IsProbabilityMeasure p] [IsProbabilityMeasure q] {P : Measure Ω}
  {X : ℕ → Ω → α} {n : ℕ}

private theorem integrable_isEstimator_of_ac (hpq : p ≪ q) {f : α → ℝ} (hf : Integrable f p)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) : Integrable (isEstimator p q f X n) P := by
  let g := fun x ↦ (p.rnDeriv q x).toReal * f x
  have hg : Integrable g q := (integrable_toReal_rnDeriv_mul_iff hpq).2 hf
  have he : isEstimator p q f X n = fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) := by
    funext ω
    simp [isEstimator_def, isWeight_def, g]
  rw [he]
  exact (integrable_finsetSum _ (fun i hi ↦ (hX i hi).integrable_comp hg)).const_mul _

private theorem measureReal_sample_above_le (hpq : p ≪ q)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) {a : ℝ} (ha : 0 < a) :
    P.real (⋃ i ∈ Finset.range n, {ω | a < (p.rnDeriv q (X i ω)).toReal}) ≤ n / a := by
  let w := fun x ↦ (p.rnDeriv q x).toReal
  have hwi : Integrable w q := by
    simpa [w] using (integrable_toReal_rnDeriv_mul_iff (f := fun _ ↦ (1 : ℝ)) hpq).2
      (integrable_const _)
  have hwmean : (∫ x, w x ∂q) = 1 := by
    simpa [w] using (integral_toReal_rnDeriv_mul (f := fun _ ↦ (1 : ℝ)) hpq)
  have hbound : q.real {x | a < w x} ≤ 1 / a := by
    apply (measureReal_mono (μ := q) (s₁ := {x | a < w x}) (s₂ := {x | a ≤ w x})
      (fun _ (hx : a < _) ↦ hx.le)).trans
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm, ← hwmean]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ ENNReal.toReal_nonneg) hwi a
  calc
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range n, 1 / a := by
      apply Finset.sum_le_sum
      intro i hi
      rw [(hX i hi).measureReal_eq (p := fun x ↦ a < w x)
        (measurableSet_lt measurable_const (measurable_rnDeriv p q).ennreal_toReal)]
      exact hbound
    _ = _ := by simp [div_eq_mul_inv]

/-- At any positive cutoff and positive success threshold, the probability of estimating the
constant one above the threshold is bounded using just the marginal sample laws. -/
theorem measureReal_isEstimator_one_ge_le_of_cutoff (hpq : p ≪ q)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P.real {ω | b ≤ isEstimator p q (fun _ ↦ (1 : ℝ)) X n ω} ≤
      n / a + p.real {x | (p.rnDeriv q x).toReal ≤ a} / b := by
  by_cases hn : n = 0
  · subst n
    have he (ω : Ω) : isEstimator p q (fun _ ↦ (1 : ℝ)) X 0 ω = 0 := by simp [isEstimator_def]
    simp [he, hb.not_ge, div_nonneg, measureReal_nonneg, hb.le]
  have : IsProbabilityMeasure P :=
    (hX 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.2 inferInstance
  let w := fun x ↦ (p.rnDeriv q x).toReal
  let S := {x | w x ≤ a}
  have hS : MeasurableSet S := measurableSet_le (measurable_rnDeriv p q).ennreal_toReal
    measurable_const
  let f := S.indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable f p := (integrable_const _).indicator hS
  have hnon (ω) : 0 ≤ isEstimator p q f X n ω := by
    rw [isEstimator_def]
    apply smul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro i _
    exact smul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hmark : P.real {ω | b ≤ isEstimator p q f X n ω} ≤ p.real S / b := by
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm]
    have hy := mul_meas_ge_le_integral_of_nonneg (.of_forall hnon)
      (integrable_isEstimator_of_ac hpq hi hX) b
    rwa [integral_isEstimator hi ((withDensity_absolutelyContinuous _ _).trans hpq) hn hX,
      integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at hy
  let A := ⋃ i ∈ Finset.range n, {ω | a < w (X i ω)}
  have hsub : {ω | b ≤ isEstimator p q (fun _ ↦ (1 : ℝ)) X n ω} ⊆
      A ∪ {ω | b ≤ isEstimator p q f X n ω} := by
    intro ω hω
    by_cases h : ω ∈ A
    · exact Or.inl h
    · right
      have hh (i : ℕ) (hi : i ∈ Finset.range n) : X i ω ∈ S := by
        change w (X i ω) ≤ a
        exact le_of_not_gt fun hbad ↦ h (Set.mem_iUnion₂.mpr ⟨i, hi, hbad⟩)
      change b ≤ isEstimator p q f X n ω
      apply hω.trans_eq
      rw [isEstimator_def, isEstimator_def]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [f, Set.indicator_of_mem (hh i hi)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_sample_above_le hpq hX ha) hmark))

private theorem measureReal_weight_le_exp {r : ℝ} (hpq : p ≪ q) :
    p.real {x | (p.rnDeriv q x).toReal ≤ exp r} =
      p.real {x | log (p.rnDeriv q x).toReal ≤ r} := by
  apply measureReal_congr
  filter_upwards [rnDeriv_pos hpq, hpq.ae_le (rnDeriv_ne_top p q)] with x hx hfin
  exact (Real.log_le_iff_le_exp (ENNReal.toReal_pos hx.ne' hfin)).symm

/-- Chatterjee–Diaconis lower sample-size bound. Taking the center to be the Kullback–Leibler
divergence yields Theorem 1.1. The bound holds for every real center and sample with the
prescribed marginals. -/
theorem measureReal_isEstimator_one_ge_le (hpq : p ≪ q)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) {L t δ : ℝ}
    (hn : (n : ℝ) ≤ exp (L - t)) (hδ : δ < 1) :
    P.real {ω | 1 - δ ≤ isEstimator p q (fun _ ↦ (1 : ℝ)) X n ω} ≤
      exp (-t / 2) + p.real {x | log (p.rnDeriv q x).toReal ≤ L - t / 2} / (1 - δ) := by
  have hb := measureReal_isEstimator_one_ge_le_of_cutoff hpq hX
    (exp_pos (L - t / 2)) (sub_pos.mpr hδ)
  rw [measureReal_weight_le_exp hpq] at hb
  apply hb.trans (add_le_add_left _ _)
  calc
    _ ≤ exp (L - t) / exp (L - t / 2) :=
      div_le_div_of_nonneg_right hn (exp_pos _).le
    _ = _ := by rw [← exp_sub]; congr 1; ring

omit [IsProbabilityMeasure p] [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem abs_isEstimator_le {f : α → ℝ} (ω : Ω) :
    |isEstimator p q f X n ω| ≤ isEstimator p q (fun x ↦ |f x|) X n ω := by
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  simp only [isEstimator_def, isWeight_def, smul_eq_mul, abs_mul, abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

private theorem integral_abs_isEstimator_le (hpq : p ≪ q) {f : α → ℝ} (hf : Integrable f p)
    (hn : n ≠ 0) (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) :
    (∫ ω, |isEstimator p q f X n ω| ∂P) ≤ ∫ x, |f x| ∂p := by
  apply (integral_mono (integrable_isEstimator_of_ac hpq hf hX).abs
    (integrable_isEstimator_of_ac hpq hf.abs hX) (fun ω ↦ abs_isEstimator_le ω)).trans_eq
  exact integral_isEstimator hf.abs ((withDensity_absolutelyContinuous _ _).trans hpq) hn hX

private theorem integral_abs_indicator_le_sqrt {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {S : Set α} (hf : MemLp f 2 μ) (hS : MeasurableSet S) :
    (∫ x, |S.indicator f x| ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(μ.real S) := by
  let g := S.indicator (fun _ ↦ (1 : ℝ))
  have hg : MemLp g 2 μ := (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  have hh : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (f := fun x ↦ |f x|) (g := g) hh
    (.of_forall fun x ↦ abs_nonneg (f x))
    (.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (by simpa using hf.norm) (by simpa using hg)
  have he (x) : |S.indicator f x| = |f x| * g x := by
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hg₂ (x) : g x ^ (2 : ℝ) = g x := by
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hgi : (∫ x, g x ∂μ) = μ.real S := by
    simp [g, integral_indicator hS]
  simp_rw [he]
  simp_rw [hg₂] at h
  simpa only [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow, hgi] using h

private theorem truncated_second_moment (hpq : p ≪ q) {f : α → ℝ} (hf : MemLp f 2 p)
    {a : ℝ} (ha : 0 ≤ a) :
    let w := fun x ↦ (p.rnDeriv q x).toReal
    let g := {x | w x ≤ a}.indicator f
    MemLp (fun x ↦ w x * g x) 2 q ∧
      (∫ x, w x * g x ^ 2 ∂p) ≤ a * ∫ x, f x ^ 2 ∂p := by
  intro w g
  have hw : Measurable w := (measurable_rnDeriv p q).ennreal_toReal
  have hS : MeasurableSet {x | w x ≤ a} := measurableSet_le hw measurable_const
  have hgm : AEStronglyMeasurable g p := hf.aestronglyMeasurable.indicator hS
  have hge (x) : 0 ≤ w x * g x ^ 2 := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have he (x) : w x * g x ^ 2 ≤ a * f x ^ 2 := by
    by_cases h : w x ≤ a
    · simpa [g, h] using mul_le_mul_of_nonneg_right h (sq_nonneg (f x))
    · simpa [g, h] using mul_nonneg ha (sq_nonneg (f x))
  have hi : Integrable (fun x ↦ w x * g x ^ 2) p :=
    (hf.integrable_sq.const_mul a).mono' (hw.aestronglyMeasurable.mul (hgm.pow 2)) <|
      .of_forall fun x ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (hge x)] using he x
  have hg : Integrable g p := (hf.integrable (by norm_num)).indicator hS
  have hwi := (integrable_toReal_rnDeriv_mul_iff hpq).2 hg
  refine ⟨(memLp_two_iff_integrable_sq hwi.aestronglyMeasurable).2 ?_, ?_⟩
  · apply ((integrable_toReal_rnDeriv_mul_iff hpq).2 hi).congr
    exact .of_forall fun x ↦ by change w x * (w x * g x ^ 2) = (w x * g x) ^ 2; ring
  · rw [← integral_const_mul]
    exact integral_mono hi (hf.integrable_sq.const_mul a) he

private theorem centered_estimator_error_le {g : α → ℝ} (hpq : p ≪ q) (hg : Integrable g p)
    (h₂ : MemLp (fun x ↦ (p.rnDeriv q x).toReal * g x) 2 q)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) (hn : n ≠ 0) :
    (∫ ω, |isEstimator p q g X n ω - ∫ x, g x ∂p| ∂P) ≤
      √(variance (isEstimator p q g X n) P) := by
  have : IsProbabilityMeasure P :=
    (hX 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.2 inferInstance
  let Y := isEstimator p q g X n
  have hm : (∫ ω, Y ω ∂P) = ∫ x, g x ∂p :=
    integral_isEstimator hg ((withDensity_absolutelyContinuous _ _).trans hpq) hn hX
  have hY : MemLp Y 2 P := by
    have he : Y = fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (fun x ↦ (p.rnDeriv q x).toReal * g x) (X i ω) := by
      funext ω
      simp [Y, isEstimator_def, isWeight_def]
    rw [he]
    exact (memLp_finsetSum _ (fun i hi ↦ (hX i hi).memLp_comp h₂)).const_mul _
  have h := integral_abs_indicator_le_sqrt (S := Set.univ)
    (hY.sub (memLp_const (∫ x, g x ∂p))) MeasurableSet.univ
  rw [variance_eq_integral hY.aemeasurable, hm]
  simpa only [Set.indicator_univ, Pi.sub_apply, measureReal_def, measure_univ,
    ENNReal.toReal_one, Real.sqrt_one, mul_one] using h

omit [IsProbabilityMeasure p] [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem isEstimator_add_apply (g r : α → ℝ) (ω : Ω) :
    isEstimator p q (g + r) X n ω = isEstimator p q g X n ω + isEstimator p q r X n ω := by
  simp [isEstimator_def, isWeight_def, smul_eq_mul, mul_add, Finset.sum_add_distrib]

private theorem integral_abs_error_split_le (hpq : p ≪ q) {g r : α → ℝ}
    (hg : Integrable g p) (hr : Integrable r p)
    (h₂ : MemLp (fun x ↦ (p.rnDeriv q x).toReal * g x) 2 q)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) (hn : n ≠ 0) :
    (∫ ω, |isEstimator p q (g + r) X n ω - ∫ x, (g + r) x ∂p| ∂P) ≤
      √(variance (isEstimator p q g X n) P) + 2 * ∫ x, |r x| ∂p := by
  have : IsProbabilityMeasure P :=
    (hX 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.2 inferInstance
  let G := isEstimator p q g X n
  let R := isEstimator p q r X n
  let m := ∫ x, g x ∂p
  let b := ∫ x, r x ∂p
  have hG : Integrable G P := integrable_isEstimator_of_ac hpq hg hX
  have hR : Integrable R P := integrable_isEstimator_of_ac hpq hr hX
  have hgp : Integrable (fun ω ↦ |G ω - m|) P := (hG.sub (integrable_const m)).abs
  have hp (ω) : |isEstimator p q (g + r) X n ω - ∫ x, (g + r) x ∂p| ≤
      |G ω - m| + |R ω| + |b| := by
    have e : isEstimator p q (g + r) X n ω - ∫ x, (g + r) x ∂p = (G ω - m + R ω) + (-b) := by
      simp only [isEstimator_add_apply, Pi.add_apply, integral_add hg hr, G, R, m, b]
      ring
    rw [e]
    exact (abs_add_le _ _).trans (by
      simpa only [abs_neg] using add_le_add_left (abs_add_le _ _) |b|)
  have hh := integral_mono ((integrable_isEstimator_of_ac hpq (hg.add hr) hX).sub
    (integrable_const (∫ x, (g + r) x ∂p))).abs ((hgp.add hR.abs).add (integrable_const |b|)) hp
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  have hsum : Integrable (fun ω ↦ |G ω - m| + |R ω|) P := hgp.add hR.abs
  rw [integral_add hsum (integrable_const |b|),
    integral_add hgp hR.abs, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hh
  have h₁ := centered_estimator_error_le hpq hg h₂ hX hn
  have h₂' := integral_abs_isEstimator_le hpq hr hn hX
  have h₃ : |b| ≤ ∫ x, |r x| ∂p := abs_integral_le_integral_abs
  exact hh.trans (by
    change (∫ ω, |G ω - m| ∂P) + (∫ ω, |R ω| ∂P) + |b| ≤ _
    calc
      _ ≤ √(variance G P) + (∫ x, |r x| ∂p) + ∫ x, |r x| ∂p :=
        add_le_add (add_le_add h₁ h₂') h₃
      _ = _ := by dsimp only [G]; ring)

/-- Truncating the target-to-proposal density at any positive cutoff bounds absolute error using
only the target second moment and the target mass above the cutoff. -/
theorem integral_abs_isEstimator_sub_le_of_cutoff (hpq : p ≪ q) {f : α → ℝ} (hf : MemLp f 2 p)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) (hn : n ≠ 0)
    (hind : Set.Pairwise (↑(Finset.range n) : Set ℕ) ((· ⟂ᵢ[P] ·) on X)) {a : ℝ} (ha : 0 ≤ a) :
    (∫ ω, |isEstimator p q f X n ω - ∫ x, f x ∂p| ∂P) ≤
      √(∫ x, f x ^ 2 ∂p) * (√(a / n) + 2 * √(p.real {x | a < (p.rnDeriv q x).toReal})) := by
  have : IsProbabilityMeasure P :=
    (hX 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.2 inferInstance
  let w := fun x ↦ (p.rnDeriv q x).toReal
  let S := {x | w x ≤ a}
  have hS : MeasurableSet S := measurableSet_le (measurable_rnDeriv p q).ennreal_toReal
    measurable_const
  let g := S.indicator f
  let r := Sᶜ.indicator f
  have hs : f = g + r := by
    ext x
    by_cases h : x ∈ S <;> simp [g, r, h]
  have hg : Integrable g p := (hf.integrable (by norm_num)).indicator hS
  have hr : Integrable r p := (hf.integrable (by norm_num)).indicator hS.compl
  obtain ⟨hg₂, hsecond⟩ := truncated_second_moment hpq hf ha
  have hv : variance (isEstimator p q g X n) P ≤ (∫ x, f x ^ 2 ∂p) * (a / n) := by
    rw [variance_isEstimator n hX hind hg.aestronglyMeasurable
      ((withDensity_absolutelyContinuous _ _).trans hpq) hg₂, ← mul_div_assoc, mul_comm _ a]
    exact div_le_div_of_nonneg_right ((sub_le_self _ (sq_nonneg _)).trans hsecond)
      (Nat.cast_nonneg n)
  have he := integral_abs_error_split_le hpq hg hr hg₂ hX hn
  rw [← hs] at he
  have hroot := Real.sqrt_le_sqrt hv
  rw [Real.sqrt_mul (integral_nonneg fun x ↦ sq_nonneg (f x))] at hroot
  have htail := integral_abs_indicator_le_sqrt hf hS.compl
  have ht : Sᶜ = {x | a < (p.rnDeriv q x).toReal} := by ext x; simp [S, w]
  rw [ht] at htail
  dsimp only [r] at he
  rw [ht] at he
  linarith

/-- Chatterjee–Diaconis mean absolute error bound above the exponential sample-size threshold.
Choosing the center as the target-to-proposal relative entropy recovers Theorem 1.1. Only
pairwise independence of the sampled coordinates is required. -/
theorem integral_abs_isEstimator_sub_le (hpq : p ≪ q) {f : α → ℝ} (hf : MemLp f 2 p)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P)
    (hind : Set.Pairwise (↑(Finset.range n) : Set ℕ) ((· ⟂ᵢ[P] ·) on X))
    {L t : ℝ} (hn : exp (L + t) ≤ n) :
    (∫ ω, |isEstimator p q f X n ω - ∫ x, f x ∂p| ∂P) ≤
      √(∫ x, f x ^ 2 ∂p) * (exp (-t / 4) + 2 * √(p.real {x | L + t / 2 <
        log (p.rnDeriv q x).toReal})) := by
  have hn' : 0 < (n : ℝ) := (exp_pos _).trans_le hn
  have hb := integral_abs_isEstimator_sub_le_of_cutoff hpq hf hX
    (Nat.ne_of_gt (Nat.cast_pos.mp hn')) hind (exp_pos (L + t / 2)).le
  have hs : p.real {x | exp (L + t / 2) < (p.rnDeriv q x).toReal} =
      p.real {x | L + t / 2 < log (p.rnDeriv q x).toReal} := by
    apply measureReal_congr
    filter_upwards [rnDeriv_pos hpq, hpq.ae_le (rnDeriv_ne_top p q)] with x hx hfin
    exact (Real.lt_log_iff_exp_lt (ENNReal.toReal_pos hx.ne' hfin)).symm
  rw [hs] at hb
  apply hb.trans
  gcongr
  calc
    _ ≤ √(exp (L + t / 2) / exp (L + t)) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hn)
    _ = _ := by rw [← exp_sub, ← exp_half]; congr 1; ring

end TauCeti.Probability
