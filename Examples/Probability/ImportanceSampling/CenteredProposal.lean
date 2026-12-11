/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Ratio
public import TauCeti.Probability.ImportanceSampling
public import TauCeti.Probability.ImportanceSampling.OptimalProposal
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart

/-!
# Self-normalized importance sampling when the target has mass at its mean

For a target probability law and an integrable nonconstant observable, consider the proposal
proportional to the absolute centered observable. The normalized estimator converges to the
target mean. Its limiting Gaussian variance is the squared mean absolute deviation divided by
the squared target mass away from the mean. This gives the Gaussian law even when the target
assigns positive mass to the zero set of the proposal density.

The underlying accessible-mass result applies to other proposals whenever the centered influence
has a second moment and the accessible mass is positive.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Real
open scoped ENNReal Topology Function

namespace ProbabilityTheory

variable {α Ω Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {p q : Measure α} {P : Measure Ω} {P' : Measure Ω'} {X : ℕ → Ω → α} {Y : Ω' → ℝ}

/-- The proposal mean of the real importance weight is the accessible target mass. -/
theorem integral_toReal_rnDeriv_eq_real_withDensity_univ [IsFiniteMeasure p]
    [IsProbabilityMeasure q] :
    ∫ x, (p.rnDeriv q x).toReal ∂q = (q.withDensity (p.rnDeriv q)).real Set.univ := by
  let r := q.withDensity (p.rnDeriv q)
  have : IsFiniteMeasure r := isFiniteMeasure_of_le p (withDensity_rnDeriv_le p q)
  have h := integral_withDensity_eq_integral_toReal_smul (μ := q)
    (measurable_rnDeriv p q) (rnDeriv_lt_top p q) (g := fun _ ↦ (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one] using h.symm

/-- The ratio has a Gaussian fluctuation around its accessible target mean, scaled by the
reciprocal of the accessible mass. Only the centered weighted influence needs a second moment. -/
theorem tendstoInDistribution_snisEstimator_accessible [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [IsFiniteMeasure p] [IsProbabilityMeasure q]
    {f : α → ℝ} {μ : ℝ} (hf : Integrable f (q.withDensity (p.rnDeriv q)))
    (hμ : μ = (∫ x, f x ∂q.withDensity (p.rnDeriv q)) /
      (q.withDensity (p.rnDeriv q)).real Set.univ)
    (hm : (q.withDensity (p.rnDeriv q)).real Set.univ ≠ 0)
    (hg : MemLp (fun x ↦ (p.rnDeriv q x).toReal * (f x - μ)) 2 q)
    (hX : ∀ i, HasLaw (X i) q P) (hind : iIndepFun X P)
    (hY : HasLaw Y
      (gaussianReal 0 (variance (fun x ↦ (p.rnDeriv q x).toReal * (f x - μ)) q).toNNReal)
      P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * (snisEstimator p q f X n ω - μ))
      atTop (fun ω ↦ Y ω / (q.withDensity (p.rnDeriv q)).real Set.univ) (fun _ ↦ P) P' := by
  let w := fun x ↦ (p.rnDeriv q x).toReal
  let r := q.withDensity (p.rnDeriv q)
  have hw : Integrable w q := integrable_toReal_rnDeriv
  have hw0 : (∫ x, w x ∂q) = r.real Set.univ := integral_toReal_rnDeriv_eq_real_withDensity_univ
  have he : (fun x ↦ w x * f x - μ * w x) = (fun x ↦ w x * (f x - μ)) := by
    funext x
    ring
  have hwi : Integrable (fun x ↦ w x * f x) q := by
    simpa only [smul_eq_mul] using (integrable_withDensity_iff_integrable_smul'
      (measurable_rnDeriv p q) (rnDeriv_lt_top p q)).1 hf
  have hmean : ∫ x, w x * f x ∂q = ∫ x, f x ∂r := by
    simpa only [smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul (measurable_rnDeriv p q)
        (rnDeriv_lt_top p q) (g := f)).symm
  have hc : (∫ x, w x * f x - μ * w x ∂q) = 0 := by
    rw [integral_sub hwi (hw.const_mul _), integral_const_mul, hmean, hw0, sub_eq_zero]
    exact ((eq_div_iff hm).mp hμ).symm
  have h := TauCeti.tendstoInDistribution_ratio_of_hasLaw (μ := μ) (a := fun x ↦ w x * f x)
    hw (hw0.trans_ne hm) (he ▸ hg) hc hX hind (he ▸ hY)
  simpa only [snisEstimator_def, hw0] using h

end ProbabilityTheory

namespace TauCeti

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {p q : Measure α} {P : Measure Ω} {X : ℕ → Ω → α}

/-- Positive overlap holds whenever a probability proposal is dominated by the target. -/
theorem real_withDensity_rnDeriv_univ_ne_zero [IsFiniteMeasure p] [IsProbabilityMeasure q]
    (hqp : q ≪ p) : (q.withDensity (p.rnDeriv q)).real Set.univ ≠ 0 := by
  let r := q.withDensity (p.rnDeriv q)
  have : IsFiniteMeasure r := isFiniteMeasure_of_le p (withDensity_rnDeriv_le p q)
  have hr : r ≠ 0 := by
    intro hz
    have hsing := (withDensity_rnDeriv_eq_zero p q).mp hz
    exact (NeZero.ne q) (eq_zero_of_absolutelyContinuous_of_mutuallySingular hqp hsing.symm)
  let : NeZero r := ⟨hr⟩
  exact measureReal_univ_ne_zero

/-- The proposal proportional to the absolute centered observable consistently estimates the
original target mean, even if the observable equals its mean on a target atom. -/
theorem ae_tendsto_snisEstimator_optimalProposal_centered [IsProbabilityMeasure p]
    {f : α → ℝ} (hf : Integrable f p)
    (h0 : (∫⁻ x, ‖f x - ∫ y, f y ∂p‖ₑ ∂p) ≠ 0)
    (hX : ∀ i, HasLaw (X i) (optimalProposal p (fun x ↦ f x - ∫ y, f y ∂p)) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ snisEstimator p (optimalProposal p (fun x ↦ f x - ∫ y, f y ∂p))
      f X n ω) atTop (𝓝 (∫ x, f x ∂p)) := by
  let g := fun x ↦ f x - ∫ y, f y ∂p
  let q := optimalProposal p g
  have hg : Integrable g p := hf.sub (integrable_const _)
  have hfin : (∫⁻ x, ‖g x‖ₑ ∂p) ≠ ∞ := hg.hasFiniteIntegral.ne
  have : IsProbabilityMeasure q := isProbabilityMeasure_optimalProposal h0 hfin
  have hqp : q ≪ p := by
    change optimalProposal p g ≪ p
    rw [optimalProposal_def]
    exact weighted_absolutelyContinuous
  have hm := real_withDensity_rnDeriv_univ_ne_zero hqp
  have hsing : (∫ x, g x ∂p.singularPart q) = 0 :=
    integral_singularPart_eq_zero (withDensity_absolutelyContinuous_optimalProposal hfin)
  have hmean := (integral_div_withDensity_rnDeriv_eq_iff hf hm).2 hsing
  simpa only [hmean] using ae_tendsto_snisEstimator_withDensity_rnDeriv
    (hf.mono_measure (withDensity_rnDeriv_le p q)) hX hind

end TauCeti

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {p : Measure α} [IsProbabilityMeasure p] {g : α → ℝ}

/-- The proposal proportional to the magnitude of an observable retains exactly the target mass
outside the observable's zero set. -/
theorem real_withDensity_rnDeriv_optimalProposal (hg : Integrable g p)
    (h0 : (∫⁻ x, ‖g x‖ₑ ∂p) ≠ 0) :
    let q := optimalProposal p g
    (q.withDensity (p.rnDeriv q)).real Set.univ = 1 - p.real {x | g x = 0} := by
  intro q
  have ht := hg.hasFiniteIntegral.ne
  have : IsProbabilityMeasure q := isProbabilityMeasure_optimalProposal h0 ht
  let r := q.withDensity (p.rnDeriv q)
  have : IsFiniteMeasure r := isFiniteMeasure_of_le p (withDensity_rnDeriv_le p q)
  have he : r + p.singularPart q = p := rnDeriv_add_singularPart p q
  have hm : r.real Set.univ + (p.singularPart q).real Set.univ = 1 := by
    rw [← measureReal_add_apply, he, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hs : p.singularPart q = p.restrict {x | g x = 0} := by
    have h := singularPart_weighted_right hg.aemeasurable.nnNorm
      (by simpa only [← eNorm_eq_nnNorm] using h0) (by simpa only [← eNorm_eq_nnNorm] using ht)
    simpa only [q, optimalProposal_def, nnNorm_eq_zero] using h
  rw [hs, measureReal_restrict_apply_univ] at hm
  exact eq_sub_of_add_eq hm

/-- For a centered observable, its optimal-proposal weighted influence has squared norm-integral
as its variance, and is square integrable even when the importance weight itself is not. -/
theorem memLp_variance_mul_isWeight_optimalProposal (hg : Integrable g p)
    (hm : ∫ x, g x ∂p = 0) (h0 : (∫⁻ x, ‖g x‖ₑ ∂p) ≠ 0) :
    let q := optimalProposal p g
    MemLp (fun x ↦ g x * isWeight p q x) 2 q ∧
      variance (fun x ↦ g x * isWeight p q x) q = (∫⁻ x, ‖g x‖ₑ ∂p).toReal ^ 2 := by
  intro q
  have ht := hg.hasFiniteIntegral.ne
  have : IsProbabilityMeasure q := isProbabilityMeasure_optimalProposal h0 ht
  have hqp : q ≪ p := by
    change optimalProposal p g ≪ p
    rw [optimalProposal_def]
    exact weighted_absolutelyContinuous
  have hmean : ∫ x, g x * isWeight p q x ∂q = 0 :=
    (integral_mul_isWeight_of_withDensity_absolutelyContinuous hg
      (withDensity_absolutelyContinuous_optimalProposal ht)).trans hm
  have hev : evariance (fun x ↦ g x * isWeight p q x) q = (∫⁻ x, ‖g x‖ₑ ∂p) ^ 2 := by
    rw [evariance, hmean]
    simpa only [sub_zero] using lintegral_mul_isWeight_optimalProposal_sq hg.aemeasurable ht
  have hgm := ((hg.aemeasurable.mono_ac hqp).mul (measurable_isWeight p q).aemeasurable)
  refine ⟨(evariance_lt_top_iff_memLp hgm.aestronglyMeasurable).mp ?_, ?_⟩
  · change evariance (fun x ↦ g x * isWeight p q x) q < ∞
    rw [hev]
    exact ENNReal.pow_lt_top ht.lt_top
  · rw [variance, hev, ENNReal.toReal_pow]

end TauCeti

namespace TauCeti

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {p : Measure α}
  [IsProbabilityMeasure p] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}

/-- For the proposal proportional to the absolute centered observable, the Gaussian variance
is the square of its mean absolute deviation divided by the square of the target mass away
from its mean. A target atom at the mean changes the Gaussian fluctuation, even though the
estimate still converges to the full target mean. -/
theorem tendstoInDistribution_snisEstimator_optimalProposal_centered {f : α → ℝ}
    (hf : Integrable f p) (h0 : (∫⁻ x, ‖f x - ∫ y, f y ∂p‖ₑ ∂p) ≠ 0)
    (hX : ∀ i, HasLaw (X i) (optimalProposal p (fun x ↦ f x - ∫ y, f y ∂p)) P)
    (hind : iIndepFun X P) :
    let μ := ∫ x, f x ∂p
    let g := fun x ↦ f x - μ
    let c := (∫⁻ x, ‖g x‖ₑ ∂p).toReal
    let m := 1 - p.real {x | f x = μ}
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * (snisEstimator p (optimalProposal p g) f X n ω - μ))
      atTop id (fun _ ↦ P)
        (gaussianReal 0 ((c ^ 2).toNNReal / NNReal.mk (m ^ 2) (sq_nonneg _))) := by
  intro μ g c m
  let q := optimalProposal p g
  let r := q.withDensity (p.rnDeriv q)
  have hg : Integrable g p := hf.sub (integrable_const _)
  have : IsProbabilityMeasure q := isProbabilityMeasure_optimalProposal h0 hg.hasFiniteIntegral.ne
  have hqp : q ≪ p := by
    change optimalProposal p g ≪ p
    rw [optimalProposal_def]
    exact weighted_absolutelyContinuous
  have hm := real_withDensity_rnDeriv_univ_ne_zero hqp
  have hm' : r.real Set.univ = m := by
    simpa only [m, g, sub_eq_zero] using real_withDensity_rnDeriv_optimalProposal hg h0
  have hsing : (∫ x, g x ∂p.singularPart q) = 0 :=
    integral_singularPart_eq_zero
      (withDensity_absolutelyContinuous_optimalProposal hg.hasFiniteIntegral.ne)
  have hmean := (integral_div_withDensity_rnDeriv_eq_iff hf hm).2 hsing
  have hc : ∫ x, g x ∂p = 0 := by
    simp [g, μ, integral_sub hf (integrable_const _)]
  obtain ⟨hlp, hv⟩ := memLp_variance_mul_isWeight_optimalProposal hg hc h0
  have he : (fun x ↦ (p.rnDeriv q x).toReal * (f x - μ)) = fun x ↦ g x * isWeight p q x :=
    by
      funext x
      rw [isWeight_def, mul_comm]
  have hY : HasLaw id (gaussianReal 0 (c ^ 2).toNNReal) (gaussianReal 0 (c ^ 2).toNNReal) :=
    HasLaw.id
  have hvar : variance (fun x ↦ (p.rnDeriv q x).toReal * (f x - μ)) q = c ^ 2 := he ▸ hv
  have h := tendstoInDistribution_snisEstimator_accessible (μ := μ)
    (hf.mono_measure (withDensity_rnDeriv_le p q)) hmean.symm hm (he ▸ hlp) hX hind
    (hvar ▸ hY)
  have hmap := (gaussianReal_div_const hY m).map_eq
  simp only [zero_div, id_eq] at hmap
  refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  change (q.withDensity (p.rnDeriv q)).real Set.univ = m at hm'
  simpa only [Measure.map_id, id_eq, hvar, hm', hmap] using h.tendsto

end TauCeti
