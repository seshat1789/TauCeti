/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling
public import TauCeti.Probability.ImportanceSampling.SelfNormalized
public import Mathlib.Probability.CentralLimitTheorem

/-!
# Central limit theorem for self-normalized importance sampling

The weighted centered observations obey the classical central limit theorem. The sample average
of the weights converges to one, so multiplication by its inverse preserves the Gaussian limit.
Although the denominator may vanish at any fixed sample size, it is nonzero eventually almost
surely. The resulting difference of scaled variables converges to zero in probability.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, equation (9.8).
-/

public section

open TauCeti.Probability MeasureTheory Measure Filter Real
open scoped ENNReal Topology Function

namespace ProbabilityTheory

variable {α Ω Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {p q : Measure α} {P : Measure Ω} {P' : Measure Ω'} {X : ℕ → Ω → α} {Y : Ω' → ℝ}

/-- The variance of the centered weighted influence function is the self-normalized asymptotic
variance under absolute continuity of a probability target with respect to the proposal. -/
private theorem influence_variance [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hpq : p ≪ q)
    {f : α → ℝ} (hf : Integrable f p) :
    let g := fun x ↦ (p.rnDeriv q x).toReal * (f x - ∫ y, f y ∂p)
    (∫ x, g x ∂q) = 0 ∧ evariance g q = snisAsymptoticVariance p q f := by
  intro g
  have hm : (∫ x, g x ∂q) = 0 := by
    rw [show (∫ x, g x ∂q) = ∫ x, f x - ∫ y, f y ∂p ∂p from integral_toReal_rnDeriv_mul hpq,
      integral_sub hf (integrable_const _)]
    simp
  refine ⟨hm, ?_⟩
  rw [evariance, hm, snisAsymptoticVariance]
  apply lintegral_congr_ae
  filter_upwards [rnDeriv_ne_top p q] with x hx
  simp [g, mul_pow, Real.eNorm_toReal hx]

private theorem ratio_eq_of_den_ne_zero (n : ℕ) {μ A B : ℝ} (hn : 0 < n) (hB : B ≠ 0) :
    √n * (A / B - μ) = (√n)⁻¹ * (A - μ * B) * (B / n)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt hn'.le
  field_simp [Real.sqrt_ne_zero'.2 hn', hB]
  nlinarith [congrArg (fun x : ℝ ↦ x * (A - μ * B)) hs]

/-- If the sample denominator divided by the sample size tends almost surely to one, normalization
preserves the limiting law of the centered numerator. This includes zero denominators at finite
sample sizes. -/
private theorem tendstoInDistribution_sqrt_mul_ratio_sub
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {A B : ℕ → Ω → ℝ} {μ : ℝ} (hA : ∀ n, AEMeasurable (A n) P)
    (hB : ∀ n, AEMeasurable (B n) P)
    (hden : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B n ω / n) atTop (𝓝 1))
    (hnum : TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * (A n ω - μ * B n ω))
      atTop Y (fun _ ↦ P) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (A n ω / B n ω - μ)) atTop Y (fun _ ↦ P) P' := by
  let D := fun (n : ℕ) ω ↦ (B n ω / n)⁻¹
  have hmD (n) : AEMeasurable (D n) P := ((hB n).div_const _).inv
  have hD : TendstoInMeasure P D atTop (fun _ ↦ 1) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmD n).aestronglyMeasurable)
    filter_upwards [hden] with ω hω
    simpa [D] using hω.inv₀ one_ne_zero
  have hprod := hnum.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) hD hmD
  simp only [mul_one] at hprod
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ √n * (A n ω / B n ω - μ)) P :=
    (((hA n).div (hB n)).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hprod ?_ hm
  apply tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((hm n).sub (hprod.forall_aemeasurable n)).aestronglyMeasurable)
  filter_upwards [hden] with ω hω
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0, hω.eventually_ne one_ne_zero] with n hn hne
  have hb : B n ω ≠ 0 := fun h ↦ hne (by simp [h])
  exact (sub_eq_zero.mpr (ratio_eq_of_den_ne_zero n (μ := μ) (A := A n ω) hn hb)).symm

/-- For i.i.d. samples, the centered weighted influence sum has the self-normalized Gaussian limit.
Only the centered influence function needs a second moment. -/
private theorem influence_clt [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {f : α → ℝ} (hpq : p ≪ q)
    (hX : ∀ i, HasLaw (X i) q P) (hind : iIndepFun X P)
    (hg : MemLp (fun x ↦ (p.rnDeriv q x).toReal * (f x - ∫ y, f y ∂p)) 2 q)
    (hY : HasLaw Y (gaussianReal 0 (snisAsymptoticVariance p q f).toNNReal) P') :
    let g := fun x ↦ (p.rnDeriv q x).toReal * (f x - ∫ y, f y ∂p)
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω))
      atTop Y (fun _ ↦ P) P' := by
  intro g
  have hc := (integrable_toReal_rnDeriv_mul_iff hpq).1 (hg.integrable (by norm_num))
  have hf : Integrable f p := by
    convert hc.add (integrable_const (∫ y, f y ∂p)) using 1
    ext x
    exact (sub_add_cancel _ _).symm
  obtain ⟨hm, hv⟩ := influence_variance hpq hf
  have hgm (i : ℕ) : AEMeasurable g (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hg.aemeasurable
  have hy : HasLaw Y (gaussianReal 0 (variance (g ∘ X 0) P).toNNReal) P' := by
    rwa [← variance_map (hgm 0) (hX 0).aemeasurable, (hX 0).map_eq, variance, hv,
      ENNReal.toNNReal_toReal_eq]
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ↦ g ∘ X i) hy
    ((hX 0).memLp_comp hg)
    (hind.comp₀ (fun _ ↦ g) (fun i ↦ (hX i).aemeasurable) hgm)
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hgm i))
  have hm' : (∫ ω, g (X 0 ω) ∂P) = 0 := ((hX 0).integral_comp hg.aestronglyMeasurable).trans hm
  simpa only [Function.comp_apply, hm', mul_zero, sub_zero] using h

/-- For independent samples from a common proposal, the centered self-normalized estimate scaled
by the square root of the sample size converges in law to a centered Gaussian. Its variance is
the second moment of the weighted centered observable under the proposal. -/
theorem tendstoInDistribution_snisEstimator [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [IsProbabilityMeasure p] {f : α → ℝ} (hpq : p ≪ q)
    (hX : ∀ i, HasLaw (X i) q P) (hind : iIndepFun X P)
    (hg : MemLp (fun x ↦ (p.rnDeriv q x).toReal * (f x - ∫ y, f y ∂p)) 2 q)
    (hY : HasLaw Y (gaussianReal 0 (snisAsymptoticVariance p q f).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (snisEstimator p q f X n ω - ∫ y, f y ∂p))
      atTop Y (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  let μ := ∫ y, f y ∂p
  let w := fun x ↦ (p.rnDeriv q x).toReal
  let g := fun x ↦ w x * (f x - μ)
  let A := fun (n : ℕ) ω ↦ ∑ i ∈ Finset.range n, w (X i ω) * f (X i ω)
  let B := fun (n : ℕ) ω ↦ ∑ i ∈ Finset.range n, w (X i ω)
  have he (n : ℕ) (ω : Ω) : A n ω - μ * B n ω = ∑ i ∈ Finset.range n, g (X i ω) := by
    simp only [A, B, g, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hwm (i : ℕ) : AEMeasurable (fun ω ↦ w (X i ω)) P :=
    ((measurable_rnDeriv p q).ennreal_toReal.comp_aemeasurable (hX i).aemeasurable)
  have hgm (i : ℕ) : AEMeasurable (fun ω ↦ g (X i ω)) P := ((hX i).memLp_comp hg).aemeasurable
  have hB (n : ℕ) : AEMeasurable (B n) P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hwm i
  have hA (n : ℕ) : AEMeasurable (A n) P := by
    have e : A n = fun ω ↦ (∑ i ∈ Finset.range n, g (X i ω)) + μ * B n ω :=
      funext fun ω ↦ (sub_eq_iff_eq_add.mp (he n ω))
    rw [e]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hgm i).add ((hB n).const_mul _)
  have hden := TauCeti.Probability.strong_law_ae_real_comp_of_hasLaw hX
    (fun _ _ hij ↦ hind.indepFun hij) (integrable_toReal_rnDeriv (μ := p) (ν := q))
  rw [integral_toReal_rnDeriv hpq, measureReal_def, measure_univ, ENNReal.toReal_one] at hden
  have hnum := influence_clt hpq hX hind hg hY
  have hratio := tendstoInDistribution_sqrt_mul_ratio_sub (μ := μ) hA hB hden
    (by simpa only [he] using hnum)
  simpa only [snisEstimator_def] using hratio

end ProbabilityTheory
