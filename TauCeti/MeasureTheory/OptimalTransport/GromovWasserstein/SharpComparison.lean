/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Sturm

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.TwoPoint
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal factors in the distortion-to-transport comparison

For each finite positive exponent `r`, two-point laws with a light atom of mass `q` force any
universal comparison factor to be at least `2^(1/r)`. The upper bound from the comparison
module therefore has the best possible constant throughout `0 < r < 1`. Uniform equilateral
spaces of increasing size rule out every factor below two at every finite positive exponent.
Together these give the optimal factor `max(2, 2^(1/r))`. A uniform two-point space attains
the factor two at the infinity endpoint.
-/
public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

private abbrev law (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1

private theorem probability {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsProbabilityMeasure (law q) := by
  constructor
  simp only [law, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq') hq, sub_add_cancel, ENNReal.ofReal_one]

private theorem integral_atoms (q : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂law q = ENNReal.ofReal (1 - q) * f 0 + ENNReal.ofReal q * f 1 := by
  simp [law, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma gw_dist {q r : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : 0 < r) :
    gromovWassersteinEDist (ENNReal.ofReal r) (law q) (fun z : ℝ × ℝ ↦ dist z.1 z.2)
      (Measure.dirac (0 : ℝ)) (fun z : ℝ × ℝ ↦ dist z.1 z.2) =
        ENNReal.ofReal ((2 * (1 - q) * q) ^ r⁻¹) := by
  have := probability hq.le hq'.le
  have ha := mul_nonneg (sub_nonneg.mpr hq'.le) hq.le
  have hb := mul_nonneg hq.le (sub_nonneg.mpr hq'.le)
  rw [gromovWassersteinEDist_dirac_right,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr) (by finiteness)
      (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp_rw [integral_atoms]
  simp only [ENNReal.toReal_ofReal hr.le, dist_self, edist_dist, Real.dist_eq,
    abs_one, zero_sub, abs_neg, sub_zero, ENNReal.ofReal_zero,
    ENNReal.ofReal_one, eNorm_eq_self, ENNReal.zero_rpow_of_pos hr, ENNReal.one_rpow, mul_zero,
    mul_one, zero_add, add_zero, one_div]
  rw [show 2 * (1 - q) * q = (1 - q) * q + q * (1 - q) by ring,
    ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) (inv_nonneg.mpr hr.le),
    ENNReal.ofReal_add ha hb, ENNReal.ofReal_mul (sub_nonneg.mpr hq'.le),
    ENNReal.ofReal_mul hq.le]

private lemma sturm_dist {q r : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : 0 < r) :
    sturmEDist (ENNReal.ofReal r) (law q) (Measure.dirac (0 : ℝ)) ≤
      ENNReal.ofReal (q ^ r⁻¹) := by
  have := probability hq.le hq'.le
  apply (sturmEDist_le_wassersteinEDist _ _ _).trans
  rw [wassersteinEDist_dirac_right continuous_edist.measurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr) (by finiteness)
      (by fun_prop), integral_atoms]
  simp [ENNReal.toReal_ofReal hr.le, edist_dist, ENNReal.zero_rpow_of_pos hr,
    ENNReal.ofReal_rpow_of_nonneg hq.le (inv_nonneg.mpr hr.le)]

/-- A factor below `2^(1/r)` fails for a two-point law against a point mass. Combined with the
subunit-exponent upper bound, this gives the optimal universal factor whenever `0 < r < 1`. -/
theorem exists_probabilityMeasure_lt_gromovWassersteinEDist_of_lt_two_rpow {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hC' : C < (2 : ℝ) ^ r⁻¹) :
    ∃ m : Measure ℝ, IsProbabilityMeasure m ∧
      ENNReal.ofReal C * sturmEDist (ENNReal.ofReal r) m (Measure.dirac (0 : ℝ)) <
        gromovWassersteinEDist (ENNReal.ofReal r) m (fun z : ℝ × ℝ ↦ dist z.1 z.2)
          (Measure.dirac (0 : ℝ)) (fun z : ℝ × ℝ ↦ dist z.1 z.2) := by
  have hCr : C ^ r < 2 := by
    simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.ne'] using
      Real.rpow_lt_rpow hC hC' hr
  let q := (2 - C ^ r) / 4
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := by dsimp [q]; linarith [Real.rpow_nonneg hC r]
  have hdiff : 0 < 1 - q := sub_pos.mpr hq'
  have hgap : C ^ r < 2 * (1 - q) := by dsimp [q]; linarith
  refine ⟨law q, probability hq.le hq'.le, ?_⟩
  rw [gw_dist hq hq' hr]
  apply (mul_le_mul_right (sturm_dist hq hq' hr) _).trans_lt
  rw [← ENNReal.ofReal_mul hC, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hr).mp
  rw [Real.mul_rpow hC (Real.rpow_nonneg hq.le _), Real.rpow_inv_rpow hq.le hr.ne',
    Real.rpow_inv_rpow (by positivity) hr.ne']
  exact mul_lt_mul_of_pos_right hgap hq

@[instance_reducible] private def discreteFin (n : ℕ) : MetricSpace (Fin (n + 1)) where
  dist i j := if i = j then 0 else 1
  dist_self _ := by simp
  dist_comm i j := by simp [eq_comm]
  dist_triangle i j k := by
    by_cases h : i = j
    · subst j; simp
    by_cases h' : j = k
    · subst k; simp
    split <;> simp_all
  eq_of_dist_eq_zero := by intro i j h; by_contra hn; simp [hn] at h

private abbrev U (n : ℕ) := Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))

private lemma offdiag (n : ℕ) :
    ((U n).prod (U n)) {z | z.1 ≠ z.2} = 1 - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Measure.prod_apply (Set.toFinite _).measurableSet]
  have h (x : Fin (n + 1)) : (fun y ↦ (x, y)) ⁻¹' {z | z.1 ≠ z.2} = {x}ᶜ := by
    ext y
    simp [eq_comm]
  simp_rw [h, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    Measure.uniformOfFinset_apply_singleton]
  simp

private lemma finite_pair (n : ℕ) {r : ℝ} (hr : 0 < r) :
    letI := discreteFin n
    gromovWassersteinEDist (ENNReal.ofReal r) (U n)
        (fun z : Fin (n + 1) × Fin (n + 1) ↦ dist z.1 z.2)
        (Measure.dirac ()) (fun z : Unit × Unit ↦ dist z.1 z.2) =
      (1 - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ r⁻¹ ∧
    sturmEDist (ENNReal.ofReal r) (U n) (Measure.dirac ()) ≤ 2⁻¹ := by
  let _ := discreteFin n
  have hd (x y : Fin (n + 1)) : dist x y = if x = y then 0 else 1 := rfl
  constructor
  · rw [gromovWassersteinEDist_dirac_right]
    have h : (fun z : Fin (n + 1) × Fin (n + 1) ↦ edist (dist z.1 z.2) (dist () ())) =
        {z : Fin (n + 1) × Fin (n + 1) | z.1 ≠ z.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext z
      by_cases he : z.1 = z.2 <;> simp [hd, he, Set.indicator, edist_dist]
    rw [h, eLpNorm_indicator_const (Set.toFinite _).measurableSet.nullMeasurableSet
      (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top, offdiag]
    simp [ENNReal.toReal_ofReal hr.le]
  · have hf : IsMetricCoupling (fun (_ : Fin (n + 1)) (_ : Unit) ↦ (2 : ℝ≥0∞)⁻¹) := by
      constructor
      · intro x y z; exact le_add_self
      · intro x y z; exact le_self_add
      · intro x y z
        rw [ENNReal.inv_two_add_inv_two, edist_dist, hd]
        split <;> simp
      · intro x y z
        simp
    apply (sturmEDist_le hf (isCoupling_prod (U n) (Measure.dirac ())) _).trans
    have h := eLpNorm_le_of_ae_eNorm_bound (p := ENNReal.ofReal r)
      (μ := (U n).prod (Measure.dirac ())) aestronglyMeasurable_const
      (C := (2 : ℝ≥0∞)⁻¹) (f := fun _ ↦ (2 : ℝ≥0∞)⁻¹) (.of_forall fun _ ↦ by simp)
    simpa using h

/-- At every finite positive exponent, each factor below two fails on a finite equilateral
probability space compared with a singleton. -/
theorem exists_fin_sturmEDist_lt_gromovWassersteinEDist {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hC' : C < 2) :
    ∃ (n : ℕ) (m : MetricSpace (Fin (n + 1))), letI := m
      ENNReal.ofReal C * sturmEDist (ENNReal.ofReal r)
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) (Measure.dirac ()) <
        gromovWassersteinEDist (ENNReal.ofReal r)
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1))))
          (fun z : Fin (n + 1) × Fin (n + 1) ↦ dist z.1 z.2)
          (Measure.dirac ()) (fun z : Unit × Unit ↦ dist z.1 z.2) := by
  have hb : (C / 2) ^ r < 1 := Real.rpow_lt_one (by positivity) (by linarith) hr
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (C / 2) ^ r))
  let _ := discreteFin n
  refine ⟨n, discreteFin n, ?_⟩
  obtain ⟨hg, hs⟩ := finite_pair n hr
  rw [hg]
  apply (mul_le_mul_right hs _).trans_lt
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hi : 1 / ((n : ℝ) + 1) < 1 - (C / 2)^r := by
    rw [div_lt_iff₀ hN]
    have := (div_lt_iff₀ (sub_pos.mpr hb)).1 hn
    nlinarith
  have hn0 : 0 ≤ 1 - ((n : ℝ) + 1)⁻¹ := by
    rw [← one_div]
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ C / 2) r]
  have hl : C / 2 < (1 - ((n : ℝ) + 1)⁻¹) ^ r⁻¹ := by
    apply (Real.rpow_lt_rpow_iff (by positivity) (Real.rpow_nonneg hn0 _) hr).mp
    rw [Real.rpow_inv_rpow hn0 hr.ne']
    linarith [show ((n : ℝ) + 1)⁻¹ = 1/((n : ℝ)+1) by rw [one_div]]
  have hle : (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ 1 := by
    apply ENNReal.inv_le_one.2
    exact_mod_cast Nat.succ_pos n
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).1
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
  simpa [ENNReal.toReal_ofReal hC, ENNReal.toReal_add (by finiteness) ENNReal.one_ne_top,
    div_eq_mul_inv] using hl

/-- All nonnegative distortion-to-transport comparison factors at a fixed exponent. -/
def distortionComparisonConstants (p : ℝ≥0∞) : Set ℝ :=
  {C | 0 ≤ C ∧ ∀ (A B : Type) [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [OpensMeasurableSpace (A × A)]
    [OpensMeasurableSpace (B × B)] [OpensMeasurableSpace (A × B)]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν],
    gromovWassersteinEDist p μ (fun z : A × A ↦ dist z.1 z.2)
        ν (fun z : B × B ↦ dist z.1 z.2) ≤ ENNReal.ofReal C * sturmEDist p μ ν}


/-- Among nonnegative constants working on all metric probability spaces with measurable opens on
the products, the least unhalved distortion-to-transport factor is `max 2 (2^(1/r))`. -/
theorem isLeast_distortionComparisonConstants_ofReal {r : ℝ} (hr : 0 < r) :
    IsLeast (distortionComparisonConstants (ENNReal.ofReal r)) (max 2 ((2 : ℝ) ^ r⁻¹)) := by
  constructor
  · refine ⟨le_max_of_le_left (by norm_num), ?_⟩
    intro A B ma mb sa sb oa ob oab μ hμ ν hν
    by_cases h : r < 1
    · have hp : ENNReal.ofReal r ∈ Ioo 0 1 := by
        refine ⟨ENNReal.ofReal_pos.mpr hr, ?_⟩
        simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr h
      apply (gromovWassersteinEDist_dist_le_two_rpow_mul_sturmEDist μ ν hp).trans
      apply mul_le_mul_left
      rw [ENNReal.toReal_ofReal hr.le, one_div, ENNReal.ofReal_max]
      apply le_max_of_le_right
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    · have hp : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal (le_of_not_gt h)
      apply (gromovWassersteinEDist_dist_le_two_mul_sturmEDist μ ν hp).trans
      apply mul_le_mul_left
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (le_max_left 2 ((2 : ℝ)^r⁻¹))
  · rintro C ⟨hC, hbound⟩
    apply max_le
    · by_contra! h
      obtain ⟨n, m, bad⟩ := exists_fin_sturmEDist_lt_gromovWassersteinEDist hr hC h
      let _ := m
      exact (not_lt_of_ge (hbound (Fin (n+1)) Unit _ _)) bad
    · by_contra! h
      obtain ⟨m, hm, bad⟩ := exists_probabilityMeasure_lt_gromovWassersteinEDist_of_lt_two_rpow
        hr hC h
      exact (not_lt_of_ge (hbound ℝ ℝ m (Measure.dirac 0))) bad


section
local instance finTwoInducedMetric : MetricSpace (Fin 2) :=
  MetricSpace.induced Fin.val Fin.val_injective inferInstance
local notation "U₂" => Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))

private theorem uniform_dist_to_point_top :
    gromovWassersteinEDist ∞ U₂ (fun q : Fin 2 × Fin 2 ↦ dist q.1 q.2)
      (Measure.dirac ()) (fun q : Unit × Unit ↦ dist q.1 q.2) = 1 := by
  rw [gromovWassersteinEDist_dirac_right]
  have h (q : Fin 2 × Fin 2) : dist q.1 q.2 = twoPointKernel 1 q := by
    obtain ⟨i, j⟩ := q
    change dist (i.val : ℕ) j.val = _
    fin_cases i <;> fin_cases j <;> norm_num [Nat.dist_eq]
  have hz (q : Fin 2 × Fin 2) : twoPointKernel 0 q = 0 := by
    obtain ⟨i, j⟩ := q
    simp
  simpa [h, hz] using eLpNorm_twoPointKernel_edist 1 0 ENNReal.top_ne_zero

/-- Two is the least universal distortion comparison factor at exponent infinity. -/
theorem isLeast_distortionComparisonConstants_top :
    IsLeast (distortionComparisonConstants ∞) 2 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro A B ma mb sa sb oa ob oab μ hμ ν hν
    simpa using gromovWassersteinEDist_dist_le_two_mul_sturmEDist μ ν le_top
  · rintro C ⟨hC, hbound⟩
    have h := hbound (Fin 2) Unit U₂ (Measure.dirac ())
    have hstar := gromovWassersteinEDist_dist_top_eq_two_mul_sturmEDist U₂ (Measure.dirac ())
    rw [uniform_dist_to_point_top] at hstar
    rw [gromovWassersteinEDist_dist_top_eq_two_mul_sturmEDist] at h
    have h0 : sturmEDist ∞ U₂ (Measure.dirac ()) ≠ 0 := by intro hz; simp [hz] at hstar
    have ht : sturmEDist ∞ U₂ (Measure.dirac ()) ≠ ∞ := by intro hz; simp [hz] at hstar
    have hle := (ENNReal.mul_le_mul_iff_left h0 ht).mp h
    simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
end

/-- The least factor for every nonzero exponent, with the infinite exponent included. -/
theorem isLeast_distortionComparisonConstants {p : ℝ≥0∞} (hp : p ≠ 0) :
    IsLeast (distortionComparisonConstants p) (max 2 ((2 : ℝ) ^ p.toReal⁻¹)) := by
  by_cases ht : p = ∞
  · simpa [ht] using isLeast_distortionComparisonConstants_top
  · simpa only [ENNReal.ofReal_toReal ht] using
      isLeast_distortionComparisonConstants_ofReal (ENNReal.toReal_pos hp ht)

end TauCeti
end
