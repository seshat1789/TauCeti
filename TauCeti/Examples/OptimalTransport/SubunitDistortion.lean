/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Sturm
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The factor-two distortion comparison fails below exponent one

Against a point mass at zero, a law with masses seven eighths at zero and one eighth at one
has unhalved Gromov–Wasserstein distance 49/1024 at exponent one half. Its Sturm distance
is at most 1/64, by placing the point at the heavier atom.
-/

public section
namespace TauCeti.Examples.SubunitDistortion

noncomputable section
open MeasureTheory TauCeti
open scoped ENNReal

private abbrev μ : Measure ℝ :=
  (7 / 8 : ℝ≥0∞) • Measure.dirac 0 + (1 / 8 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure μ := by
  constructor
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private lemma integral_atoms (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = (7 / 8 : ℝ≥0∞) * f 0 + (1 / 8 : ℝ≥0∞) * f 1 := by
  simp [μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private abbrev p : ℝ≥0∞ := 2⁻¹

private lemma half_norm {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → ℝ≥0∞}
    (hf : AEStronglyMeasurable f m) :
    eLpNorm f p m = (∫⁻ x, (f x) ^ (1 / 2 : ℝ) ∂m) ^ (2 : ℕ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [p]) (by simp [p]) hf]
  norm_num [p, ENNReal.rpow_two, eNorm_eq_self]

private lemma gw_half :
    gromovWassersteinEDist p μ (fun z : ℝ × ℝ ↦ dist z.1 z.2)
      (Measure.dirac (0 : ℝ)) (fun z : ℝ × ℝ ↦ dist z.1 z.2) = 49 / 1024 := by
  rw [gromovWassersteinEDist_dirac_right, half_norm (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  simp_rw [integral_atoms]
  norm_num [Real.dist_eq, edist_dist]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
  rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private lemma sturm_half :
    sturmEDist p μ (Measure.dirac (0 : ℝ)) ≤ 1 / 64 := by
  apply (sturmEDist_le_wassersteinEDist _ _ _).trans
  rw [wassersteinEDist_dirac_right continuous_edist.measurable, half_norm (by fun_prop),
    integral_atoms]
  norm_num [Real.dist_eq, edist_dist]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1
  norm_num [ENNReal.toReal_pow]

private lemma strict_gap : 2 * sturmEDist p μ (Measure.dirac (0 : ℝ)) <
    gromovWassersteinEDist p μ (fun z : ℝ × ℝ ↦ dist z.1 z.2)
      (Measure.dirac (0 : ℝ)) (fun z : ℝ × ℝ ↦ dist z.1 z.2) := by
  rw [gw_half]
  apply (mul_le_mul_right sturm_half _).trans_lt
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).1
  norm_num


/-- A two-point probability law and a point mass violate the factor-two inequality at exponent ½. -/
theorem exists_probabilityMeasure_two_mul_sturmEDist_lt_gromovWassersteinEDist :
    ∃ m : Measure ℝ, IsProbabilityMeasure m ∧
      2 * sturmEDist (2⁻¹ : ℝ≥0∞) m (Measure.dirac (0 : ℝ)) <
        gromovWassersteinEDist (2⁻¹ : ℝ≥0∞) m (fun z : ℝ × ℝ ↦ dist z.1 z.2)
          (Measure.dirac (0 : ℝ)) (fun z : ℝ × ℝ ↦ dist z.1 z.2) :=
  ⟨μ, inferInstance, strict_gap⟩

end

end TauCeti.Examples.SubunitDistortion
