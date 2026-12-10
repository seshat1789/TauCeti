import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology Interval

namespace HalfDiscCertificate

theorem inv_two_sq_le_exp_inv {x : ℝ} (hx : 0 < x) :
    (2 * x ^ 2)⁻¹ ≤ Real.exp x⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (inv_nonneg.mpr hx.le)
  rw [mul_inv_rev, ← inv_pow]
  nlinarith [inv_pos.mpr hx]

theorem diameter_lower {a d : ℝ} (ha : 0 < a) (had : a ≤ d) :
    (a⁻¹ - d⁻¹) / 2 ≤ ∫ x in a..d, Real.exp x⁻¹ := by
  have hn : ∀ x ∈ [[a,d]], x ≠ 0 := by
    rw [uIcc_of_le had]
    exact fun x hx ↦ (ha.trans_le hx.1).ne'
  have hc : ContinuousOn (fun x : ℝ ↦ x⁻¹) [[a,d]] := continuousOn_id.inv₀ hn
  have hL : ContinuousOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-2 : ℤ)) [[a,d]] :=
    (continuousOn_const (c := (1 / 2 : ℝ))).mul (by simpa only [id_eq] using (continuousOn_id (s := [[a,d]])).zpow₀ (-2 : ℤ) (fun x hx ↦ Or.inl (hn x hx)))
  have h := intervalIntegral.integral_mono_on (μ := volume) had (hL.intervalIntegrable)
    ((Real.continuous_exp.comp_continuousOn hc).intervalIntegrable) (fun x hx ↦ by
      simpa [zpow_neg, mul_inv_rev, mul_comm, one_div] using
        inv_two_sq_le_exp_inv (ha.trans_le hx.1))
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, fun hz ↦ hn 0 hz rfl⟩)] at h
  norm_num at h
  linarith

theorem diameter_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (fun a : ℝ ↦ ∫ x in a..d, Real.exp x⁻¹) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [(tendsto_atTop.1 tendsto_inv_nhdsGT_zero (2*b+d⁻¹)),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with a hb ha had
  exact le_trans (by linarith : b ≤ (a⁻¹-d⁻¹)/2) (diameter_lower ha had.le)

end HalfDiscCertificate



#print axioms HalfDiscCertificate.inv_two_sq_le_exp_inv
#print axioms HalfDiscCertificate.diameter_lower
#print axioms HalfDiscCertificate.diameter_tendsto
