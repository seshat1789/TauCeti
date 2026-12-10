import Diameter

open MeasureTheory Set Filter
open scoped Interval Topology

namespace HalfDiscCertificate

theorem integral_re_lower_of_diameter {g : ℝ → ℂ} {a d l r C : ℝ}
    (ha : 0 < a) (hla : l ≤ a) (had : a ≤ d) (hdr : d ≤ r) (hC : 0 ≤ C)
    (hg : IntervalIntegrable g volume l r)
    (hlo : ∀ᵐ x ∂volume.restrict (Ioc l r), -C ≤ (g x).re)
    (hdiam : EqOn (fun x ↦ (g x).re) (fun x ↦ Real.exp x⁻¹) (Icc a d)) :
    (a⁻¹ - d⁻¹) / 2 - (r - l) * C ≤ (∫ x in l..r, g x).re := by
  have hlr := hla.trans (had.trans hdr)
  have hc : IntervalIntegrable (fun x ↦ (g x).re) volume l r := ⟨hg.1.re, hg.2.re⟩
  have hsub : [[a,d]] ⊆ [[l,r]] := by
    rw [uIcc_of_le had, uIcc_of_le hlr]
    exact Icc_subset_Icc hla hdr
  have hc' := hc.mono_set hsub
  have hp : 0 ≤ᵐ[volume.restrict (Ioc l r)] (fun x ↦ (g x).re + C) := by
    filter_upwards [hlo] with x hx
    change 0 ≤ (g x).re + C
    linarith
  have h := intervalIntegral.integral_mono_interval hla had hdr hp
    (hc.add (intervalIntegrable_const (c := C)))
  rw [intervalIntegral.integral_add hc' intervalIntegrable_const,
    intervalIntegral.integral_add hc intervalIntegrable_const] at h
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  have he := intervalIntegral.integral_congr (μ := volume)
    (show EqOn (fun x ↦ (g x).re) (fun x ↦ Real.exp x⁻¹) [[a,d]] by
      rwa [uIcc_of_le had])
  have hr : (∫ x in l..r, (g x).re) = (∫ x in l..r, g x).re := by
    simp only [intervalIntegral.integral_of_le hlr]
    exact integral_re hg.1
  rw [he, hr] at h
  linarith [diameter_lower ha had, mul_nonneg (sub_nonneg.mpr had) hC]

end HalfDiscCertificate

theorem HalfDiscCertificate.truncated_diameter_re_lower {g : ℝ → ℂ} {ε d : ℝ}
    (hε : 0 < ε) (hd : 2 * ε ≤ d) (hdr : d ≤ 1 + Real.pi)
    (hg : IntervalIntegrable g volume (-1) (1 + Real.pi))
    (hlo : ∀ᵐ x ∂volume.restrict (Ioc (-1 : ℝ) (1 + Real.pi)), -Real.exp 1 ≤ (g x).re)
    (hdiam : EqOn (fun x ↦ (g x).re) (fun x ↦ Real.exp x⁻¹) (Icc (2 * ε) d)) :
    ((2 * ε)⁻¹ - d⁻¹) / 2 - (2 + Real.pi) * Real.exp 1 ≤
      (∫ x in (-1 : ℝ)..(1 + Real.pi), g x).re := by
  have H := integral_re_lower_of_diameter (by positivity) (by linarith : -1 ≤ 2 * ε)
    hd hdr (Real.exp_pos 1).le hg hlo hdiam
  linarith

#print axioms HalfDiscCertificate.integral_re_lower_of_diameter
#print axioms HalfDiscCertificate.truncated_diameter_re_lower
