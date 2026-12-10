import ContourBounds
import Geometry
import Truncated

open MeasureTheory Set Complex Filter TauCeti.Contour
open scoped Interval Topology

namespace HalfDiscCertificate
open Classical

theorem not_hasCauchyPV_unit (v : ℂ) :
    ¬ HasCauchyPV (halfDiscBoundary 1) (-1) (1 + Real.pi)
      (fun z ↦ Complex.exp z⁻¹) v := by
  intro hv
  obtain ⟨S, hint, hlim⟩ := hasCauchyPV_iff.mp hv
  change ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable (trunc S ε) volume (-1) (1 + Real.pi) at hint
  change Tendsto (fun ε ↦ ∫ t in (-1 : ℝ)..(1 + Real.pi), trunc S ε t) (𝓝[>] 0) (𝓝 v) at hlim
  obtain ⟨d, hd, hd', hclean⟩ := exists_unexcised_diameter S
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hupper := hre.eventually (gt_mem_nhds (lt_add_one v.re))
  have hgrowth := (tendsto_atTop.mp tendsto_inv_nhdsGT_zero)
    (4 * (v.re + 1 + (1 + Real.pi - (-1)) * C) + 2 * d⁻¹)
  have impossible : ∀ᶠ ε in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hint, hupper, hgrowth, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with ε hi hu hg hε hsmall
    change 0 < ε at hε
    change ε < d / 2 at hsmall
    change (∫ t in (-1 : ℝ)..(1 + Real.pi), trunc S ε t).re < v.re + 1 at hu
    have hc : 0 ≤ C := add_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hdiam : EqOn (fun x ↦ (trunc S ε x).re) (fun x ↦ Real.exp x⁻¹) (Icc (2*ε) d) := by
      intro x hx
      exact trunc_diameter S (by linarith [hx.2])
        (hclean ε x hε (by linarith [hx.1]) hx.2)
    have hlow := integral_re_lower_of_diameter (by positivity : 0 < 2 * ε)
      (by linarith : -1 ≤ 2 * ε) (by linarith : 2 * ε ≤ d)
      (by linarith [Real.pi_pos] : d ≤ 1 + Real.pi) hc hi
      (Filter.Eventually.of_forall (trunc_ge S ε)) hdiam
    rw [mul_inv_rev] at hlow
    norm_num at hlow
    linarith
  exact impossible.exists.elim fun _ h ↦ h

end HalfDiscCertificate
