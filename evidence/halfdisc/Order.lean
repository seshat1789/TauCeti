import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The order bound alone permits an essential singularity -/

open Filter Topology

namespace HalfDiscCounterexample

/-- An isolated essential singularity, assigned its totalized value at zero. -/
noncomputable def f (z : ℂ) : ℂ := Complex.exp z⁻¹

theorem differentiableOn_f : DifferentiableOn ℂ f {0}ᶜ := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  exact Complex.differentiableAt_exp.comp z (differentiableAt_inv (by simpa using hz))

private theorem tendsto_reciprocal : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹)) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def] using h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']

theorem not_meromorphicAt_f : ¬ MeromorphicAt f 0 := by
  intro hm
  have negPath : Tendsto (fun n : ℕ ↦ -((n : ℂ)⁻¹)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using tendsto_reciprocal.mono_right nhdsWithin_le_nhds |>.neg
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp [hn.ne']
  rcases lt_or_ge (meromorphicOrderAt f 0) 0 with horder | horder
  · have htop := (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg horder)).comp negPath
    have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply not_tendsto_atTop_of_tendsto_nhds hz
    change Tendsto (fun n : ℕ ↦ ‖Complex.exp (-((n : ℂ)⁻¹))⁻¹‖) atTop atTop at htop
    simpa only [inv_neg, inv_inv, Complex.norm_exp, Complex.neg_re, Complex.natCast_re,
      Function.comp_apply, Function.comp_def] using htop
  · obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm horder
    have hh := (hc.norm.comp tendsto_reciprocal)
    apply not_tendsto_atTop_of_tendsto_nhds hh
    simpa [f, Function.comp_def, Complex.norm_exp] using
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem orderAt_f : meromorphicOrderAt f 0 = 0 :=
  meromorphicOrderAt_of_not_meromorphicAt not_meromorphicAt_f

theorem order_bound : -1 ≤ meromorphicOrderAt f 0 := by
  rw [orderAt_f]
  exact WithTop.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)

end HalfDiscCounterexample
