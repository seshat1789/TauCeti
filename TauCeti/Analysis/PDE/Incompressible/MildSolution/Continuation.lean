/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.MaximalLifespan
import all TauCeti.Analysis.PDE.Incompressible.MildSolution.MaximalLifespan
import all TauCeti.Analysis.PDE.Incompressible.MildSolution.Restart

/-!
# Continuation in a stronger space

An injective spatial embedding transfers uniqueness and gluing to continuous mild paths.
A local existence time controlled by a seminorm then gives a lower bound at every time of a
finite maximal interval, including time zero.
-/

public section
noncomputable section
namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- Continuation and uniqueness on compact intervals produce a maximal path. The continuation
time is measured by a nonnegative function of the endpoint, including the initial point. -/
private theorem exists_maximal_path_of_continuation {X : Type*}
    (a : X) (P : ℝ → (ℝ → X) → Prop) (N : X → ℝ) (C : ℝ) (hC : 0 < C)
    (hlocal : ∀ T, 0 ≤ T → T * N a ^ 4 ≤ C → ∃ u, P T u)
    (hzero : ∀ {T u}, P T u → u 0 = a)
    (hmono : ∀ {s t u}, s ≤ t → P t u → P s u)
    (hcongr : ∀ {T u v}, 0 ≤ T → EqOn u v (Icc 0 T) → P T v → P T u)
    (huniq : ∀ {T u v}, P T u → P T v → EqOn u v (Icc 0 T))
    (hext : ∀ {t T u}, 0 < t → P t u → 0 ≤ T → T * N (u t) ^ 4 ≤ C →
      ∃ z, P (t + T) z) :
    let S := {T : ℝ | 0 ≤ T ∧ ∃ u, P T u}
    ∃ u : ℝ → X, u 0 = a ∧ (∀ t ∈ S, P t u) ∧ (¬ BddAbove S → S = Ici 0) ∧
      (BddAbove S → 0 < sSup S ∧ S = Ico 0 (sSup S) ∧
        ∀ t ∈ Ico 0 (sSup S), C ≤ (sSup S - t) * N (u t) ^ 4) := by
  classical
  intro S
  have mono {s t : ℝ} (ht : t ∈ S) (hs : 0 ≤ s) (hst : s ≤ t) : s ∈ S :=
    ⟨hs, _, hmono hst ht.2.choose_spec⟩
  let u (t : ℝ) := if h : t ∈ S then h.2.choose t else a
  have h₀ : u 0 = a := by
    by_cases h : 0 ∈ S
    · simpa [u, h] using hzero h.2.choose_spec
    · simp [u, h]
  have hu {T : ℝ} (hT : T ∈ S) : P T u := by
    refine hcongr (v := hT.2.choose) hT.1 (fun t ht ↦ ?_) hT.2.choose_spec
    have h := mono hT ht.1 ht.2
    simpa [u, h] using huniq h.2.choose_spec (hmono ht.2 hT.2.choose_spec) ⟨ht.1, le_rfl⟩
  let b := C / (N a ^ 4 + 1)
  have hb : 0 < b := div_pos hC (by positivity)
  have hb' : b * (N a ^ 4 + 1) = C := div_mul_cancel₀ _ (by positivity)
  have hbS : b ∈ S := ⟨hb.le, hlocal b hb.le (by nlinarith)⟩
  refine ⟨u, h₀, fun _ ↦ hu, ?_, ?_⟩
  · intro hn
    ext t
    refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
    obtain ⟨x, hx, htx⟩ := not_bddAbove_iff.mp hn t
    exact mono hx ht htx.le
  · intro hfin
    have hT := lt_csSup_of_lt hfin hbS hb
    have hrate {t : ℝ} (ht : t ∈ S) : C ≤ (sSup S - t) * N (u t) ^ 4 := by
      let m := sSup S - t
      have hm : 0 ≤ m := sub_nonneg.mpr (le_csSup hfin ht)
      change C ≤ m * N (u t) ^ 4
      by_contra! hsmall
      let ε := (C - m * N (u t) ^ 4) / (N (u t) ^ 4 + 1)
      have hε : 0 < ε := div_pos (sub_pos.mpr hsmall) (by positivity)
      have hmul : ε * (N (u t) ^ 4 + 1) = C - m * N (u t) ^ 4 :=
        div_mul_cancel₀ _ (by positivity)
      have htime : (m + ε) * N (u t) ^ 4 ≤ C := by nlinarith
      have hmore : t + (m + ε) ∈ S := by
        refine ⟨by linarith [ht.1], ?_⟩
        rcases ht.1.eq_or_lt with rfl | htpos
        · simpa only [zero_add] using hlocal (m + ε) (by positivity) (h₀ ▸ htime)
        · exact hext htpos (hu ht) (by positivity) htime
      have h := le_csSup hfin hmore
      dsimp [m] at h
      linarith
    have hlast : sSup S ∉ S := fun h ↦ hC.not_ge (by simpa using hrate h)
    have hset : S = Ico 0 (sSup S) := by
      ext t
      refine ⟨fun h ↦ ⟨h.1, (le_csSup hfin h).lt_of_ne (fun he ↦ hlast (he ▸ h))⟩, fun h ↦ ?_⟩
      obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup ⟨_, hbS⟩ h.2
      exact mono hx h.1 htx.le
    exact ⟨hT, hset, fun t ht ↦ hrate (hset ▸ ht)⟩


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p]

/-- Changing the initial Lebesgue exponent preserves mild solutions if the two representatives
of the initial datum agree almost everywhere. -/
theorem IsNavierStokesMildSolution.congr_initial_ae {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
    {h₀ : p₀ ≠ ∞} {h₁ : p₁ ≠ ∞} {ν T : ℝ} (hν : 0 ≤ ν)
    {a : Lp E p₀ (volume : Measure E)} {b : Lp E p₁ (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (h : IsNavierStokesMildSolution p h₀ ν T a u)
    (hab : a =ᵐ[volume] b) : IsNavierStokesMildSolution p h₁ ν T b u := by
  apply (isNavierStokesMildSolution_iff h₁).2
  intro t ht
  let s : ℝ≥0 := ⟨ν * t, mul_nonneg hν ht.1.le⟩
  have ha : (heatSemigroup h₀).realOperator (ν * t) = heatSemigroup (E := E) (F := E) h₀ s :=
    (heatSemigroup h₀).realOperator_coe s
  have hb : (heatSemigroup h₁).realOperator (ν * t) = heatSemigroup (E := E) (F := E) h₁ s :=
    (heatSemigroup h₁).realOperator_coe s
  have he := heatSemigroup_ae_eq_of_ae_eq h₀ h₁ s hab
  rw [← ha, ← hb] at he
  exact ((isNavierStokesMildSolution_iff h₀).1 h t ht).trans (he.sub (by rfl))

private theorem mild_congr_on {hr : r ≠ ∞} {ν T : ℝ} {a : Lp E r (volume : Measure E)}
    {u v : ℝ → Lp E r (volume : Measure E)} (hv : IsNavierStokesMildSolution p hr ν T a v)
    (he : EqOn u v (Icc 0 T)) : IsNavierStokesMildSolution p hr ν T a u := by
  apply (isNavierStokesMildSolution_iff hr).2
  intro t ht
  rw [he (Ioc_subset_Icc_self ht),
    oseenDuhamel_congrOn ht.1.le (he.mono (Icc_subset_Icc_right ht.2))]
  exact (isNavierStokesMildSolution_iff hr).1 hv t ht

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Horizons admitting a mild path continuous in the stronger norm on an embedded space. -/
def embeddedMildTimes (B : H →L[ℝ] Lp E r (volume : Measure E))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderTriple r r p] (hr : r ≠ ∞) (ν : ℝ) (a : H) :
    Set ℝ := {T | 0 ≤ T ∧ ∃ u : ℝ → H, u 0 = a ∧ ContinuousOn u (Icc 0 T) ∧
      IsNavierStokesMildSolution p hr ν T (B a) (fun t ↦ B (u t))}

/-- A gradient-controlled local lifespan in a stronger space gives a maximal path there. -/
theorem exists_maximal_embedded_mild_path (B : H →L[ℝ] Lp E r (volume : Measure E))
    (hB : Function.Injective B) (N : H → ℝ) (hr : r ≠ ∞)
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) {ν C : ℝ} (hν : 0 < ν) (hC : 0 < C)
    (hlocal : ∀ (T : ℝ), 0 ≤ T → ∀ a : H, T * N a ^ 4 ≤ C → ∃ u : ℝ → H,
      u 0 = a ∧ ContinuousOn u (Icc 0 T) ∧
        IsNavierStokesMildSolution p hr ν T (B a) (fun t ↦ B (u t))) (a : H) :
    let S := embeddedMildTimes B p hr ν a
    ∃ u : ℝ → H, u 0 = a ∧ (∀ t ∈ S, ContinuousOn u (Icc 0 t) ∧
      IsNavierStokesMildSolution p hr ν t (B a) (fun t ↦ B (u t))) ∧
      (¬ BddAbove S → S = Ici 0) ∧ (BddAbove S → 0 < sSup S ∧ S = Ico 0 (sSup S) ∧
        ∀ t ∈ Ico 0 (sSup S), C ≤ (sSup S - t) * N (u t) ^ 4) := by
  let P (T : ℝ) (u : ℝ → H) := u 0 = a ∧ ContinuousOn u (Icc 0 T) ∧
    IsNavierStokesMildSolution p hr ν T (B a) (fun t ↦ B (u t))
  have hmono {s t u} (hst' : s ≤ t) (h : P t u) : P s u := by
    refine ⟨h.1, h.2.1.mono (Icc_subset_Icc_right hst'), (isNavierStokesMildSolution_iff hr).2 ?_⟩
    exact fun q hq ↦ (isNavierStokesMildSolution_iff hr).1 h.2.2 q ⟨hq.1, hq.2.trans hst'⟩
  have hcongr {t u v} (ht : 0 ≤ t) (he : EqOn u v (Icc 0 t)) (hv : P t v) : P t u :=
    ⟨(he ⟨le_rfl, ht⟩).trans hv.1, hv.2.1.congr he,
      mild_congr_on hv.2.2 fun s hs ↦ congrArg B (he hs)⟩
  have huniq {t u v} (hu : P t u) (hv : P t v) : EqOn u v (Icc 0 t) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hspos
    · exact hu.1.trans hv.1.symm
    have cw : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 4 : ℝ)) (Icc 0 t) := by fun_prop
    apply hB
    exact hu.2.2.eqOn hv.2.2 hd hν (cw.smul (B.continuous.comp_continuousOn hu.2.1))
      (cw.smul (B.continuous.comp_continuousOn hv.2.1)) ⟨hspos, hs.2⟩
  have hext {t T u} (ht : 0 < t) (hu : P t u) (hT : 0 ≤ T) (htime : T * N (u t) ^ 4 ≤ C) :
      ∃ z, P (t + T) z := by
    obtain ⟨v, hv₀, cv, hv⟩ := hlocal T hT (u t) htime
    obtain ⟨z, hz, -, he, hs⟩ := hu.2.2.exists_continuation_of_restart hr hd hν ht
      (B.continuous.comp_continuousOn hu.2.1) hv (B.continuous.comp_continuousOn cv)
      (congrArg B hv₀)
    let w (s : ℝ) := if s ≤ t then u s else v (s - t)
    have hw : ContinuousOn w (Icc 0 (t + T)) := continuousOn_pasteAt hu.2.1 cv hv₀
    refine ⟨w, by simpa [w, ht.le] using hu.1, hw, mild_congr_on hz ?_⟩
    intro s h
    by_cases hst : s ≤ t
    · simpa [w, hst] using (he ⟨h.1, hst⟩).symm
    · have h' : s - t ∈ Icc 0 T := ⟨by linarith, by linarith [h.2]⟩
      simpa [w, hst] using (hs (s - t) h').symm
  obtain ⟨u, h₀, hu, hg, hf⟩ := exists_maximal_path_of_continuation a P N C hC
    (fun t ht ↦ hlocal t ht a) (fun h ↦ h.1) (fun hst ↦ hmono hst)
    (fun ht he ↦ hcongr ht he) (fun h h' ↦ huniq h h') (fun ht hu hT ↦ hext ht hu hT)
  exact ⟨u, h₀, fun t ht ↦ (hu t ht).2, hg, hf⟩


/-- A fourth-power lower bound at a finite endpoint forces divergence of the norm and its
fourth-power time integral. -/
theorem tendsto_norm_and_lintegral_enorm_four_of_lifespan_bound {F : Type*}
    [SeminormedAddCommGroup F] {v : ℝ → F} {T C : ℝ} (hT : 0 < T) (hC : 0 < C)
    (h : ∀ t ∈ Ico 0 T, C ≤ (T - t) * ‖v t‖ ^ 4) :
    Tendsto (fun t ↦ ‖v t‖) (𝓝[<] T) atTop ∧ ∫⁻ t in Ioo 0 T, ‖v t‖ₑ ^ 4 = ∞ := by
  have hh (t : ℝ) (ht : t ∈ Ioo 0 T) : C ≤ (T - t) * ‖v t‖ ^ (4 : ℝ) := by
    simpa using h t ⟨ht.1.le, ht.2⟩
  exact ⟨tendsto_norm_of_time_mul_pow_bound (by norm_num) hT hC hh, by
    simpa using lintegral_enorm_pow_eq_top_of_time_mul_pow_bound (by norm_num) hT hC hh⟩

end TauCeti
