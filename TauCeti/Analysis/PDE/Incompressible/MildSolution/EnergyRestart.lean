/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato
public import TauCeti.Analysis.Sobolev.Homogeneous
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# A global mild solution from small critical data and a quantitative energy restart time

The finite-horizon Fujita–Kato construction and uniqueness give a single trajectory on all
positive times. Its weak derivative satisfies the same fourth-power estimate on the whole half-line.

An averaged dissipation bound and a uniform kinetic norm bound give a time when the critical
half-derivative seminorm is small. This time can be chosen from any specified set of full
measure. For kinetic norm bound `M`, viscosity `ν`, and the Fujita–Kato threshold `ε`, the
selection works on `(0,T)` whenever `M^4 ≤ 2 ε^4 ν^5 T`. The chosen field launches one global
mild solution. Agreement of a particular weak trajectory with this solution requires a separate
weak–strong uniqueness theorem.

The time-selection argument follows Ożański and Pooley, *Leray's fundamental work on the
Navier–Stokes equations: a modern review of “Sur le mouvement d'un liquide visqueux emplissant
l'espace”*, proof of Theorem 4.12.
-/

public section
noncomputable section
open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r p₀ : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p₀)] [ENNReal.HolderTriple r r p]

/-- Changing a mild trajectory on a null set of times preserves its almost-everywhere
integral equation. -/
theorem IsNavierStokesMildSolutionAE.congr {hp₀ : p₀ ≠ ∞} {ν T : ℝ}
    {a : Lp E p₀ (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolutionAE p hp₀ ν T a u)
    (huv : u =ᵐ[volume.restrict (Ioo 0 T)] v) :
    IsNavierStokesMildSolutionAE p hp₀ ν T a v := by
  rw [isNavierStokesMildSolutionAE_iff] at hu ⊢
  filter_upwards [hu, huv, ae_restrict_mem measurableSet_Ioo] with t ht he htime
  have hD : oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t =
      oseenDuhamel (ENNReal.HolderTriple.le r r p) ν v v t := by
    rw [oseenDuhamel_def, oseenDuhamel_def]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le htime.1.le]
    have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt htime.2⟩
    exact (ae_restrict_of_ae_restrict_of_subset hsub huv).mono fun s hs ↦ by simp only [hs]
  rwa [← he, ← hD]

end TauCeti

namespace TauCeti

/-- Real-time paths that agree almost everywhere on the overlap of each pair of integer horizons
admit a single representative on the positive half-line. -/
private theorem exists_ae_eq_on_nat_horizons {X : Type*} (v : ℕ → ℝ → X)
    (h : ∀ n m : ℕ, v n =ᵐ[volume.restrict (Ioo 0 (min (n : ℝ) (m : ℝ)))] v m) :
    ∃ u : ℝ → X, ∀ n : ℕ, u =ᵐ[volume.restrict (Ioo 0 (n : ℝ))] v n := by
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n m : ℕ,
      t ∈ Ioo 0 (min (n : ℝ) (m : ℝ)) → v n t = v m t :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ (ae_restrict_iff' measurableSet_Ioo).1 (h n m)
  refine ⟨fun t ↦ v (⌈t⌉₊ + 1) t, fun n ↦ (ae_restrict_iff' measurableSet_Ioo).2 ?_⟩
  filter_upwards [hall] with t ht htn
  apply ht
  exact ⟨htn.1, lt_min (by push_cast; linarith [Nat.le_ceil t]) htn.2⟩

end TauCeti

namespace TauCeti

/-- Uniform fourth-power control on bounded time intervals gives the same bound on the half-line. -/
private theorem eLpNorm_four_Ioi_le_of_forall_Ioo {Y : Type*} [NormedAddCommGroup Y] (f : ℝ → Y)
    {C : ℝ≥0∞} (hmeas : ∀ n : ℕ, AEStronglyMeasurable f (volume.restrict (Ioo 0 (n : ℝ))))
    (h : ∀ n : ℕ, eLpNorm f 4 (volume.restrict (Ioo 0 (n : ℝ))) ≤ C) :
    eLpNorm f 4 (volume.restrict (Ioi 0)) ≤ C := by
  have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) n := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ (exists_nat_gt t).imp fun n hn ↦ ⟨ht, hn⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  have hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    rw [hU, aestronglyMeasurable_iUnion_iff]
    exact hmeas
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4 : ℕ) ≠ 0)).1
  have hpow {μ : Measure ℝ} (hm : AEStronglyMeasurable f μ) :
      ∫⁻ t, ‖f t‖ₑ ^ 4 ∂μ = eLpNorm f 4 μ ^ 4 := by
    simpa only [Nat.cast_ofNat] using lintegral_enorm_pow_eq_eLpNorm_pow
      (by decide : (4 : ℕ) ≠ 0) hm
  rw [← hpow hf, hU]
  have hd : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioo (0 : ℝ) n) :=
    fun i j ↦ ⟨max i j, Ioo_subset_Ioo_right (by exact_mod_cast le_max_left i j),
      Ioo_subset_Ioo_right (by exact_mod_cast le_max_right i j)⟩
  rw [setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun n ↦ (hpow (hmeas n)).le.trans (pow_le_pow_left' (h n) 4)

end TauCeti

namespace TauCeti

/-- Select a good time strictly before the energy deadline, retaining any full-measure
condition required to restart a solution. -/
private theorem exists_mul_le_sq_of_energy (g : ℝ → ℝ) (good : ℝ → Prop)
    {ν T M ε : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (hg : IntegrableOn (fun t ↦ g t ^ 2) (Ioo 0 T))
    (hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 T), good t)
    (henergy : 2 * ν * (∫ t in Ioo 0 T, g t ^ 2) ≤ M ^ 2)
    (htime : M ^ 4 ≤ 2 * ν * T * (ε * ν) ^ 4) :
    ∃ t ∈ Ioo 0 T, good t ∧ M * g t ≤ (ε * ν) ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hm : μ.real univ = T := by
    simp [μ, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le]
  have hμ : μ ≠ 0 := by
    intro h
    rw [h] at hm
    exact hT.ne' (by simpa using hm.symm)
  have hg' : Integrable (fun t ↦ g t ^ 2) μ := hg
  have hfull : ∀ᵐ t ∂μ, t ∈ Ioo 0 T ∧ good t :=
    (ae_restrict_mem measurableSet_Ioo).and hgood
  obtain ⟨t, hmem, havg⟩ := exists_notMem_null_le_average hμ hg' (ae_iff.mp hfull)
  have ht : t ∈ Ioo 0 T ∧ good t := by simpa [and_assoc] using hmem
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [average_eq, hm, smul_eq_mul, ← div_eq_inv_mul] at havg
  have hpt := (le_div_iff₀ hT).1 havg
  have hint : 2 * ν * (T * g t ^ 2) ≤ M ^ 2 :=
    (mul_le_mul_of_nonneg_left (by simpa only [mul_comm T] using hpt) (by positivity)).trans henergy
  apply le_of_sq_le_sq _ (sq_nonneg _)
  apply le_of_mul_le_mul_left ?_ (show 0 < 2 * ν * T by positivity)
  calc
    2 * ν * T * (M * g t) ^ 2 = M ^ 2 * (2 * ν * (T * g t ^ 2)) := by ring
    _ ≤ M ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hint (sq_nonneg _)
    _ ≤ 2 * ν * T * ((ε * ν) ^ 2) ^ 2 := by nlinarith only [htime]

end TauCeti

namespace TauCeti
open WeakDerivStep
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Averaged kinetic-energy dissipation yields a time at which the critical homogeneous
half-derivative seminorm is small. One may require the selected time to belong to any prescribed
set of full measure. The spatial gradient is measured in the Hilbert–Schmidt norm. -/
theorem exists_eHomogeneousSobolevNorm_half_le_of_energy
    (u : ℝ → Lp E 2 (volume : Measure E)) (D : ℝ → E → E →L[ℝ] E)
    (g : ℝ → ℝ) (good : ℝ → Prop) {M ν T ε : ℝ}
    (hM : 0 ≤ M) (hν : 0 < ν) (hT : 0 < T) (hε : 0 < ε)
    (hreg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), good t ∧ ‖u t‖ ≤ M ∧
      HasWeakFDerivOn volume ⊤ (u t) (D t) ∧ MemLp (D t) 2 volume ∧
      eLpNorm (fun x ↦ ((D t) x).hilbertSchmidtNorm) 2 volume ≤ ENNReal.ofReal (g t))
    (hg : IntegrableOn (fun t ↦ g t ^ 2) (Ioo 0 T))
    (henergy : 2 * ν * (∫ t in Ioo 0 T, g t ^ 2) ≤ M ^ 2)
    (htime : M ^ 4 ≤ 2 * ν * T * (ε * ν) ^ 4) :
    ∃ t ∈ Ioo 0 T, good t ∧ Lp.eHomogeneousSobolevNorm
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u t)) (1 / 2) ≤
      ENNReal.ofReal (ε * ν) := by
  obtain ⟨t, ht, ⟨hgood, hb, hd, hd₂, hgrad⟩, hsmall⟩ :=
    exists_mul_le_sq_of_energy g _ hν hT hg hreg henergy htime
  refine ⟨t, ht, hgood, (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_⟩
  let J := (WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 (volume : Measure E)
  have hl : ‖J (u t)‖ₑ ≤ ENNReal.ofReal M := by
    simpa [J, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hb
  have hd' : Lp.eHomogeneousSobolevNorm (J (u t)) 1 ≤ ENNReal.ofReal (g t) := by
    rw [hd.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm hd₂]
    exact hgrad
  calc
    _ ≤ ‖J (u t)‖ₑ * Lp.eHomogeneousSobolevNorm (J (u t)) 1 :=
      Lp.eHomogeneousSobolevNorm_half_sq_le _
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (g t) := mul_le_mul' hl hd'
    _ = ENNReal.ofReal (M * g t) := (ENNReal.ofReal_mul hM).symm
    _ ≤ ENNReal.ofReal ((ε * ν) ^ 2) := ENNReal.ofReal_le_ofReal hsmall
    _ = _ := ENNReal.ofReal_pow (mul_nonneg hε.le hν.le) _

private theorem exists_global_path_of_exists_memLp_four
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p]
    {hr : r ≠ ∞} {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹}
    (hE : finrank ℝ E = 3) {ν : ℝ} (hν : 0 < ν) (a : Lp E 2 (volume : Measure E))
    (hex : ∀ n : ℕ, ∃ v : ℝ → WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
        (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      MemLp v 4 (volume.restrict (Ioo 0 (n : ℝ))) ∧
      IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν n a
        (fun s ↦ sobolevEmbeddingTopL hr hexp (v s))) :
    ∃ v : ℝ → WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
        (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      ∀ S : ℝ, MemLp v 4 (volume.restrict (Ioo 0 S)) ∧
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν S a
          (fun s ↦ sobolevEmbeddingTopL hr hexp (v s)) := by
  choose v hm hs using hex
  obtain ⟨u, hu⟩ := exists_ae_eq_on_nat_horizons v (fun n m ↦
    ((hs n).mono (min_le_left _ _)).ae_eq_of_memLp_four
      ((hs m).mono (min_le_right _ _)) hE hν
      ((hm n).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (min_le_left _ _)) le_rfl))
      ((hm m).mono_measure (Measure.restrict_mono
        (Ioo_subset_Ioo_right (min_le_right _ _)) le_rfl)))
  refine ⟨u, fun S ↦ ?_⟩
  let n := ⌈S⌉₊
  have hSn : S ≤ (n : ℝ) := Nat.le_ceil S
  have he := (hu n).symm
  refine ⟨((memLp_congr_ae he).1 (hm n)).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_right hSn) le_rfl), ?_⟩
  exact ((hs n).congr (he.mono fun t ht ↦ congrArg (sobolevEmbeddingTopL hr hexp) ht)).mono hSn

/-- A single global Fujita–Kato trajectory for small critical data, with a bound on the fourth
power of the gradient integrated over the entire positive half-line. -/
theorem exists_global_memLp_four_of_small_half_norm {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p]
    (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 0 < ν → ∀ a : Lp E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume a)
        (1 / 2) ≤ ENNReal.ofReal (ε * ν) →
      ∃ v : ℝ → WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
          (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        (∀ S : ℝ, MemLp v 4 (volume.restrict (Ioo 0 S)) ∧ IsNavierStokesMildSolutionAE p
          ENNReal.ofNat_ne_top ν S a (fun s ↦ sobolevEmbeddingTopL hr hexp (v s))) ∧
        eLpNorm (fun t ↦ weakFDeriv _ (v t)) 4 (volume.restrict (Ioi 0)) ≤
          2 * (ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume a) (1 / 2)) := by
  obtain ⟨ε, hε, hs⟩ := exists_memLp_four_isNavierStokesMildSolutionAE_of_le E p r hE hr hexp
  refine ⟨ε, hε, fun {ν} hν a ha ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_global_path_of_exists_memLp_four
    (p := p) (hr := hr) (hexp := hexp) hE hν a (fun n ↦ by
    obtain ⟨w, hw, hsol, -⟩ := hs hν a ha n
    exact ⟨w, hw, hsol⟩)
  refine ⟨v, hv, eLpNorm_four_Ioi_le_of_forall_Ioo _ (fun n ↦ ?_) (fun n ↦ ?_)⟩
  · simpa only [weakFDerivL_apply] using
      (weakFDerivL _).continuous.comp_aestronglyMeasurable (hv n).1.aestronglyMeasurable
  · obtain ⟨w, hw, hsol, hb⟩ := hs hν a ha n
    have he := (hv n).2.ae_eq_of_memLp_four hsol hE hν (hv n).1 hw
    exact (eLpNorm_congr_ae (he.mono fun t ht ↦ congrArg (weakFDeriv _) ht)).le.trans hb

/-- By the quantitative time bound, a finite-energy trajectory has a good time from whose
velocity a single Fujita–Kato mild solution exists on the entire nonnegative time axis. -/
theorem exists_memLp_four_restart_of_energy {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple r r p] (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : ℝ → Lp E 2 (volume : Measure E)) (D : ℝ → E → E →L[ℝ] E)
      (g : ℝ → ℝ) (good : ℝ → Prop) {M ν T : ℝ}, 0 ≤ M → 0 < ν → 0 < T →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), good t ∧ ‖u t‖ ≤ M ∧
        HasWeakFDerivOn volume ⊤ (u t) (D t) ∧ MemLp (D t) 2 volume ∧
        eLpNorm (fun x ↦ ((D t) x).hilbertSchmidtNorm) 2 volume ≤ ENNReal.ofReal (g t)) →
      IntegrableOn (fun t ↦ g t ^ 2) (Ioo 0 T) →
      2 * ν * (∫ t in Ioo 0 T, g t ^ 2) ≤ M ^ 2 →
      M ^ 4 ≤ 2 * ν * T * (ε * ν) ^ 4 →
      ∃ t ∈ Ioo 0 T, good t ∧ ∃ v : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        ∀ S : ℝ, MemLp v 4 (volume.restrict (Ioo 0 S)) ∧ IsNavierStokesMildSolutionAE p
          ENNReal.ofNat_ne_top ν S (u t) (fun s ↦ sobolevEmbeddingTopL hr hexp (v s)) := by
  obtain ⟨ε, hε, hsolve⟩ :=
    exists_global_memLp_four_of_small_half_norm (p := p) hE hr hexp
  refine ⟨ε, hε, fun u D g good {M ν T} hM hν hT hreg hg henergy htime ↦ ?_⟩
  obtain ⟨t, ht, htgood, hsmall⟩ := exists_eHomogeneousSobolevNorm_half_le_of_energy
    u D g good hM hν hT hε hreg hg henergy htime
  obtain ⟨v, hv, -⟩ := hsolve hν (u t) hsmall
  exact ⟨t, ht, htgood, v, hv⟩

end TauCeti
