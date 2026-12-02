module

public import TauCeti.Probability.HiddenMarkovModel.Filter
public import Mathlib.Probability.Kernel.CondDistrib
import all TauCeti.Probability.HiddenMarkovModel.Trajectory
import all TauCeti.Probability.HiddenMarkovModel.Filter

/-! # The filter as the conditional distribution of the present hidden state -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Y] (M : HMM S Y)

private abbrev observed (n : ℕ) (p : ℕ → S × Y) (i : Fin (n + 1)) := (p i.val).2
private abbrev terminal (n : ℕ) (p : ℕ → S × Y) := (p n).1

private theorem terminal_mass [SigmaFinite M.ref] (n : ℕ) (s : S)
    {B : Set (Fin (n + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw (observed n ⁻¹' B ∩ terminal n ⁻¹' {s}) =
      ∫⁻ w in B, M.forward (fun t ↦ w (Fin.clamp t n)) n s
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref) := by
  classical
  let A := {x : Fin (n + 1) → S | x (Fin.last n) = s}
  have hA : MeasurableSet A := (measurableSet_singleton s).preimage (measurable_pi_apply _)
  have he : observed (S := S) n ⁻¹' B ∩ terminal n ⁻¹' {s} = records n ⁻¹' (A ×ˢ B) := by
    ext p
    exact and_comm
  rw [he, ← Measure.map_apply (by unfold records; fun_prop) (hA.prod hB), jointLaw_map_prefix,
    finiteRecordLaw_apply _ _ (hA.prod hB)]
  simp_rw [forward_eq_tsum_jointDensity]
  rw [lintegral_tsum (fun x ↦ (M.measurable_jointDensity_clamp _ n).aemeasurable)]
  let F (x : Fin (n + 1) → S) := ∫⁻ w in B,
    M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref)
  refine Eq.trans ?_ (tsum_subtype A F).symm
  apply tsum_congr
  intro x
  by_cases hx : x ∈ A
  · rw [Set.mk_preimage_prod_right hx, Set.indicator_of_mem hx]
  · rw [Set.mk_preimage_prod_right_eq_empty hx, Set.indicator_of_notMem hx]
    simp

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem measurable_forward_record (n : ℕ) (s : S) :
    Measurable fun w : Fin (n + 1) → Y ↦ M.forward (fun t ↦ w (Fin.clamp t n)) n s := by
  simp_rw [forward_eq_tsum_jointDensity]
  exact Measurable.tsum fun x ↦ M.measurable_jointDensity_clamp _ n

/-- Under the observation-prefix marginal, the regular conditional probability of ending in
state s is the normalized forward weight of s. -/
theorem condDistrib_state_eq_filter [Nonempty S] [SigmaFinite M.ref] (n : ℕ) (s : S) :
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2)),
      condDistrib (fun p : ℕ → S × Y ↦ (p n).1) (fun p (i : Fin (n + 1)) ↦ (p i.val).2)
        M.jointLaw w {s} = M.filter (fun t ↦ w (Fin.clamp t n)) n s := by
  let O := observed (S := S) (Y := Y) n
  let T := terminal (S := S) (Y := Y) n
  let L (w : Fin (n + 1) → Y) := M.likelihood (fun t ↦ w (Fin.clamp t n)) n
  let F (w : Fin (n + 1) → Y) := M.forward (fun t ↦ w (Fin.clamp t n)) n s
  let μ := Measure.pi fun _ : Fin (n + 1) ↦ M.ref
  have hO : Measurable O := by unfold O observed; fun_prop
  have hT : Measurable T := by unfold T terminal; fun_prop
  have hL : Measurable L := M.measurable_likelihood_record n
  have hF : Measurable F := M.measurable_forward_record n s
  have hmap : M.jointLaw.map O = μ.withDensity L := M.jointLaw_map_obs n
  have hnorm : ∫⁻ w, L w ∂μ = 1 := by
    have hu := congrArg (fun ν : Measure (Fin (n + 1) → Y) ↦ ν univ) hmap
    rw [Measure.map_apply hO MeasurableSet.univ, Set.preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu.symm
  have hfinite := ae_lt_top hL (show ∫⁻ w, L w ∂μ ≠ ∞ by rw [hnorm]; simp)
  change (fun w ↦ condDistrib T O M.jointLaw w {s}) =ᵐ[M.jointLaw.map O] fun w ↦ F w / L w
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Kernel.measurable_coe _ (measurableSet_singleton _)) (hF.div hL) fun B hB _ ↦ ?_
  rw [setLIntegral_map hB (Kernel.measurable_coe _ (measurableSet_singleton _)) hO,
    setLIntegral_preimage_condDistrib hO hT.aemeasurable (measurableSet_singleton _) hB,
    M.terminal_mass n s hB, hmap, setLIntegral_withDensity_eq_setLIntegral_mul μ hL
      (show Measurable (fun w ↦ F w / L w) from hF.div hL) hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfinite] with w hw
  change F w = L w * (F w / L w)
  by_cases hz : L w = 0
  · have hf := tsum_eq_zero_iff.mp
      ((M.likelihood_eq_tsum_forward (fun t ↦ w (Fin.clamp t n)) n).symm.trans hz)
    simp [F, hz, hf s]
  · rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hz hw.ne, mul_one]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
private theorem filter_congr {u v : ℕ → Y} {n : ℕ} (h : ∀ t ≤ n, u t = v t) (s : S) :
    M.filter u n s = M.filter v n s := by
  have hf (r : S) : M.forward u n r = M.forward v n r := by
    rw [forward_eq_tsum_jointDensity, forward_eq_tsum_jointDensity]
    exact tsum_congr fun _ ↦ M.jointDensity_congr (fun _ _ ↦ rfl) h
  simp only [filter, likelihood_eq_tsum_forward, hf]

/-- Along almost every infinite trajectory, conditioning on its observed prefix yields the
filter evaluated on the original observation sequence. -/
theorem ae_condDistrib_state_eq_filter [Nonempty S] [SigmaFinite M.ref] (n : ℕ) (s : S) :
    ∀ᵐ p ∂M.jointLaw, condDistrib (fun q : ℕ → S × Y ↦ (q n).1)
      (fun q (i : Fin (n + 1)) ↦ (q i.val).2) M.jointLaw (fun i ↦ (p i.val).2) {s} =
        M.filter (fun t ↦ (p t).2) n s := by
  have ho : Measurable (observed (S := S) (Y := Y) n) := by unfold observed; fun_prop
  filter_upwards [ae_of_ae_map ho.aemeasurable (M.condDistrib_state_eq_filter n s)] with p hp
  exact hp.trans (M.filter_congr (fun t ht ↦ by simp [observed, Fin.clamp, Nat.min_eq_left ht]) s)

end TauCeti.HMM
