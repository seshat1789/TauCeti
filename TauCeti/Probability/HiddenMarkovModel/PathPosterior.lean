/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Smoothing
public import TauCeti.Probability.HiddenMarkovModel.Reference
import all TauCeti.Probability.HiddenMarkovModel.Smoothing
import all TauCeti.Probability.HiddenMarkovModel.Trajectory
import all TauCeti.Probability.HiddenMarkovModel.Reference

/-!
# Posterior probabilities of hidden path cylinders

The regular conditional distribution of the infinite hidden trajectory, evaluated on a finite
cylinder, is the joint density of that record divided by the observation likelihood.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Nonempty S] [MeasurableSpace Y] (M : HMM S Y)

/-- Conditional probabilities of all hidden cylinders of a fixed length, on a single
full-measure set of observed records. -/
private theorem condDistrib_states_cylinder_of_sigmaFinite [SigmaFinite M.ref] (n : ℕ) :
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2)), ∀ x : Fin (n + 1) → S,
      condDistrib (fun p : ℕ → S × Y ↦ fun t ↦ (p t).1) (fun p (i : Fin (n + 1)) ↦ (p i.val).2)
        M.jointLaw w {z | ∀ i : Fin (n + 1), z i.val = x i} =
      M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n /
        M.likelihood (fun t ↦ w (Fin.clamp t n)) n := by
  classical
  rw [ae_all_iff]
  intro x
  let O := fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).2
  let X := fun (p : ℕ → S × Y) t ↦ (p t).1
  let R := fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).1
  let C := {z : ℕ → S | ∀ i : Fin (n + 1), z i.val = x i}
  have hC : MeasurableSet C := by
    simpa only [C, Set.preimage, Set.mem_singleton_iff, funext_iff] using
      (measurableSet_singleton x).preimage
        (show Measurable (fun (z : ℕ → S) (i : Fin (n + 1)) ↦ z i.val) by fun_prop)
  have hO : Measurable O := by unfold O; fun_prop
  have hX : Measurable X := by unfold X; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  have he : (fun w ↦ condDistrib X O M.jointLaw w C) =ᵐ[M.jointLaw.map O]
      fun w ↦ condDistrib R O M.jointLaw w {x} := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe _ hC)
      (Kernel.measurable_coe _ (measurableSet_singleton _)) fun B hB _ ↦ ?_
    rw [setLIntegral_map hB (Kernel.measurable_coe _ hC) hO,
      setLIntegral_map hB (Kernel.measurable_coe _ (measurableSet_singleton _)) hO,
      setLIntegral_preimage_condDistrib hO hX.aemeasurable hC hB,
      setLIntegral_preimage_condDistrib hO hR.aemeasurable (measurableSet_singleton _) hB]
    congr 2
    ext p
    exact funext_iff.symm
  have hf := M.condDistrib_statistic_eq_weight n id x
  filter_upwards [he, hf] with w hw hw'
  apply hw.trans
  change condDistrib R O M.jointLaw w {x} = _ at hw'
  rw [hw']
  congr 1
  unfold statisticWeight
  let _ : Unique {z : Fin (n + 1) → S // id z = x} :=
    ⟨⟨⟨x, rfl⟩⟩, fun z ↦ Subtype.ext z.property⟩
  exact tsum_eq_single (⟨x, rfl⟩ : {z : Fin (n + 1) → S // id z = x}) fun b hb ↦
    False.elim (hb (Subsingleton.elim b _))

omit [Nonempty S] in
private theorem restrictEmissionSupport_jointLaw :
    M.restrictEmissionSupport.jointLaw = M.jointLaw := by
  have he : M.restrictEmissionSupport.emitKernel = M.emitKernel := by
    ext1 s
    exact M.withDensity_restrict_emissionSupport s
  have ht : M.restrictEmissionSupport.transKernel = M.transKernel := by rfl
  simp only [jointLaw, pairKernel, he, ht, restrictEmissionSupport_init]

/-- Conditional probabilities of all hidden cylinders of a fixed length, on a single
full-measure set of observed records, for an arbitrary reference measure. -/
theorem condDistrib_states_cylinder (n : ℕ) :
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2)), ∀ x : Fin (n + 1) → S,
      condDistrib (fun p : ℕ → S × Y ↦ fun t ↦ (p t).1) (fun p (i : Fin (n + 1)) ↦ (p i.val).2)
        M.jointLaw w {z | ∀ i : Fin (n + 1), z i.val = x i} =
      M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n /
        M.likelihood (fun t ↦ w (Fin.clamp t n)) n := by
  simpa only [M.restrictEmissionSupport_jointLaw, likelihood_eq_tsum_jointDensity,
    restrictEmissionSupport_jointDensity] using
    M.restrictEmissionSupport.condDistrib_states_cylinder_of_sigmaFinite n

end TauCeti.HMM
