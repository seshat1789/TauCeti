import CompleteLifting

/-! # Eventual stabilization makes a nilpotent ideal complete -/

namespace HochschildLift

universe u v
variable {K : Type v} [CommRing K] {A : Type u} [Ring A] [Algebra K A]

/-- The diagonal map from the ring to its compatible power residues. -/
def toCompatibleResidues (I : Ideal A) [I.IsTwoSided] (a : A) :
    {x : (n : ℕ) → A ⧸ I ^ (n + 1) //
      ∀ n, powerTransition (K := K) I n (x (n + 1)) = x n} :=
  ⟨fun n ↦ Ideal.Quotient.mk (I ^ (n + 1)) a, fun _ ↦ rfl⟩

theorem completePowerQuotients_iff_bijective (I : Ideal A) [I.IsTwoSided] :
    CompletePowerQuotients K I ↔ Function.Bijective (toCompatibleResidues (K := K) I) := by
  constructor
  · intro h
    refine ⟨fun {a b} hab ↦ ?_, fun x ↦ ?_⟩
    · exact (h _ (toCompatibleResidues (K := K) I b).property).unique
        (fun n ↦ congrFun (congrArg Subtype.val hab) n) (fun _ ↦ rfl)
    · obtain ⟨a, ha⟩ := (h x.val x.property).exists
      exact ⟨a, Subtype.ext (funext ha)⟩
  · intro h x hx
    obtain ⟨a, ha⟩ := h.surjective ⟨x, hx⟩
    refine ⟨a, fun n ↦ congrFun (congrArg Subtype.val ha) n, fun b hb ↦ h.injective ?_⟩
    exact (Subtype.ext (funext hb)).trans ha.symm

theorem residue_of_le (I : Ideal A) [I.IsTwoSided] (x : (n : ℕ) → A ⧸ I ^ (n + 1))
    (hx : ∀ n, powerTransition (K := K) I n (x (n + 1)) = x n)
    {m n : ℕ} (hmn : m ≤ n) {a : A} (ha : Ideal.Quotient.mk (I ^ (n + 1)) a = x n) :
    Ideal.Quotient.mk (I ^ (m + 1)) a = x m := by
  induction n, hmn using Nat.le_induction with
  | base => exact ha
  | succ n _ ih =>
    apply ih
    rw [← hx n, ← ha]
    rfl

theorem completePowerQuotients_of_nilpotent (I : Ideal A) [I.IsTwoSided] (hn : IsNilpotent I) :
    CompletePowerQuotients K I := by
  obtain ⟨N, hN⟩ := hn
  have hb : I ^ (N + 1) = ⊥ :=
    le_antisymm ((Ideal.pow_le_pow_right (Nat.le_succ N)).trans hN.le) bot_le
  have hi := ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr hb).injective
  intro x hx
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x N)
  refine ⟨a, fun n ↦ ?_, fun b hb ↦ hi ((hb N).trans ha.symm)⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x (max n N))
  have he : b = a := hi ((residue_of_le I x hx (le_max_right n N) hb).trans ha.symm)
  exact he ▸ residue_of_le I x hx (le_max_left n N) hb

end HochschildLift
