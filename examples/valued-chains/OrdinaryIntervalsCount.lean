import OrdinaryIntervals
import Mathlib.Algebra.BigOperators.Intervals

namespace TerminalFlags

variable {K : Type*} [Field K] {n : ℕ} {M : Fin n → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  {F : ∀ {i j : Fin n}, i ≤ j → M i →ₗ[K] M j} {a b c d : Fin n}

theorem OrdinaryInterval.support_iff (I : OrdinaryInterval F a b) (i : Fin n) :
    (∃ x : M i, x ≠ 0) ↔ a ≤ i ∧ i ≤ b := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra h
    exact hx (I.outside i h x)
  · rintro ⟨ha,hb⟩
    exact ⟨_, I.nonzero i ha hb⟩

theorem OrdinaryInterval.endpoints_unique (I : OrdinaryInterval F a b) (J : OrdinaryInterval F c d) :
    a = c ∧ b = d := by
  have h (i) := (I.support_iff i).symm.trans (J.support_iff i)
  exact ⟨le_antisymm ((h c).2 ⟨le_rfl,J.ordered⟩).1 ((h a).1 ⟨le_rfl,I.ordered⟩).1,
    le_antisymm ((h b).1 ⟨I.ordered,le_rfl⟩).2 ((h d).2 ⟨J.ordered,le_rfl⟩).2⟩

/-- Number of nonempty inclusive intervals in a chain of n vertices. -/
theorem card_ordinary_intervals (n : ℕ) :
    Fintype.card {ab : Fin n × Fin n // ab.1 ≤ ab.2} = n * (n + 1) / 2 := by
  let e : {ab : Fin n × Fin n // ab.1 ≤ ab.2} ≃ (Σ b : Fin n, Fin (b.val+1)) :=
    { toFun := fun ⟨⟨a,b⟩,h⟩ ↦ ⟨b, ⟨a.val, Nat.lt_succ_of_le h⟩⟩
      invFun := fun ⟨b,i⟩ ↦ ⟨⟨⟨i.val, lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) b.isLt⟩, b⟩,
        Nat.le_of_lt_succ i.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) n]
  have h := Finset.sum_range_id (n+1)
  rw [Finset.sum_range_succ' _ n] at h
  simpa [Nat.mul_comm] using h

end TerminalFlags

