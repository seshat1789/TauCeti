import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Counting the terminal-line dimension profiles

A monotone sequence in 0,1,2 is determined by the two cuts at which zeros and
ones stop. With m preceding vertices there are (m+1)(m+2)/2 possible profiles.
-/
namespace TerminalFlags
open Finset
variable {m : ℕ}

abbrev Profile (m : ℕ) := {d : Fin m → Fin 3 // Monotone d}
abbrev Cuts (m : ℕ) := (b : Fin (m+1)) × Fin (b.val+1)

private def stops (d : Profile m) (t : Fin 3) := Finset.univ.filter fun i ↦ d.1 i < t

private theorem value_lt (d : Profile m) (t : Fin 3) (i : Fin m) :
    d.1 i < t ↔ i.val < (stops d t).card := by
  constructor
  · intro hi
    have h : Finset.Iic i ⊆ stops d t := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(d.2 (Finset.mem_Iic.mp hj)).trans_lt hi⟩
    simpa [Fin.card_Iic] using Finset.card_le_card h
  · contrapose!
    intro hi
    have h : stops d t ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hji
      exact (not_lt_of_ge (hi.trans (d.2 hji))) (Finset.mem_filter.mp hj).2
    simpa [Fin.card_Iio] using Finset.card_le_card h

private def cuts (d : Profile m) : Cuts m :=
  ⟨⟨(stops d 2).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (stops d 2))⟩,
   ⟨(stops d 1).card,Nat.lt_succ_of_le (Finset.card_le_card fun _ h ↦
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.trans (by decide : (1 : Fin 3) < 2)⟩)⟩⟩

private def profile (c : Cuts m) : Profile m :=
  ⟨fun i ↦ if i.val<c.2.val then 0 else if i.val<c.1.val then 1 else 2,by
    intro i j hij
    have := Fin.le_iff_val_le_val.mp hij
    dsimp only
    split_ifs <;> omega⟩

private theorem cut_unique {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m)
    (h : ∀ i : Fin m, i.val < x ↔ i.val < y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have := h ⟨x,by omega⟩
    simp [hxy] at this
  · exact hxy
  · have := h ⟨y,by omega⟩
    simp [hyx] at this

private theorem thresholds (c : Cuts m) (i : Fin m) :
    ((profile c).1 i < 1 ↔ i.val<c.2.val) ∧ ((profile c).1 i < 2 ↔ i.val<c.1.val) := by
  have h := c.2.isLt
  simp only [profile]
  split_ifs <;> omega

def profileEquivCuts : Profile m ≃ Cuts m where
  toFun := cuts
  invFun := profile
  left_inv d := by
    apply Subtype.ext
    funext i
    have h1 := (thresholds (cuts d) i).1.trans (value_lt d 1 i).symm
    have h2 := (thresholds (cuts d) i).2.trans (value_lt d 2 i).symm
    omega
  right_inv c := by
    have h1 : (cuts (profile c)).1.val = c.1.val :=
      cut_unique (by omega) (by omega) (fun i ↦ (value_lt (profile c) 2 i).symm.trans (thresholds c i).2)
    have h2 : (cuts (profile c)).2.val = c.2.val :=
      cut_unique (by have := (cuts (profile c)).2.isLt; omega) (by have := c.2.isLt; omega)
        (fun i ↦ (value_lt (profile c) 1 i).symm.trans (thresholds c i).1)
    rcases c with ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    generalize he : cuts (profile ⟨⟨b,hb⟩,⟨a,ha⟩⟩) = e at *
    rcases e with ⟨⟨z,hz⟩,⟨y,hy⟩⟩
    dsimp at h1 h2
    subst z
    subst y
    rfl

theorem card_profiles (m : ℕ) : Fintype.card (Profile m) = (m+1)*(m+2)/2 := by
  rw [Fintype.card_congr (profileEquivCuts (m := m)),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have twice (k : ℕ) : 2 * (∑ i : Fin k, (i.val+1)) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.mul_add,ih]
      ring
  have h : (m+1)*(m+2) = 2 * (∑ i : Fin (m+1), (i.val+1)) := (twice (m+1)).symm
  rw [h,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

#print axioms profileEquivCuts
#print axioms card_profiles
end TerminalFlags
