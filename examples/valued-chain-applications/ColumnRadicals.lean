import ProjectiveResolution
namespace TerminalChainAlgebra
open LinearMap
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
local notation "R" => Ring K L n

theorem columnGenerator_ne_zero (i : Vertex n) : columnGenerator K L n i ≠ 0 := by
  intro h
  have he := congrArg (fun x : column K L n i ↦ x.val.val i i) h
  change Matrix.single i i (1 : L) i i = 0 at he
  simp at he

/-- The projective at the terminal field is already simple: its only possible
nonzero entry is its diagonal coefficient, and any such element generates. -/
theorem terminal_submodule_dichotomy (S : Submodule R (column K L n (Fin.last n))) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases he : ∃ x ∈ S, (x : column K L n (Fin.last n)).val.val (Fin.last n) (Fin.last n) ≠ 0
  · obtain ⟨x,hx,hn⟩ := he
    exact Or.inr (submodule_eq_top_of_head_ne_zero K L n _ S hx hn)
  · left
    apply bot_unique
    intro x hx
    change x = 0
    apply Subtype.ext
    apply Subtype.ext
    ext a b
    change x.val.val a b = 0
    by_cases hb : b = Fin.last n
    · subst b
      by_cases ha : a = Fin.last n
      · subst a
        exact by_contra fun hn ↦ he ⟨x,hx,hn⟩
      · exact x.val.property.1 _ _ (lt_of_le_of_ne (Fin.le_last _) ha)
    · exact column_eq_zero_off K L n _ x a b hb

/-- The unique maximal submodule at an ordinary head is its module radical. -/
theorem ordinary_radical (i : Fin n) :
    sInf {S : Submodule R (column K L n i.castSucc) | IsCoatom S} =
      range (successorMap K L n i) := by
  apply le_antisymm (sInf_le (successor_isCoatom K L n i))
  refine le_sInf fun S hS ↦ ?_
  have hi := successor_isCoatom K L n i
  have hs : IsCoatom S := hS
  have hle := le_successor_of_ne_top K L n i S hs.1
  rcases hle.eq_or_lt with he | hlt
  · exact he.ge
  · exact (hi.1 (hs.2 _ hlt)).elim

#print axioms columnGenerator_ne_zero
#print axioms terminal_submodule_dichotomy
#print axioms ordinary_radical
end TerminalChainAlgebra
