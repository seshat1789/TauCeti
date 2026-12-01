import SuccessorColumns
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.SimpleModule.Basic
namespace TerminalChainAlgebra
open scoped Matrix
open LinearMap
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
local notation "R" => Ring K L n

def columnGenerator (i : Vertex n) : column K L n i :=
  ⟨unitPath K L n (le_refl i),unitPath_comp K L n (le_refl i) (le_refl i)⟩

theorem submodule_eq_top_of_head_ne_zero (i : Vertex n) (S : Submodule R (column K L n i))
    {x : column K L n i} (hx : x ∈ S) (hne : x.val.val i i ≠ 0) : S = ⊤ := by
  let c := x.val.val i i
  have hc (hi : i ≠ Fin.last n) : c⁻¹ ∈ (⊥ : Subalgebra K L) := by
    obtain ⟨a,ha⟩ := Algebra.mem_bot.mp (x.val.property.2 i i hi)
    change (x.val.val i i)⁻¹ ∈ _
    rw [← ha,← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  let r := entry K L n i i le_rfl c⁻¹ hc
  have hgen : r • x = columnGenerator K L n i := by
    apply Subtype.ext
    apply Subtype.ext
    ext a b
    change (Matrix.single i i c⁻¹ * x.val.val : Matrix (Vertex n) (Vertex n) L) a b = Matrix.single i i 1 a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp [c,hne]
      · simp [column_eq_zero_off K L n i x i b hb,Ne.symm hb]
    · simp [ha,Ne.symm ha]
  have he := hgen ▸ S.smul_mem r hx
  apply top_unique
  intro y _
  exact (show y.val • columnGenerator K L n i = y from Subtype.ext y.property) ▸ S.smul_mem y.val he

theorem le_successor_of_ne_top (i : Fin n) (S : Submodule R (column K L n i.castSucc)) (h : S ≠ ⊤) :
    S ≤ range (successorMap K L n i) := by
  intro x hx
  apply (mem_range_successor_iff K L n i x).2
  exact by_contra fun hn ↦ h (submodule_eq_top_of_head_ne_zero K L n _ S hx hn)

theorem successor_isCoatom (i : Fin n) : IsCoatom (range (successorMap K L n i)) := by
  constructor
  · intro h
    have mem : columnGenerator K L n i.castSucc ∈ range (successorMap K L n i) := h ▸ Submodule.mem_top
    have hn := (mem_range_successor_iff K L n i _).1 mem
    change Matrix.single i.castSucc i.castSucc (1 : L) i.castSucc i.castSucc = 0 at hn
    simp at hn
  · intro S h
    exact by_contra fun hn ↦ (not_le_of_gt h) (le_successor_of_ne_top K L n i S hn)

set_option backward.isDefEq.respectTransparency false in
/-- The displayed projectives give a short exact projective resolution of the simple head. -/
theorem exact_simple_resolution (i : Fin n) :
    Function.Injective (successorMap K L n i) ∧
    Function.Exact (successorMap K L n i) (Submodule.mkQ («R» := R) (M := column K L n i.castSucc) (range (successorMap K L n i))) ∧
    Function.Surjective (Submodule.mkQ («R» := R) (M := column K L n i.castSucc) (range (successorMap K L n i))) := by
  refine ⟨successorMap_injective K L n i,?_,Submodule.mkQ_surjective _⟩
  intro x
  exact Submodule.Quotient.mk_eq_zero _

#print axioms successor_isCoatom
#print axioms exact_simple_resolution
end TerminalChainAlgebra
