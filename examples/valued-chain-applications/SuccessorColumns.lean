import ModuleCorners
import Mathlib.Algebra.Module.Projective
open scoped Matrix
namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
local notation "R" => Ring K L n

/-- The left ideal R e_i as the elements fixed by right multiplication by e_i. -/
def column (i : Vertex n) : Submodule R R where
  carrier := {x | x * unitPath K L n (le_refl i) = x}
  zero_mem' := zero_mul _
  add_mem' {x y} hx hy := (add_mul x y _).trans (congrArg₂ (·+·) hx hy)
  smul_mem' r x hx := (mul_assoc r x _).trans (congrArg (r*·) hx)

def projectColumn (i : Vertex n) : R →ₗ[R] column K L n i where
  toFun x := ⟨x * unitPath K L n (le_refl i),by
    change _ * _ * _ = _
    rw [mul_assoc,unitPath_comp]⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' r x := Subtype.ext (mul_assoc _ _ _)

instance column_projective (i : Vertex n) : Module.Projective R (column K L n i) :=
  Module.Projective.of_split (column K L n i).subtype (projectColumn K L n i)
    (LinearMap.ext fun x ↦ Subtype.ext x.property)

theorem column_eq_zero_off (i : Vertex n) (x : column K L n i) (a b : Vertex n) (hb : b ≠ i) :
    x.val.val a b = 0 := by
  have he := congrArg (fun z : R ↦ z.val a b) x.property
  exact he.symm.trans (Matrix.mul_single_apply_of_ne (1 : L) i i a b hb _)

/-- Right multiplication by the length-one path from i to i+1. -/
def successorMap (i : Fin n) : column K L n i.succ →ₗ[R] column K L n i.castSucc where
  toFun x := ⟨x.val * unitPath K L n (Fin.castSucc_le_succ i),by
    change _ * _ * _ = _
    rw [mul_assoc,unitPath_comp]⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' r x := Subtype.ext (mul_assoc _ _ _)

theorem successorMap_apply (i : Fin n) (x : column K L n i.succ) (a : Vertex n) :
    (successorMap K L n i x).val.val a i.castSucc = x.val.val a i.succ := by
  change (x.val.val * Matrix.single i.succ i.castSucc (1 : L) : Matrix (Vertex n) (Vertex n) L) a i.castSucc = _
  simp

theorem successorMap_injective (i : Fin n) : Function.Injective (successorMap K L n i) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  ext a b
  by_cases hb : b = i.succ
  · subst b
    simpa only [successorMap_apply] using congrArg (fun z : column K L n i.castSucc ↦ z.val.val a i.castSucc) he
  · rw [column_eq_zero_off K L n _ x a b hb,column_eq_zero_off K L n _ y a b hb]

/-- At each ordinary head, the image of the successor column is precisely the
vectors with zero head entry, including when the successor is the extension vertex. -/
theorem mem_range_successor_iff (i : Fin n) (x : column K L n i.castSucc) :
    x ∈ LinearMap.range (successorMap K L n i) ↔ x.val.val i.castSucc i.castSucc = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [successorMap_apply]
    exact y.val.property.1 _ _ Fin.castSucc_lt_succ
  · intro hx
    let m : Matrix (Vertex n) (Vertex n) L := fun a b ↦ if b = i.succ then x.val.val a i.castSucc else 0
    have hm : m ∈ pathAlgebra K L n := by
      constructor
      · intro a b hab
        by_cases hb : b = i.succ
        · subst b
          by_cases ha : a = i.castSucc
          · simpa [m,ha] using hx
          · have hlt : a < i.castSucc := by
              change a.val < i.val
              have hh : a.val < i.val+1 := hab
              have hn : a.val ≠ i.val := fun h ↦ ha (Fin.ext h)
              omega
            simpa [m] using x.val.property.1 _ _ hlt
        · simp [m,hb]
      · intro a b ha
        by_cases hb : b = i.succ
        · simpa [m,hb] using x.val.property.2 a i.castSucc ha
        · simp [m,hb]
    let y : R := ⟨m,hm⟩
    have hy : y ∈ column K L n i.succ := by
      apply Subtype.ext
      ext a b
      by_cases hb : b = i.succ
      · subst b
        change (m * Matrix.single i.succ i.succ (1 : L) : Matrix (Vertex n) (Vertex n) L) a i.succ = m a i.succ
        simp
      · exact (Matrix.mul_single_apply_of_ne (1 : L) i.succ i.succ a b hb m).trans (by change 0 = m a b; simp [m,hb])
    refine ⟨⟨y,hy⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext a b
    by_cases hb : b = i.castSucc
    · subst b
      rw [successorMap_apply]
      simp [y,m]
    · exact (column_eq_zero_off K L n _ _ a b hb).trans (column_eq_zero_off K L n _ x a b hb).symm

noncomputable def successorEquiv (i : Fin n) :
    column K L n i.succ ≃ₗ[R] LinearMap.range (successorMap K L n i) :=
  LinearEquiv.ofInjective _ (successorMap_injective K L n i)

#print axioms column_projective
#print axioms mem_range_successor_iff
end TerminalChainAlgebra
