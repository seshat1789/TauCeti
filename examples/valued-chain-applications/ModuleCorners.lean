import PathAlgebra

namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)

local notation "last" => Fin.last n

def terminalScalar (c : L) : Ring K L n := entry K L n last last le_rfl c (by simp)

theorem scalar_mul (c d : L) :
    terminalScalar K L n c * terminalScalar K L n d = terminalScalar K L n (c*d) := by
  apply Subtype.ext
  exact Matrix.single_mul_single_same _ _ _ _ _

theorem scalar_add (c d : L) :
    terminalScalar K L n (c+d) = terminalScalar K L n c + terminalScalar K L n d := by
  apply Subtype.ext
  exact Matrix.single_add _ _ _ _

theorem scalar_base (r : K) (c : L) :
    algebraMap K (Ring K L n) r * terminalScalar K L n c = terminalScalar K L n (r • c) := by
  apply Subtype.ext
  change algebraMap K (Matrix (Vertex n) (Vertex n) L) r * Matrix.single last last c = _
  rw [← Algebra.smul_def, Matrix.smul_single]
  rfl

variable (M : Type*) [AddCommGroup M] [Module (Ring K L n) M] [Module K M] [IsScalarTower K (Ring K L n) M]

def corner (i : Vertex n) : Submodule K M where
  carrier := {x | unitPath K L n (le_refl i) • x = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := (smul_add _ x y).trans (congrArg₂ (·+·) hx hy)
  smul_mem' r x hx := ((Algebra.lsmul K K M _).map_smul r x).trans (congrArg (r • ·) hx)

def cornerMap {i j : Vertex n} (h : i ≤ j) :
    corner K L n M i →ₗ[K] corner K L n M j where
  toFun x := ⟨unitPath K L n h • (x : M), by
    change unitPath K L n (le_refl j) • (unitPath K L n h • (x:M)) = _
    rw [← mul_smul,unitPath_comp]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' r x := Subtype.ext ((Algebra.lsmul K K M _).map_smul r (x:M))

instance terminalModule : Module L (corner K L n M last) where
  smul c x := ⟨terminalScalar K L n c • (x : M), by
    change terminalScalar K L n 1 • (terminalScalar K L n c • (x:M)) = _
    rw [← mul_smul,scalar_mul,one_mul]⟩
  one_smul x := Subtype.ext x.property
  mul_smul c d x := Subtype.ext (by
    change terminalScalar K L n (c*d) • (x:M) = _
    rw [← scalar_mul,mul_smul]; rfl)
  smul_zero c := Subtype.ext (smul_zero _)
  smul_add c x y := Subtype.ext (smul_add _ _ _)
  add_smul c d x := Subtype.ext (by
    change terminalScalar K L n (c+d) • (x:M) = _
    rw [scalar_add,add_smul]; rfl)
  zero_smul x := Subtype.ext (by
    have hz : terminalScalar K L n 0 = 0 := Subtype.ext (Matrix.single_zero _ _)
    change terminalScalar K L n 0 • (x:M) = 0
    rw [hz,zero_smul])

instance terminalTower : IsScalarTower K L (corner K L n M last) where
  smul_assoc r c x := Subtype.ext (by
    change terminalScalar K L n (r • c) • (x:M) = r • (terminalScalar K L n c • (x:M))
    rw [← scalar_base,mul_smul,IsScalarTower.algebraMap_smul])

/-- The diagonal corners of any left module and multiplication by the paths form exactly the
forward-oriented raw chain used in the classification. -/
def moduleChain : TerminalFlags.RawChain K (corner K L n M last)
    (fun i : Fin n ↦ corner K L n M i.castSucc) where
  into i := cornerMap K L n M (Fin.le_last i.castSucc)
  forward h := cornerMap K L n M (Fin.castSucc_le_castSucc_iff.mpr h)
  compat _ x := Subtype.ext (by
    change unitPath K L n _ • (unitPath K L n _ • (x:M)) = _
    rw [← mul_smul,unitPath_comp]; rfl)
  forward_refl _ x := Subtype.ext x.property
  forward_trans _ _ x := Subtype.ext (by
    change unitPath K L n _ • (unitPath K L n _ • (x:M)) = _
    rw [← mul_smul,unitPath_comp]; rfl)

end TerminalChainAlgebra

