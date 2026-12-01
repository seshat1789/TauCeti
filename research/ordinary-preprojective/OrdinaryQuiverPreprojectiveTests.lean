import OrdinaryQuiverPreprojective
import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
import Mathlib.Algebra.Field.ZMod

open OrdinaryPreprojective TauCeti TauCeti.Quiver

private theorem connected_kronecker (n : ℕ) [NeZero n] : (underlyingGraph (Kronecker (Fin n))).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨.src, ?_⟩
  intro i
  cases i with
  | src => exact .refl _
  | tgt => exact (underlyingGraph_adj_of_hom (show (Kronecker.src : Kronecker (Fin n)) ⟶ .tgt from (0 : Fin n)) Kronecker.src_ne_tgt).reachable

example (k : Type*) [Field k] :
    FiniteDimensional k (preprojectiveAlgebra k (Kronecker (Fin 1))) :=
  (finite_iff_posDef k (connected_kronecker 1)).mpr (Kronecker.titsForm_posDef (by simp))

example (k : Type*) [Field k] :
    ¬ FiniteDimensional k (preprojectiveAlgebra k (Kronecker (Fin 2))) := by
  intro hf
  have := Kronecker.titsForm_posDef_iff.mp ((finite_iff_posDef k (connected_kronecker 2)).mp hf)
  simp at this

section
local instance : _root_.Quiver Unit where Hom _ _ := Fin 1
local instance (i j : Unit) : Fintype (i ⟶ j) := inferInstanceAs (Fintype (Fin 1))

example : ¬ FiniteDimensional (ZMod 2) (preprojectiveAlgebra (ZMod 2) Unit) := by
  intro hf
  have hc : (underlyingGraph Unit).Connected := ⟨fun _ _ ↦ by apply SimpleGraph.Reachable.rfl⟩
  have he := isEmpty_hom_self_of_titsForm_posDef Unit ((finite_iff_posDef (ZMod 2) hc).mp hf) ()
  exact he.false (show (() : Unit) ⟶ () from (0 : Fin 1))

end

#print axioms OrdinaryPreprojective.map_relator
#print axioms OrdinaryPreprojective.presentationEquiv
#print axioms OrdinaryPreprojective.finite_iff_posDef
