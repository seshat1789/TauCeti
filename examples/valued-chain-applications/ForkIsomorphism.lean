import ForkSink
import RawChainIsomorphism
namespace ValuedFork
open LinearMap Module TerminalFlags
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
 {A B C D T U : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
 [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
 [AddCommGroup T] [Module K T] [Module L T] [IsScalarTower K L T] [FiniteDimensional L T] [Nontrivial T]
 [AddCommGroup U] [Module K U] [Module L U] [IsScalarTower K L U] [FiniteDimensional L U] [Nontrivial U]

structure ForkIso (L : Type*) [Field L] [Module L T] [Module L U]
    (f : B →ₗ[K] A) (t : B →ₗ[K] T) (g : D →ₗ[K] C) (u : D →ₗ[K] U) where
  sink : A ≃ₗ[K] C
  mid : B ≃ₗ[K] D
  term : T ≃ₗ[L] U
  left_sq : ∀ x, sink (f x) = g (mid x)
  right_sq : ∀ x, term (t x) = u (mid x)

/-- Among indecomposable forks having nonzero terminals, the dimensions of
both ordinary vertices are a complete isomorphism invariant. -/
theorem forkIso_iff (f : B →ₗ[K] A) (t : B →ₗ[K] T) (g : D →ₗ[K] C) (u : D →ₗ[K] U)
    (h1 : ForkIndecomp L f t) (h2 : ForkIndecomp L g u) :
    Nonempty (ForkIso L f t g u) ↔ finrank K A = finrank K C ∧ finrank K B = finrank K D := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.sink.finrank_eq,e.mid.finrank_eq⟩,fun ⟨da,db⟩ ↦ ?_⟩
  obtain ⟨sf,it,ht⟩ := (fork_indecomp_iff f t).1 h1
  obtain ⟨sg,iu,hu⟩ := (fork_indecomp_iff g u).1 h2
  let : FiniteDimensional K T := Module.Finite.trans L T
  let : FiniteDimensional K U := Module.Finite.trans L U
  let : FiniteDimensional K B := FiniteDimensional.of_injective t it
  let : FiniteDimensional K D := FiniteDimensional.of_injective u iu
  have dk : finrank K (ker f) = finrank K (ker g) := by
    have d1 := f.finrank_range_add_finrank_ker
    have d2 := g.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr sf,finrank_top] at d1
    rw [range_eq_top.mpr sg,finrank_top] at d2
    omega
  let F := pairChain (ker f).subtype t
  let G := pairChain (ker g).subtype u
  obtain ⟨e⟩ := (rawIso_iff_finrank_of_terminal_lines F G (Algebra.IsQuadraticExtension.finrank_eq_two K L)
    ht hu (fun i ↦ by fin_cases i; exact it.comp Subtype.val_injective;exact it)
    (fun i ↦ by fin_cases i;exact iu.comp Subtype.val_injective;exact iu)).2 (fun i ↦ by fin_cases i;exact dk;exact db)
  let m : B ≃ₗ[K] D := e.node 1
  let k : ker f ≃ₗ[K] ker g := e.node 0
  have sq (x : ker f) : m x = (k x : D) := e.comm_arrows (show (0 : Fin 2) ≤ 1 by decide) x
  have hk : (ker f).map m.toLinearMap = ker g := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (sq ⟨y,hy⟩).symm ▸ (k ⟨y,hy⟩).property
    · intro hx
      let y := k.symm ⟨x,hx⟩
      exact ⟨y,y.property,(sq y).trans (congrArg Subtype.val (k.apply_symm_apply _))⟩
  let q := Submodule.Quotient.equiv _ _ m hk
  let a := ((f.quotKerEquivOfSurjective sf).symm.trans q).trans (g.quotKerEquivOfSurjective sg)
  refine ⟨⟨a,m,e.terminal,?_,fun x ↦ (e.comm_term 1 x).symm⟩⟩
  intro x
  change g.quotKerEquivOfSurjective sg (q ((f.quotKerEquivOfSurjective sf).symm
    (f.quotKerEquivOfSurjective sf (Submodule.Quotient.mk x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

#print axioms forkIso_iff
end ValuedFork
