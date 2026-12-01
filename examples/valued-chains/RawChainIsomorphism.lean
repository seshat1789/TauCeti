import ChainSplitting
import FlagProfiles

/-!
# Isomorphism classes in the nonzero-terminal family

The terminal division-algebra line can be any one-dimensional space, so the
criterion allows a field-linear change of basis at the terminal vertex as well
as independent isomorphisms at the preceding base-field vertices.
-/
namespace TerminalFlags
open Module
variable {K L T U : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [AddCommGroup T] [Module K T] [Module L T] [IsScalarTower K L T]
  [AddCommGroup U] [Module K U] [Module L U] [IsScalarTower K L U]
  {m : ℕ} {V W : Fin m → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

structure RawIso (L : Type*) [Field L] [Module L T] [Module L U]
    (f : RawChain K T V) (g : RawChain K U W) where
  terminal : T ≃ₗ[L] U
  node : ∀ i, V i ≃ₗ[K] W i
  comm_term : ∀ i x, g.into i (node i x) = terminal (f.into i x)
  comm_arrows : ∀ {i j : Fin m} (h : i ≤ j) x,
    node j (f.forward h x) = g.forward h (node i x)

private def asLine (f : RawChain K T V) (hinj : ∀ i, Function.Injective (f.into i))
    (e : T ≃ₗ[L] L) : Chain K L V where
  into i := (e.restrictScalars K).toLinearMap.comp (f.into i)
  injective i := e.injective.comp (hinj i)
  forward h := f.forward h
  compat h x := congrArg e (f.compat h x)

theorem rawIso_iff_finrank_of_terminal_lines (f : RawChain K T V) (g : RawChain K U W)
    (degree : finrank K L = 2) (ht : finrank L T = 1) (hu : finrank L U = 1)
    (hf : ∀ i, Function.Injective (f.into i)) (hg : ∀ i, Function.Injective (g.into i)) :
    Nonempty (RawIso L f g) ↔ ∀ i, finrank K (V i) = finrank K (W i) := by
  refine ⟨fun ⟨a⟩ i ↦ (a.node i).finrank_eq,fun dims ↦ ?_⟩
  obtain ⟨t⟩ := nonempty_linearEquiv_of_finrank_eq_one ht
  obtain ⟨u⟩ := nonempty_linearEquiv_of_finrank_eq_one hu
  obtain ⟨a⟩ := (chainIso_iff_finrank (asLine f hf t.symm) (asLine g hg u.symm) degree).2 dims
  refine ⟨⟨t.symm.trans (a.last.trans u),a.atVertex,?_,a.atArrow⟩⟩
  intro i x
  have h : u.symm (g.into i (a.atVertex i x)) = a.last (t.symm (f.into i x)) := a.atLast i x
  exact u.symm.injective (by simpa using h)

/-- Combinatorial types for the whole chain: an interval among the m ordinary
vertices, or a terminal line with two weakly ordered cut positions among m vertices. -/
abbrev ChainShape (m : ℕ) := ((b : Fin m) × Fin (b.val+1)) ⊕ Cuts m

theorem card_chain_shapes (m : ℕ) : Fintype.card (ChainShape m) = (m+1)^2 := by
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum (k : ℕ) : 2 * (∑ i : Fin k, (i.val+1)) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.mul_add,ih]
      ring
  have h : 2 * ((∑ i : Fin m, (i.val+1)) + ∑ i : Fin (m+1), (i.val+1)) = 2*(m+1)^2 := by
    rw [Nat.mul_add,hsum,hsum]
    ring
  omega

#print axioms rawIso_iff_finrank_of_terminal_lines
#print axioms card_chain_shapes
end TerminalFlags
