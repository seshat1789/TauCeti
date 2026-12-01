import ChainSplittingClassification

namespace TerminalFlags.RawChain
open LinearMap
variable (K : Type*) [Field K]

private def projection : K × K →ₗ[K] K × K := (fst K K K).prod 0

/-- Two base-field planes with a rank-one connecting arrow, followed by the
first-coordinate map to the terminal field. -/
private def planes : RawChain K K (fun _ : Fin 2 ↦ K × K) where
  into _ := fst K K K
  forward {i j} _ := if i = j then LinearMap.id else projection K
  compat {i j} _ x := by by_cases h : i = j <;> simp [h,projection]
  forward_refl _ _ := by simp
  forward_trans {i j k} h h' x := by
    by_cases e : i = j
    · subst j; simp
    by_cases e' : j = k
    · subst k; simp
    have ne : i ≠ k := fun he ↦ e (le_antisymm h (he ▸ h'))
    simp [e,e',ne,projection]

example : ¬ (planes K).ValuedIndecomp K := by
  intro hi
  have inj := (planes K).injective_of_valuedIndecomp K hi 0
  have eq := inj (show ((planes K).into 0) (0,1) = ((planes K).into 0) (0,0) from rfl)
  exact one_ne_zero (congrArg Prod.snd eq)

example : ∃ (e : ∀ i, (K × K) ≃ₗ[K] ker ((planes K).into i) × range ((planes K).into i)),
    ∀ x, e 1 (projection K x) = ((planes K).kerForward (show (0 : Fin 2) ≤ 1 by decide) (e 0 x).1,
      (planes K).inc (show (0 : Fin 2) ≤ 1 by decide) (e 0 x).2) := by
  obtain ⟨e,_,h⟩ := (planes K).exists_split
  exact ⟨e,h (show (0 : Fin 2) ≤ 1 by decide)⟩

end TerminalFlags.RawChain
