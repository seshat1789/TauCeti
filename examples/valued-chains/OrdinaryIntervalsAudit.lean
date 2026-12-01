import OrdinaryIntervalsModel
import Mathlib.Analysis.Complex.Basic

open TerminalFlags

private def singletonMiddle : IntervalEnds 3 := ⟨(1,1), by decide⟩
private def whole : IntervalEnds 3 := ⟨(0,2), by decide⟩

example : (ordinaryChain ℝ ℂ singletonMiddle).ValuedIndecomp ℂ := ordinaryChain_indecomp _ _ _
example : ¬ Nonempty (RawIso ℂ (ordinaryChain ℝ ℂ singletonMiddle) (ordinaryChain ℝ ℂ whole)) := by
  rw [ordinaryChain_iso_iff]
  decide

example : (ordinarySpace ℝ singletonMiddle 0) = ⊥ := rfl
example : (ordinarySpace ℝ singletonMiddle 1) = ⊤ := rfl
example : (ordinarySpace ℝ singletonMiddle 2) = ⊥ := rfl
example : Fintype.card (IntervalEnds 0) = 0 := by rw [card_ordinary_intervals]
example : Fintype.card (IntervalEnds 5) = 15 := by rw [card_ordinary_intervals]
#print axioms TerminalFlags.card_ordinary_intervals
#print axioms TerminalFlags.ordinaryChain_indecomp
#print axioms TerminalFlags.ordinaryChain_iso_iff
