module

public import TruthMines.Results.CyclicTripleBasis.Digit

/-! # The order of decoding in the nonlinear block

Only the main run has carries. The delayed row at a starter determines
where decoding can begin. Whichever starter is used, we visit the main
run in increasing order.
-/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

abbrev Stage (L K : ℕ) := Fin (L + 1) ⊕ Fin (K + 1)

namespace Stage

variable {L K : ℕ}

def prev : Stage L K → Stage L K
  | .inl i => Fin.cases (.inr (Fin.last K)) (fun l => .inl l.castSucc) i
  | .inr i => Fin.cases (.inl (Fin.last L)) (fun l => .inr l.castSucc) i

lemma prev_surjective : Function.Surjective (prev (L := L) (K := K)) := by
  rintro (i | i)
  · induction i using Fin.lastCases with
    | last => exact ⟨.inr 0, by simp [prev]⟩
    | cast j => exact ⟨.inl j.succ, by simp [prev]⟩
  · induction i using Fin.lastCases with
    | last => exact ⟨.inl 0, by simp [prev]⟩
    | cast j => exact ⟨.inr j.succ, by simp [prev]⟩

def Earlier (P : Stage L K → Prop) : Stage L K → Prop
  | .inl i => ∀ j, j < i → P (.inl j)
  | .inr _ => True

lemma forward (P : Stage L K → Prop) (h : ∀ i, Earlier P i → P i) : ∀ i, P i := by
  rintro (i | i)
  · exact WellFoundedLT.induction (motive := fun j => P (.inl j)) i
      (fun j hj => h (.inl j) hj)
  · exact h (.inr i) trivial

theorem around (s : Fin (K + 1)) (P : Stage L K → Prop)
    (h : ∀ i, (P (prev i) ∨ prev i = .inr s) → Earlier P i → P i) : ∀ i, P i := by
  have hs (i : Fin (K + 1)) : s ≤ i → P (.inr i) ∨ .inr i = (Sum.inr s : Stage L K) := by
    induction i using Fin.induction with
    | zero =>
      intro hi
      right
      exact congrArg Sum.inr (le_antisymm (Fin.zero_le _) hi)
    | succ j ih =>
      intro hi
      rcases hi.eq_or_lt with he | he
      · exact Or.inr (congrArg Sum.inr he.symm)
      · left
        apply h (.inr j.succ) _ trivial
        simp only [prev, Fin.cases_succ]
        exact ih (by simpa [Fin.lt_def, Fin.le_def] using he)
  have hm (i : Fin (L + 1)) : P (.inl i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply h (.inl i) _ ih
      cases i using Fin.cases with
      | zero => simpa [prev] using hs (Fin.last K) (Fin.le_last _)
      | succ j =>
        simp only [prev, Fin.cases_succ]
        exact Or.inl (ih j.castSucc Fin.castSucc_lt_succ)
  rintro (i | i)
  · exact hm i
  · induction i using Fin.induction with
    | zero =>
      apply h (.inr 0) _ trivial
      simp only [prev, Fin.cases_zero]
      exact Or.inl (hm _)
    | succ j ih =>
      apply h (.inr j.succ) _ trivial
      simp only [prev, Fin.cases_succ]
      exact Or.inl ih

end Stage

end TruthMines.Results.CyclicTripleBasis
