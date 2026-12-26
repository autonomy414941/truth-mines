module

public import TruthMines.Results.BlackwellFeedback.Rates
public import TruthMines.Results.BlackwellPerfect.Capacity

/-!
# Zero-error feedback achievability

Repeating a single perfect code gives unbounded lengths with no
error and the same rate. We use the existing fixed-length definition
of symmetric zero-error capacity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

theorem Realized.achievable {r : ℝ} (h : Realized r) : ZeroErrorAchievable r := by
  obtain ⟨l,a,hl,ha,hr,hx⟩ := h
  let : NeZero a := ⟨ha.ne'⟩
  intro ε hε n
  let A := Word (Fin a) n
  have hn := Fintype.card_pos (α := A)
  let : NeZero (Fintype.card A) := ⟨hn.ne'⟩
  have ht := (hx.repeat n).relabel (Fintype.equivFin A).symm.toEmbedding
  have hm : (r-ε) * (↑(n*l : ℕ) : ℝ) * log 2 ≤ log (Fintype.card A) := by
    simp only [A,Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,Nat.cast_mul]
    have hp : 0 ≤ ε * (n:ℝ) * l * log 2 := mul_nonneg (by positivity) (log_pos (by norm_num)).le
    linarith only [hp,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨_,_,_,Nat.le_mul_of_pos_right _ hl,hn,hn,hm,hm,_,_,ht,fun _ _ ↦ ⟨rfl,rfl⟩⟩

theorem feedback_achievable : ZeroErrorAchievable 0.5972 := realized.achievable

theorem feedback_lower : 0.5972 ≤ zeroErrorCapacity :=
  le_csSup (s := {r | ZeroErrorAchievable r})
    (show BddAbove {r | ZeroErrorAchievable r} from ⟨0.623,fun _ h ↦ ZeroErrorAchievable.le h⟩)
    feedback_achievable


end TruthMines.BMC.Feedback
