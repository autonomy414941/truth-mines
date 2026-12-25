module

public import TruthMines.Results.BinarySinkReset.Access
import Mathlib.Tactic.FinCases
public import TruthMines.Results.BinarySinkReset.Corridor

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset

variable {m : ℕ}

private lemma core_reach (m : ℕ) (i : Fin 8) :
    ∃ w, (engine m).eval (core i) w = none := by
  fin_cases i
  · exact ⟨[false],rfl⟩
  · exact ⟨[true,false],rfl⟩
  · exact ⟨[true,true,false],rfl⟩
  · exact ⟨[true,true,true,false],rfl⟩
  · exact ⟨[true,true,true,false,true,true,false],rfl⟩
  · exact ⟨[true,true,false,true,true,false],rfl⟩
  · exact ⟨[false,true,true,false],rfl⟩
  exact ⟨[true,false,true,true,false],rfl⟩

private lemma track_reach (i : Fin (m+1)) :
    ∃ w, (engine m).eval (track i) w = none := by
  by_cases h : i.val < m
  · obtain ⟨w,hw⟩ := track_reach ⟨i.val+1,by omega⟩
    exact ⟨false::w,by rw [Automaton.eval_cons,track_shift i h,hw]⟩
  have he : (engine m).step (track i) false = core 4 := by simp [engine,track,shift,h]
  obtain ⟨w,hw⟩ := core_reach m 4
  exact ⟨false::w,by rw [Automaton.eval_cons,he,hw]⟩
termination_by m - i.val
decreasing_by omega

lemma resettable (m k : ℕ) : ((engine m).machine k).IsSynchronizing := by
  apply Body.synchronizes
  rintro (_|i|i)
  · exact ⟨[],rfl⟩
  · exact core_reach m i
  exact track_reach i

end TruthMines.Results.BinarySinkReset
