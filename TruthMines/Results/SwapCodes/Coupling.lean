module

public import TruthMines.Results.SwapCodes.Model

/-!
# Coupling two executions

As long as one worker has the same local state, its next step with
the same private choice can only decrease the Hamming distance.
If its local states diverge, the decrease must be strict. This
uses the overwrite even on the first distinguishing access.
-/

@[expose] public section

namespace TruthMines.Results.SwapCodes

open Finset Function
open MixedHammingCodes.BinarySections

namespace Protocol

variable {n b t q : ℕ} {S C : Type} {M : Protocol n b t q S C}
  {x y : State n b t S} {i j : Fin n} {v z : Fin q}

theorem other (M : Protocol n b t q S C) (x : State n b t S)
    (e : Fin n × C) (ne : j ≠ e.1) :
    (M.step x e).pc j = x.pc j := by
  simp only [step]
  split
  · split <;> simp [ne]
  rfl

theorem permanent (h : M.result x i = some v) (e : Fin n × C) :
    M.result (M.step x e) i = some v := by
  by_cases eq : i = e.1
  · subst i
    simp [step,h]
  unfold result
  rw [other _ _ _ eq]
  exact h

theorem overwrite {l r : ℕ} (a : Fin l) (d : Fin r) (u v : Fin l → Fin r) :
    hamming (update u a d) (update v a d) + (if u a = v a then 0 else 1) =
      hamming u v := by
  unfold hamming
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ (fun j =>
    if u j = v j then (0 : ℕ) else 1) (mem_univ a)]
  simp only [update_self,↓reduceIte,add_zero]
  congr 1
  exact sum_congr rfl fun j hj => by simp [update_of_ne (mem_erase.mp hj).1]

theorem coupled (M : Protocol n b t q S C) (c : C) (same : x.pc i = y.pc i) :
    distance (M.step x (i,c)).mem (M.step y (i,c)).mem ≤ distance x.mem y.mem ∧
    ((M.step x (i,c)).pc i = (M.step y (i,c)).pc i ∨
      distance (M.step x (i,c)).mem (M.step y (i,c)).mem < distance x.mem y.mem) := by
  by_cases run : M.output i (y.pc i) = none <;> simp only [step,result,same,run,↓reduceIte]
  · cases M.next i (y.pc i) c with
    | internal => simp
    | bit a d f =>
      have h := overwrite a d x.mem.1 y.mem.1
      simp only [distance,update_self]
      by_cases e : x.mem.1 a = y.mem.1 a
      · rw [ite_eq_left e] at h
        exact ⟨by omega,.inl (congrArg f e)⟩
      rw [ite_eq_right e] at h
      exact ⟨by omega,.inr (by omega)⟩
    | trit a d f =>
      have h := overwrite a d x.mem.2 y.mem.2
      simp only [distance,update_self]
      by_cases e : x.mem.2 a = y.mem.2 a
      · rw [ite_eq_left e] at h
        exact ⟨by omega,.inl (congrArg f e)⟩
      rw [ite_eq_right e] at h
      exact ⟨by omega,.inr (by omega)⟩
  exact ⟨le_rfl,.inl trivial⟩

theorem solo_copy (M : Protocol n b t q S C) (w : List C)
    (mem : x.mem = y.mem) (same : x.pc i = y.pc i) :
    (M.solo x i w).mem = (M.solo y i w).mem ∧ (M.solo x i w).pc i = (M.solo y i w).pc i := by
  induction w generalizing x y with
  | nil => exact ⟨mem,same⟩
  | cons c w ih =>
    apply ih
    · by_cases run : M.output i (y.pc i) = none <;>
        simp only [step,result,same,mem,run,↓reduceIte]
      · split <;> rfl
    by_cases run : M.output i (y.pc i) = none <;>
      simp only [step,result,same,mem,run,↓reduceIte]
    split <;> simp

theorem untouched (M : Protocol n b t q S C) (x : State n b t S)
    (w : List C) (ne : j ≠ i) : (M.solo x i w).pc j = x.pc j := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => exact (ih (M.step x (i,c))).trans (M.other _ _ ne)

end Protocol

end TruthMines.Results.SwapCodes
