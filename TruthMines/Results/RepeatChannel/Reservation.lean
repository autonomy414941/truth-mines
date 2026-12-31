module

public import TruthMines.Results.RepeatChannel.SourcePairs

/-!
# Using survivors on the opposite side of a deletion

Each revealed symbol can exclude itself for K more slots. At a missing
position count the exclusions still available after conditioning on the
following K letters. A coincident exclusion costs at most K credits.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ}

abbrev Counters (q : ℕ) := Fin q → ℕ

def tick (w : Counters q) : Counters q := fun b => w b - 1

def setFor (w : Counters q) (a : Fin q) (k : ℕ) : Counters q :=
  fun b => if b = a then k else w b

def allowed (w : Counters q) (x : Word q) : Prop :=
  ∀ a : Fin q, a ∉ window (w a) x

lemma allowed_empty (x : Word q) : allowed (fun _ => 0) x := by simp [allowed]

lemma allowed_head {w : Counters q} {a : Fin q} {x : Word q} (h : allowed w (a::x)) :
    w a = 0 := by
  specialize h a
  cases he : w a with
  | zero => rfl
  | succ k => simp [he] at h

lemma allowed_tick {w : Counters q} {a : Fin q} {x : Word q} (h : allowed w (a::x)) :
    allowed (tick w) x := by
  intro b
  specialize h b
  cases he : w b with
  | zero => simp [tick, he]
  | succ k =>
    rw [he, window_cons] at h
    simpa [tick,he] using (show b ∉ window k x from fun hb => h (mem_insert_of_mem hb))

lemma allowed_set {w : Counters q} {a : Fin q} {x : Word q}
    (h : allowed w (a::x)) (ha : a ∉ window K x) :
    allowed (setFor (tick w) a K) x := by
  intro b
  by_cases hb : b = a
  · subst b
    simpa [setFor] using ha
  simpa [setFor,hb] using allowed_tick h b

def credit (K : ℕ) (w : Counters q) (x : Word q) : ℝ :=
  ((free K x).filter (fun b => 0 < w b)).card

def bank (K : ℕ) (w : Counters q) : Word q → ℝ
  | [] => 0
  | _::x => credit K w x + bank K (tick w) x

lemma credit_sum (K : ℕ) (w : Counters q) (x : Word q) :
    credit K w x = ∑ b ∈ free K x, if 0 < w b then (1:ℝ) else 0 := by
  simp [credit]

lemma credit_set (K j : ℕ) (a : Fin q) (x : Word q)
    {w : Counters q} (ha : w a = 0) :
    credit K (setFor w a (j+1)) x =
      credit K w x + (if a ∈ free K x then (1:ℝ) else 0) := by
  have he (b : Fin q) : (if 0 < setFor w a (j+1) b then (1:ℝ) else 0) =
      (if 0 < w b then 1 else 0) + if a = b then 1 else 0 := by
    by_cases h : b = a
    · subst b
      simp [setFor,ha]
    simp [setFor,h,Ne.symm h]
  rw [credit_sum, credit_sum]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq]

@[simp] lemma tick_set (a : Fin q) (j : ℕ) (w : Counters q) :
    tick (setFor w a (j+1)) = setFor (tick w) a j := by
  funext b
  by_cases he : b = a <;> simp [tick,setFor,he]

lemma set_zero (a : Fin q) {w : Counters q} (ha : w a = 0) :
    setFor w a 0 = w := by
  funext b
  by_cases he : b = a <;> simp [he,setFor,ha]

lemma bank_increases (K j : ℕ) (a : Fin q) (x : Word q) {w : Counters q}
    (ha : w a = 0) : bank K w x ≤ bank K (setFor w a j) x := by
  induction j generalizing x w with
  | zero => rw [set_zero a ha]
  | succ j ih =>
    cases x with
    | nil => exact le_rfl
    | cons b x =>
      rw [bank,bank,credit_set _ _ _ _ ha,tick_set]
      exact add_le_add (le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl))
        (ih x (by simp [tick,ha]))

lemma bank_full (K j : ℕ) (a : Fin q) (x : Word q) {w : Counters q}
    (ha : w a = 0) (hx : a ∉ window (K+j) x) :
    bank K (setFor w a j) x = bank K w x + (min j x.length : ℕ) := by
  induction j generalizing x w with
  | zero => simp [set_zero a ha]
  | succ j ih =>
    cases x with
    | nil => simp [bank]
    | cons b x =>
      rw [← Nat.add_assoc,window_cons] at hx
      have he : a ∉ window (K+j) x := fun h => hx (mem_insert_of_mem h)
      have hf : a ∈ free K x := (mem_free ..).mpr (fun h => he (window_mono (by omega) x h))
      rw [bank, bank, credit_set _ _ _ _ ha, ite_eq_left hf, tick_set,
        ih x (by simp [tick,ha]) he, List.length_cons,
        show min (j+1) (x.length+1) = min j x.length + 1 by omega]
      push_cast
      ring

lemma bank_gain (K : ℕ) (a : Fin q) (x : Word q) {w : Counters q}
    (ha : w a = 0) :
    bank K w x + (min K x.length : ℕ) - K * clash (2*K) a x ≤ bank K (setFor w a K) x := by
  by_cases hx : a ∈ window (2*K) x
  · have hm : ((min K x.length : ℕ):ℝ) ≤ K := by exact_mod_cast min_le_left K x.length
    rw [clash, ite_eq_left hx, mul_one]
    linarith only [hm, bank_increases K K a x ha]
  rw [clash,ite_eq_right hx,mul_zero,sub_zero,
    bank_full K K a x ha (by rw [← two_mul]; exact hx)]

@[simp] lemma bank_empty (K : ℕ) (x : Word q) : bank K (fun _ => 0) x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [bank,credit_sum]
    rw [show tick (fun _ : Fin q => 0) = (fun _ => 0) by rfl, ih]
    simp

end

end TruthMines.Results.RepeatChannel
