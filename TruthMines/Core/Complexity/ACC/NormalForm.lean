module

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Pi
public import TruthMines.Core.Complexity.ACC.Circuit

/-!
# Disjunctive normal form in the `AC⁰[m]` circuit model

Every Boolean function on `n` inputs is computed by a circuit of depth at most two in the model of
`TruthMines.Core.Complexity.ACC.Circuit`: `n` free negations, one `AND` gate per accepted input
and a final `OR` gate.  Lower bounds for constant-depth circuits in this model therefore concern
the number of gates, not computability.

* `dnf`: the disjunctive normal form listing a given list of accepted inputs;
* `Circuit.exists_eval_eq`: every Boolean function has a circuit of depth at most two.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.ACC

variable {m n : ℕ}

/-- The first `k` negated inputs. -/
def notsDag (m : ℕ) : (k : ℕ) → k ≤ n → Dag m n k
  | 0, _ => .nil
  | k + 1, h => .snoc (notsDag m k (Nat.le_of_succ_le h)) (.not (.inl ⟨k, h⟩))

/-- Wire carrying the literal of `y` at input `j` above at least `n` gates. -/
def litWire (y : Fin n → Bool) {s : ℕ} (hs : n ≤ s) (j : Fin n) : Wire n s :=
  if y j then .inl j else .inr ⟨j, lt_of_lt_of_le j.2 hs⟩

/-- Negated inputs followed by one `AND` gate per listed point. -/
def mintermsDag (m : ℕ) : (ys : List (Fin n → Bool)) → Dag m n (n + ys.length)
  | [] => notsDag m n le_rfl
  | y :: ys => .snoc (mintermsDag m ys) (.and n (litWire y (Nat.le_add_right n ys.length)))

/-- The disjunctive normal form listing the points `ys`. -/
def dnf (m : ℕ) (ys : List (Fin n → Bool)) : Circuit m n where
  size := n + ys.length + 1
  dag := .snoc (mintermsDag m ys)
    (.or ys.length fun t => .inr ⟨n + t, Nat.add_lt_add_left t.2 n⟩)
  out := .inr (Fin.last _)

lemma notsDag_eval (x : Fin n → Bool) (k : ℕ) (h : k ≤ n) (i : Fin k) :
    (notsDag m k h).eval x i = !x ⟨i, lt_of_lt_of_le i.2 h⟩ := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [notsDag, Dag.eval, Gate.eval]
    · simpa [notsDag, Dag.eval] using ih (Nat.le_of_succ_le h) i

lemma notsDag_depth (k : ℕ) (h : k ≤ n) (i : Fin k) : (notsDag m k h).depth i = 0 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [notsDag, Dag.depth, Gate.depth]
    · simpa [notsDag, Dag.depth] using ih (Nat.le_of_succ_le h) i

lemma mintermsDag_eval_not (x : Fin n → Bool) (ys : List (Fin n → Bool)) (j : Fin n) :
    (mintermsDag m ys).eval x ⟨j, lt_of_lt_of_le j.2 (Nat.le_add_right n ys.length)⟩ = !x j := by
  induction ys with
  | nil => exact notsDag_eval x n le_rfl j
  | cons y ys ih =>
    have hj : (⟨j, lt_of_lt_of_le j.2 (Nat.le_add_right n (y :: ys).length)⟩ :
        Fin (n + ys.length + 1)) =
        (⟨j, lt_of_lt_of_le j.2 (Nat.le_add_right n ys.length)⟩ : Fin (n + ys.length)).castSucc :=
      rfl
    change Dag.run x _ (Dag.snoc (mintermsDag m ys) _) _ = _
    rw [hj, Dag.run_snoc_castSucc]
    exact ih

lemma mintermsDag_eval_and (x : Fin n → Bool) (ys : List (Fin n → Bool)) :
    (∃ t : Fin ys.length, (mintermsDag m ys).eval x ⟨n + t, Nat.add_lt_add_left t.2 n⟩ = true) ↔
      x ∈ ys := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.mem_cons, ← ih]
    change (∃ t : Fin (ys.length + 1), (mintermsDag m (y :: ys)).eval x
      ⟨n + t, Nat.add_lt_add_left t.2 n⟩ = true) ↔ _
    rw [Fin.exists_fin_succ']
    have hlast : (mintermsDag m (y :: ys)).eval x
        ⟨n + (Fin.last ys.length : Fin (ys.length + 1)), Nat.add_lt_add_left (Fin.last _).2 n⟩ =
        decide (x = y) := by
      change Dag.run x _ (Dag.snoc (mintermsDag m ys) _) (Fin.last (n + ys.length)) = _
      rw [Dag.run_snoc_last]
      simp only [Gate.eval]
      congr 1
      refine propext ⟨fun h => funext fun j => ?_, fun h j => ?_⟩
      · have hj := h j
        by_cases hy : y j = true
        · simpa [litWire, hy] using hj
        · have hy' : y j = false := by simpa using hy
          have := mintermsDag_eval_not (m := m) x ys j
          simp only [litWire, hy', Bool.false_eq_true, ↓reduceIte, Sum.elim_inr] at hj
          change (mintermsDag m ys).eval x _ = true at hj
          rw [this] at hj
          simpa [hy'] using hj
      · subst h
        by_cases hy : x j = true
        · simp [litWire, hy]
        · have hy' : x j = false := by simpa using hy
          have := mintermsDag_eval_not (m := m) x ys j
          simp only [litWire, hy', Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
          change (mintermsDag m ys).eval x _ = true
          rw [this, hy']
          rfl
    have hcast : ∀ t : Fin ys.length, (mintermsDag m (y :: ys)).eval x
        ⟨n + (t.castSucc : Fin (ys.length + 1)), Nat.add_lt_add_left t.castSucc.2 n⟩ =
        (mintermsDag m ys).eval x ⟨n + t, Nat.add_lt_add_left t.2 n⟩ := by
      intro t
      change Dag.run x _ (Dag.snoc (mintermsDag m ys) _)
        (Fin.castSucc ⟨n + t, Nat.add_lt_add_left t.2 n⟩) = _
      rw [Dag.run_snoc_castSucc]
      rfl
    simp only [hlast, hcast, decide_eq_true_eq]
    tauto

lemma mintermsDag_depth_not (ys : List (Fin n → Bool)) (j : Fin n) :
    (mintermsDag m ys).depth ⟨j, lt_of_lt_of_le j.2 (Nat.le_add_right n ys.length)⟩ = 0 := by
  induction ys with
  | nil => exact notsDag_depth n le_rfl j
  | cons y ys ih =>
    change Dag.run _ _ (Dag.snoc (mintermsDag m ys) _)
      (Fin.castSucc ⟨j, lt_of_lt_of_le j.2 (Nat.le_add_right n ys.length)⟩) = _
    rw [Dag.run_snoc_castSucc]
    exact ih

lemma mintermsDag_depth_le (ys : List (Fin n → Bool)) (i : Fin (n + ys.length)) :
    (mintermsDag m ys).depth i ≤ 1 := by
  induction ys with
  | nil => exact (notsDag_depth n le_rfl i).le.trans zero_le_one
  | cons y ys ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change Dag.run _ _ (Dag.snoc (mintermsDag m ys) _) (Fin.last (n + ys.length)) ≤ 1
      rw [Dag.run_snoc_last]
      simp only [Gate.depth, add_le_iff_nonpos_left, nonpos_iff_eq_zero]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => ?_)
      by_cases hy : y j = true
      · simp [litWire, hy]
      · have hy' : y j = false := by simpa using hy
        simp only [litWire, hy', Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
        exact (mintermsDag_depth_not (m := m) ys j).le
    · change Dag.run _ _ (Dag.snoc (mintermsDag m ys) _) i.castSucc ≤ 1
      rw [Dag.run_snoc_castSucc]
      exact ih i

lemma dnf_eval (ys : List (Fin n → Bool)) (x : Fin n → Bool) :
    (dnf m ys).eval x = decide (x ∈ ys) := by
  simp only [Circuit.eval, dnf, Sum.elim_inr, Dag.eval, Dag.run_snoc_last, Gate.eval]
  congr 1
  exact propext (mintermsDag_eval_and x ys)

lemma dnf_depth_le (ys : List (Fin n → Bool)) : (dnf m ys).depth ≤ 2 := by
  simp only [Circuit.depth, dnf, Sum.elim_inr, Dag.depth, Dag.run_snoc_last, Gate.depth]
  exact Nat.succ_le_succ (Finset.sup_le fun t _ => mintermsDag_depth_le ys _)

/-- **Disjunctive normal form.**  Every Boolean function is computed by a circuit of depth at
most two. -/
theorem Circuit.exists_eval_eq (m : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ C : Circuit m n, C.depth ≤ 2 ∧ ∀ x, C.eval x = f x := by
  refine ⟨dnf m (Finset.univ.filter fun y => f y = true).toList, dnf_depth_le _, fun x => ?_⟩
  rw [dnf_eval]
  cases h : f x <;> simp [h]

end TruthMines.Core.Complexity.ACC
