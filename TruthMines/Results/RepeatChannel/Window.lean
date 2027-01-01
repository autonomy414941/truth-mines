module

public import TruthMines.Results.RepeatChannel.Pairs

/-!
# A finite window of visible symbols

The missing letters due to collisions within the window are charged to
the earlier collision. A sum of prefix deficits keeps the boundary term
independent of the blocklength.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q J : ℕ} {r : ℝ}

def window (J : ℕ) (y : Word q) := (y.take J).toFinset

def clash (J : ℕ) (a : Fin q) (y : Word q) : ℝ :=
  if a ∈ window J y then 1 else 0

def deficit (J : ℕ) (y : Word q) : ℝ := J - ((window J y).card : ℝ)

def debt : ℕ → Word q → ℝ
  | 0, _ => 0
  | J+1, y => deficit (J+1) y + debt J y

@[simp] lemma window_zero (y : Word q) : window 0 y = ∅ := by simp [window]

@[simp] lemma window_cons (J : ℕ) (a : Fin q) (y : Word q) :
    window (J+1) (a :: y) = insert a (window J y) := by simp [window]

lemma window_mono {I : ℕ} (h : I ≤ J) (y : Word q) :
    window I y ⊆ window J y := by
  intro a ha
  simp only [window, List.mem_toFinset] at *
  apply List.mem_of_mem_take (i := I)
  simpa only [List.take_take, min_eq_left h] using ha

lemma window_card (J : ℕ) (y : Word q) : (window J y).card ≤ J :=
  (List.toFinset_card_le _).trans (by rw [List.length_take]; exact min_le_left _ _)

lemma deficit_nonneg (J : ℕ) (y : Word q) : 0 ≤ deficit J y :=
  sub_nonneg.mpr (by exact_mod_cast window_card J y)

lemma clash_nn (J : ℕ) (a : Fin q) (y : Word q) : 0 ≤ clash J a y :=
  ite_nonneg zero_le_one le_rfl

lemma clash_mono {I : ℕ} (h : I ≤ J) (a : Fin q) (y : Word q) :
    clash I a y ≤ clash J a y := by
  by_cases ha : a ∈ window I y
  · simp [clash, ha, window_mono h y ha]
  simpa only [clash, ite_eq_right ha] using clash_nn J a y

lemma deficit_cons (J : ℕ) (a : Fin q) (y : Word q) :
    deficit (J+1) (a::y) = deficit J y + clash J a y := by
  unfold deficit clash
  rw [window_cons]
  split
  next h => rw [insert_eq_of_mem h]; push_cast; ring
  next h => rw [card_insert_of_notMem h]; push_cast; ring

lemma debt_nonneg (J : ℕ) (y : Word q) : 0 ≤ debt J y := by
  induction J with
  | zero => exact le_rfl
  | succ J ih => exact add_nonneg (deficit_nonneg ..) ih

lemma debt_nil (q J : ℕ) : debt J ([] : Word q) ≤ (J:ℝ)^2 := by
  induction J with
  | zero => simp [debt]
  | succ J ih =>
    rw [debt]
    simp only [deficit, window, List.take_nil, List.toFinset_nil, card_empty, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero]
    linarith only [ih, Nat.cast_nonneg (α := ℝ) J]

lemma debt_step (J : ℕ) (a : Fin q) (y : Word q) :
    debt J (a::y) + deficit J y ≤ debt J y + J * clash J a y := by
  induction J with
  | zero => simp [debt,deficit]
  | succ J ih =>
    rw [debt, debt, deficit_cons, Nat.cast_add, Nat.cast_one]
    have h := clash_mono (Nat.le_succ J) a y
    linarith only [ih, mul_le_mul_of_nonneg_left h (show 0 ≤ (J:ℝ)+1 by positivity)]

lemma near_window (hr : 0 < r) (hr' : r < 1) (J : ℕ) (a : Fin q) (y : Word q) :
    clash J a y ≤ (r^J)⁻¹ * near r (some a) y := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  induction J generalizing y with
  | zero => simpa [clash] using near_nonneg hr.le (some a) y
  | succ J ih =>
    cases y with
    | nil => simp [window, clash, near]
    | cons b y =>
      rw [near]
      by_cases h : a = b
      · subst b
        simp only [clash, window_cons, mem_insert_self, ite_true, one_mul]
        exact (pow_le_one₀ hr.le hr'.le).trans (le_add_of_nonneg_right
          (mul_nonneg hr.le (near_nonneg hr.le _ _)))
      have ht : clash (J+1) a (b::y) = clash J a y := by simp [clash,h]
      rw [ht, pow_succ, ← mul_assoc, ite_eq_right (mt Option.some.inj h), zero_add,
        mul_comm r]
      exact mul_le_mul_of_nonneg_right (ih y) hr.le

end

end TruthMines.Results.RepeatChannel
