import TruthMines.SubcubicSynchronization.Cover

/-!
# Weighted tests at every state

Weight each equivalence class of a reply by the marginal utility of its
load. Summing over the mixed replies yields a symmetric kernel. Each
row tests how much mass shares a class with a given state. The same
gap budget bounds the change in *every* such test, without paying a
factor for the dimension or for the number of states.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization.Game

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {c : ℝ}

/-- Weight of all classes containing both states. -/
noncomputable def kernel (D : Game A c) (x y : Q) :=
  ∑ i, D.weight i * slope (push A D.mass (D.word i) (A.eval x (D.word i))) *
    if A.eval y (D.word i) = A.eval x (D.word i) then 1 else 0

/-- Test the row of the kernel at `x` against `q`. -/
noncomputable def localLoad (D : Game A c) (q : Q → ℝ) (x : Q) :=
  ∑ y, D.kernel x y * q y

lemma kernel_self (D : Game A c) (x : Q) : D.kernel x x = D.cover x := by
  simp [kernel,cover]

lemma kernel_symm (D : Game A c) (x y : Q) : D.kernel x y = D.kernel y x := by
  unfold kernel
  refine sum_congr rfl fun i _ => ?_
  by_cases he : A.eval y (D.word i) = A.eval x (D.word i)
  · simp [he]
  · simp [he, Ne.symm he]

lemma kernel_nonneg (D : Game A c) (x y : Q) : 0 ≤ D.kernel x y := by
  refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg (D.positive i)
    (by unfold slope; positivity)) ?_
  split <;> norm_num

lemma kernel_triangle (D : Game A c) (x y z : Q) :
    D.kernel y x + D.kernel y z ≤ D.kernel x z + D.cover y := by
  simp only [kernel,cover,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h (t : Q) : 0 ≤ D.weight i * slope (push A D.mass (D.word i) (A.eval t (D.word i))) :=
    mul_nonneg (D.positive i) (by unfold slope; positivity)
  by_cases he : A.eval x (D.word i) = A.eval y (D.word i)
  · simp [he,add_comm]
  by_cases he' : A.eval z (D.word i) = A.eval y (D.word i)
  · simp [he,he',Ne.symm he]
  · simp only [he,he',ite_false,mul_zero,zero_add]
    refine add_nonneg (mul_nonneg (h x) ?_) (h y)
    split <;> norm_num

lemma kernel_le (D : Game A c) (x y : Q) : D.kernel x y ≤ D.cover x := by
  refine sum_le_sum fun i _ => mul_le_of_le_one_right
    (mul_nonneg (D.positive i) (by unfold slope; positivity)) ?_
  split <;> norm_num

lemma localLoad_nonneg (D : Game A c) {q : Q → ℝ} (hq : ∀ x, 0 ≤ q x) (x : Q) :
    0 ≤ D.localLoad q x :=
  sum_nonneg fun y _ => mul_nonneg (D.kernel_nonneg x y) (hq y)

lemma atom_le_load (D : Game A c) {q : Q → ℝ} (hq : ∀ x, 0 ≤ q x) (x : Q) :
    D.cover x * q x ≤ D.localLoad q x := by
  rw [← D.kernel_self]
  exact single_le_sum (fun y _ => mul_nonneg (D.kernel_nonneg x y) (hq y)) (mem_univ x)

lemma localLoad_eq (D : Game A c) (q : Q → ℝ) (x : Q) :
    D.localLoad q x =
      ∑ i, D.weight i * slope (push A D.mass (D.word i) (A.eval x (D.word i))) *
        push A q (D.word i) (A.eval x (D.word i)) := by
  simp only [localLoad,kernel,push,Finset.sum_mul]
  rw [sum_comm]
  simp [mul_assoc,ite_mul,Finset.mul_sum]

private lemma slope_cap {b : ℝ} (hb : 0 ≤ b) : slope b * b ≤ 4 * slope b + 5 := by
  unfold slope
  field_simp
  nlinarith only [sq_nonneg (b - 9)]

lemma localLoad_le (D : Game A c) (x : Q) : D.localLoad D.mass x ≤ 9 := by
  rw [D.localLoad_eq]
  have h (i) := mul_le_mul_of_nonneg_left (slope_cap
    (push_nonneg D.nonneg A (D.word i) (A.eval x (D.word i)))) (D.positive i)
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [mul_add, mul_left_comm (D.weight _) 4, ← mul_assoc, sum_add_distrib,
    ← Finset.sum_mul, D.unit, one_mul] at hs
  simp only [mul_assoc (4:ℝ), ← Finset.mul_sum] at hs
  have hc := D.cover_le x
  unfold cover at hc
  linarith only [hs,hc]

lemma mass_le (D : Game A c) (x : Q) : D.mass x ≤ 9 := by
  rcases (D.nonneg x).eq_or_lt with h|h
  · rw [← h]
    norm_num
  have hh := (D.atom_le_load D.nonneg x).trans (D.localLoad_le x)
  rwa [D.cover_eq h,one_mul] at hh

private lemma gap_sq {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (d * slope b * a - d * slope b * b)^2 =
      d * (100 * gap a b) * (d * slope b + d * slope b * a) := by
  unfold slope gap
  field_simp

/-- The gap controls the discrepancy of an entire row. -/
lemma load_gap (D : Game A c) {q : Q → ℝ} (hq : ∀ x, 0 ≤ q x) (x : Q) :
    (D.localLoad q x - D.localLoad D.mass x)^2 ≤
      D.energy q * (D.cover x + D.localLoad q x) := by
  simp only [localLoad_eq,energy,cover,← sum_sub_distrib,← sum_add_distrib]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (D.positive i) (mul_nonneg (by norm_num)
      (sum_nonneg fun j _ => gap_nonneg (push_nonneg hq A _ _)))
  · intro i _
    have := D.positive i
    have := push_nonneg hq A (D.word i) (A.eval x (D.word i))
    unfold slope
    positivity
  · intro i _
    let j := A.eval x (D.word i)
    have hq' := push_nonneg hq A (D.word i) j
    rw [gap_sq hq' (push_nonneg D.nonneg A (D.word i) j)]
    have hh := D.positive i
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (single_le_sum (fun l _ => gap_nonneg (push_nonneg hq A (D.word i) l)) (mem_univ j))
        (by norm_num)) hh
    · unfold j at hq'
      unfold slope
      positivity

/-- All rows satisfy the same estimate, even at unoccupied states. -/
theorem load_shift (D : Game A c) (u : List α) (x : Q) :
    (D.localLoad (push A D.mass u) x - D.localLoad D.mass x)^2 ≤
      c * u.length * (D.cover x + D.localLoad (push A D.mass u) x) :=
  le_trans (D.load_gap (push_nonneg D.nonneg A u) x)
    (mul_le_mul_of_nonneg_right (D.energy_le u) (add_nonneg (D.cover_nonneg x)
      (D.localLoad_nonneg (push_nonneg D.nonneg _ _) x)))

end TruthMines.SubcubicSynchronization.Game
