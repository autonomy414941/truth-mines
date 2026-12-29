module

public import TruthMines.Results.LefschetzDiagonal.Coefficients
public import TruthMines.Results.LefschetzDiagonal.Difference
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! Solving the matrix equation on each primitive string. -/

@[expose] public section

namespace TruthMines.Results.LefschetzDiagonal

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {G : ℤ → Submodule ℚ V} {L T : Module.End ℚ V} {n : ℕ}

/-- Proposed action of the solution on L^i u. -/
noncomputable def down (L : End ℚ V) (w : ℕ) (u : V) (i : ℕ) : V :=
  weight w i • (L^(i-1)) u

theorem down_zero (L : End ℚ V) (w : ℕ) (u : V) : down L w u 0 = 0 := by
  simp [down, weight_zero]

theorem Bottom.down_above {u : V} {w : ℕ} (hu : Bottom G L w u)
    {i : ℕ} (hi : w < i) : down L w u i = 0 := by
  rcases Nat.eq_or_lt_of_le hi with he | h
  · rw [← he, down, weight_last, zero_smul]
  · rw [down, hu.above (show w < i-1 by omega), smul_zero]

theorem raise_down (L : End ℚ V) (w : ℕ) (u : V) (i : ℕ) :
    L (down L w u i) = weight w i • (L^i) u := by
  cases i with
  | zero => simp [down_zero, weight_zero]
  | succ i =>
    rw [down, Nat.add_sub_cancel, map_smul, pow_succ', End.mul_apply]

theorem down_rec (L : End ℚ V) (w : ℕ) (u : V) (i : ℕ) :
    (16:ℚ) • down L w u (i+2) + (8:ℚ) • L (down L w u (i+1)) + L (L (down L w u i))
      = (5:ℚ) • (L^(i+1)) u := by
  rw [raise_down, raise_down, map_smul, ← End.mul_apply, ← pow_succ' L i,
    down, show i+2-1 = i+1 by omega, smul_smul, smul_smul,
    ← add_smul, ← add_smul, weight_rec]

theorem equation_apply (e : Equation L T) (u : V) (i : ℕ) :
    (16:ℚ) • T ((L^(i+2)) u) + (8:ℚ) • L (T ((L^(i+1)) u)) + L (L (T ((L^i) u)))
      = (5:ℚ) • (L^(i+1)) u := by
  have he := DFunLike.congr_fun e ((L^i) u)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, End.mul_apply, sq] at he
  simpa only [pow_succ', End.mul_apply] using he

theorem action (h : Strings n G L) (t : Shift G (-2) T) (e : Equation L T)
    {w : ℕ} {u : V} (hu : Bottom G L w u) (i : ℕ) :
    T ((L^i) u) = down L w u i := by
  let X (j : ℕ) := T ((L^j) u) - down L w u j
  have hX (j : ℕ) :
      (16:ℚ) • X (j+2) + (8:ℚ) • L (X (j+1)) + L (L (X j)) = 0 := by
    simp only [X, map_sub]
    linear_combination (norm := module) equation_apply e u j - down_rec L w u j
  have ha : X 0 ∈ G (-((w+2 : ℕ) : ℤ)) := by
    rw [show -((w+2 : ℕ) : ℤ) = -(w : ℤ)+(-2) by omega]
    simpa [X, down_zero] using t _ _ hu.1
  have hb : X 1 ∈ G (-(w : ℤ)) := by
    apply Submodule.sub_mem
    · rw [show -(w : ℤ) = 2*(1:ℤ)-w+(-2) by omega]
      exact t _ _ (hu.degree h 1)
    · simpa [down] using (G (-(w:ℤ))).smul_mem (weight w 1) hu.1
  have hend (j : ℕ) (hj : w < j) : X j = 0 := by
    simp [X, hu.above hj, hu.down_above hj]
  exact sub_eq_zero.mp (recurrence_unique h hX ha hb (hend _ (by omega))
    (hend _ (by omega)) i)

theorem equation_of_action (h : Strings n G L)
    (act : ∀ w ≤ n, ∀ i ≤ w, ∀ u, Bottom G L w u → T ((L^i) u) = down L w u i) :
    Shift G (-2) T ∧ Equation L T := by
  constructor
  · apply h.shift
    intro w hw i hi u hu
    rw [act w hw i hi u hu]
    cases i with
    | zero => rw [down_zero]; exact (G _).zero_mem
    | succ i =>
      rw [down, Nat.add_sub_cancel,
        show 2*((i+1 : ℕ) : ℤ)-w+(-2) = 2*(i : ℤ)-w by omega]
      exact (G _).smul_mem _ (hu.degree h i)
  · apply h.ext
    intro w hw i hi u hu
    have he (j : ℕ) : T ((L^j) u) = down L w u j := by
      rcases le_or_gt j w with hj | hj
      · exact act w hw j hj u hu
      · rw [hu.above hj, map_zero, hu.down_above hj]
    have hr := down_rec L w u i
    rw [← he (i+2), ← he (i+1), ← he i] at hr
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, sq, pow_succ', pow_zero, End.one_apply, End.mul_apply] using hr

end TruthMines.Results.LefschetzDiagonal
