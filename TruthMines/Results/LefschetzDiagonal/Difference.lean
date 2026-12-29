module

public import TruthMines.Results.LefschetzDiagonal.Strings
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A homogeneous second difference with two zero end values. -/

public section

namespace TruthMines.Results.LefschetzDiagonal

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {G : ℤ → Submodule ℚ V} {L T : Module.End ℚ V} {n : ℕ}

private theorem cancelQ {r : ℚ} {x : V} (hr : r ≠ 0) (he : r • x = 0) : x = 0 := by
  rw [← one_smul ℚ x, ← inv_mul_cancel₀ hr, mul_smul, he, smul_zero]

theorem difference_zero (h : Strings n G L) {w : ℕ} {Z : ℕ → V}
    (hZ : ∀ i, Z (i+2) - (2:ℚ) • L (Z (i+1)) + L (L (Z i)) = 0)
    (ha : Z 0 ∈ G (-((w+2 : ℕ) : ℤ))) (hb : Z 1 ∈ G (-(w : ℤ)))
    (he : Z (w+1) = 0) (hf : Z (w+2) = 0) :
    ∀ i, Z i = 0 := by
  let D (i : ℕ) := Z (i+1) - L (Z i)
  have hD (i : ℕ) : D i = (L^i) (D 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', End.mul_apply, ← ih]
      unfold D
      rw [map_sub]
      linear_combination (norm := module) hZ i
  have hs (i : ℕ) :
      Z (i+1) = (L^(i+1)) (Z 0) + ((i:ℚ)+1) • (L^i) (D 0) := by
    induction i with
    | zero =>
      simp [D]
    | succ i ih =>
      have hd := hD (i+1)
      change Z (i+2) - L (Z (i+1)) = (L^(i+1)) (D 0) at hd
      rw [ih, map_add, map_smul] at hd
      rw [sub_eq_iff_eq_add.mp hd, pow_succ' L (i+1), End.mul_apply,
        pow_succ' L i, End.mul_apply, End.mul_apply, Nat.cast_succ]
      module
  have htop : (L^(w+1)) (D 0) = 0 := by
    rw [← hD]
    simp [D, show w+1+1 = w+2 by rfl, he, hf]
  have h0 : Z 0 = 0 := by
    apply h.injective (w+2) _ ha
    have hc := congrArg L ((hs w).symm.trans he)
    rw [map_add, map_smul, ← End.mul_apply, ← pow_succ' L (w+1),
      ← End.mul_apply, ← pow_succ' L w, htop, smul_zero, add_zero, map_zero] at hc
    exact hc
  have hd0 : D 0 = 0 := by
    apply h.injective w
    · simpa [D, h0] using hb
    · have hc := (hs w).symm.trans he
      rw [h0, map_zero, zero_add] at hc
      exact cancelQ (by positivity) hc
  rintro (_ | i)
  · exact h0
  · rw [hs, h0, hd0, map_zero, map_zero, smul_zero, add_zero]

/-- Two solutions of the string recurrence coincide if the difference
starts in the two right grades and vanishes just past the top. -/
theorem recurrence_unique (h : Strings n G L) {w : ℕ} {X : ℕ → V}
    (hX : ∀ i, (16:ℚ) • X (i+2) + (8:ℚ) • L (X (i+1)) + L (L (X i)) = 0)
    (ha : X 0 ∈ G (-((w+2 : ℕ) : ℤ))) (hb : X 1 ∈ G (-(w : ℤ)))
    (he : X (w+1) = 0) (hf : X (w+2) = 0) :
    ∀ i, X i = 0 := by
  let Z (i : ℕ) := (-4 : ℚ)^i • X i
  have hZ (i : ℕ) : Z (i+2) - (2:ℚ) • L (Z (i+1)) + L (L (Z i)) = 0 := by
    simp only [Z, map_smul, pow_add]
    linear_combination (norm := module) ((-4 : ℚ)^i) • hX i
  have e := difference_zero h hZ ((G _).smul_mem _ ha) ((G _).smul_mem _ hb)
    (by simp [Z, he]) (by simp [Z, hf])
  intro i
  exact cancelQ (pow_ne_zero i (by decide : (-4:ℚ) ≠ 0)) (e i)

end TruthMines.Results.LefschetzDiagonal
