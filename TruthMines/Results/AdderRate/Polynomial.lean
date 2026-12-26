module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.LinearCombination

/-!
# An exact univariate sign check on the unit interval
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

/- Coefficients are listed in increasing order of degree. The transformation
below substitutes x/(1+x) and clears the positive denominator. -/
namespace Coeff

def value : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::l, x => a + x * value l x

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::l, b::r => Int.add a b :: add l r

def scale (a : ℤ) (l : List ℤ) := l.map (Int.mul a)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::l, r => add (scale a r) (0 :: mul l r)

theorem value_add (l r : List ℤ) (x : ℝ) : value (add l r) x = value l x + value r x := by
  induction l generalizing r with
  | nil => simp [add, value]
  | cons a l ih =>
    cases r with
    | nil => simp [add, value]
    | cons b r =>
      change ((a+b:ℤ):ℝ) + x * value (add l r) x = _
      rw [ih, Int.cast_add, value, value]
      ring

theorem value_scale (a : ℤ) (l : List ℤ) (x : ℝ) : value (scale a l) x = a * value l x := by
  induction l with
  | nil => simp [scale, value]
  | cons b l ih =>
    change ((a*b:ℤ):ℝ) + x * value (scale a l) x = _
    rw [ih, Int.cast_mul, value]
    ring

theorem value_mul (l r : List ℤ) (x : ℝ) : value (mul l r) x = value l x * value r x := by
  induction l with
  | nil => simp [mul, value]
  | cons a l ih =>
    rw [mul, value_add, value_scale, value, ih, value, Int.cast_zero]
    ring

def hom : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | a::l =>
    let h := hom l
    (add (scale a h.2) (0::h.1), add h.2 (0::h.2))

private theorem hom_value (l : List ℤ) (x : ℝ) (hx : 0 ≤ x) :
    0 < value (hom l).2 x ∧
    value (hom l).1 x * (1+x) = value (hom l).2 x * value l (x/(1+x)) := by
  induction l with
  | nil => simp [hom, value]
  | cons a l ih =>
    simp only [hom, value_add, value_scale, value, Int.cast_zero, zero_add]
    constructor
    · exact add_pos_of_pos_of_nonneg ih.1 (mul_nonneg hx ih.1.le)
    rw [show value (hom l).2 x + x * value (hom l).2 x =
      value (hom l).2 x * (1+x) by ring]
    have hn : 0 < 1+x := by positivity
    field_simp
    linear_combination x*ih.2

private theorem positive (l : List ℤ) (h : l.all (fun a ↦ decide (0 ≤ a)) = true)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ value l x := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1 : (0:ℝ) ≤ a) (mul_nonneg hx (ih h.2))

def check (l : List ℤ) := (hom l).1.all (fun a ↦ decide (0 ≤ a))

theorem sound (l : List ℤ) (h : check l = true) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ value l x := by
  have hc : Continuous (value l) := by
    clear h
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
  have he : Set.Ico (0:ℝ) 1 ⊆ {y | 0 ≤ value l y} := by
    intro y hy
    have hp := sub_pos.mpr hy.2
    let z := y/(1-y)
    have hz : 0 ≤ z := div_nonneg hy.1 hp.le
    obtain ⟨hl,hr⟩ := hom_value l z hz
    rw [show z/(1+z) = y by unfold z; field_simp; ring] at hr
    exact nonneg_of_mul_nonneg_right
      ((mul_nonneg (positive _ h z hz) (by positivity : 0 ≤ 1+z)).trans_eq hr) hl
  have hh := closure_minimal he (isClosed_le continuous_const hc)
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at hh
  exact hh ⟨hx,hu⟩

end Coeff

end TruthMines.Results.AdderRate
