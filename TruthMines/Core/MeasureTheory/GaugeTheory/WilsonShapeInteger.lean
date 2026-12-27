module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeRoute

/-!
# Integer certificates for sharp shape changes

All entries are nonnegative integers with common denominator g.
The checking predicates contain only additions, multiplications, small
natural powers and comparisons. Their soundness uses neither numerical
real evaluation nor external arithmetic.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

namespace IntegerTest

def unit (g x : ℕ) : ℝ := (x:ℝ)/g

abbrev SideTest (g k l x a u : ℕ) : Prop :=
  a^k * g^l ≤ x^l * g^k ∧
    (g+x)^(2*l) * ((g^2+u^2)*g^2)^k ≤ ((g+u)^2 * (g^2+a^2))^k * g^(2*l)

abbrev Test (g k l x y a u b v c w : ℕ) : Prop :=
  0 < g ∧ k ≤ l ∧ l ≤ 2*k ∧ 0 < x ∧ 1000*x ≤ 31*g ∧
  0 < u ∧ 4*u ≤ g ∧ 0 < v ∧ 4*v ≤ g ∧ 0 < w ∧ 4*w ≤ g ∧ y < g ∧
  SideTest g k l x a u ∧ SideTest g k l u b v ∧ SideTest g k l v c w ∧
  w^l * g^k ≤ y^k * g^l

variable {g k l x y a u b v c w : ℕ}

private theorem clear (hg : 0 < g) (h : a^k * g^l ≤ x^l * g^k) :
    unit g a ^ k ≤ unit g x ^ l := by
  unfold unit
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem expand (hg : 0 < g) (x : ℕ) :
    1 + unit g x = ((g:ℝ)+x)/g := by
  unfold unit
  field_simp

private theorem square (hg : 0 < g) (x : ℕ) :
    1 + (unit g x)^2 = ((g:ℝ)^2+(x:ℝ)^2)/(g:ℝ)^2 := by
  unfold unit
  field_simp

private theorem weight (hg : 0 < g) (u : ℕ) :
    1 + twoMode (unit g u) = ((g:ℝ)+u)^2 / ((g:ℝ)^2 + (u:ℝ)^2) := by
  apply mul_right_cancel₀ (by positivity : 1+(unit g u)^2 ≠ 0)
  rw [one_add_twoMode, expand hg, square hg]
  field_simp

theorem SideTest.sound (h : SideTest g k l x a u) (hg : 0 < g) :
    Side k l (unit g x) (unit g a) (unit g u) := by
  refine ⟨by unfold unit; positivity, by unfold unit; positivity, clear hg h.1, ?_⟩
  rw [expand hg, weight hg, square hg, div_mul_div_comm, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h.2

theorem sound [NeZero k] [NeZero l] (a u b v c w : ℕ)
    (h : Test g k l x y a u b v c w) :
    Route k l (unit g x) (unit g y) := by
  obtain ⟨hg, hkl, hl, hx, hx', hu, hu', hv, hv', hw, hw', hy, h1, h2, h3, h4⟩ := h
  have hu₀ (j : ℕ) (hj : 0 < j) : 0 < unit g j := by unfold unit; positivity
  have hu₁ (j : ℕ) (hj : 4*j ≤ g) : unit g j ≤ 1/4 := by
    rw [unit, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast hj
  apply Rule.route (a := unit g a) (b := unit g b) (c := unit g c)
    (u := unit g u) (v := unit g v) (w := unit g w)
  refine ⟨hkl, hl, hu₀ x hx, ?_, hu₀ u hu, hu₁ u hu', hu₀ v hv, hu₁ v hv',
    hu₀ w hw, hu₁ w hw', by unfold unit; positivity, ?_,
    h1.sound hg, h2.sound hg, h3.sound hg, clear hg h4⟩
  · rw [unit, show (0.031:ℝ) = 31/1000 by norm_num,
      div_le_div_iff₀ (by positivity) (by norm_num), mul_comm (x:ℝ)]
    exact_mod_cast hx'
  rw [unit, div_lt_one (by positivity : (0:ℝ) < g)]
  exact_mod_cast hy

end IntegerTest

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
