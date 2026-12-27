module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BennettPrices
import Mathlib.Tactic

/-!
# Two cuts on a fixed pair of replicas

Discrepancy of the two signed contrasts controls the sum of the two
replacement masses. A determinant estimate reduces the discrepancy
to a squared distance between the two fillings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

def harm (a b : ℝ) := a*b/(a+b)
def gate (a b : ℝ) := b/(a+b)
def skew (a b : ℝ) := (a-b)/(a+b)
def volume (a b c d : ℝ) := (a+b)*(c+d)/2
def first (a b c d : ℝ) := 2*harm a b*(c+d)
def second (a b c d : ℝ) := 2*(a+b)*harm c d
def joint (a b c d : ℝ) := 8*harm a b*harm c d
def gap (a b c d : ℝ) := 2*(a*d+b*c)-first a b c d-second a b c d

variable {a b c d : ℝ}

theorem gate_pos (ha : 0 < a) (hb : 0 < b) : 0 < gate a b ∧ gate a b < 1 :=
  ⟨div_pos hb (add_pos ha hb),(div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

theorem gate_mul (a b : ℝ) : a * gate a b = harm a b := by
  rw [gate,harm,← mul_div_assoc]

theorem harm_comm (a b : ℝ) : harm a b = harm b a := by
  rw [harm,harm,mul_comm,add_comm]

theorem factor (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    first a b c d = volume a b c d * (1-skew a b ^ 2) ∧
    second a b c d = volume a b c d * (1-skew c d ^ 2) ∧
    joint a b c d = volume a b c d * (1-skew a b ^ 2) * (1-skew c d ^ 2) ∧
    gap a b c d = volume a b c d * (skew a b - skew c d)^2 := by
  have := (add_pos ha hb).ne'
  have := (add_pos hc hd).ne'
  unfold gap joint first second harm volume skew
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

private theorem determinant (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (_hd : 0 < d)
    (h : a+b ≤ c+d) :
    (a*d-b*c)^2 ≤ (a+b)*(c+d)*((a-c)^2+(b-d)^2) := by
  have hs : a^2+b^2 ≤ (a+b)*(c+d) := by
    nlinarith only [mul_le_mul_of_nonneg_left h (add_pos ha hb).le,mul_pos ha hb]
  nlinarith only [mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ (a-c)^2+(b-d)^2),sq_nonneg (a*(a-c)+b*(b-d))]

theorem gap_bounds (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ gap a b c d ∧ gap a b c d ≤ 2*((a-c)^2+(b-d)^2) := by
  have he : (a*d-b*c)^2 ≤ (a+b)*(c+d)*((a-c)^2+(b-d)^2) := by
    rcases le_total (a+b) (c+d) with h|h
    · exact determinant ha hb hc hd h
    nlinarith only [determinant hc hd ha hb h]
  rw [(factor ha hb hc hd).2.2.2]
  unfold volume skew
  constructor
  · positivity
  field_simp
  linarith only [he]

private theorem quadratic (x y : ℝ) :
    1000 * |(1-x^2)-(1-y^2)| ≤ 500000*(x-y)^2+2-(1-x^2)-(1-y^2) := by
  rcases le_total (1-x^2) (1-y^2) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [sq_nonneg (1000*(x-y)-(x+y)),sq_nonneg (x-y)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith only [sq_nonneg (1000*(x-y)+(x+y)),sq_nonneg (x-y)]

theorem within (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1000*|first a b c d-second a b c d| ≤
      500000*gap a b c d+2*volume a b c d-first a b c d-second a b c d := by
  obtain ⟨hp,hq,-,hg⟩ := factor ha hb hc hd
  have h : 0 ≤ volume a b c d := by unfold volume; positivity
  rw [hp,hq,hg,← mul_sub,abs_mul,abs_of_nonneg h]
  linarith only [mul_le_mul_of_nonneg_left (quadratic (skew a b) (skew c d)) h]

theorem bounds (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (0 ≤ first a b c d ∧ first a b c d ≤ volume a b c d) ∧
    (0 ≤ second a b c d ∧ second a b c d ≤ volume a b c d) ∧
    0 ≤ joint a b c d ∧
    first a b c d+second a b c d-volume a b c d ≤ joint a b c d ∧
    joint a b c d ≤ first a b c d ∧ joint a b c d ≤ second a b c d := by
  obtain ⟨hp,hq,hj,-⟩ := factor ha hb hc hd
  have h : 0 ≤ volume a b c d := by unfold volume; positivity
  have h₁ : 0 ≤ first a b c d := by unfold first harm; positivity
  have h₂ : 0 ≤ second a b c d := by unfold second harm; positivity
  refine ⟨⟨h₁,?_⟩,⟨h₂,?_⟩,by unfold joint harm; positivity,?_,?_,?_⟩
  · rw [hp]
    exact mul_le_of_le_one_right h (sub_le_self _ (sq_nonneg _))
  · rw [hq]
    exact mul_le_of_le_one_right h (sub_le_self _ (sq_nonneg _))
  · rw [hp,hq,hj]
    linarith only [mul_nonneg h (mul_nonneg (sq_nonneg (skew a b)) (sq_nonneg (skew c d)))]
  · rw [hj,← hp]
    exact mul_le_of_le_one_right h₁ (sub_le_self _ (sq_nonneg _))
  rw [hj,mul_right_comm,← hq]
  exact mul_le_of_le_one_right h₂ (sub_le_self _ (sq_nonneg _))

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett
