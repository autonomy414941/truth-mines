module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BennettMasses
import Mathlib.Tactic

/-!
# Both swap covariances in absolute value

The smaller short-ensemble mean squared can be used as a common
denominator for both covariances. Neither covariance is replaced by
a difference between partition functions in the conclusion.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

/-- Normalized expectation in a pairing of two cuts. -/
def expect {X : Type*} [MeasurableSpace X] (μ : Measure X) (L R f : X → ℝ) :=
  (∫ x, L x*R x*f x ∂μ) / (∫ x, L x*R x ∂μ)

def cov {X : Type*} [MeasurableSpace X] (μ : Measure X) (L R f g : X → ℝ) :=
  expect μ L R (fun x => f x*g x) - expect μ L R f * expect μ L R g

private theorem scale {A B P Q J : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h : Prices (A/B) (P/B) (Q/B) (J/B)) :
    let x := P/4/A
    let y := Q/4/A
    0.495 ≤ min x y ∧
    |J/8/A-x*y|+B/A*|J/8/B-(P/4/B)*(Q/4/B)| ≤ 0.009892*(min x y)^2 := by
  intro x y
  obtain ⟨-, -, hp,hq,-⟩ := h.range
  have hp' : 0 < P := by
    rw [le_div_iff₀ hb] at hp
    linarith only [hp,hb]
  have hq' : 0 < Q := by
    rw [le_div_iff₀ hb] at hq
    linarith only [hq,hb]
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : (min (P/B) (Q/B))/(4*(A/B)) = min x y := by
    unfold x y
    rw [min_div_div_right hb.le,min_div_div_right ha.le,min_div_div_right (by norm_num : (0:ℝ) ≤ 4)]
    field_simp
  have hv : |J/8/A-x*y|+B/A*|J/8/B-(P/4/B)*(Q/4/B)| =
      total (A/B) (P/B) (Q/B) (J/B) * (x*y) := by
    have h₁ : (gain (A/B) (P/B) (Q/B) (J/B) - 1)*(x*y) = J/8/A-x*y := by
      unfold x y gain
      field_simp
      ring
    have h₂ : (gain (A/B) (P/B) (Q/B) (J/B) - A/B)*(x*y) = B/A*(J/8/B-(P/4/B)*(Q/4/B)) := by
      unfold x y gain
      field_simp
      ring
    rw [total,add_mul,← abs_of_pos (div_pos hb ha),← abs_mul,← h₂,abs_mul,
      ← h₁,abs_mul,abs_of_pos (mul_pos hx hy)]
  have hr : max (P/B) (Q/B) / min (P/B) (Q/B) * (min x y)^2 = x*y := by
    have hw : max (P/B) (Q/B) / min (P/B) (Q/B) = max x y / min x y := by
      unfold x y
      rw [min_div_div_right hb.le,max_div_div_right hb.le,min_div_div_right ha.le,
        max_div_div_right ha.le,min_div_div_right (by norm_num : (0:ℝ) ≤ 4),
        max_div_div_right (by norm_num : (0:ℝ) ≤ 4)]
      have : 0 < min P Q := lt_min hp' hq'
      field_simp
    rw [hw]
    rcases le_total x y with hh|hh
    · rw [min_eq_left hh,max_eq_right hh]
      field_simp
    rw [min_eq_right hh,max_eq_left hh]
    field_simp
  obtain ⟨hl,hr'⟩ := h.minimum_price
  rw [he] at hl
  rw [hv,← hr,← mul_assoc]
  exact ⟨hl,mul_le_mul_of_nonneg_right hr' (sq_nonneg _)⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a c : X → ℝ} {A B : ℝ} {τ : X ≃ᵐ X}

local notation "b" => (a ∘ τ)
local notation "d" => (c ∘ τ)
local notation "E" => moment μ a b c d
local notation "F" => apply4 a b c d

namespace Stage

theorem absolute (h : Stage μ τ a c A B)
    (hp : Prices (A/B) (E first/B) (E second/B) (E joint/B)) :
    let l := min (expect μ a c (mark a b)) (expect μ a c (mark c d))
    0.495 ≤ l ∧
    |cov μ a c (mark a b) (mark c d)| + B/A*|cov μ b c (mark b a) (mark c d)| ≤
      0.009892*l^2 := by
  obtain ⟨hl,hl'⟩ := h.exchange_left
  obtain ⟨hr,hr'⟩ := h.exchange_right
  obtain ⟨hj,hj'⟩ := exchange_both (μ := μ) (a := a) (c := c) (τ := τ)
  simp only [cov,expect,h.same,h.across,hl,hl',hr,hr',hj,hj']
  exact scale h.small h.large hp

theorem relative (h : Stage μ τ a c A B)
    (hc : A ≤ 1.004933^2*B)
    (ha : Integrable (fun x => (a x)^2) μ) (hb : Integrable (fun x => (c x)^2) μ)
    (h₁ : (1-1e-9)^2*(∫ x, (a x)^2 ∂μ) ≤ A)
    (h₂ : (1-1e-9)^2*(∫ x, (c x)^2 ∂μ) ≤ A) :
    let l := min (expect μ a c (mark a b)) (expect μ a c (mark c d))
    0.495 ≤ l ∧
    |cov μ a c (mark a b) (mark c d)| + B/A*|cov μ b c (mark b a) (mark c d)| ≤
      0.009892*l^2 := h.absolute (h.paired_price hc ha hb h₁ h₂)

end Stage

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett
