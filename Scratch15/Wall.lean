import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Projection.Wall

variable {K : Type*} [Field K]

/-- Normalization of the angular error on the side s = 1 + δ - u. -/
def term (H c w f g M : K) := (c * H * g + w * (M-H) * f)
def denom (H c w f g m : K) := term H c w f g m

theorem changeDir (H c w f g M m : K) (hm : denom H c w f g m ≠ 0) :
    term H c w f g M / denom H c w f g m =
        1 + w * f * (M - m) / denom H c w f g m := by
  field_simp
  unfold denom term
  ring

/-- Numerators of the limiting two-step transfer coefficients. -/
def tr (b l v : K) := b*l + b^2*(1-b^2)*v + 2*b^4*v^2
def dt (b v : K) := b^2*(1-v)*(1-b^2*v)
def sc (b v : K) := (1+b^2*v)^2

theorem gap (b l v : K) :
    sc b v + dt b v - tr b l v = 1+b^2-b*l := by
  unfold sc dt tr
  ring

theorem gapMinus (b l v : K) :
    sc b v + dt b v + tr b l v =
    1+b^2+b*l + 2*b^2*(1-b^2)*v + 4*b^4*v^2 := by
  unfold sc dt tr
  ring

theorem schur {b l v : ℝ} (hb : 0 < b) (hb' : b < 1) (hv : 0 ≤ v)
    (hv' : v ≤ 1) (hl : |l| ≤ 2) :
    0 ≤ dt b v ∧ dt b v < sc b v ∧ |tr b l v| < sc b v + dt b v := by
  have h₁ : 0 < 1-b^2 := by nlinarith
  have h₂ : b^2*v ≤ 1 := by nlinarith
  have h₃ : 0 ≤ 1-b^2*v := sub_nonneg.mpr h₂
  have h₄ : 0 ≤ 1-v := sub_nonneg.mpr hv'
  refine ⟨by unfold dt; positivity, ?_, ?_⟩
  · have hm : (1-v)*(1-b^2*v) ≤ 1 :=
      le_trans (mul_le_of_le_one_right h₄ (by nlinarith [show 0 ≤ b^2*v by positivity])) (by linarith)
    have hc : b^2*(1-v)*(1-b^2*v) ≤ b^2 := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (sq_nonneg b) hm
    unfold dt sc
    nlinarith [show 0 ≤ b^2*v by positivity]
  · have hh := sq_pos_of_pos (sub_pos.mpr hb')
    apply abs_lt.mpr
    constructor
    · have hpos : 0 < sc b v + dt b v + tr b l v := by
        rw [gapMinus]
        have hz : 0 < 1+b^2+b*l := by nlinarith [(abs_le.mp hl).1]
        positivity
      linarith
    · have hpos : 0 < sc b v + dt b v - tr b l v := by
        rw [gap]
        nlinarith [(abs_le.mp hl).2]
      linarith

end Projection.Wall
