import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Two charges and a positive family of twisted heat traces

The trace estimates below separate the group-theoretic choice of twist from
the analytic work required to estimate the omitted spectrum. The four listed
terms may be any particular eigenstates. Degeneracies are permitted.
-/

set_option autoImplicit false
noncomputable section
namespace TwistTest
open Real
abbrev Bits := Bool × Bool × Bool

def zero : Bits := (false, false, false)

def odd (a x : Bits) : Bool :=
  xor (xor (a.1 && x.1) (a.2.1 && x.2.1)) (a.2.2 && x.2.2)

def sign (a x : Bits) : ℝ := if odd a x then -1 else 1

/-- Any two nontrivial characters, even if equal, can be made negative together. -/
theorem simultaneous : ∀ x y : Bits, x ≠ zero → y ≠ zero →
    ∃ a : Bits, odd a x = true ∧ odd a y = true := by
  decide

/-- tail a is the signed contribution of all the other levels, bounded above
by their untwisted heat. The charge of the first and fourth states is arbitrary. -/
theorem forced_neutral {a b c d : ℝ} {w x y z : Bits} {tail : Bits → ℝ} {B : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ht : ∀ h, tail h ≤ B)
    (hp : ∀ h, 0 ≤ a * sign h w + b * sign h x + c * sign h y + d * sign h z + tail h)
    (h : a + d + B < b + c) : x = zero ∨ y = zero := by
  by_contra! hn
  obtain ⟨j, hx, hy⟩ := simultaneous x y hn.1 hn.2
  have hs (e : Bits) : sign j e ≤ 1 := by
    unfold sign
    split <;> norm_num
  have ht' := hp j
  rw [show sign j x = -1 by simp [sign,hx], show sign j y = -1 by simp [sign,hy]] at ht'
  linarith [mul_le_mul_of_nonneg_left (hs w) ha, mul_le_mul_of_nonneg_left (hs z) hd, ht j]

/-- The strict imbalance persists without resolving any of the four levels
in charge, provided the total positive error is small enough. -/
theorem robust_neutral {a b c d δ η : ℝ} {w x y z : Bits} {tail : Bits → ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ht : ∀ h, tail h ≤ η)
    (hp : ∀ h, 0 ≤ a * sign h w + b * sign h x + c * sign h y + d * sign h z + tail h)
    (hg : δ ≤ b + c - (a + d)) (hη : η < δ) : x = zero ∨ y = zero :=
  forced_neutral ha hd ht hp (by linarith)

/-- A quadratic estimate on [0, 1/2] from the elementary exponential estimates. -/
private lemma small_cosh {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1/2) :
    cosh x ≤ 1 + x^2 := by
  have h₂ : exp x - 1 ≤ 2*x := by
    have h₃ := exp_bound_div_one_sub_of_interval hx (by linarith)
    have h₄ : 1/(1-x) ≤ 1 + 2*x := by
      rw [div_le_iff₀ (by linarith : 0 < 1-x)]
      nlinarith [mul_nonneg hx (show 0 ≤ 1/2-x by linarith)]
    linarith
  have h₅ : 1 - exp (-x) ≤ x := by linarith [add_one_le_exp (-x)]
  have h₆ := mul_le_mul h₂ h₅ (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
    (by positivity)
  rw [cosh_eq]
  have hx' : exp x * exp (-x) = 1 := by rw [← exp_add];simp
  nlinarith

/-- Analytical reduction for the four normalized energies in the thin box. -/
theorem splitting {A B : ℝ} (ha : 0 ≤ A) (has : A ≤ 1/20)
    (hb : 0 ≤ B) (hh : A^2 ≤ B/100) :
    3*B ≤ 2 * exp (-2*(A-B)) - (1 + exp (-4*A)) := by
  have hc := small_cosh (show 0 ≤ 2*A by linarith) (by linarith)
  have h₁ : 19/10 * B ≤ exp (2*B) - cosh (2*A) := by
    linarith [add_one_le_exp (2*B)]
  have h₂ : 9/10 ≤ exp (-2*A) := by linarith [add_one_le_exp (-2*A)]
  calc
    3*B ≤ 2 * (9/10) * (19/10 * B) := by linarith
    _ ≤ 2 * exp (-2*A) * (exp (2*B) - cosh (2*A)) := by
      gcongr
    _ = _ := by
      rw [cosh_eq]
      have hu : exp (-2*A) * exp (2*A) = 1 := by rw [← exp_add]; ring_nf; simp
      have hv : exp (-2*A) * exp (-(2*A)) = exp (-4*A) := by rw [← exp_add]; ring_nf
      have hw : exp (-2*A) * exp (2*B) = exp (-2*(A-B)) := by rw [← exp_add]; ring_nf
      linear_combination -hu - hv + 2*hw

end TwistTest
