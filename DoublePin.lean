module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Shared moving targets in two successive pairs of plane steps

The two old edges have increments a,d and the target edge has
increment t. The limiting cost can vanish at nonzero relative chord.
Below, this chord pays for both distances to the target, with flexible
prices. No positivity of the subtracted Wilson term is postulated.
-/
@[expose] public section
namespace DoublePin
open scoped RealInnerProductSpace

noncomputable def phi (L : ℝ) := 2-(max 0 (2-L))^2/2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def loss (x y : E) : ℝ := 1-⟪x,y⟫

theorem projection {a d t : E} (ha : ‖a‖=1) (hd : ‖d‖=1) (ht : ‖t‖=1) :
    loss a d ≤ 2-(2-(loss a t+loss d t))^2/2 := by
  have h := abs_real_inner_le_norm (a+d) t
  rw [ht,mul_one,inner_add_left] at h
  have s := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,norm_add_sq_real,ha,hd] at s
  unfold loss
  linarith only [s]

theorem unit {a t : E} (ha : ‖a‖=1) (ht : ‖t‖=1) :
    0 ≤ loss a t ∧ loss a t ≤ 2 := by
  have h := abs_real_inner_le_norm a t
  rw [ha,ht,mul_one] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold loss
  constructor <;> linarith

theorem oneLeg {x y : ℝ} (hx : x ≤ 2) (hy : 0 ≤ y) (hl : 0 ≤ x+y) :
    x ≤ phi (x+y) := by
  unfold phi
  rcases le_total 0 (2-(x+y)) with h|h
  · rw [max_eq_right h]
    nlinarith only [mul_nonneg h hl, hy]
  · rw [max_eq_left h]
    linarith

variable {L R : ℝ}
theorem pin (h : R ≤ 2-(2-L)^2/2) : 0 ≤ phi L - R := by
  unfold phi
  rcases le_total 0 (2-L) with e|e
  · rw [max_eq_right e]
    linarith
  · rw [max_eq_left e]
    linarith [sq_nonneg (2-L)]

theorem pair (hL : 0 ≤ L) (h : R ≤ 2-(2-L)^2/2) :
    L ≤ 2*(phi L-R)+1.5*R ∧ L ≤ 9*(phi L-R)+1.032*R := by
  unfold phi
  rcases le_total 0 (2-L) with e|e
  · rw [max_eq_right e]
    constructor <;> linarith only [h,mul_nonneg e hL,hL]
  · rw [max_eq_left e]
    constructor
    · linarith only [h,sq_nonneg (L-4)]
    · linarith only [h,sq_nonneg (7.968*(2-L)+1)]

theorem near (hL : 0 ≤ L) (hS : L ≤ 0.02) :
    L ≤ 0.51*((phi L-R)+R) := by
  unfold phi
  rw [max_eq_right (show 0 ≤ 2-L by linarith)]
  nlinarith

/-- Last scalar absorption. The directed Cauchy estimate and the
    word and pin support bounds are external hypotheses. S is the
    increment with its tangent subtracted. -/
theorem supported {a z s g : ℝ} (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hG : g ≤ 0.00000002)
    (hroute : a ≤ 35000*z+40000000*(2048*g)^2*a)
    (hcost : z-(70*g+0.000000000001)*a ≤ s) :
    0.000025*a ≤ s := by
  have aux : (2048*g)^2 ≤ (2048*0.00000002 : ℝ)^2 := by
    gcongr
  linarith only [ha,hroute,hcost,mul_le_mul_of_nonneg_right hG ha,
    mul_le_mul_of_nonneg_right aux ha]

end DoublePin

