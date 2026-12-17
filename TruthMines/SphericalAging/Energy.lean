module

public import TruthMines.SphericalAging.Refine

/-!
# Sharp energy bound on every interval of a grading
-/

@[expose] public section

open Filter Set Real Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalAging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ} {a b s t : ℝ} {x y g j : H}


def scale (m : ℕ) (b : ℝ) : ℝ := √(m:ℝ) * b^(m-1)

theorem scale_nonneg (m : ℕ) (ha : 0 ≤ a) : 0 ≤ scale m a := by
  unfold scale
  positivity

theorem step_error (hm : 1 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b) :
    scale m b * (b^2-a^2) ≤ cap m * (b^(m+1)-a^(m+1)) +
      2 * √(m:ℝ) * (b^m - a^m) * (b-a) := by
  have hb := ha.trans hab
  calc
    _ ≤ scale m b * (2*b * (b-a)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b-a)]) (scale_nonneg _ hb)
    _ = 2 * √(m:ℝ) * b^m * (b-a) := by
      unfold scale
      rw [show b^m = b^(m-1)*b by rw [← pow_succ, Nat.sub_add_cancel hm]]
      ring
    _ ≤ _ := by linarith only [power_step m ha hab]

/-- Difference from the sharp upper bound at the state's own norm. -/
def loss (m : ℕ) (x g : H) : ℝ := cap m * ‖x‖^(m+1) - ⟪x,g⟫

namespace Grading

variable (P : Grading H)

theorem norm_increment (hg : P.Power m x g) (h : a ≤ b) :
    ‖P.strip a b g‖ ≤ scale m ‖P b x‖ * ‖P.strip a b x‖ := by
  have e : ‖P.strip a b g‖^2 ≤ (scale m ‖P b x‖ * ‖P.strip a b x‖)^2 := by
    rw [mul_pow, P.strip_norm h, P.strip_norm h, hg, hg]
    exact square_power m (norm_nonneg _) (P.mono x h)
  exact le_of_sq_le_sq e (mul_nonneg (scale_nonneg _ (norm_nonneg _)) (norm_nonneg _))

theorem inner_increment (hg : P.Power m x g) (h : a ≤ b) :
    ⟪P b x,g⟫ - ⟪P a x,g⟫ ≤ scale m ‖P b x‖ * (‖P b x‖^2-‖P a x‖^2) := by
  rw [← P.strip_inner h, ← P.strip_norm h, _root_.sq, ← mul_assoc, mul_comm _ ‖P.strip a b x‖]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (P.norm_increment hg h) (norm_nonneg _)))

/-- The energy lost on a strip is nonnegative, even when both endpoint norms are small. -/
theorem loss_mono (hm : 1 ≤ m) (hg : P.Power m x g) :
    Monotone fun a => loss m (P a x) (P a g) := by
  let w := fun a => ‖P a x‖^m + ‖P a x‖
  have hw : Continuous w := ((P.mass x).pow m).add (P.mass x)
  have hw' : Monotone w := by
    intro a b h
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (P.mono x h) _) (P.mono x h)
  intro a b h
  apply neg_le_neg_iff.mp
  apply refine (f := fun t => -loss m (P t x) (P t g)) h hw (2 * √(m:ℝ)) _ hw'
  intro s t _ hst _
  simp only [loss, P.left le_rfl]
  have e := (P.inner_increment hg hst).trans (step_error hm (norm_nonneg _) (P.mono x hst))
  have ee : (‖P t x‖^m - ‖P s x‖^m) * (‖P t x‖ - ‖P s x‖) ≤ (w t - w s)^2 := by
    unfold w
    nlinarith [sq_nonneg (‖P t x‖^m - ‖P s x‖^m), sq_nonneg (‖P t x‖ - ‖P s x‖),
      sq_nonneg ((‖P t x‖^m - ‖P s x‖^m) + (‖P t x‖ - ‖P s x‖))]
  linarith only [e, mul_le_mul_of_nonneg_left ee (Real.sqrt_nonneg m)]

theorem loss_nonneg (hm : 1 ≤ m) (hg : P.Power m x g) : 0 ≤ loss m x g := by
  simpa [P.start, P.stop, loss] using P.loss_mono hm hg zero_le_one

theorem cap_upper (hm : 1 ≤ m) (hg : P.Power m x g) (a : ℝ) :
    ⟪P a x,g⟫ ≤ cap m * ‖P a x‖^(m+1) := by
  have e := P.loss_nonneg hm (P.power_cut hg a)
  rwa [loss, P.left le_rfl, sub_nonneg] at e

theorem cap_lower (hm : 1 ≤ m) (hg : P.Power m x g) (ha : a ≤ 1) :
    cap m * ‖P a x‖^(m+1) - loss m x g ≤ ⟪P a x,g⟫ := by
  have e := P.loss_mono hm hg ha
  dsimp at e
  rw [P.stop, P.stop, loss, P.left le_rfl] at e
  exact sub_le_comm.mp e
