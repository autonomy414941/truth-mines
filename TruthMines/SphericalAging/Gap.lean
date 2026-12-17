module

public import TruthMines.SphericalAging.Energy

/-!
# A monotone witness for misalignment of two projected states
-/

@[expose] public section

open Filter Set Real Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalAging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ} {a b s t : ℝ} {x y g j : H}

namespace Grading

variable (P : Grading H)


/-- Slack in Cauchy–Schwarz. -/
def gap (x y : H) : ℝ := ‖x‖ * ‖y‖ - ⟪x,y⟫

theorem gap_nonneg (x y : H) : 0 ≤ gap x y :=
  sub_nonneg.mpr ((le_abs_self _).trans (abs_real_inner_le_norm x y))

theorem gap_mono (x y : H) :
    Monotone fun a => gap (P a x) (P a y) := by
  intro a b h
  have cmp : ‖P a x‖ * ‖P a y‖ + ‖P.strip a b x‖ * ‖P.strip a b y‖ ≤
      ‖P b x‖ * ‖P b y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, show ‖P b x‖^2 = ‖P.strip a b x‖^2 + ‖P a x‖^2 by
      rw [P.strip_norm h]; ring,
      show ‖P b y‖^2 = ‖P.strip a b y‖^2 + ‖P a y‖^2 by rw [P.strip_norm h]; ring]
    linarith only [sq_nonneg (‖P a x‖ * ‖P.strip a b y‖ - ‖P a y‖ * ‖P.strip a b x‖)]
  have g := gap_nonneg (P.strip a b x) (P.strip a b y)
  rw [gap, P.strip_inner h] at g
  simp only [gap, P.left le_rfl]
  linarith only [cmp, g]

theorem scale_mono (m : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    scale m a ≤ scale m b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (Real.sqrt_nonneg _)

theorem power_gap (hm : 1 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b-a)^m ≤ b^m - a^m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  simp only [pow_succ]
  calc
    _ ≤ b^k * (b-a) := by gcongr; linarith
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab k) ha]

theorem scale_gap (hm : 2 ≤ m) (x y : H) (h : 0 ≤ ⟪x,y⟫) :
    (gap x y)^(m-1) + m * ⟪x,y⟫^(m-1) ≤ scale m ‖x‖ * scale m ‖y‖ := by
  have ht := gap_nonneg x y
  have hh := power_gap (show 1 ≤ m-1 by omega) h (sub_nonneg.mp ht)
  have e : scale m ‖x‖ * scale m ‖y‖ = m * (‖x‖ * ‖y‖)^(m-1) := by
    unfold scale
    rw [mul_mul_mul_comm, ← _root_.sq, Real.sq_sqrt (by positivity), mul_pow]
  rw [e]
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  change (gap x y)^(m-1) ≤ _ at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right h1 (pow_nonneg ht (m-1))]

theorem mixed_gap (hm : 2 ≤ m) (hpos : P.Positive x y)
    (ht : P.Mixed m x g y j) (hs : 0 ≤ s) (hsa : s ≤ a) (hab : a ≤ b) :
    (gap (P s x) (P s y))^(m-1) * (⟪P b x,y⟫ - ⟪P a x,y⟫) ≤
      scale m ‖P b x‖ * scale m ‖P b y‖ * ⟪P.strip a b x, P.strip a b y⟫ -
      ⟪P.strip a b g, P.strip a b j⟫ := by
  have ha := P.overlap_nonneg hpos (hs.trans hsa)
  have h' : ⟪P a x,y⟫ ≤ ⟪P b x,y⟫ := hpos hab
  have e := scale_gap hm (P b x) (P b y) (by rw [P.left le_rfl]; exact ha.trans h')
  rw [P.left le_rfl] at e
  have d := pow_le_pow_left₀ (gap_nonneg _ _) (P.gap_mono x y (hsa.trans hab)) (m-1)
  have f := mul_le_mul_of_nonneg_right ((add_le_add_left d _).trans e) (sub_nonneg.mpr h')
  rw [P.strip_inner hab, P.strip_inner hab, ht, ht]
  linarith only [f, power_upper m ha h']
