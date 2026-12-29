module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentSquare
import Mathlib.Tactic

/-! # Hermitian margins for the oriented type-D coefficients -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent

/-- A uniform quantitative margin for both principal minors, after subtracting
the energy weights times `margin * n₂`. -/
def Margin (margin n₂ : ℝ) (L H B : ℂ) : Prop :=
  let A := conj (H+B)
  let C := H-B
  0 < k₁ n₂ A C B-12*margin*n₂ ∧ 0 < k₂ n₂ A C B-5*margin*n₂ ∧
    Complex.normSq (cross L A C B) <
      4*(k₁ n₂ A C B-12*margin*n₂)*(k₂ n₂ A C B-5*margin*n₂)

theorem typeD_coefficients (n₂ : ℝ) (L H B : ℂ) :
    (k₁ n₂ (conj (H+B)) (H-B) B =
      18*n₂-3*Complex.normSq B-Complex.normSq (H+3*B)/20) ∧
    (k₂ n₂ (conj (H+B)) (H-B) B =
      15*n₂/2-5*Complex.normSq B/4-Complex.normSq (5*H+11*B)/192) ∧
    cross L (conj (H+B)) (H-B) B =
      L*(11*H+5*B)+conj B*((5*conj H+3*conj B)/4) := by
  simp only [k₁,k₂,cross,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    div_eq_mul_inv, map_add,map_sub,Complex.conj_conj]
  constructor
  · norm_num; ring
  constructor
  · norm_num; ring
  · ring

private theorem upper_lin (v w : ℂ) (m n : ℕ) :
    ‖(m:ℂ)*v+(n:ℂ)*w‖ ≤ (m:ℝ)*‖v‖+(n:ℝ)*‖w‖ := by
  simpa [norm_mul] using norm_add_le ((m:ℂ)*v) ((n:ℂ)*w)

private theorem upper_sq (v : ℂ) {u : ℝ} (hv : ‖v‖ ≤ u) :
    Complex.normSq v ≤ u^2 := by
  simpa only [Complex.sq_norm] using pow_le_pow_left₀ (norm_nonneg v) hv 2

/-- A coarse homogeneous test which is useful up to and across all four
edges; the diagonal terms and the off-diagonal are bounded separately. -/
theorem margin_of_norm_bounds {L H B : ℂ} {n h b e : ℝ}
    (hn : 0 < n) (_hh : 0 ≤ h) (hb : 0 ≤ b)
    (hL : ‖L‖ ≤ n) (hH : ‖H‖ ≤ h*n) (hB : ‖B‖ ≤ b*n)
    (u : 0 < 360-60*b^2-(h+3*b)^2-240*e)
    (v : 0 < 1440-240*b^2-(5*h+11*b)^2-960*e)
    (d : 240*(44*h+20*b+5*b*h+3*b^2)^2 <
      4*(360-60*b^2-(h+3*b)^2-240*e)*(1440-240*b^2-(5*h+11*b)^2-960*e)) :
    Margin e (n^2) L H B := by
  have hs := typeD_coefficients (n^2) L H B
  have c₁ : ‖H+3*B‖ ≤ (h+3*b)*n := by
    have hw := upper_lin H B 1 3
    norm_num at hw; linarith
  have c₂ : ‖5*H+11*B‖ ≤ (5*h+11*b)*n := by
    have hw := upper_lin H B 5 11
    norm_num at hw; linarith
  have h₁ : (360-60*b^2-(h+3*b)^2-240*e)*n^2 ≤
      20*(k₁ (n^2) (conj (H+B)) (H-B) B-12*e*n^2) := by
    rw [hs.1]; nlinarith only [upper_sq B hB, upper_sq _ c₁]
  have h₂ : (1440-240*b^2-(5*h+11*b)^2-960*e)*n^2 ≤
      192*(k₂ (n^2) (conj (H+B)) (H-B) B-5*e*n^2) := by
    rw [hs.2.1]; nlinarith only [upper_sq B hB, upper_sq _ c₂]
  have c₃ : ‖11*H+5*B‖ ≤ (11*h+5*b)*n := by
    have hw := upper_lin H B 11 5
    norm_num at hw; linarith
  have c₄ : ‖5*conj H+3*conj B‖ ≤ (5*h+3*b)*n := by
    have hw := upper_lin (conj H) (conj B) 5 3
    norm_num at hw; linarith
  have cr : ‖cross L (conj (H+B)) (H-B) B‖ ≤ (44*h+20*b+5*b*h+3*b^2)*n^2/4 := by
    rw [hs.2.2]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_div, Complex.norm_conj]
    norm_num
    have x := mul_le_mul hL c₃ (norm_nonneg _) hn.le
    have y := mul_le_mul hB (div_le_div_of_nonneg_right c₄ (by norm_num : (0:ℝ) ≤ 4))
      (div_nonneg (norm_nonneg _) (by norm_num)) (mul_nonneg hb hn.le)
    linarith
  have nn : 0 < n^2 := sq_pos_of_pos hn
  constructor
  · nlinarith only [h₁,mul_pos u nn]
  constructor
  · nlinarith only [h₂,mul_pos v nn]
  · have big := mul_le_mul h₁ h₂ (mul_nonneg v.le nn.le) ((mul_pos u nn).le.trans h₁)
    have qw := upper_sq _ cr
    have gg := mul_lt_mul_of_pos_right d (mul_pos nn nn)
    nlinarith only [big, qw, gg]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
