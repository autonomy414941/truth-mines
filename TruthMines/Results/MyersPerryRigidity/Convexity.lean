module
public import TruthMines.Results.MyersPerryRigidity.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace TruthMines.Results.MyersPerryRigidity

/-- At fixed angular data the stationary radial numerator is quadratic. -/
def radial (a b P Q K u : ℝ) : ℝ :=
  (u - 1) * (u - a^2*b^2) * K +
    (b^2-a^2) * ((u+b^2)*P^2 - (u+a^2)*Q^2) -
    (1+a^2)*(1+b^2)*(b*P+a*Q)^2

theorem radial_margin (a b P Q K u : ℝ) :
    (u-1) * ((2*u-1-a^2*b^2)*K + (b^2-a^2)*(P^2-Q^2)) - radial a b P Q K u =
      (a*(1+b^2)*P + b*(1+a^2)*Q)^2 + (u-1)^2*K := by
  unfold radial
  ring

theorem strict_turn {a b P Q K u : ℝ} (hu : 1 < u) (hK : 0 < K)
    (hw : radial a b P Q K u = 0) :
    0 < (2*u-1-a^2*b^2)*K + (b^2-a^2)*(P^2-Q^2) := by
  have h := radial_margin a b P Q K u
  rw [hw, sub_zero] at h
  have hpos := mul_pos (pow_pos (sub_pos.mpr hu) 2) hK
  exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_nonneg_of_pos
    (sq_nonneg (a*(1+b^2)*P + b*(1+a^2)*Q)) hpos) (sub_nonneg.mpr hu.le)

/-- The shell is selected independently of the exterior germ. -/
theorem uniform_shell {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ ρ H : ℝ, 0 < ρ → ρ ≤ δ →
      H ≤ -c*ρ + C*ρ*Real.sqrt ρ → H ≤ -(c/2)*ρ ∧ H < 0 := by
  refine ⟨min (1/2) ((c/(2*C))^2), by positivity, min_le_left _ _, ?_⟩
  intro ρ H hρ hδ h
  have hs := (Real.sqrt_le_iff.mpr ⟨by positivity, hδ.trans (min_le_right _ _)⟩)
  have hb := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hs
  have he : H ≤ -(c/2)*ρ := by nlinarith [mul_le_mul_of_nonneg_right hb hρ.le]
  exact ⟨he, he.trans_lt (mul_neg_of_neg_of_pos (by linarith) hρ)⟩

/-- Outer compact levels carry timelike tangential integral curves. -/
theorem outer_timelike {F NN : ℝ} (hF : 0 < F) (h : F*NN < 1) :
    -F + F^2*NN < 0 := by nlinarith [mul_lt_mul_of_pos_left h hF]

/-- Scaled radial block of the log-weight commutator, before perturbation.
Here x = f √ρ A, y = B / √ρ and z² is the weighted screen norm. -/
theorem singular_block (x y z : ℝ) :
    (x^2+y^2+z^2)/2 ≤ x^2 - 2*x*y + 4*y^2 + z^2 := by
  nlinarith [sq_nonneg (x-2*y), sq_nonneg y, sq_nonneg z]

/-- Leading potential after setting F=ρf, μ=σ f/2 and σ=λ/ρ. -/
theorem singular_potential {ρ f Lf : ℝ} (hr : 0 < ρ) (h : 4*Lf ≤ f^2) :
    ρ*f^2/2 ≤ 4*(ρ*f)^2/ρ - f*(ρ*f) - 2*(ρ*f*f + ρ*Lf) := by
  rw [show 4*(ρ*f)^2/ρ = 4*ρ*f^2 by
    apply (div_eq_iff hr.ne').mpr
    ring]
  nlinarith [mul_le_mul_of_nonneg_left h hr.le]

/-- After summing the scalar wave and transport inequalities, absorb the
bounded first-order coupling uniformly in the two cutoff surfaces. -/
theorem absorb {W B lam C err : ℝ} (hw : 0 ≤ W) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hl : 2*C + 1 ≤ lam) (h : lam*W + lam^2*B ≤ C*(W+B) + err) :
    lam*(W+B) ≤ 2*err := by
  have hs : lam ≤ lam^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hs hb,
    mul_le_mul_of_nonneg_right hl (add_nonneg hw hb)]

/-- Divide the integrated estimate by the maximum squared weight on the
cutoff support. Any unweighted energy on an inner band then vanishes.
This only uses monotonicity of the weight and arbitrarily large parameters. -/
theorem inner_energy_zero {E C err threshold : ℝ} (he : 0 ≤ E) (hc : 0 ≤ C)
    (estimate : ∀ lam : ℝ, threshold ≤ lam →
      ∃ W B : ℝ, 0 ≤ W ∧ 0 ≤ B ∧ E ≤ W + B ∧
        lam*W + lam^2*B ≤ C*(W+B) + err) : E = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne he (Ne.symm h)
  let lam := max threshold (max (2*C+1) (2*err/E+1))
  obtain ⟨W,B,hw,hb,hi,hs⟩ := estimate lam (le_max_left _ _)
  have hl : 2*C+1 ≤ lam := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha := absorb hw hb hc hl hs
  have ht : 2*err/E < lam := lt_of_lt_of_le (lt_add_one _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  exact (not_le.mpr ((div_lt_iff₀ hp).mp ht))
    ((mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ lam)).trans ha)

end TruthMines.Results.MyersPerryRigidity
