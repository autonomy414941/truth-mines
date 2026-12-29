module
public import TruthMines.Results.MyersPerryRigidity.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace TruthMines.Results.MyersPerryRigidity

/-- Scaled radial block of the singular commutator before perturbation.
Here x = f √s A, y = B / √s and z² is the weighted screen norm. -/
theorem singular_block (x y z : ℝ) :
    (x^2+y^2+z^2)/2 ≤ x^2 - 2*x*y + 4*y^2 + z^2 := by
  nlinarith [sq_nonneg (x-2*y), sq_nonneg y, sq_nonneg z]

/-- The exact log-weight potential multiplied by s². The middle term
on the left is −2s²Y(M). The smooth remainder R is s²□(p/s). -/
theorem scaled_potential (lam f Lf R : ℝ) :
    -lam*R - 2*lam^2*(lam+1/2)*(Lf-f^2) - lam^2*(lam+1/2)*f^2 =
      lam^2*(lam+1/2)*(f^2-2*Lf) - lam*R := by ring

theorem singular_potential {lam f Lf R : ℝ} (hl : 0 ≤ lam) (hf : 1 ≤ f)
    (hd : 4*Lf ≤ f^2) (hr : 4*|R| ≤ lam^2) :
    lam^3/4 ≤ lam^2*(lam+1/2)*(f^2-2*Lf) - lam*R := by
  have h : 1/2 ≤ f^2-2*Lf := by nlinarith
  have hb := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ lam^2*(lam+1/2))
  have he : 4*R ≤ lam^2 := by linarith [le_abs_self R]
  nlinarith [mul_le_mul_of_nonneg_left he hl, sq_nonneg lam]

end TruthMines.Results.MyersPerryRigidity
