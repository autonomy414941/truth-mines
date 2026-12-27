module

public import TruthMines.Results.RingSpinHolonomy.InputRotations
public import TruthMines.Results.RingSpinHolonomy.WeightSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The two angular symmetries reduce the projective curvature test to one of four weights. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

private lemma plane_mixed : plane₁ * mixed = -(mixed * plane₁) ∧
    plane₂ * mixed = -(mixed * plane₂) ∧ plane₁ * flipLift = -(flipLift * plane₁) ∧
    plane₂ * flipLift = -(flipLift * plane₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [plane₁, plane₂, Matrix.neg_apply, diagonal_mul, mul_diagonal] <;>
    simp [mixed, flipLift]

lemma spin_first (w : Pair) : plane₁ * spin02 w = -(spin02 w * plane₁) := by
  unfold spin02
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, plane_mixed.1, plane_mixed.2.2.1, smul_neg, smul_neg]
  abel

lemma spin_second (w : Pair) : plane₂ * spin02 w = -(spin02 w * plane₂) := by
  unfold spin02
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, plane_mixed.2.1, plane_mixed.2.2.2, smul_neg, smul_neg]
  abel

variable {n : ℕ} {A : Law n}

theorem Natural.necessary (h : Natural A) (p : Test n)
    (hc : CommonLine (curvature A p) (curvature12 A p)) :
    ∃ k, entry (curvature A p) k = 0 := by
  have h₁ : plane₁ * delta A p 0 2 = -(delta A p 0 2 * plane₁) := by
    simpa [halfFirst] using (h.first p).conjugate h (match_first p) 0 2
  have h₂ : plane₂ * delta A p 0 2 = -(delta A p 0 2 * plane₂) := by
    simpa [halfSecond] using (h.second p).conjugate h (match_second p) 0 2
  have h₃ : turn₁ * delta A p 0 2 = delta A p 1 2 * turn₁ := by
    simpa [quarterFirst] using (h.quarter p).conjugate h (match_turn p) 0 2
  apply common_zero _ _ _ hc
  · rw [curvature, mul_add, add_mul, spin_first, h₁, neg_add]
  · rw [curvature, mul_add, add_mul, spin_second, h₂, neg_add]
  · have eq : turn₁ * spin02 p.1.2.2 = plane₁ * spin02 p.1.2.2 * turn₁ :=
      anti_square (spin_first _)
    rw [curvature, curvature12, mul_add, add_mul, eq, h₃]

/-- For a fixed weight the sign is determined by which half of the spin
representation contains that weight. -/
def chirality : Ix → ℝ := ![1,-1,-1,1]

lemma entry_spin (F : EndS) (w : Pair) (k : Ix) :
    entry (spin02 w + F) k =
      ((w.1 + chirality k * w.2 : ℝ) : ℂ) / 4 + entry F k := by
  fin_cases k <;> simp [entry, parity, opposite, spin02, chirality, mixed, flipLift,
    Complex.real_smul] <;> ring

end TruthMines.Results.RingSpinHolonomy
