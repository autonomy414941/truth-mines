module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.InternalDynamics

/-!
# Differentiating the Heisenberg evolution

The two signs of conjugation are kept explicit because the backwards
internal evolution cancels the interaction inside a specified region.
-/

@[expose] public section

open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}
variable {H : ℝ → SpinOp d} {U : ℝ → ℝ → SpinOp d}

theorem heisenberg_sub (U : ℝ → ℝ → SpinOp d) (t s : ℝ) (A B : SpinOp d) :
    heisenberg U t s (A - B) = heisenberg U t s A - heisenberg U t s B := by
  simp [heisenberg, mul_sub, sub_mul]

theorem heisenberg_smul (U : ℝ → ℝ → SpinOp d) (t s : ℝ) (c : ℂ) (A : SpinOp d) :
    heisenberg U t s (c • A) = c • heisenberg U t s A := by
  simp [heisenberg]

theorem heisenberg_sum {γ : Type*} (U : ℝ → ℝ → SpinOp d) (t s : ℝ)
    (I : Finset γ) (A : γ → SpinOp d) :
    heisenberg U t s (∑ i ∈ I, A i) = ∑ i ∈ I, heisenberg U t s (A i) := by
  simp [heisenberg, Finset.mul_sum, Finset.sum_mul]

theorem heisenberg_isHermitian (U : ℝ → ℝ → SpinOp d) (t s : ℝ) {A : SpinOp d}
    (hA : A.IsHermitian) : (heisenberg U t s A).IsHermitian := by
  change star (heisenberg U t s A) = heisenberg U t s A
  simp [heisenberg, star_mul, show star A = A from hA, mul_assoc]

theorem heisenberg_mul (hU : IsMatrixPropagator H a b U)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (A B : SpinOp d) :
    heisenberg U t s (A * B) = heisenberg U t s A * heisenberg U t s B := by
  have hh : U t s * star (U t s) = 1 := Matrix.mem_unitaryGroup_iff.mp (hU.unitary t ht s hs)
  symm
  calc
    _ = star (U t s) * A * (U t s * star (U t s)) * B * U t s := by
      simp only [heisenberg, mul_assoc]
    _ = _ := by simp [heisenberg, hh, mul_assoc]

theorem heisenberg_commutator (hU : IsMatrixPropagator H a b U)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (A B : SpinOp d) :
    heisenberg U t s (⁅A, B⁆) =
      ⁅heisenberg U t s A, heisenberg U t s B⁆ := by
  simp only [Ring.lie_def, heisenberg_sub, heisenberg_mul hU ht hs]

theorem norm_reverse_unitary_conjugate {V : SpinOp d}
    (hV : V ∈ Matrix.unitaryGroup (SpinWord d) ℂ) (A : SpinOp d) :
    ‖V * A * star V‖ = ‖A‖ := by
  let W : unitary (SpinOp d) := ⟨V, hV⟩
  change ‖(W : SpinOp d) * A * ((star W : unitary (SpinOp d)) : SpinOp d)‖ = ‖A‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- The adjoint of a propagator differentiates by right multiplication. -/
theorem star_propagator_derivative (hU : IsMatrixPropagator H a b U)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hH : (H t).IsHermitian) :
    HasDerivWithinAt (fun r => star (U r s))
      (Complex.I • (star (U t s) * H t)) (Icc a b) t := by
  have hv := (hU.hasDerivWithinAt s hs t ht).star
  have hd : star ((-Complex.I) • (H t * U t s)) = Complex.I • (star (U t s) * H t) := by
    rw [star_smul, star_mul, show star (H t) = H t from hH]
    simp
  rw [hd] at hv
  exact hv

theorem reverseHeisenberg_hasDerivWithinAt (hU : IsMatrixPropagator H a b U)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hH : (H t).IsHermitian)
    (A : SpinOp d) :
    HasDerivWithinAt (fun r => U r s * A * star (U r s))
      ((-Complex.I) • ⁅H t, U t s * A * star (U t s)⁆) (Icc a b) t := by
  have hv := ((hU.hasDerivWithinAt s hs t ht).mul_const A).mul
    (star_propagator_derivative hU ht hs hH)
  have hd :
      ((-Complex.I) • (H t * U t s) * A) * star (U t s) +
        (U t s * A) * (Complex.I • (star (U t s) * H t)) =
      (-Complex.I) • ⁅H t, U t s * A * star (U t s)⁆ := by
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub, neg_smul, neg_mul,
      mul_assoc]
    abel
  rw [hd] at hv
  exact hv

theorem heisenberg_hasDerivWithinAt (hU : IsMatrixPropagator H a b U)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hH : (H t).IsHermitian)
    {A : ℝ → SpinOp d} {D : SpinOp d} (hA : HasDerivWithinAt A D (Icc a b) t) :
    HasDerivWithinAt (fun r => heisenberg U r s (A r))
      (Complex.I • heisenberg U t s (⁅H t, A t⁆) + heisenberg U t s D)
      (Icc a b) t := by
  have hv := ((star_propagator_derivative hU ht hs hH).mul hA).mul
    (hU.hasDerivWithinAt s hs t ht)
  have hd :
      (Complex.I • (star (U t s) * H t) * A t + star (U t s) * D) * U t s +
        (star (U t s) * A t) * ((-Complex.I) • (H t * U t s)) =
      Complex.I • heisenberg U t s (⁅H t, A t⁆) + heisenberg U t s D := by
    simp only [heisenberg, Ring.lie_def, add_mul, mul_sub, sub_mul, smul_sub, smul_mul_assoc,
      mul_smul_comm, neg_smul, mul_neg, mul_assoc]
    abel
  simp only [Pi.mul_apply] at hv
  rw [hd] at hv
  exact hv

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
