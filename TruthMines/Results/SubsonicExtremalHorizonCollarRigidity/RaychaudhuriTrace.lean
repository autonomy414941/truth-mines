/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The nonnegative null deformation square and periodic Raychaudhuri

For a positive angular metric and a symmetric variation, the trace
of the square of the mixed deformation endomorphism is nonnegative,
with equality only for zero variation. The proof uses the actual
positive-matrix factorization, not an assumption on the sign of the
coordinate entries. The second theorem is the periodic affine
Raychaudhuri comparison on the entire real generator line.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix
open scoped Topology MatrixOrder

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- Trace of the true mixed deformation square, with its exact equality
case in a positive, not necessarily orthonormal, angular metric. -/
theorem mixed_deformation_trace_sq {n : Type*} [Fintype n] [DecidableEq n]
    {Q H : Matrix n n ℝ} (hq : Q.PosDef) (hh : H.IsHermitian) :
    0 ≤ Matrix.trace ((Q⁻¹ * H) * (Q⁻¹ * H)) ∧
      (Matrix.trace ((Q⁻¹ * H) * (Q⁻¹ * H)) = 0 ↔ H = 0) := by
  classical
  obtain ⟨R, hR, hfactor⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hq.inv.isStrictlyPositive
  let A := R * H * star R
  have hA_star : star A = A := by
    dsimp [A]
    rw [star_mul, star_mul, star_star, star_eq_conjTranspose H, hh.eq]
    simp only [mul_assoc]
  have hA : Matrix.trace ((Q⁻¹ * H) * (Q⁻¹ * H)) = Matrix.trace (star A * A) := by
    rw [hfactor, hA_star]
    dsimp [A]
    calc
      _ = Matrix.trace (star R * (R * H * star R * R * H)) := by simp only [mul_assoc]
      _ = Matrix.trace (R * H * star R * R * H * star R) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  have hAz : A = 0 ↔ H = 0 := by
    constructor
    · intro hz
      have hr : R * H = 0 := hR.star.mul_left_injective (by simpa only [zero_mul] using hz)
      exact hR.mul_right_injective (by simpa only [mul_zero] using hr)
    · intro hz
      simp [A, hz]
  rw [hA, star_eq_conjTranspose]
  refine ⟨(Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg, ?_⟩
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.trans hAz

/-- A smooth periodic expansion with derivative equal to the
negative nonnegative deformation trace must have zero deformation
trace at every generator time. -/
theorem periodic_negative_derivative_zero {θ B : ℝ → ℝ} {P : ℝ}
    (hP : 0 < P) (hp : Function.Periodic θ P)
    (hd : ∀ t : ℝ, HasDerivAt θ (-B t) t) (hB : ∀ t, 0 ≤ B t) :
    ∀ t, B t = 0 := by
  have hm : Antitone θ := antitone_of_deriv_nonpos
    (fun t => (hd t).differentiableAt) (fun t => by rw [(hd t).deriv]; exact neg_nonpos.mpr (hB t))
  intro t
  let a := t - P / 2
  let b := t + P / 2
  have hab : a + P = b := by dsimp [a, b]; ring
  have hpa : θ b = θ a := by rw [← hab]; exact hp a
  have ht : t ∈ Ioo a b := by
    constructor <;> dsimp [a, b] <;> linarith
  have he : θ =ᶠ[𝓝 t] (fun _ => θ a) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact le_antisymm (hm hs.1.le) (hpa ▸ hm hs.2.le)
  have h0 : HasDerivAt θ 0 t := (hasDerivAt_const t (θ a)).congr_of_eventuallyEq he
  exact neg_eq_zero.mp ((hd t).unique h0)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
