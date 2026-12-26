module
public import TruthMines.Results.WilsonAdjointEdge.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The adjoint orbit of any unit direction is the full unit sphere. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

theorem spin_square (v : Spin) : encode v * encode v = ((‖v‖^2 : ℝ) : ℂ) • (1 : ColorMat) := by
  rw [encode_formula, EuclideanSpace.norm_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Real.norm_eq_abs] <;> ring_nf <;> simp [Complex.I_sq]

theorem spin_det (v : Spin) : (encode v).det = -((‖v‖^2 : ℝ) : ℂ) := by
  rw [encode_formula, Matrix.det_fin_two, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem spin_invol {v : Spin} (hv : ‖v‖ = 1) : encode v * encode v = 1 := by
  simp [spin_square, hv]

def halfTurn (v : Spin) (hv : ‖v‖ = 1) : SUN 2 := by
  refine ⟨Complex.I • encode v, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, encode_herm,
      Matrix.smul_mul, Matrix.mul_smul, spin_invol hv, smul_smul]
    simp [Complex.I_mul_I]
  · rw [Matrix.det_smul, spin_det, hv]
    simp [Complex.I_sq]

theorem rot_to {v u : Spin} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (h : u+v ≠ 0) :
    ∃ U : SUN 2, rot U v = u := by
  let w := ‖u+v‖⁻¹ • (u+v)
  let U := halfTurn w (norm_smul_inv_norm (𝕜 := ℝ) h)
  have ha : U.1 * encode v = encode u * U.1 := by
    change (Complex.I • encode w) * _ = _ * (Complex.I • encode w)
    unfold w
    simp [encode_smul, encode_add, Matrix.add_mul, Matrix.mul_add, spin_invol hu, spin_invol hv, add_comm]
  have hU : U.1 * U.1ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  refine ⟨U, encode_inj ?_⟩
  rw [rot_encode, ha, Matrix.mul_assoc, hU, Matrix.mul_one]

def north : Spin := EuclideanSpace.single 2 1
def east : Spin := EuclideanSpace.single 0 1

@[simp] theorem north_unit : ‖north‖ = 1 := by simp [north]
@[simp] theorem east_unit : ‖east‖ = 1 := by simp [east]

theorem north_to (u : Spin) (hu : ‖u‖ = 1) : ∃ U : SUN 2, rot U north = u := by
  by_cases h : u+north = 0
  · have hn : east+north ≠ 0 := by
      intro heq
      have hi := congrArg (fun v : Spin => v 0) heq
      simp [east,north,EuclideanSpace.single] at hi
    have he : u+east ≠ 0 := by
      intro heq
      have h' : east = north := add_left_cancel (heq.trans h.symm)
      have hi := congrArg (fun v : Spin => v 0) h'
      simp [east,north,EuclideanSpace.single] at hi
    obtain ⟨A,hA⟩ := rot_to north_unit east_unit hn
    obtain ⟨B,hB⟩ := rot_to east_unit hu he
    exact ⟨B*A, by rw [rot_mul, hA, hB]⟩
  · exact rot_to north_unit hu h

theorem rot_transitive {u v : Spin} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : SUN 2, rot U v = u := by
  obtain ⟨A,hA⟩ := north_to u hu
  obtain ⟨B,hB⟩ := north_to v hv
  exact ⟨A * B⁻¹, by rw [← hB, ← rot_mul, inv_mul_cancel_right, hA]⟩

end
end
end TruthMines.Results.WilsonAdjointEdge
