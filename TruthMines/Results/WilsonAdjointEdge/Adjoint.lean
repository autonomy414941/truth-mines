module
public import TruthMines.Results.WilsonAdjointEdge.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Real coordinates for Pauli conjugation and the adjoint action. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open TruthMines.Core.LinearAlgebra
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

theorem color_sq (v : Fin 3 → ℝ) :
    hsNormSq (color v) = 2 * ∑ a, v a ^ 2 := by
  apply Complex.ofReal_injective
  rw [← hsInner_self_eq_hsNormSq, color, hsInner_sum_left]
  simp only [hsInner_smul_left, hsInner_sum_right, hsInner_smul_right,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow]
  have h (a b : Fin 3) :
      hsInner (pauliMatrix a.succ) (pauliMatrix b.succ) =
        if a = b then 2 else 0 := by
    simp [hsInner, pauliMatrix_conjTranspose, pauliMatrix_trace_mul]
  simp [h, Finset.mul_sum, sq, mul_assoc, mul_comm, mul_left_comm]

theorem rotate_sq (U : SUN 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    hsNormSq (U.1 * A * U.1ᴴ) = hsNormSq A := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  rw [← hsNormSq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hsNormSq_mul_left_unitary hU,
    hsNormSq_conjTranspose, hsNormSq_mul_left_unitary hU]

abbrev Spin := EuclideanSpace ℝ (Fin 3)
abbrev ColorMat := Matrix (Fin 2) (Fin 2) ℂ

def encode (v : Spin) : ColorMat := color v.ofLp

def decode (M : ColorMat) : Spin :=
  WithLp.toLp 2 ![(M 1 0).re, (M 1 0).im, (M 0 0).re]

def rot (U : SUN 2) (v : Spin) := decode (U.1 * encode v * U.1ᴴ)

theorem encode_formula (v : Spin) :
    encode v = !![(v 2 : ℂ), (v 0 : ℂ) - v 1 * Complex.I;
      (v 0 : ℂ) + v 1 * Complex.I, -(v 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [encode, color, Fin.sum_univ_three, pauliMatrix, sub_eq_add_neg]

theorem encode_inj : Function.Injective encode := by
  have h (v : Spin) : decode (encode v) = v := by
    ext i
    fin_cases i <;> simp [decode, encode_formula]
  exact Function.LeftInverse.injective (g := decode) h

theorem encode_zero : encode 0 = 0 := by simp [encode, color]

theorem encode_add (u v : Spin) : encode (u + v) = encode u + encode v := by
  simp [encode, color, add_smul, Finset.sum_add_distrib]

theorem encode_sub (u v : Spin) : encode (u - v) = encode u - encode v := by
  simp [encode, color, sub_smul, Finset.sum_sub_distrib]

theorem encode_smul (c : ℝ) (u : Spin) : encode (c • u) = (c : ℂ) • encode u := by
  simp [encode, color, Finset.smul_sum, mul_smul]

theorem encode_norm (v : Spin) : hsNormSq (encode v) = 2 * ‖v‖^2 := by
  simp [encode, color_sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem encode_herm (v : Spin) : (encode v)ᴴ = encode v := by
  simp [encode, color, conjTranspose_sum, pauliMatrix_conjTranspose]

theorem encode_trace (v : Spin) : (encode v).trace = 0 := by
  simp [encode_formula, trace, Fin.sum_univ_two]

theorem encode_decode {M : ColorMat} (hh : Mᴴ = M) (ht : M.trace = 0) :
    encode (decode M) = M := by
  have h00 : star (M 0 0) = M 0 0 := congrArg (fun A : ColorMat => A 0 0) hh
  have h10 : star (M 1 0) = M 0 1 := congrArg (fun A : ColorMat => A 0 1) hh
  have him : (M 0 0).im = 0 := by
    have h := congrArg Complex.im h00
    simp at h
    linarith
  have hr : ((M 0 0).re : ℂ) = M 0 0 := by apply Complex.ext <;> simp [him]
  simp [trace, Fin.sum_univ_two] at ht
  have h11 : -(M 0 0) = M 1 1 := neg_eq_of_add_eq_zero_right ht
  rw [encode_formula]
  ext i j
  fin_cases i <;> fin_cases j
  · exact hr
  · refine Eq.trans ?_ h10
    apply Complex.ext <;> simp [decode]
  · exact Complex.re_add_im (M 1 0)
  · exact congrArg Neg.neg hr |>.trans h11

theorem rot_encode (U : SUN 2) (v : Spin) :
    encode (rot U v) = U.1 * encode v * U.1ᴴ := by
  apply encode_decode
  · simp [encode_herm, Matrix.mul_assoc]
  · have hu := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hu,
      Matrix.one_mul, encode_trace]

theorem rot_mul (U V : SUN 2) (v : Spin) : rot (U * V) v = rot U (rot V v) := by
  apply encode_inj
  rw [rot_encode, rot_encode, rot_encode]
  change U.1 * V.1 * encode v * (U.1 * V.1)ᴴ = _
  simp [Matrix.mul_assoc]

@[simp] theorem rot_zero (U : SUN 2) : rot U 0 = 0 := by
  apply encode_inj
  simp [rot_encode, encode_zero]

theorem rot_smul (U : SUN 2) (a : ℝ) (v : Spin) : rot U (a • v) = a • rot U v := by
  apply encode_inj
  simp [rot_encode, encode_smul]

theorem rot_sub (U : SUN 2) (u v : Spin) : rot U (u-v) = rot U u - rot U v := by
  apply encode_inj
  simp [rot_encode, encode_sub, Matrix.mul_sub, Matrix.sub_mul]

@[simp] theorem rot_norm (U : SUN 2) (v : Spin) : ‖rot U v‖ = ‖v‖ := by
  have h := encode_norm (rot U v)
  rw [rot_encode, rotate_sq, encode_norm] at h
  nlinarith [norm_nonneg (rot U v), norm_nonneg v]

@[simp] theorem rot_dist (U : SUN 2) (u v : Spin) : dist (rot U u) (rot U v) = dist u v := by
  rw [dist_eq_norm, ← rot_sub, rot_norm, dist_eq_norm]

theorem encode_dist (U : SUN 2) (u v : Spin) :
    hsNormSq (encode u - U.1 * encode v * U.1ᴴ) / 2 = dist u (rot U v)^2 := by
  rw [← rot_encode, ← encode_sub, encode_norm, dist_eq_norm]
  ring

theorem continuous_encode : Continuous encode := by
  unfold encode color
  fun_prop

theorem continuous_decode : Continuous decode := by
  unfold decode
  apply Continuous.comp (PiLp.continuous_toLp _ _)
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem continuous_rot : Continuous (fun p : SUN 2 × Spin => rot p.1 p.2) := by
  unfold rot
  exact continuous_decode.comp ((continuous_fst.subtype_val.mul
    (continuous_encode.comp continuous_snd)).mul continuous_fst.subtype_val.matrix_conjTranspose)

end
end
end TruthMines.Results.WilsonAdjointEdge
