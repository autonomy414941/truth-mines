/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeRelativeWalsh
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeLinks
public import TruthMines.Results.YangMills4DStationaryGap.QuaternionBianchi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Exact true SU(2) Bianchi vector decomposition on a twelve-link cube

The quadratic, odd-model correction, and scalar-weighted cross terms
are identified from literal SU(2) products. In particular the scalar
cross correction is retained; it is not silently set to zero in the
nonlinear group identity.
-/

@[expose] public noncomputable section
open Matrix TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Results.YangMills4DStationaryGap
open scoped Matrix BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

local infixl:75 " ⨯c " => crossProduct
local infixl:70 " ⬝c " => dotProduct

def nativeCubeImag (P : SUN 2) : ColorVector := fun i => su2Im i P

def nativeCubeScalarDefect (P : SUN 2) : ℝ := 1-su2Re P

private theorem native_re_mul (P Q : SUN 2) :
    su2Re (P*Q)=su2Re P*su2Re Q-nativeCubeImag P⬝c nativeCubeImag Q := by
  simp [su2Re_eq_entry,nativeCubeImag,dotProduct,Fin.sum_univ_three,
    su2Im_zero_eq_entry,su2Im_one_eq_entry,su2Im_two_eq_entry,Submonoid.coe_mul,
    Matrix.mul_apply,Fin.sum_univ_two,su2_entry_one_zero,
    Complex.mul_re,Complex.add_re,Complex.neg_re,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem native_im_mul (P Q : SUN 2) :
    nativeCubeImag (P*Q) =
      su2Re P • nativeCubeImag Q+su2Re Q • nativeCubeImag P+
        nativeCubeImag P ⨯c nativeCubeImag Q := by
  ext i
  fin_cases i <;>
    simp [nativeCubeImag,su2Re_eq_entry,su2Im_zero_eq_entry,su2Im_one_eq_entry,
      su2Im_two_eq_entry,Submonoid.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      su2_entry_one_zero,su2_entry_one_one,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.neg_im,
      Complex.conj_re,Complex.conj_im,cross_apply] <;> ring

private theorem native_im_inv (P : SUN 2) :
    nativeCubeImag P⁻¹ = -nativeCubeImag P := by
  ext i
  simp [nativeCubeImag]

def nativeTripleQuadratic (P Q R : SUN 2) : ColorVector :=
  let u := nativeCubeImag P; let v := nativeCubeImag Q; let w := nativeCubeImag R
  u⨯c w-u⨯c v-v⨯c w

def nativeTripleGamma (P Q R : SUN 2) : ColorVector :=
  let u := nativeCubeImag P; let v := nativeCubeImag Q; let w := nativeCubeImag R
  let s := nativeCubeScalarDefect P; let t := nativeCubeScalarDefect Q; let r := nativeCubeScalarDefect R
  (-t-r+t*r) • u - (-s-r+s*r) • v + (-s-t+s*t) • w +
    (u⬝c v) • w - (u⬝c w) • v + (v⬝c w) • u

def nativeTripleCrossDefect (P Q R : SUN 2) : ColorVector :=
  let u := nativeCubeImag P; let v := nativeCubeImag Q; let w := nativeCubeImag R
  (-nativeCubeScalarDefect Q) • (u⨯c w) +
    nativeCubeScalarDefect R • (u⨯c v) + nativeCubeScalarDefect P • (v⨯c w)

/-- Literal imaginary component of the product with middle factor
inverted, retaining all of its scalar-weighted cross terms. -/
theorem native_triple_imaginary_full (P Q R : SUN 2) :
    nativeCubeImag (P*Q⁻¹*R) =
      nativeCubeImag P-nativeCubeImag Q+nativeCubeImag R+
        nativeTripleQuadratic P Q R+nativeTripleGamma P Q R+
        nativeTripleCrossDefect P Q R := by
  rw [native_im_mul,native_re_mul,native_im_mul,native_im_inv,su2Re_inv]
  ext i
  fin_cases i <;>
    simp [nativeTripleQuadratic,nativeTripleGamma,nativeTripleCrossDefect,
      nativeCubeScalarDefect,cross_apply,dotProduct,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail] <;> ring

def nativeCubeBeta (U : CubeLinks (SUN 2)) (v : CubeVertex) : ColorVector :=
  ∑ i : Fin 3,nativeCubeImag (farFace U v i) -
    ∑ i : Fin 3,nativeCubeImag (nearFace U v i)

def nativeCubeQuadratic (U : CubeLinks (SUN 2)) (v : CubeVertex) : ColorVector :=
  nativeTripleQuadratic (nearFace U v 2) (farFace U v 1) (nearFace U v 0) -
    nativeTripleQuadratic (farFace U v 0) (nearFace U v 1) (farFace U v 2)

def nativeCubeGamma (U : CubeLinks (SUN 2)) (v : CubeVertex) : ColorVector :=
  nativeTripleGamma (nearFace U v 2) (farFace U v 1) (nearFace U v 0) -
    nativeTripleGamma (farFace U v 0) (nearFace U v 1) (farFace U v 2)

def nativeCubeCrossDefect (U : CubeLinks (SUN 2)) (v : CubeVertex) : ColorVector :=
  nativeTripleCrossDefect (nearFace U v 2) (farFace U v 1) (nearFace U v 0) -
    nativeTripleCrossDefect (farFace U v 0) (nearFace U v 1) (farFace U v 2)

/-- Exact full nonlinear Bianchi vector decomposition on every vertex
of the genuine twelve-link cube. -/
theorem native_cube_bianchi_vector (U : CubeLinks (SUN 2)) (v : CubeVertex) :
    nativeCubeBeta U v =
      nativeCubeQuadratic U v+nativeCubeGamma U v+nativeCubeCrossDefect U v := by
  have h := congrArg nativeCubeImag (twelveLink_cube_bianchi U v)
  rw [native_triple_imaginary_full,native_triple_imaginary_full] at h
  unfold nativeCubeBeta nativeCubeQuadratic nativeCubeGamma nativeCubeCrossDefect
  simp only [Fin.sum_univ_three]
  -- Rearranging the two complete imaginary products gives the beta sum.
  apply sub_eq_zero.mp
  calc
    _ = -((nativeCubeImag (nearFace U v 2)-nativeCubeImag (farFace U v 1)+
      nativeCubeImag (nearFace U v 0)+nativeTripleQuadratic (nearFace U v 2) (farFace U v 1) (nearFace U v 0)+
      nativeTripleGamma (nearFace U v 2) (farFace U v 1) (nearFace U v 0)+
      nativeTripleCrossDefect (nearFace U v 2) (farFace U v 1) (nearFace U v 0)) -
      (nativeCubeImag (farFace U v 0)-nativeCubeImag (nearFace U v 1)+
      nativeCubeImag (farFace U v 2)+nativeTripleQuadratic (farFace U v 0) (nearFace U v 1) (farFace U v 2)+
      nativeTripleGamma (farFace U v 0) (nearFace U v 1) (farFace U v 2)+
      nativeTripleCrossDefect (farFace U v 0) (nearFace U v 1) (farFace U v 2))) := by abel
    _ = 0 := by rw [h,sub_self,neg_zero]

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
