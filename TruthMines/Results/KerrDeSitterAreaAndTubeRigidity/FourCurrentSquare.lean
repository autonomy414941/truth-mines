module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Chiral

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # A four-current square completion on the reduced orbit plane

The orientation is fixed: the two frame defects are not interchangeable with the
same weights. All complex expressions use the usual real inner product.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent

open scoped ComplexConjugate

/-- The shifted first chiral derivative. -/
def q₁ (A C β P T U : ℂ) : ℂ :=
  P - β * T / 2 + conj (3 * C / 2 - 4 * conj A) * U / 24

/-- The shifted second chiral derivative. -/
def q₂ (A C β Q T U : ℂ) : ℂ :=
  Q + conj β * U / 2 + conj (2 * A - conj C) * T / 10

/-- The real density after applying the frame equations to the four currents,
but **before** completing either square. -/
def expandedDensity (n₂ : ℝ) (L A C β P Q T U : ℂ) : ℝ :=
  (12 * ((-conj β * P + (A*Q + L*conj A*U + 3*(n₂:ℂ)*T)/2) * conj T +
          P * conj P) +
   5 * ((β * Q + (C*P + conj L*conj C*T + 3*(n₂:ℂ)*U)/2) * conj U +
          Q * conj Q) -
   (Q * conj T + U * conj P) * (4 * A + conj C) -
   U * conj T * (conj β * (-4 * A + conj C) - L * (4 * conj A + C)/2)).re

private theorem normSq_pair (z : ℂ) : Complex.normSq z = z.re*z.re + z.im*z.im :=
  Complex.normSq_apply _

/-- Exact (12,5,4,1) square completion; no condition on either chiral defect,
the Coulomb Weyl scalar, or the value or sign of its real part. -/
theorem complete (n₂ : ℝ) (L A C β P Q T U : ℂ) :
    expandedDensity n₂ L A C β P Q T U =
       12 * Complex.normSq (q₁ A C β P T U) + 5 * Complex.normSq (q₂ A C β Q T U) +
       k₁ n₂ A C β * Complex.normSq T + k₂ n₂ A C β * Complex.normSq U +
       (cross L A C β * U * conj T).re := by
  simp only [expandedDensity, q₁, q₂, k₁, k₂, cross, normSq_pair,
    div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
