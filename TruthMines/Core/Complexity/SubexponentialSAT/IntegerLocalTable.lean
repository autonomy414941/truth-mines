module

public import TruthMines.Core.Complexity.SubexponentialSAT.FixedDenominator
public import TruthMines.Core.Complexity.SubexponentialSAT.DeformedCounting

/-! All rational constants in the deformed counting formula are drawn
from one table depending only on the fixed parameters. Clearing this
table once produces actual integral polynomials and integer local
coefficients for all input sizes. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {α : Type} [Fintype α] [LinearOrder α] {Q : ℕ}

/-- Finite table of deformation coefficients, local-node coefficients,
and exceptional-mode coefficients. -/
abbrev LocalTableIndex (α : Type) (Q R : ℕ) :=
  (ArrayLabel (Fin Q) α × ArrayLabel (Fin Q) α × Fin (2 * R + 1)) ⊕
    ((ArrayLabel (Fin Q) α × ArrayLabel (Fin Q) α × Fin Q) ⊕
      (ArrayLabel (Fin Q) α × ArrayLabel (Fin Q) α))

noncomputable def localTableValue (R : ℕ) : LocalTableIndex α Q R → ℚ
  | .inl (x, y, j) => (deformationCoeff R x y).coeff j.val
  | .inr (.inl (x, y, t)) =>
      replacementKernel (bandPolynomial α Q R) x y *
        (mismatchPolynomial x y).eval ((t.val : ℚ) + 1)
  | .inr (.inr (x, a)) => exceptionalCoeff R x a

noncomputable def localScale (R : ℕ) : ℕ :=
  tableDenominator (localTableValue (α := α) (Q := Q) R)

theorem localScale_pos (R : ℕ) : 0 < localScale (α := α) (Q := Q) R :=
  tableDenominator_pos _

noncomputable def integerDeformation (R : ℕ) (x y : ArrayLabel (Fin Q) α) : Polynomial ℤ :=
  clearPolynomial (localScale (α := α) (Q := Q) R) (deformationCoeff R x y)

theorem integerDeformation_map (R : ℕ) (x y : ArrayLabel (Fin Q) α) :
    (integerDeformation R x y).map (Int.castRingHom ℚ) =
      C (localScale (α := α) (Q := Q) R : ℚ) * deformationCoeff R x y := by
  unfold integerDeformation
  apply clearPolynomial_map
  intro j hj
  have hj' : j < 2 * R + 1 := by
    have hd := deformationCoeff_natDegree R x y
    have hh := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
    omega
  exact den_dvd_tableDenominator (localTableValue R) (.inl (x, y, ⟨j, hj'⟩))

noncomputable def integerLocalCoefficient (R : ℕ) (x y : ArrayLabel (Fin Q) α) (t : Fin Q) : ℤ :=
  clearRat (localScale (α := α) (Q := Q) R) (localTableValue R (.inr (.inl (x, y, t))))

theorem integerLocalCoefficient_cast (R : ℕ) (x y : ArrayLabel (Fin Q) α) (t : Fin Q) :
    (integerLocalCoefficient R x y t : ℚ) =
      (localScale (α := α) (Q := Q) R : ℚ) *
        (replacementKernel (bandPolynomial α Q R) x y *
          (mismatchPolynomial x y).eval ((t.val : ℚ) + 1)) := by
  apply clearRat_cast
  exact den_dvd_tableDenominator (localTableValue R) (.inr (.inl (x, y, t)))

noncomputable def integerExceptionalCoefficient (R : ℕ) (x a : ArrayLabel (Fin Q) α) : ℤ :=
  clearRat (localScale (α := α) (Q := Q) R) (exceptionalCoeff R x a)

theorem integerExceptionalCoefficient_cast (R : ℕ) (x a : ArrayLabel (Fin Q) α) :
    (integerExceptionalCoefficient R x a : ℚ) =
      (localScale (α := α) (Q := Q) R : ℚ) * exceptionalCoeff R x a :=
  clearRat_cast _ _ (den_dvd_tableDenominator (localTableValue R) (.inr (.inr (x, a))))

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {B : ℕ}
variable {var : I → V} {factor : I → E}
variable (L : IncidenceLayout var factor Q B α)

/-- Integral basis values at actual array slots. Their magnitudes are
at most one by injectivity of the placement. -/
noncomputable def placedBasisBit (i : I) (v : V) (y : ArrayLabel (Fin Q) α) : ℤ :=
  ∑ j ∈ univ.filter (fun j => L.copy j = L.copy i ∧ L.label j = y),
    if var j = v then 1 else 0

omit [Fintype V] [Fintype E] [Fintype α] in
theorem placedBasisBit_cast (i : I) (v : V) (y : ArrayLabel (Fin Q) α) :
    (placedBasisBit L i v y : ℚ) =
      placedValue L (fun w => if w = v then 1 else 0) (L.copy i) y := by
  unfold placedBasisBit placedValue
  push_cast
  apply sum_congr rfl
  intro j hj
  split <;> simp

/-- Actual integral form coefficient for a particular shared
variable and incidence. -/
noncomputable def integerPlacedBasis (R : ℕ) (i : I) (v : V) : Polynomial ℤ :=
  ∑ y, C (placedBasisBit L i v y) * integerDeformation R (L.label i) y

omit [Fintype V] [Fintype E] in
theorem integerPlacedBasis_map (R : ℕ) (i : I) (v : V) :
    (integerPlacedBasis L R i v).map (Int.castRingHom ℚ) =
      C (localScale (α := α) (Q := Q) R : ℚ) * placedBasis L R i v := by
  unfold integerPlacedBasis placedBasis placedForm
  rw [Polynomial.map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [Polynomial.map_mul, Polynomial.map_C, integerDeformation_map]
  change C (placedBasisBit L i v y : ℚ) * _ = _
  rw [placedBasisBit_cast]
  ring

end TruthMines.Core.Complexity.SubexponentialSAT

