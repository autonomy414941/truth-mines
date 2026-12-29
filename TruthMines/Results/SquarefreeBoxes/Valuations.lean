module

public import TruthMines.Results.SquarefreeBoxes.Inequality
public import TruthMines.Core.NumberTheory.AdelicPlaceCharges

/-!
# Local gains from triangular polynomial charts

We use the negative logarithm of the normalized absolute value. At a
finite place each nonunit integer supplies at least the penalty of the
entire chart.
-/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian

noncomputable section
namespace SquarefreeBoxes

variable {σ ι : Type}

structure Smooth (q : ι → Poly σ) (z : σ ⊕ ι → ℚ) : Prop where
  base : ∀ i, z (.inl i) ≠ 0
  val : ∀ i, value (q i) z i ≠ 0
  deriv : ∀ i, value (Polynomial.derivative (q i)) z i ≠ 0

section
variable [Fintype σ] [Fintype ι] {q : ι → Poly σ} {z : σ ⊕ ι → ℚ}

lemma Smooth.jac_ne (h : Smooth q z) : jac q z ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (h.base i))
    (prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (inv_ne_zero (h.val i)) (h.deriv i))

lemma Smooth.log_jac (h : Smooth q z) (v : Place ℚ) :
    log (v.abv (jac q z)) = (∑ i, ord v (z (.inl i))) +
      ∑ i, (ord v (value (q i) z i) - ord v (value (Polynomial.derivative (q i)) z i)) := by
  have hl (i) (_ : i ∈ (univ : Finset σ)) : v.abv ((z (.inl i))⁻¹) ≠ 0 :=
    (v.abv.pos (inv_ne_zero (h.base i))).ne'
  have hr (j) (_ : j ∈ (univ : Finset ι)) :
      v.abv ((value (q j) z j)⁻¹ * value (Polynomial.derivative (q j)) z j) ≠ 0 :=
    (v.abv.pos (mul_ne_zero (inv_ne_zero (h.val j)) (h.deriv j))).ne'
  rw [jac, map_mul, map_prod, map_prod, log_mul (prod_ne_zero_iff.mpr hl)
    (prod_ne_zero_iff.mpr hr), log_prod hl, log_prod hr]
  congr 1
  · simp [ord]
  · refine sum_congr rfl fun j _ => ?_
    rw [map_mul, log_mul (v.abv.pos (inv_ne_zero (h.val j))).ne' (v.abv.pos (h.deriv j)).ne',
      map_inv₀, log_inv, ord, ord, sub_neg_eq_add]

end

end SquarefreeBoxes
