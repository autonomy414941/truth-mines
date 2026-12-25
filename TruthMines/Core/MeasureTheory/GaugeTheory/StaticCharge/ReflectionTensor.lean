module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection

/-!
# Matrix-entry families for the static-charge comparison

The two temporal legs and two boundary legs are paired over four fundamental
colour indices. Their mixed contraction is a single rectangular trace, while
the self-contraction of the temporal legs is a product of two traces.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

open scoped Matrix

abbrev Colour := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- The pair of parallel lines, with the second in its conjugate representation. -/
def legs (A B : SUN 2) (p : Colour) : ℂ :=
  A.1 p.1.1 p.1.2 * star (B.1 p.2.1 p.2.2)

/-- Oppositely oriented edges of the boundary, with indices crossed for the trace. -/
def edges (C D : SUN 2) (p : Colour) : ℂ :=
  star (C.1 p.1.2 p.2.2) * D.1 p.1.1 p.2.1

theorem contract_mixed (A B C D : SUN 2) :
    ∑ p : Colour, star (edges C D p) * legs A B p = (A * C * B⁻¹ * D⁻¹).1.trace := by
  change _ = (A.1 * C.1 * B.1ᴴ * D.1ᴴ).trace
  simp only [edges, legs, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul, star_star,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  ring

theorem contract_legs (A B A' B' : SUN 2) :
    ∑ p : Colour, star (legs A' B' p) * legs A B p =
      (A * A'⁻¹).1.trace * (B' * B⁻¹).1.trace := by
  rw [trace_mul_inv_eq_sum, trace_mul_inv_eq_sum, Finset.sum_mul]
  simp only [legs, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul, star_star]
  ring

theorem contract_edges (C D : SUN 2) :
    ∑ p : Colour, star (edges C D p) * edges C D p = 4 := by
  have h (A : SUN 2) : (∑ p : Fin 2 × Fin 2, star (A.1 p.1 p.2) * A.1 p.1 p.2) = 2 := by
    rw [← trace_mul_inv_eq_sum, mul_inv_cancel]
    norm_num [Matrix.trace, Fin.sum_univ_two]
  calc
    _ = (∑ p : Fin 2 × Fin 2, star (C.1 p.1 p.2) * C.1 p.1 p.2) *
        (∑ p : Fin 2 × Fin 2, star (D.1 p.1 p.2) * D.1 p.1 p.2) := by
          simp only [edges, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul, star_star]
          ring
    _ = _ := by rw [h C, h D]; norm_num

end TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
