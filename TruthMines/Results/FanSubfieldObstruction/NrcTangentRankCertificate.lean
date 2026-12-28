module

public import TruthMines.Results.FanSubfieldObstruction.NrcTangentRankChecks

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant.TangentRankCertificate

open Finset Matrix GlynnPacked GlynnBoundary

variable {K : Type*} [Field K]

/-- The augmented mixed pencil on the rational-tangent model line is injective
at every parameter in every field extension of `GF(9)`. -/
theorem injective (φ : F9 →+* K) (t : K) (c : Fin 77 → K)
    (h : ∀ s, (∑ k, (φ (raw false s k) + t * φ (raw true s k)) * c k) = 0) :
    ∀ j, c j = 0 := by
  intro j
  let e := fun d b => ∑ k, φ (entry d b j k) * c k
  have eq (d : Fin 3) : e d false + t * e d true = 0 := by
    have e_eq (b : Bool) : e d b = ∑ s, φ (weight d j s) * (∑ k, φ (raw b s k) * c k) := by
      dsimp only [e]
      simp only [← product_eq, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    rw [e_eq, e_eq, mul_sum, ← sum_add_distrib]
    apply sum_eq_zero
    intro s _
    have eq' := h s
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at eq'
    linear_combination φ (weight d j s) * eq'
  have diag (d : Fin 4) :
      (∑ k, φ (read (coefficientRow j d) k) * c k) = φ (scalar d) * c j := by
    simp only [coefficients, read_scale, unit_read, map_mul, apply_ite φ, map_one, map_zero]
    simp [mul_ite, ite_mul]
  have c0 := diag 0
  have c1 := diag 1
  have c2 := diag 2
  have c3 := diag 3
  simp only [coefficientRow, scalar, Matrix.cons_val, read_add, map_add, add_mul,
    sum_add_distrib, map_one, map_zero, zero_mul, one_mul] at c0 c1 c2 c3
  change e 0 false = c j at c0
  change e 1 false + e 0 true = 0 at c1
  change e 2 false + e 1 true = 0 at c2
  change e 2 true = 0 at c3
  linear_combination (eq 0) + t * (eq 1) + t ^ 2 * (eq 2) -
    c0 - t * c1 - t ^ 2 * c2 - t ^ 3 * c3

end TruthMines.FanSubfieldObstruction.NrcSecant.TangentRankCertificate
