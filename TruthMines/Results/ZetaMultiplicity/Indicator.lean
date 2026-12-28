module

public import TruthMines.Results.ZetaMultiplicity.CosetCharacters

/-!
# An upper bound for the Frobenius–Schur indicator

The average of the alternating part of the tensor square is idempotent.
Its trace compares the sum of character squares with the character sum
on squares. We need only the upper bound on the indicator.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory Artin
open scoped Classical

namespace TruthMines.ZetaMultiplicity

namespace Indicator

open Matrix

variable {ι : Type} [Fintype ι]

private def alt (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * A i.2 j.2 - A i.1 j.2 * A i.2 j.1

private theorem alt_trace (A : Matrix ι ι ℂ) :
    (alt A).trace = A.trace * A.trace - (A*A).trace := by
  simp only [Matrix.trace, diag_apply, alt, of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Fintype.sum_mul_sum, Finset.sum_sub_distrib]

private theorem alt_mul (A B : Matrix ι ι ℂ) :
    alt A * alt B = (2:ℂ) • alt (A*B) := by
  ext ⟨i,j⟩ ⟨p,q⟩
  simp only [alt, Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.sum_mul_sum, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k l => A i l * A j k * (B k p * B l q - B k q * B l p))]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

open LinearMap in
private theorem nonneg {M : Matrix ι ι ℂ} (h : IsIdempotentElem M) : 0 ≤ M.trace.re := by
  let e := LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ ι)
  have he : LinearMap.trace ℂ _ (e.symm M) = M.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
    exact congrArg Matrix.trace (e.apply_symm_apply M)
  have hp := h.map e.symm
  rw [← he, hp.isProj_range.trace]
  simp

variable {G : Type} [Group G] [Fintype G]

private theorem alt_sum [DecidableEq ι] (A : G →* Matrix ι ι ℂ) :
    0 ≤ (∑ g : G, ((A g).trace * (A g).trace - (A (g*g)).trace)).re := by
  let S := ∑ g, alt (A g)
  let d : ℂ := (Fintype.card G : ℂ) * 2
  have hd : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) two_ne_zero
  have hs : S*S = d • S := by
    have hh (g : G) : alt (A g) * S = (2:ℂ) • S := by
      simp only [S, Finset.mul_sum, alt_mul, ← map_mul, ← Finset.smul_sum]
      exact congrArg ((2:ℂ) • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun i => alt (A i)))
    change (∑ g, alt (A g)) * S = _
    rw [Finset.sum_mul]
    simp only [hh, Finset.sum_const, Finset.card_univ, d, mul_smul, Nat.cast_smul_eq_nsmul]
  have hi : IsIdempotentElem (d⁻¹ • S) := by
    rw [IsIdempotentElem, smul_mul_assoc, mul_smul_comm, hs, inv_smul_smul₀ hd]
  have ht : (d⁻¹ • S).trace = d⁻¹ * ∑ g : G, ((A g).trace * (A g).trace - (A (g*g)).trace) := by
    simp only [S, Matrix.trace_smul, Matrix.trace_sum, alt_trace, smul_eq_mul, map_mul]
  have hn := nonneg hi
  have hd' : d⁻¹ = (((Fintype.card G:ℝ)*2)⁻¹:ℝ) := by simp [d]
  rw [ht, hd', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hn
  have hc : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hn (by positivity)

variable [TopologicalSpace G]

theorem le_one [DiscreteTopology G] (A : Artin ℂ G) (h : A.Irred) :
    (∑ g : G, A.character (g*g)).re ≤ (Nat.card G : ℝ) := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ A.V)
  let M := (e.toAlgHom.toRingHom.toMonoidHom).comp A.ρ
  have ht (g : G) : (M g).trace = A.character g :=
    (LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ A.V) (A.ρ g)).symm
  have hp := A.dual.pair_eq_sum A
  simp only [character_dual, inv_inv] at hp
  have he := congrArg (fun z : ℂ => (Nat.card G:ℂ)*z) hp.symm
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at he
  have hi := alt_sum M
  simp only [ht, Finset.sum_sub_distrib, he, Complex.sub_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hi
  refine (sub_nonneg.mp hi).trans ?_
  rw [h.dual.pair_eq h]
  split <;> simp

end Indicator

end TruthMines.ZetaMultiplicity
