/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.MatrixSchur
import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Torus
import Mathlib.Tactic.NoncommRing

/-! # Matrix Schur polynomials and genuine special-unitary representations

A partition is normalized by removing its smallest part, the determinant
power that is trivial on SU(N). The resulting ordinary matrix Schur
function restricts to the already constructed irreducible character.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Polynomial Finset
open scoped Matrix Polynomial
open SUNWeylIntegration CompactHarmonic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {N : ℕ}

/-- The determinant exponent in a polynomial highest weight. -/
def partitionMinimum (hN : 0<N) (s : SchurPartition N) : ℕ :=
  s.val (Fin.revPerm ⟨0,hN⟩)

theorem partitionMinimum_le (hN : 0<N) (s : SchurPartition N) (i : Fin N) :
    partitionMinimum hN s ≤ s.val i := by
  apply s.property
  change i.val ≤ (Fin.revPerm (⟨0,hN⟩ : Fin N)).val
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

/-- The partition after removing the common determinant character. -/
def normalizedPartition (hN : 0<N) (s : SchurPartition N) : SchurPartition N :=
  ⟨fun i => s.val i - partitionMinimum hN s,
    fun _ _ h => Nat.sub_le_sub_right (s.property h) _⟩

/-- The existing genuine SU(N) Weyl index associated to a partition. -/
def partitionIndex (hN : 0<N) (s : SchurPartition N) : AlternantIndex N where
  exp i := (normalizedPartition hN s).val (Fin.revPerm i) + i.val
  strict := by
    intro i j hij
    have hrev : Fin.revPerm j ≤ Fin.revPerm i := by
      change (Fin.revPerm j).val ≤ (Fin.revPerm i).val
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    exact Nat.add_lt_add_of_le_of_lt ((normalizedPartition hN s).property hrev) hij
  normalized := by
    intro i hi
    have he : i = (⟨0,hN⟩ : Fin N) := Fin.ext hi
    subst i
    simp [normalizedPartition,partitionMinimum]

theorem partitionIndex_exp (hN : 0<N) (s : SchurPartition N) (i : Fin N) :
    (partitionIndex hN s).exp i + partitionMinimum hN s =
      s.val (Fin.revPerm i) + i.val := by
  change s.val (Fin.revPerm i) - partitionMinimum hN s + i.val + partitionMinimum hN s = _
  have h := partitionMinimum_le hN s (Fin.revPerm i)
  omega

theorem schurPolynomial_partition_shift (hN : 0<N) (s : SchurPartition N) :
    schurPolynomial s =
      (∏ i : Fin N, MvPolynomial.X i ^ partitionMinimum hN s) *
        schurPolynomial (normalizedPartition hN s) := by
  let R := MvPolynomial (Fin N) ℂ
  let q := normalizedPartition hN s
  let d := partitionMinimum hN s
  have hm : (Matrix.of fun i j : Fin N => (MvPolynomial.X i : R) ^ (s.val j + descentExponents j)) =
      diagonal (fun i : Fin N => (MvPolynomial.X i : R)^d) *
        (Matrix.of fun i j : Fin N => (MvPolynomial.X i : R) ^ (q.val j + descentExponents j)) := by
    ext i j : 1
    rw [Matrix.diagonal_mul]
    change (MvPolynomial.X i : R)^(s.val j + descentExponents j) =
      (MvPolynomial.X i : R)^d * (MvPolynomial.X i : R)^(q.val j + descentExponents j)
    rw [← pow_add]
    congr 1
    have hh := partitionMinimum_le hN s j
    dsimp [q,d,normalizedPartition]
    omega
  have h := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_diagonal] at h
  change polynomialAlternant s.val = (∏ i : Fin N, MvPolynomial.X i^d) *
    polynomialAlternant q.val at h
  rw [schurPolynomial_bialternant s, schurPolynomial_bialternant q] at h
  apply mul_left_cancel₀ polynomialAlternant_zero_ne_zero
  rw [h]
  ring

private theorem charpoly_conjugate_sun (g : SUN N) (A : Matrix (Fin N) (Fin N) ℂ) :
    (g.val * A * g.valᴴ).charpoly = A.charpoly := by
  have h : g.valᴴ*g.val=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.prop).1)
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h, one_mul]

private theorem sun_charpoly_torus (v : SUN N) (t : Torus N) :
    (v*t.val*v⁻¹).val.charpoly = (diagonal (coord t)).charpoly := by
  change (v.val*t.val.val*v.valᴴ).charpoly = _
  rw [matrix_eq_diagonal t, charpoly_conjugate_sun]

private theorem normalizedMatrixSchur_character (hN : 0<N) (s : SchurPartition N) (g : SUN N) :
    matrixSchur (normalizedPartition hN s) g.val =
      schurCharacter (partitionIndex hN s).exp g := by
  rw [matrixSchur, schurCharacter_apply]
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    (X^((normalizedPartition hN s).val j + descentExponents j) %ₘ g.val.charpoly).coeff
      (descentExponents i)
  change M.det = _
  rw [← Matrix.det_reindex_self Fin.revPerm M]
  congr 1
  ext i j
  simp only [M, Matrix.reindex_apply, Matrix.of_apply, Fin.revPerm_symm,
    descentExponents]
  change (X^((normalizedPartition hN s).val (Fin.revPerm j) + (N-1-(Fin.revPerm j).val)) %ₘ
    g.val.charpoly).coeff (N-1-(Fin.revPerm i).val) =
      virtualEval g ((characterRemainder N ((partitionIndex hN s).exp j)).coeff i.val)
  have hi : N-1-(Fin.revPerm i).val = i.val := by
    simp only [Fin.revPerm_apply,Fin.val_rev]
    omega
  have hj : N-1-(Fin.revPerm j).val = j.val := by
    simp only [Fin.revPerm_apply,Fin.val_rev]
    omega
  rw [hi,hj, ← coeff_map, characterRemainder_map]
  rfl

/-- On the genuine special-unitary group the ordinary matrix Schur
polynomial is precisely the already constructed irreducible character. -/
theorem matrixSchur_sun_character (hN : 0<N) (s : SchurPartition N) (g : SUN N) :
    matrixSchur s g.val = irrepCharacter (irrepOfIndex hN (partitionIndex hN s)) g := by
  obtain ⟨v,t,hg⟩ := exists_torus_conjugate hN g
  have hz : g.val.charpoly = (diagonal (coord t)).charpoly := by rw [hg]; exact sun_charpoly_torus v t
  rw [irrepOfIndex_character, ← normalizedMatrixSchur_character hN s g,
    matrixSchur_eq_eval_of_charpoly hN s hz,
    matrixSchur_eq_eval_of_charpoly hN (normalizedPartition hN s) hz,
    schurPolynomial_partition_shift hN s, map_mul, map_prod]
  simp_rw [map_pow, MvPolynomial.eval_X, Finset.prod_pow, coord_prod, one_pow, one_mul]

/-- Homogeneous scaling on scalar multiples of actual special-unitary
matrices. This relation includes the zero scalar. -/
theorem matrixSchur_smul_sun (hN : 0<N) (s : SchurPartition N) (c : ℂ) (g : SUN N) :
    matrixSchur s (c • g.val) = c^(∑ i, s.val i) * matrixSchur s g.val := by
  obtain ⟨v,t,hg⟩ := exists_torus_conjugate hN g
  have hz : g.val.charpoly = (diagonal (coord t)).charpoly := by rw [hg]; exact sun_charpoly_torus v t
  have h : c • g.val = v.val * diagonal (fun i => c * coord t i) * v.valᴴ := by
    rw [hg]
    change c • (v.val * t.val.val * v.valᴴ) = _
    rw [matrix_eq_diagonal t, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i=j <;> simp [h, Matrix.diagonal, smul_eq_mul]
  have hz' : (c • g.val).charpoly = (diagonal (fun i => c * coord t i)).charpoly := by
    rw [h, charpoly_conjugate_sun]
  rw [matrixSchur_eq_eval_of_charpoly hN s hz',matrixSchur_eq_eval_of_charpoly hN s hz,
    eval_schurPolynomial_scale]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
