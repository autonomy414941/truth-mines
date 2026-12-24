/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.ReciprocalParameter
public import TruthMines.Core.NumberTheory.Automorphic.Global.ContragredientCharacter
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The unordered Satake roots of a genuine unitary unramified representation

Conjugation agrees with inversion of the multiset, not necessarily
root-by-root with conjugation in any given ordering. The result does not
say that every root has absolute value one. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Representation CompactOpenHecke Global TruthMines.Core.NumberTheory.Arith Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators

theorem conj_ofInducingValues {n : ℕ} (α : Fin n → ℂˣ) :
    (SatakeParameter.ofInducingValues α).conj =
      SatakeParameter.ofInducingValues (fun i => Units.map (starRingEnd ℂ).toMonoidHom (α i)) := by
  apply Subtype.ext
  simp [SatakeParameter.conj, SatakeParameter.ofInducingValues, SatakeParameter.eigenvalues,
    List.map_ofFn, Function.comp_def]

theorem parameterCharacter_conj_elementary {n : ℕ} (b : SatakeParameter (n+1)) (r : ℕ) :
    parameterCharacter b.conj (elementaryLaurent (n+1) r) =
      star (parameterCharacter b (elementaryLaurent (n+1) r)) := by
  obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) b
  rw [conj_ofInducingValues, parameterCharacter_ofInducingValues, parameterCharacter_ofInducingValues,
    evaluateSymmetricLaurent_elementary, evaluateSymmetricLaurent_elementary,
    minusculeEulerCoefficient_eq_sum, minusculeEulerCoefficient_eq_sum]
  simp only [star_sum, star_prod, Units.coe_map, RingHom.toMonoidHom_eq_coe]
  rfl

variable {K E : Type*} [Field K] [NumberField K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {n : ℕ}

theorem star_satakeNormalizationUnit (v : FinPlace K) (i : Fin n) :
    star (satakeNormalizationUnit v i : ℂ) = (satakeNormalizationUnit v i : ℂ) := by
  rw [satakeNormalizationUnit_val, star_pow]
  change (star ((Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ))) ^ _ =
    ((Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ)) ^ _
  simp

theorem scalarDiagonal_inv_one (v : FinPlace K) :
    (uniformizerDiagonal v (constantCartanWeight n 1).val)⁻¹ =
      uniformizerDiagonal v (constantCartanWeight n (-1)).val := by
  change (Gn.diag (fun _ : Fin n => v.uniformizer^(1:ℤ)))⁻¹ =
    Gn.diag (fun _ : Fin n => v.uniformizer^(-1:ℤ))
  rw [← map_inv]
  congr 1

theorem parameterCharacter_elementary_zero (a : SatakeParameter (n+1)) :
    parameterCharacter a (elementaryLaurent (n+1) 0) = 1 := by
  obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) a
  rw [parameterCharacter_ofInducingValues, evaluateSymmetricLaurent_elementary, minusculeEulerCoefficient_eq_sum]
  simp

theorem evaluate_inverse_central_one (v : FinPlace K) (a : SatakeParameter (n+1)) :
    parameterCharacter a (finitePlaceNormalizedSatake n v (trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)⁻¹ (sphericalCosetSupport_finite v _))) =
    parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v
      (cartanOperator v (constantCartanWeight (n+1) 1))) := by
  have invcos : trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)⁻¹ (sphericalCosetSupport_finite v _) =
      cartanOperator v (constantCartanWeight (n+1) (-1)) := by
    simp only [scalarDiagonal_inv_one, cartanOperator]
  rw [invcos, finitePlaceNormalizedSatake_central, finitePlaceNormalizedSatake_central,
    ← elementaryLaurent_top, parameterCharacter_reciprocal_elementary a _ le_rfl,
    Nat.sub_self, parameterCharacter_elementary_zero, one_mul]

theorem evaluate_inverse_jump (v : FinPlace K) (a : SatakeParameter (n+1)) (i : Fin n) :
    parameterCharacter a (finitePlaceNormalizedSatake n v (trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      (uniformizerDiagonal v (jumpCartanWeight i).val)⁻¹ (sphericalCosetSupport_finite v _))) =
    parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v (cartanOperator v (jumpCartanWeight i))) := by
  rw [inverse_jump_trueDoubleCoset, map_mul, map_mul, finitePlaceNormalizedSatake_minuscule,
    finitePlaceNormalizedSatake_central, finitePlaceNormalizedSatake_minuscule, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, normalizationUnit_complement, parameterCharacter_reciprocal_elementary a _ (by omega)]
  have hr : n-i.rev.val = n+1-(n-i.val) := by rw [Fin.val_rev]; omega
  rw [hr, mul_assoc]

/-- The unitary scalar on the central uniformizer has reciprocal complex conjugate. -/
theorem IsAdelicSatakeParameter.conj_top_reciprocal
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    parameterCharacter a.conj (elementaryLaurent (n+1) (n+1)) =
    parameterCharacter a.reciprocal (elementaryLaurent (n+1) (n+1)) := by
  have h := ha.inverse_coset_eq_conj hu (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)
  have e := h.symm.trans (evaluate_inverse_central_one v a)
  change star (parameterCharacter a (finitePlaceNormalizedSatake n v
      (cartanOperator v (constantCartanWeight (n+1) 1)))) =
    parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v
      (cartanOperator v (constantCartanWeight (n+1) 1))) at e
  rw [parameterCharacter_conj_elementary, elementaryLaurent_top]
  simpa only [finitePlaceNormalizedSatake_central] using e

/-- Complementary fundamental double cosets give reciprocity for every
noncentral elementary symmetric function. -/
theorem IsAdelicSatakeParameter.conj_minuscule_reciprocal
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    (i : Fin n) :
    parameterCharacter a.conj (elementaryLaurent (n+1) (n-i.val)) =
    parameterCharacter a.reciprocal (elementaryLaurent (n+1) (n-i.val)) := by
  have h := ha.inverse_coset_eq_conj hu (uniformizerDiagonal v (jumpCartanWeight i).val)
  have e := h.symm.trans (evaluate_inverse_jump v a i)
  change star (parameterCharacter a (finitePlaceNormalizedSatake n v (cartanOperator v (jumpCartanWeight i)))) =
    parameterCharacter a.reciprocal (finitePlaceNormalizedSatake n v (cartanOperator v (jumpCartanWeight i))) at e
  rw [finitePlaceNormalizedSatake_minuscule, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    star_mul, star_satakeNormalizationUnit] at e
  rw [parameterCharacter_conj_elementary]
  apply mul_left_cancel₀ (Units.ne_zero (satakeNormalizationUnit v i))
  rwa [mul_comm (star _)] at e

/-- For arbitrary positive rank and every genuine unramified place of a
unitary adelic representation, complex conjugation of the native Satake
multiset equals inversion, with multiplicity and without temperedness. -/
theorem IsAdelicSatakeParameter.conj_eq_reciprocal
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    a.conj = a.reciprocal := by
  apply (parameterCharacterEquiv n).injective
  apply symmetricLaurent_ext_esymm
  intro j
  change parameterCharacter a.conj (elementaryLaurent (n+1) (j.val+1)) =
    parameterCharacter a.reciprocal (elementaryLaurent (n+1) (j.val+1))
  refine Fin.lastCases (ha.conj_top_reciprocal hu) (fun i => ?_) j
  have h := ha.conj_minuscule_reciprocal hu i.rev
  have he : n-i.rev.val = i.val+1 := by rw [Fin.val_rev]; omega
  simpa only [he, Fin.val_castSucc] using h

end TruthMines.Core.NumberTheory.Automorphic.Spherical
