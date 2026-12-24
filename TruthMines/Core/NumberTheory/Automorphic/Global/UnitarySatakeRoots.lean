/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.ReciprocalParameter
public import TruthMines.Core.NumberTheory.Automorphic.Global.ContragredientSatake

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

variable {K E : Type*} [Field K] [NumberField K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {n : ℕ}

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

/-- The unitary scalar on the central uniformizer has reciprocal complex conjugate. -/
theorem IsAdelicSatakeParameter.conj_top_reciprocal
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    parameterCharacter a.conj (elementaryLaurent (n+1) (n+1)) =
    parameterCharacter a.reciprocal (elementaryLaurent (n+1) (n+1)) := by
  rw [parameterCharacter_conj_elementary, parameterCharacter_reciprocal_elementary a _ le_rfl,
    Nat.sub_self, parameterCharacter_elementary_zero, one_mul, elementaryLaurent_top]
  have h := ha.inverse_coset_eq_conj hu (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)
  dsimp only at h
  have invcos : trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)⁻¹ (sphericalCosetSupport_finite v _) =
      cartanOperator v (constantCartanWeight (n+1) (-1)) := by
    simp only [scalarDiagonal_inv_one, cartanOperator]
  rw [invcos] at h
  change parameterCharacter a (finitePlaceNormalizedSatake n v (cartanOperator v (constantCartanWeight (n+1) (-1)))) =
    star (parameterCharacter a (finitePlaceNormalizedSatake n v (cartanOperator v (constantCartanWeight (n+1) 1)))) at h
  simpa only [finitePlaceNormalizedSatake_central] using h.symm

/-- Complementary fundamental double cosets give reciprocity for every
noncentral elementary symmetric function. -/
theorem IsAdelicSatakeParameter.conj_minuscule_reciprocal
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    (i : Fin n) :
    parameterCharacter a.conj (elementaryLaurent (n+1) (n-i.val)) =
    parameterCharacter a.reciprocal (elementaryLaurent (n+1) (n-i.val)) := by
  have h := ha.inverse_coset_eq_conj hu (uniformizerDiagonal v (jumpCartanWeight i).val)
  dsimp only at h
  rw [inverse_jump_trueDoubleCoset] at h
  change parameterCharacter a (finitePlaceNormalizedSatake n v
    (cartanOperator v (jumpCartanWeight i.rev) * cartanOperator v (constantCartanWeight (n+1) (-1)))) =
    star (parameterCharacter a (finitePlaceNormalizedSatake n v (cartanOperator v (jumpCartanWeight i)))) at h
  rw [map_mul, map_mul, finitePlaceNormalizedSatake_minuscule, finitePlaceNormalizedSatake_central,
    finitePlaceNormalizedSatake_minuscule, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    star_mul, star_satakeNormalizationUnit, normalizationUnit_complement] at h
  have hr : n-i.rev.val = n+1-(n-i.val) := by rw [Fin.val_rev]; omega
  rw [hr] at h
  rw [parameterCharacter_conj_elementary, parameterCharacter_reciprocal_elementary a _ (by omega)]
  have hn : (satakeNormalizationUnit v i : ℂ) ≠ 0 := Units.ne_zero _
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, h, mul_comm]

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

/-- Every spherical Hecke operator acts on the genuine smooth dual by the
reciprocal Satake multiset. -/
theorem IsAdelicSatakeParameter.smoothDual_reciprocalNormalizedSatake
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    localHeckeAction v (localSmoothDual ρ v) =
      (Algebra.ofId ℂ _).comp ((parameterCharacter a.reciprocal).comp (finitePlaceNormalizedSatake n v).toAlgHom) :=
  (ha.smoothDual_normalizedSatake hu).trans (congrArg (fun b : SatakeParameter (n+1) =>
    (Algebra.ofId ℂ (Module.End ℂ (sphericalInvariants v (localSmoothDual ρ v)))).comp
      ((parameterCharacter b).comp (finitePlaceNormalizedSatake n v).toAlgHom)) (ha.conj_eq_reciprocal hu))

/-- Almost every place of a strongly continuous irreducible unitary adelic
representation has a unique native parameter and the reciprocal-conjugate
symmetry. Its (nonzero) smooth dual space and all Hecke actions are given by
`nontrivial_smoothDual` and `smoothDual_reciprocalNormalizedSatake`. -/
theorem eventually_adelicSatake_with_reciprocal_contragredient [Nontrivial E]
    (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (hcont : ∀ x : E, Continuous fun g => ρ g x)
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hirr : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x)).topologicalClosure = ⊤) :
    ∀ᶠ v : FinPlace K in cofinite, ∃! a : SatakeParameter (n+1),
      IsAdelicSatakeParameter ρ v a ∧ a.conj = a.reciprocal := by
  filter_upwards [eventually_existsUnique_adelicSatakeParameter ρ hcont hu hirr] with v hv
  obtain ⟨a,ha,h⟩ := hv.2
  exact ⟨a, ⟨ha, ha.conj_eq_reciprocal hu⟩, fun c hc => h c hc.1⟩

end TruthMines.Core.NumberTheory.Automorphic.Spherical
