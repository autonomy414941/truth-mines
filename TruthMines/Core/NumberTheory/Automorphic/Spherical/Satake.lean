/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.NormalizedSatake
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LaurentEvaluation

/-!
# The normalized Satake transform gives the whole spherical character
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke
open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The actual right-coset convolution action on hyperspecial fixed vectors. -/
abbrev localHeckeAction (v : FinPlace K) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    LocalHecke n v →ₐ[ℂ] Module.End ℂ (sphericalInvariants v ρ) :=
  fixedAction (R := ℂ) (V := V) (Hyperspecial n v) ρ

/-- The local convolution action on the normalized principal series' fixed line. -/
abbrev principalHeckeAction (v : FinPlace K) (α : Fin n → ℂˣ) :=
  localHeckeAction v (V := UnramifiedPrincipalSeriesSpace v α)
    (unramifiedPrincipalSeries v α)

private theorem localHeckeAction_cartan (v : FinPlace K) (ell : AscendingWeight n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    localHeckeAction v ρ (cartanOperator v ell) =
      sphericalHeckeOperator v (uniformizerDiagonal v ell.val) ρ :=
  cartanHeckeAction_eq v (uniformizerDiagonal v ell.val) ρ

set_option maxHeartbeats 600000 in
private theorem principalHeckeAction_jump (v : FinPlace K) (α : Fin (n+1) → ℂˣ)
    (i : Fin n) (w : UnramifiedSphericalSpace v α) :
    principalHeckeAction v α (cartanOperator v (jumpCartanWeight i)) w =
      ((satakeNormalizationUnit v i : ℂ) * minusculeEulerCoefficient α (n-i.val)) • w := by
  let I := Finset.univ.filter (fun (j : Fin (n+1)) => (n+1)-(n-i.val) ≤ j.val)
  have hcard : I.card = n-i.val := minusculeTail_card (by omega)
  have hD : uniformizerDiagonal v (jumpCartanWeight i).val = minusculeDiagonal v I := by
    rw [jumpCartanWeight_eq_tail,minusculeTail_diagonal]
  rw [localHeckeAction_cartan,hD,sphericalHeckeOperator_minuscule_apply,hcard,
    satakeNormalizationUnit_val]

private theorem minusculeEulerCoefficient_top (α : Fin n → ℂˣ) :
    minusculeEulerCoefficient α n = ∏ i, (α i : ℂ) := by
  have hp : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [minusculeEulerCoefficient_eq_sum,hp,Finset.sum_singleton]

set_option maxHeartbeats 600000 in
private theorem principalHeckeAction_central_one (v : FinPlace K) (α : Fin n → ℂˣ)
    (w : UnramifiedSphericalSpace v α) :
    principalHeckeAction v α (cartanOperator v (constantCartanWeight n 1)) w =
      (∏ i, (α i : ℂ)) • w := by
  have hD : uniformizerDiagonal v (constantCartanWeight n 1).val =
      minusculeDiagonal v (Finset.univ : Finset (Fin n)) := by
    apply Units.ext
    rw [uniformizerDiagonal_matrix,Minuscule.minusculeDiagonal_matrix]
    simp [constantCartanWeight]
  rw [localHeckeAction_cartan,hD,sphericalHeckeOperator_minuscule_apply]
  simp [minusculeEulerCoefficient_top]

private def predictedAction (v : FinPlace K)
    (α : Fin (n+1) → ℂˣ) :
    LocalHecke (n+1) v →ₐ[ℂ] Module.End ℂ (UnramifiedSphericalSpace v α) :=
  (Algebra.ofId ℂ (Module.End ℂ (UnramifiedSphericalSpace v α))).comp
    ((evaluateSymmetricLaurent α).comp (finitePlaceNormalizedSatake n v).toAlgHom)

private theorem localHeckeHom_ext_generators (v : FinPlace K)
    {D : Type*} [Semiring D] [Algebra ℂ D]
    (A₀ B₀ : LocalHecke (n+1) v →ₐ[ℂ] D)
    (h₀ : A₀ (cartanOperator v (constantCartanWeight (n+1) 1)) =
      B₀ (cartanOperator v (constantCartanWeight (n+1) 1)))
    (h₁ : ∀ i : Fin n, A₀ (cartanOperator v (jumpCartanWeight i)) =
      B₀ (cartanOperator v (jumpCartanWeight i))) : A₀ = B₀ := by
  let e := finitePlaceNormalizedSatake n v
  let A := A₀.comp e.symm.toAlgHom
  let B := B₀.comp e.symm.toAlgHom
  have transfer (t : LocalHecke (n+1) v) (ht : A₀ t = B₀ t) : A (e t) = B (e t) := by
    simpa only [A, B, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using ht
  have he : A = B := by
    apply symmetricLaurent_ext_esymm
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change A (elementaryLaurent (n+1) (n+1)) = B (elementaryLaurent (n+1) (n+1))
      simpa only [elementaryLaurent_top, e, finitePlaceNormalizedSatake_central] using transfer _ h₀
    · have h := transfer _ (h₁ j.rev)
      change A (finitePlaceNormalizedSatake n v _) = B (finitePlaceNormalizedSatake n v _) at h
      rw [finitePlaceNormalizedSatake_minuscule, map_smul, map_smul] at h
      have h' := congrArg ((↑((satakeNormalizationUnit v j.rev)⁻¹) : ℂ) • ·) h
      have hj : n - j.rev.val = j.val + 1 := by
        rw [Fin.val_rev]; omega
      have hUnit : (↑((satakeNormalizationUnit v j.rev)⁻¹) : ℂ) *
          ↑(satakeNormalizationUnit v j.rev) = 1 := by
        change (↑((satakeNormalizationUnit v j.rev)⁻¹ * satakeNormalizationUnit v j.rev) : ℂ) = 1
        simp
      simpa only [smul_smul, hUnit, one_smul, hj, Fin.val_castSucc] using h'
  ext t : 1
  simpa only [A, B, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
    DFunLike.congr_fun he (e t)

set_option maxHeartbeats 600000 in
private theorem principalHeckeAction_eq_predicted (v : FinPlace K)
    (α : Fin (n+1) → ℂˣ) :
    principalHeckeAction v α = predictedAction v α := by
  apply localHeckeHom_ext_generators v
  · apply LinearMap.ext
    intro w
    change principalHeckeAction v α (cartanOperator v (constantCartanWeight (n+1) 1)) w =
      evaluateSymmetricLaurent α
        (finitePlaceNormalizedSatake n v (cartanOperator v (constantCartanWeight (n+1) 1))) • w
    rw [principalHeckeAction_central_one,finitePlaceNormalizedSatake_central,evaluateSymmetricLaurent_uniform]
    simp [Units.coe_prod]
  · intro i
    apply LinearMap.ext
    intro w
    change principalHeckeAction v α (cartanOperator v (jumpCartanWeight i)) w =
      evaluateSymmetricLaurent α (finitePlaceNormalizedSatake n v (cartanOperator v (jumpCartanWeight i))) • w
    rw [principalHeckeAction_jump,finitePlaceNormalizedSatake_minuscule,
      map_smul,evaluateSymmetricLaurent_elementary]
    rfl

/-- In the actual normalized unramified principal series, every spherical
operator acts by evaluation of its normalized Satake Laurent polynomial. -/
theorem finitePlaceNormalizedSatake_eigenvalue (n : ℕ) (v : FinPlace K)
    (α : Fin (n+1) → ℂˣ) (t : LocalHecke (n+1) v) (w : UnramifiedSphericalSpace v α) :
    principalHeckeAction v α t w =
      evaluateSymmetricLaurent α (finitePlaceNormalizedSatake n v t) • w := by
  rw [principalHeckeAction_eq_predicted]
  rfl

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
