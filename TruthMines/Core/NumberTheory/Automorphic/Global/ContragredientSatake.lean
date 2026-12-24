/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.ContragredientCharacter
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Satake parameter of the full smooth dual of a unitary adelic restriction

Conjugating the unordered native parameter gives the actual Hecke character
on the nonzero hyperspecial-fixed space of the smooth algebraic
contragredient. No temperedness or finite-dimensionality is imposed. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Representation CompactOpenHecke Global TruthMines.Core.NumberTheory.Arith Filter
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
  {n : ℕ}

theorem star_satakeNormalizationUnit (v : FinPlace K) (i : Fin n) :
    star (satakeNormalizationUnit v i : ℂ) = (satakeNormalizationUnit v i : ℂ) := by
  rw [satakeNormalizationUnit_val, star_pow]
  change (star ((Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ))) ^ _ =
    ((Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ)) ^ _
  simp

abbrev localSmoothDual (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)) (v : FinPlace K) :=
  smoothContragredient (localSmoothModule ρ v)

/-- The full smooth dual fixed space is nonzero at every place admitting
an intrinsic adelic Satake parameter, without a local admissibility premise. -/
theorem IsAdelicSatakeParameter.nontrivial_smoothDual
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} {v : FinPlace K} {b : SatakeParameter (n+1)}
    (hb : IsAdelicSatakeParameter ρ v b) :
    Nontrivial (invariants ((localSmoothDual ρ v).comp (Hyperspecial (n+1) v).subtype)) := by
  let H := Hyperspecial (n+1) v
  let τ := underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v)))
  have ho : IsOpen (H : Set (FinitePlaceGL (n+1) v)) := finitePlaceIntegralSubgroup_isOpen (n+1) v
  have hc : IsCompact (H : Set (FinitePlaceGL (n+1) v)) := finitePlaceIntegralSubgroup_isCompact (n+1) v
  let : Nontrivial (invariants (τ.comp H.subtype)) := hb.1
  let : Nontrivial (invariants ((smoothVectorAction τ).comp H.subtype)) :=
    (smoothVectorFixedEquiv τ H ho).toEquiv.nontrivial
  exact (smoothContragredientFixedEquiv (smoothVectorAction τ) (isSmooth_smoothVectorAction τ)
    H ho hc).toEquiv.nontrivial

set_option maxHeartbeats 750000 in
/-- Every local Hecke operator on the genuine smooth contragredient of a
unitary adelic restriction acts by the conjugated native Satake parameter. -/
theorem IsAdelicSatakeParameter.smoothDual_normalizedSatake [CompleteSpace E]
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {b : SatakeParameter (n+1)} (hb : IsAdelicSatakeParameter ρ v b) :
    localHeckeAction v (localSmoothDual ρ v) =
      (Algebra.ofId ℂ _).comp ((parameterCharacter b.conj).comp (finitePlaceNormalizedSatake n v).toAlgHom) := by
  let A := localHeckeAction v (localSmoothDual ρ v)
  let B := (Algebra.ofId ℂ (Module.End ℂ (sphericalInvariants v (localSmoothDual ρ v)))).comp
    ((parameterCharacter b.conj).comp (finitePlaceNormalizedSatake n v).toAlgHom)
  have gen (h : AscendingWeight (n+1))
      (he : parameterCharacter b.conj (finitePlaceNormalizedSatake n v (cartanOperator v h)) =
        star (parameterCharacter b (finitePlaceNormalizedSatake n v (cartanOperator v h)))) :
      A (cartanOperator v h) = B (cartanOperator v h) := by
    let g := uniformizerDiagonal v h.val
    apply LinearMap.ext
    intro x
    change fixedAction (Hyperspecial (n+1) v) (localSmoothDual ρ v)
      (trueDoubleCoset ℂ _ g (sphericalCosetSupport_finite v g)) x =
      parameterCharacter b.conj (finitePlaceNormalizedSatake n v (cartanOperator v h)) • x
    have z₀ := trueDoubleCoset_acts (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g) (localSmoothDual ρ v) x
    have z₁ := hb.smoothDual_cosetScalar g x
    have z₂ := hb.inverse_coset_eq_conj hu g
    exact z₀.trans (z₁.trans (congrArg (fun z : ℂ => z • x) (z₂.trans he.symm)))
  apply localHeckeHom_ext_generators
  · apply gen
    rw [finitePlaceNormalizedSatake_central, ← elementaryLaurent_top, parameterCharacter_conj_elementary]
  · intro i
    apply gen
    rw [finitePlaceNormalizedSatake_minuscule, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      parameterCharacter_conj_elementary, star_mul, star_satakeNormalizationUnit]
    exact mul_comm _ _

set_option maxHeartbeats 650000 in
/-- At almost every finite place both the true adelic representation and its
actual smooth local contragredient are unramified. Their native parameters
are conjugate. In particular the conjugate factor used for the Hermitian
Rankin–Selberg coefficient matrix comes from the representation itself. -/
theorem eventually_adelicSatake_with_smoothContragredient [CompleteSpace E] [Nontrivial E]
    (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (hcont : ∀ x : E, Continuous fun g => ρ g x)
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hirr : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x)).topologicalClosure = ⊤) :
    ∀ᶠ v : FinPlace K in Filter.cofinite, ∃! b : SatakeParameter (n+1),
      IsAdelicSatakeParameter ρ v b ∧
      Nontrivial (invariants ((localSmoothDual ρ v).comp (Hyperspecial (n+1) v).subtype)) ∧
      localHeckeAction v (localSmoothDual ρ v) =
        (Algebra.ofId ℂ _).comp ((parameterCharacter b.conj).comp (finitePlaceNormalizedSatake n v).toAlgHom) := by
  filter_upwards [eventually_existsUnique_adelicSatakeParameter ρ hcont hu hirr] with v hv
  obtain ⟨b,hb,uniq⟩ := hv.2
  exact ⟨b, ⟨hb,hb.nontrivial_smoothDual,hb.smoothDual_normalizedSatake hu⟩, fun c hc => uniq c hc.1⟩

end TruthMines.Core.NumberTheory.Automorphic.Spherical
