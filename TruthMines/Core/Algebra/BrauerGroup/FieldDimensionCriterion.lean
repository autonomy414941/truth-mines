/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.PrimeNormCriterion
public import TruthMines.Core.Algebra.BrauerGroup.NativeUnitCohomology
public import TruthMines.Core.FieldTheory.C1.RootStabilizer
public import TruthMines.Core.NumberTheory.Arith.GaloisSubgroup
public import TruthMines.Core.NumberTheory.Arith.GaloisSubgroupTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimensionFunctorial
public import TruthMines.Core.NumberTheory.PadicHodge.TatePrimitiveTower

/-!
# Brauer and norm criteria for absolute Galois cohomological dimension

Gille–Szamuely, Theorem 6.1.8 and Ribes, Chapter V §3 Corollary 3.7:
at a prime other than the characteristic, the absolute Galois group
has p-cohomological dimension at most one if and only if the
p-primary Brauer group is trivial over every finite separable
extension, equivalently if all degree-p Galois unit norms over those
extensions are surjective. The finite-separable-extension testing
form is used throughout.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.FieldTheory.C1

namespace TruthMines.Core.Algebra.BrauerGroup

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
variable (p : ℕ) [Fact p.Prime]

/-- The degree-two constant prime-order test follows from vanishing of the
prime torsion in the Brauer group of every finite separable extension.
The subgroup fixing a primitive root has coprime index. -/
theorem nativeConstantH2_subsingleton_of_finiteExtensionBrauer
    (hK : FiniteExtensionBrauerPPrimaryTrivial p K) (hp : (p : L) ≠ 0) :
    Subsingleton (continuousCohomology 2
      (discreteTopRep (Rep.trivial ℤ (L ≃ₐ[K] L) (ZMod p)))) := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  letI : NeZero (p : L) := ⟨hp⟩
  haveI : HasEnoughRootsOfUnity L p := by
    simpa using (IsSepClosed.hasEnoughRootsOfUnity_pow L p 1)
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  let u := (hz.isUnit (Fact.out : p.Prime).ne_zero).unit
  have hu : IsPrimitiveRoot u p := hz.isUnit_unit (Fact.out : p.Prime).ne_zero
  let ζ : rootsOfUnity p L := ⟨u,hu.pow_eq_one⟩
  let S := rootStabilizer K L p ζ
  let E := IntermediateField.fixedField S.toSubgroup
  letI : FiniteDimensional K E := openSubgroup_fixedField_finite K L S
  letI : IsSepClosure E L := openSubgroup_fixedField_isSepClosure K L S
  letI : IsGalois E L := IsSepClosure.isGalois
  letI : CompactSpace (L ≃ₐ[E] L) := inferInstance
  letI : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  have hBr := (brauerPPrimaryTrivial_iff_primeTorsion p E).1 (hK E)
  let W := openSubgroupFixedFieldEquiv K L S
  letI : LocallyCompactSpace (L ≃ₐ[E] L) :=
    W.toHomeomorph.locallyCompactSpace_iff.mp (inferInstance : LocallyCompactSpace S)
  have hfix (g : L ≃ₐ[E] L) : g • ζ = ζ := by
    let s := W.symm g
    have hs := rootStabilizer_fixes K L p ζ s
    apply Subtype.ext
    apply Units.ext
    change g ζ.val.val = ζ.val.val
    have h₁ : g ζ.val.val = s.val ζ.val.val := by
      have he := openSubgroupFixedFieldEquiv_apply K L S s ζ.val.val
      change W s ζ.val.val = s.val ζ.val.val at he
      rwa [W.apply_symm_apply g] at he
    exact h₁.trans (congrArg (fun a : rootsOfUnity p L => a.val.val) hs)
  have hB : Subsingleton (continuousCohomology 2
      (discreteTopRep (Rep.trivial ℤ (L ≃ₐ[E] L) (ZMod p)))) :=
    nativeConstantH2_subsingleton_of_root E L p ζ hu hfix
      ((nativeRootH2_subsingleton_iff_brauer_pow E L p hp).2 hBr)
  let A := Rep.trivial ℤ (L ≃ₐ[K] L) (ZMod p)
  let B := Rep.trivial ℤ S (ZMod p)
  let C := Rep.trivial ℤ (L ≃ₐ[E] L) (ZMod p)
  have hS : Subsingleton (continuousCohomology 2 (discreteTopRep B)) :=
    nativeContinuousCohomology_succ_subsingleton_transport B C W
      (AddEquiv.refl (ZMod p)) (fun _ _ => rfl) 1 hB
  have hidx := rootStabilizer_coprime_index K L p ζ hu
  have hinj := continuousRestriction_injective_of_coprime S A p 2 hidx
    (fun a => ZModModule.char_nsmul_eq_zero p a)
  exact ⟨fun x y => hinj (hS.elim (nativeOpenSubgroupRestriction S A 2 x)
    (nativeOpenSubgroupRestriction S A 2 y))⟩

/-- The finite-separable-extension Brauer test implies the full
absolute Galois p-cohomological dimension bound. -/
theorem hasPCohomologicalDimensionLE_of_finiteExtensionBrauer
    (hK : FiniteExtensionBrauerPPrimaryTrivial p K) (hp : (p : L) ≠ 0) :
    HasPCohomologicalDimensionLE p (L ≃ₐ[K] L) 1 := by
  apply (hasPCohomologicalDimensionLE_iff_openSubgroups p 1).2
  intro S
  let E := IntermediateField.fixedField S.toSubgroup
  letI : FiniteDimensional K E := openSubgroup_fixedField_finite K L S
  letI : IsSepClosure E L := openSubgroup_fixedField_isSepClosure K L S
  letI : IsGalois E L := IsSepClosure.isGalois
  letI : CompactSpace (L ≃ₐ[E] L) := inferInstance
  letI : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  have hE := finiteExtensionBrauerPPrimaryTrivial_of_finiteExtension p K hK E
  have hB := nativeConstantH2_subsingleton_of_finiteExtensionBrauer E L p hE hp
  let W := openSubgroupFixedFieldEquiv K L S
  letI : LocallyCompactSpace (L ≃ₐ[E] L) :=
    W.toHomeomorph.locallyCompactSpace_iff.mp (inferInstance : LocallyCompactSpace S)
  let B := Rep.trivial ℤ S (ZMod p)
  let C := Rep.trivial ℤ (L ≃ₐ[E] L) (ZMod p)
  exact nativeContinuousCohomology_succ_subsingleton_transport B C W
    (AddEquiv.refl (ZMod p)) (fun _ _ => rfl) 1 hB

/-- Conversely, a p-cohomological dimension bound on a genuine absolute
Galois group forces trivial p-primary Brauer group over every finite
separable extension. -/
theorem finiteExtensionBrauer_of_hasPCohomologicalDimensionLE
    (h : HasPCohomologicalDimensionLE p (L ≃ₐ[K] L) 1)
    (hp : (p : L) ≠ 0) : FiniteExtensionBrauerPPrimaryTrivial p K := by
  intro E _ _ _ _
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  let j : E →ₐ[K] L := IsSepClosed.lift
  letI : Algebra E L := j.toRingHom.toAlgebra
  letI : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  letI : IsSepClosure E L := ⟨IsSepClosure.sep_closed K,
    Algebra.isSeparable_tower_top_of_isSeparable K E L⟩
  letI : IsGalois E L := IsSepClosure.isGalois
  let S := finiteExtensionOpenSubgroup K E L
  let W := finiteExtensionOpenSubgroupEquiv K E L
  have hE : HasPCohomologicalDimensionLE p (L ≃ₐ[E] L) 1 :=
    hasPCohomologicalDimensionLE_of_equiv p 1 W
      (hasPCohomologicalDimensionLE_openSubgroup p 1 h S)
  let A := rootsRep E L p
  have ht (a : A) : ∃ r : ℕ, (p^r) • a = 0 := by
    refine ⟨1,?_⟩
    rw [pow_one]
    change (show rootsOfUnity p L from a) ^ p = 1
    apply Subtype.ext
    exact (mem_rootsOfUnity _ _).1 (show rootsOfUnity p L from a).prop
  haveI : LocallyCompactSpace (L ≃ₐ[E] L) :=
    W.toHomeomorph.locallyCompactSpace_iff.mp (inferInstance : LocallyCompactSpace S)
  have hz := hE A (roots_rep_orbit_locallyConstant (K := E) (L := L) p) ht 2 (by decide)
  exact (brauerPPrimaryTrivial_iff_primeTorsion p E).2
    ((nativeRootH2_subsingleton_iff_brauer_pow E L p hp).1 hz)

/-- Ribes, Chapter V §3 Corollary 3.7, the Brauer criterion for
the p-cohomological dimension of a field, in the finite separable
extension formulation. -/
theorem hasPCohomologicalDimensionLE_iff_finiteExtensionBrauer (hp : (p : L) ≠ 0) :
    HasPCohomologicalDimensionLE p (L ≃ₐ[K] L) 1 ↔
      FiniteExtensionBrauerPPrimaryTrivial p K :=
  ⟨fun h => finiteExtensionBrauer_of_hasPCohomologicalDimensionLE K L p h hp,
    fun h => hasPCohomologicalDimensionLE_of_finiteExtensionBrauer K L p h hp⟩

/-- Gille–Szamuely, Theorem 6.1.8, the prime-degree norm criterion in
the equivalent finite-separable-extension testing form. -/
theorem hasPCohomologicalDimensionLE_iff_primeDegreeNorm (hp : (p : L) ≠ 0) :
    HasPCohomologicalDimensionLE p (L ≃ₐ[K] L) 1 ↔ PrimeDegreeNormSurjective p K :=
  (hasPCohomologicalDimensionLE_iff_finiteExtensionBrauer K L p hp).trans
    (finiteExtensionBrauerPPrimaryTrivial_iff_primeDegreeNorm p K)

end TruthMines.Core.Algebra.BrauerGroup
