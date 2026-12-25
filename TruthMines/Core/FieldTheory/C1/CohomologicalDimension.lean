/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.BrauerTriviality
public import TruthMines.Core.FieldTheory.C1.RootStabilizer
public import TruthMines.Core.Algebra.BrauerGroup.NativeUnitCohomology
public import TruthMines.Core.NumberTheory.Arith.GaloisSubgroup
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierPPrimary
public import TruthMines.Core.NumberTheory.PadicHodge.TatePrimitiveTower

/-!
# The cohomological dimension of C1 fields and Tsen's theorem

Gille–Szamuely, Proposition 6.2.3: C1 fields have cohomological
dimension at most one, at every prime. For primes different from the
characteristic, adjoining a primitive root has prime-to-p index and
the Kummer and Brauer theorems give the open-subgroup test. In the
characteristic prime, the Artin–Schreier result applies.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.FieldTheory.C1

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
variable (p : ℕ) [Fact p.Prime]

/-- The degree-two constant prime-order test for a C1 field at a prime
different from its characteristic. The subgroup fixing a primitive root
has coprime index; its finite fixed field is again C1. -/
theorem nativeConstantH2_subsingleton_of_isC1Field
    (hK : IsC1Field K) (hp : (p : L) ≠ 0) :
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
  have hE : IsC1Field E := hK.finiteExtension
  have hBr : Subsingleton (_root_.BrauerGroup.{0,0} E) :=
    brauerGroup_subsingleton_of_isC1Field hE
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
    nativeConstantH2_subsingleton_of_brauer E L p hp ζ hu hfix hBr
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

/-- A C1 field has p-cohomological dimension at most one for every prime. -/
theorem hasPCohomologicalDimensionLE_of_isC1Field (hK : IsC1Field K) :
    HasPCohomologicalDimensionLE p (L ≃ₐ[K] L) 1 := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  by_cases hp : (p : L) = 0
  · letI : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    intro A hA ht q hq
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hq
    rw [hj]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      primaryGaloisCohomology_succ_succ_subsingleton p A hA ht j
  · apply (hasPCohomologicalDimensionLE_iff_openSubgroups p 1).2
    intro S
    let E := IntermediateField.fixedField S.toSubgroup
    letI : FiniteDimensional K E := openSubgroup_fixedField_finite K L S
    letI : IsSepClosure E L := openSubgroup_fixedField_isSepClosure K L S
    letI : IsGalois E L := IsSepClosure.isGalois
    letI : CompactSpace (L ≃ₐ[E] L) := inferInstance
    have hE : IsC1Field E := hK.finiteExtension
    have hB := nativeConstantH2_subsingleton_of_isC1Field E L p hE hp
    let W := openSubgroupFixedFieldEquiv K L S
    letI : LocallyCompactSpace (L ≃ₐ[E] L) :=
      W.toHomeomorph.locallyCompactSpace_iff.mp (inferInstance : LocallyCompactSpace S)
    let B := Rep.trivial ℤ S (ZMod p)
    let C := Rep.trivial ℤ (L ≃ₐ[E] L) (ZMod p)
    exact nativeContinuousCohomology_succ_subsingleton_transport B C W
      (AddEquiv.refl (ZMod p)) (fun _ _ => rfl) 1 hB

/-- The cohomological form of Tsen's theorem, on the actual absolute
Galois group of any essentially finite-type transcendence-degree-one
extension of an algebraically closed field. -/
theorem hasPCohomologicalDimensionLE_of_trdeg_one (k F : Type)
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (h : Algebra.trdeg k F = 1) :
    HasPCohomologicalDimensionLE p (SeparableClosure F ≃ₐ[F] SeparableClosure F) 1 :=
  hasPCohomologicalDimensionLE_of_isC1Field F (SeparableClosure F) p
    (isC1Field_of_trdeg_one k F h)

/-- Tsen's cohomological theorem in the native function field model. -/
theorem hasPCohomologicalDimensionLE_functionField (k F : Type)
    [Field k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] :
    HasPCohomologicalDimensionLE p (SeparableClosure F ≃ₐ[F] SeparableClosure F) 1 :=
  hasPCohomologicalDimensionLE_of_isC1Field F (SeparableClosure F) p
    (isC1Field_functionField (K := k) (F := F))

end TruthMines.Core.FieldTheory.C1
