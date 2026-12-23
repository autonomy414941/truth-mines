import CasselsActualCyclicIdeleBocksteinScratch
import CasselsNativeClassKernelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsClassBocksteinTowerScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open CasselsActualIdeleSequenceScratch CasselsIdeleClassH90Scratch CasselsIdeleClassTowerScratch
open CasselsBrauerBocksteinScratch CasselsFiniteTateCharacterScratch
open CasselsFiniteCharacterBrauerScratch CasselsActualCyclicIdeleBocksteinScratch
open scoped Classical

section Abstract

variable {G₀ H₀ : Type} [Group G₀] [Group H₀] [Finite G₀] [Finite H₀]
variable [NeZero (Nat.card G₀)] [NeZero (Nat.card H₀)]

private theorem finite_characterBrauer_natural (s : H₀ →* G₀)
    {A : Rep ℤ G₀} {B : Rep ℤ H₀} (p : res s A ⟶ B)
    (χ : G₀ →* qbarˣ) (a : A) (ha : ∀ g, A.ρ g a = a)
    (b : B) (hb : ∀ g, B.ρ g b = b) (e : p.hom a = b) :
    groupCohomology.map s p 2 (characterBrauer G₀ A a ha (finiteRationalCharacter χ)).toAdd =
        (characterBrauer H₀ B b hb (finiteRationalCharacter (χ.comp s))).toAdd := by
  subst b
  have hχ : finiteRationalCharacter (χ.comp s) = (finiteRationalCharacter χ).comp s :=
    rationalCharacter_restrict s (Nat.card G₀) (Nat.card H₀) χ
      (finite_root_pow χ) (finite_root_pow (χ.comp s))
  rw [hχ]
  exact characterBrauer_restrict G₀ s p (finiteRationalCharacter χ) a ha hb

end Abstract

variable (K C W : Type) [Field K] [Field C] [Field W]
variable [NumberField K] [NumberField C] [NumberField W]
variable [Algebra K C] [Algebra K W] [Algebra C W] [IsScalarTower K C W]
variable [IsGalois K C] [IsGalois K W] [IsGalois C W]

private abbrev G := Gal(W/K)
private abbrev P := Gal(C/K)
private abbrev U := Gal(W/C)
private abbrev N := kernelOnAut K C W

private abbrev f := quotientOnAut K C W
private abbrev r : U C W →* G K W := AlgEquiv.restrictScalarsHom K

def classInflationCoeff : res (f K C W) (classRep K C) ⟶ classRep K W :=
  Rep.ofHom ⟨(classMap (K := C) (L := W)).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro y
    exact congrArg Additive.ofMul (classMap_smul K C W g (Additive.toMul y))⟩

def classRestrictionCoeff : res (r K C W) (classRep K W) ⟶ classRep C W :=
  Rep.ofHom ⟨LinearMap.id,fun g => by
    apply LinearMap.ext
    intro y
    change Additive.ofMul ((g.restrictScalars K) • (Additive.toMul y : Classes W)) =
      Additive.ofMul (g • (Additive.toMul y : Classes W))
    exact congrArg Additive.ofMul (action_restrictScalars K C W g (Additive.toMul y))⟩

private abbrev S := HInfRes (classRep K W) (N K C W) 2

/-- Identify abstract inflation with the actual tower's extension of
idèle classes and restriction of automorphisms. -/
theorem classInflation_eq_map :
    (towerLowerIso K C W 2).hom ≫ (S K C W).f =
      groupCohomology.map (f K C W) (classInflationCoeff K C W) 2 := by
  let e := quotientEquiv K C W
  let R := (classRep K W).quotientToInvariants (N K C W)
  let i : Rep.res (QuotientGroup.mk' (N K C W)) R ⟶ classRep K W :=
    ConcreteCategory.ofHom (C := Rep ℤ (G K W))
      ((classRep K W).ρ.quotientToInvariants_lift (N K C W))
  let j : Rep.res e.toMonoidHom (classRep K C) ⟶ R :=
    Rep.ofHom ⟨(fixedClassEquiv K C W).toLinearMap, by
      intro g
      apply LinearMap.ext
      intro a
      have h := hom_comm_apply (A := Rep.res (f K C W) (classRep K C))
        (B := classRep K W) (classInflationCoeff K C W)
      obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective (N K C W) g
      apply Subtype.ext
      exact h s a⟩
  change groupCohomology.map e.toMonoidHom j 2 ≫
      groupCohomology.map (QuotientGroup.mk' (N K C W)) i 2 = _
  rw [← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · ext g
    rfl
  · apply LinearMap.ext
    intro a
    rfl

/-- Identify abstract restriction with the subgroup of actual field
automorphisms over the intermediate field. -/
theorem classRestriction_eq_map :
    (S K C W).g ≫ (towerUpperIso K C W 2).hom =
      groupCohomology.map (r K C W) (classRestrictionCoeff K C W) 2 := by
  let B := res (N K C W).subtype (classRep K W)
  let e := (upperEquiv K C W).toMonoidHom
  let i : res e B ⟶ classRep C W :=
    Rep.ofHom ⟨LinearMap.id,fun g => by
      apply LinearMap.ext
      intro a
      exact hom_comm_apply (classRestrictionCoeff K C W) g a⟩
  change groupCohomology.map (N K C W).subtype (𝟙 B) 2 ≫
    groupCohomology.map e i 2 = _
  rw [← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · ext g
    rfl
  · apply LinearMap.ext
    intro a
    rfl

private theorem classScalar_inflation (x : Idele K) :
    (classInflationCoeff K C W).hom (classScalar (L := C) x) = classScalar (L := W) x := by
  apply congrArg Additive.ofMul
  change classMap (projection C (Idele.map (algebraMap K C) x)) =
    projection W (Idele.map (algebraMap K W) x)
  rw [classMap_project,IsScalarTower.algebraMap_eq K C W,Idele.map_comp]
  rfl

private theorem classScalar_restriction (x : Idele K) :
    (classRestrictionCoeff K C W).hom (classScalar (K := K) (L := W) x) =
      classScalar (L := W) (Idele.map (algebraMap K C) x) := by
  apply congrArg Additive.ofMul
  change projection W (Idele.map (algebraMap K W) x) =
    projection W (Idele.map (algebraMap C W) (Idele.map (algebraMap K C) x))
  rw [IsScalarTower.algebraMap_eq K C W,Idele.map_comp]
  rfl

local instance : NeZero (Nat.card (P K C)) := ⟨Nat.card_pos.ne'⟩
local instance : NeZero (Nat.card (G K W)) := ⟨Nat.card_pos.ne'⟩
local instance : NeZero (Nat.card (U C W)) := ⟨Nat.card_pos.ne'⟩

private theorem classCharacter_map_inflate (χ : P K C →* qbarˣ) (x : Idele K) :
    groupCohomology.map (f K C W) (classInflationCoeff K C W) 2
      (classCharacterClass χ x) = classCharacterClass (χ.comp (f K C W)) x :=
  finite_characterBrauer_natural (f K C W)
    (A := classRep K C) (B := classRep K W) (classInflationCoeff K C W) χ
    (classScalar (K := K) (L := C) x) (classScalar_fixed x)
    (classScalar (K := K) (L := W) x) (classScalar_fixed x) (classScalar_inflation K C W x)

private theorem classCharacter_map_restrict (χ : G K W →* qbarˣ) (x : Idele K) :
    groupCohomology.map (r K C W) (classRestrictionCoeff K C W) 2
      (classCharacterClass χ x) =
        classCharacterClass (χ.comp (r K C W)) (Idele.map (algebraMap K C) x) :=
  finite_characterBrauer_natural (r K C W)
    (A := classRep K W) (B := classRep C W) (classRestrictionCoeff K C W) χ
    (classScalar (K := K) (L := W) x) (classScalar_fixed x)
    (classScalar (K := C) (L := W) (Idele.map (algebraMap K C) x)) (classScalar_fixed _)
    (classScalar_restriction K C W x)

/-- The canonical character carry commutes with ordinary inflation,
even if the new finite-level group has larger order. -/
theorem classCharacterClass_inflates (χ : P K C →* qbarˣ) (x : Idele K) :
    (S K C W).f ((towerLowerIso K C W 2).hom (classCharacterClass χ x)) =
      classCharacterClass (χ.comp (f K C W)) x := by
  change ((towerLowerIso K C W 2).hom ≫ (S K C W).f) (classCharacterClass χ x) = _
  exact (congrArg (fun T => T (classCharacterClass χ x)) (classInflation_eq_map K C W)).trans
    (classCharacter_map_inflate K C W χ x)

/-- The analogous identity for restriction to the upper Galois
group and arithmetic base change of the actual idèle. -/
theorem classCharacterClass_restricts (χ : G K W →* qbarˣ) (x : Idele K) :
    (towerUpperIso K C W 2).hom ((S K C W).g (classCharacterClass χ x)) =
      classCharacterClass (χ.comp (r K C W)) (Idele.map (algebraMap K C) x) := by
  change ((S K C W).g ≫ (towerUpperIso K C W 2).hom) (classCharacterClass χ x) = _
  exact (congrArg (fun T => T (classCharacterClass χ x)) (classRestriction_eq_map K C W)).trans
    (classCharacter_map_restrict K C W χ x)

#print axioms classInflation_eq_map
#print axioms classRestriction_eq_map
#print axioms classCharacterClass_inflates
#print axioms classCharacterClass_restricts

end CasselsClassBocksteinTowerScratch
