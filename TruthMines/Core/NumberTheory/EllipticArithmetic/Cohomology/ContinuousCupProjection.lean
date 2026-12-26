/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupNaturality
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTransferCochain

/-! The projection formula using the ambient equivariant tuple complex.
With subgroup cochains represented on the ambient tuples, the finite
trace commutes with multiplication by an ambient equivariant cochain. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
set_option backward.isDefEq.respectTransparency false

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [CompactSpace G]
variable (S : OpenSubgroup G) (A : Rep.{u} k G)

local notation "AS" => openSubgroupRestricted S A

/-- Forget equivariance from the ambient group to the subgroup, while
keeping the same ambient tuple variables. This is existing coinduction's
adjunction unit followed by evaluation at the identity. -/
def ambientTupleRestrict :
    equivariantTupleComplex A G ⟶ equivariantTupleComplex AS G :=
  tupleCoefficientMap (openCoinducedUnit S A) ≫ (coinducedTupleComplexIso S AS).hom

theorem ambientTupleRestrict_eval (n : ℕ) (c : equivariantTupleSubmodule A G n)
    (v : Fin (n+1) → G) :
    ((ambientTupleRestrict S A).f n c).val v = c.val v := by
  change ((coinducedTupleComplexIso S AS).hom.f n
    ((tupleCoefficientMap (openCoinducedUnit S A)).f n c)).val v = _
  rw [coinducedTupleComplexIso_hom_apply,tupleCoefficientMap_eval]
  change A.ρ (1 : G) (c.val v) = c.val v
  rw [map_one]
  rfl

/-- The finite trace of a subgroup-equivariant cochain already defined
on ambient tuples. -/
def ambientTupleTransfer :
    equivariantTupleComplex AS G ⟶ equivariantTupleComplex A G :=
  (coinducedTupleComplexIso S AS).inv ≫ tupleCoefficientMap (openCoinducedTrace S A)

theorem ambientTupleTransfer_eval (n : ℕ) (c : equivariantTupleSubmodule AS G n)
    (v : Fin (n+1) → G) :
    letI := Fintype.ofFinite (G ⧸ S.toSubgroup)
    ((ambientTupleTransfer S A).f n c).val v =
      ∑ r : G ⧸ S.toSubgroup, A.ρ (rightCosetSection S r)⁻¹
        (c.val (fun i => rightCosetSection S r * v i)) := by
  let := Fintype.ofFinite (G ⧸ S.toSubgroup)
  change (((tupleCoefficientMap (openCoinducedTrace S A)).f n
    ((coinducedTupleComplexIso S AS).inv.f n c)) : equivariantTupleSubmodule A G n).val v = _
  rw [tupleCoefficientMap_eval]
  rfl

theorem ambientTupleRestrict_comp :
    ambientTupleRestrict S A ≫ openSubgroupTupleRestriction S AS =
      nativeContinuousTupleMap (H := S) (continuousSubgroupInclusion S.toSubgroup) (𝟙 AS) := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  funext v
  change ((ambientTupleRestrict S A).f n c).val (fun i => (v i : G)) = _
  rw [ambientTupleRestrict_eval,nativeContinuousTupleMap_eval]
  rfl

/-- The ambient tuple computation induces the actual native transfer on
the class of its restriction to subgroup tuples. -/
theorem nativeCorestriction_ambientClass (n : ℕ)
    (c : tupleCycles AS G n) :
    continuousCorestriction S A n
      (nativeTupleClass (H := S) AS n (tupleCycleMap (openSubgroupTupleRestriction S AS) n c)) =
      nativeTupleClass A n (tupleCycleMap (ambientTupleTransfer S A) n c) := by
  let R := openSubgroupTupleRestriction S AS
  let E := openSubgroupTupleExtension S AS
  let T := ambientTupleTransfer S A
  apply (nativeContinuousTupleCohomologyEquiv A n).injective
  rw [continuousTransferTupleMap_homology,nativeTupleClass_compare,nativeTupleClass_compare,
    ← tupleHomologyClass_map R,← tupleHomologyClass_map T]
  let x := tupleHomologyClass AS G n c
  change homologyMap (continuousTransferTupleMap S A) n (homologyMap R n x) =
    homologyMap T n x
  rw [← ConcreteCategory.comp_apply,← homologyMap_comp]
  have he : R ≫ continuousTransferTupleMap S A = (R ≫ E) ≫ T := by
    simp only [continuousTransferTupleMap,R,E,T,ambientTupleTransfer,Category.assoc]
  rw [he,homologyMap_comp]
  have hh := (openSubgroupTupleHomotopyEquiv S AS).homotopyHomInvId.homologyMap_eq n
  change homologyMap (R ≫ E) n = homologyMap (𝟙 _) n at hh
  rw [hh,homologyMap_id,Category.id_comp]

variable {A} {B C : Rep.{u} k G}
variable (P : A →ₗ[k] B →ₗ[k] C)
variable (hP : ∀ (g : G) a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b))

local notation "BS" => openSubgroupRestricted S B
local notation "CS" => openSubgroupRestricted S C

/-- The coefficient pairing restricted to the subgroup. Its underlying
bilinear map is unchanged. -/
abbrev subgroupCupPairing : AS →ₗ[k] BS →ₗ[k] CS := P

include hP in
theorem subgroupCupPairing_equivariant (g : S) (a : AS) (b : BS) :
    subgroupCupPairing S P ((AS).ρ g a) ((BS).ρ g b) =
      (CS).ρ g (subgroupCupPairing S P a b) :=
  hP g a b

/-- At the level of ambient cochains the transfer of a cup with a
G-equivariant factor is its transfer cupped with that factor. -/
theorem ambientTupleCup_trace (p q n : ℕ) (h : p+q=n)
    (a : tupleCycles AS G p) (b : tupleCycles B G q) :
    tupleCycleMap (ambientTupleTransfer S C) n
      (tupleCycleCup (subgroupCupPairing S P) (subgroupCupPairing_equivariant S P hP) p q n h
        a (tupleCycleMap (ambientTupleRestrict S B) q b)) =
      tupleCycleCup P hP p q n h (tupleCycleMap (ambientTupleTransfer S A) p a) b := by
  classical
  letI := Fintype.ofFinite (G ⧸ S.toSubgroup)
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change ((ambientTupleTransfer S C).f n
    (continuousTupleCupAt (subgroupCupPairing S P) (subgroupCupPairing_equivariant S P hP) p q n h
      a.val ((ambientTupleRestrict S B).f q b.val))).val v = _
  rw [ambientTupleTransfer_eval]
  change _ = (continuousTupleCupAt P hP p q n h
    ((ambientTupleTransfer S A).f p a.val) b.val).val v
  rw [continuousTupleCupAt_eval,ambientTupleTransfer_eval,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [continuousTupleCupAt_eval,ambientTupleRestrict_eval]
  change C.ρ (rightCosetSection S r)⁻¹
    (P (a.val.val (fun i => rightCosetSection S r * v (cupFront p q n h i)))
      (b.val.val (fun i => rightCosetSection S r * v (cupBack p q n h i)))) = _
  rw [← hP]
  have hb := b.val.prop.2 (rightCosetSection S r) (fun i => v (cupBack p q n h i))
  change b.val.val (fun i => rightCosetSection S r * v (cupBack p q n h i)) =
    B.ρ (rightCosetSection S r) (b.val.val (fun i => v (cupBack p q n h i))) at hb
  rw [hb]
  change P _ ((B.ρ (rightCosetSection S r)⁻¹ * B.ρ (rightCosetSection S r)) _) = _
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl


/-- Forgetting to subgroup tuples commutes with the ambient restriction
of the G-equivariant class. -/
theorem nativeRestriction_ambientClass (D : Rep.{u} k G) (n : ℕ)
    (a : tupleCycles D G n) :
    nativeOpenSubgroupRestriction S D n (nativeTupleClass D n a) =
      nativeTupleClass (H := S) (openSubgroupRestricted S D) n
        (tupleCycleMap (openSubgroupTupleRestriction S (openSubgroupRestricted S D)) n
          (tupleCycleMap (ambientTupleRestrict S D) n a)) := by
  have h := nativeTupleClass_map (J := S) (continuousSubgroupInclusion S.toSubgroup)
    (𝟙 (openSubgroupRestricted S D)) n a
  change nativeOpenSubgroupRestriction S D n (nativeTupleClass D n a) = _ at h
  rw [← ambientTupleRestrict_comp] at h
  exact h

/-- Restriction of an extended subgroup cocycle is the original
cocycle, on the nose. -/
theorem tupleCycleMap_extension_restriction (D : Rep.{u} k S) (n : ℕ)
    (a : tupleCycles D S n) :
    tupleCycleMap (openSubgroupTupleRestriction S D) n
      (tupleCycleMap (openSubgroupTupleExtension S D) n a) = a := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change a.val.val (fun i => openSubgroupRetract S ((v i : S) : G)) = a.val.val v
  simp only [openSubgroupRetract_subtype]

/-- Taking the cup and restricting the common ambient tuple commute. -/
theorem ambientTupleCup_restrict (p q n : ℕ) (h : p+q=n)
    (a : tupleCycles AS G p) (b : tupleCycles BS G q) :
    tupleCycleMap (openSubgroupTupleRestriction S CS) n
      (tupleCycleCup (subgroupCupPairing S P) (subgroupCupPairing_equivariant S P hP) p q n h a b) =
      tupleCycleCup (subgroupCupPairing S P) (subgroupCupPairing_equivariant S P hP) p q n h
        (tupleCycleMap (openSubgroupTupleRestriction S AS) p a)
        (tupleCycleMap (openSubgroupTupleRestriction S BS) q b) := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  rfl

/-- The all-degree continuous projection formula (NSW §1.5,
Proposition 1.5.3(iv)) for the genuine native corestriction and the
native continuous cup product. -/
theorem nativeContinuousCupAt_corestriction (p q n : ℕ) (h : p+q=n)
    (a : continuousCohomology p (discreteTopRep AS))
    (b : continuousCohomology q (discreteTopRep B)) :
    continuousCorestriction S C n
      (nativeContinuousCupAt (H := S) (subgroupCupPairing S P)
        (subgroupCupPairing_equivariant S P hP) p q n h
          a (nativeOpenSubgroupRestriction S B q b)) =
      nativeContinuousCupAt P hP p q n h (continuousCorestriction S A p a) b := by
  obtain ⟨a,rfl⟩ := nativeTupleClass_surjective (H := S) AS p a
  obtain ⟨b,rfl⟩ := nativeTupleClass_surjective B q b
  let a' := tupleCycleMap (openSubgroupTupleExtension S AS) p a
  let b' := tupleCycleMap (ambientTupleRestrict S B) q b
  let PS := subgroupCupPairing S P
  let hPS := subgroupCupPairing_equivariant S P hP
  have ha : tupleCycleMap (openSubgroupTupleRestriction S AS) p a' = a :=
    tupleCycleMap_extension_restriction S AS p a
  have hb := nativeRestriction_ambientClass S B q b
  change nativeOpenSubgroupRestriction S B q (nativeTupleClass B q b) =
    nativeTupleClass (H := S) BS q (tupleCycleMap (openSubgroupTupleRestriction S BS) q b') at hb
  rw [hb,nativeContinuousCupAt_class]
  have hcup := ambientTupleCup_restrict S P hP p q n h a' b'
  change tupleCycleMap (openSubgroupTupleRestriction S CS) n (tupleCycleCup PS hPS p q n h a' b') =
    tupleCycleCup PS hPS p q n h (tupleCycleMap (openSubgroupTupleRestriction S AS) p a')
      (tupleCycleMap (openSubgroupTupleRestriction S BS) q b') at hcup
  rw [ha] at hcup
  have htr := nativeCorestriction_ambientClass S C n (tupleCycleCup PS hPS p q n h a' b')
  rw [hcup] at htr
  rw [htr]
  have hproj := ambientTupleCup_trace S P hP p q n h a' b
  change tupleCycleMap (ambientTupleTransfer S C) n (tupleCycleCup PS hPS p q n h a' b') =
    tupleCycleCup P hP p q n h (tupleCycleMap (ambientTupleTransfer S A) p a') b at hproj
  rw [hproj,← nativeContinuousCupAt_class]
  have htrans := nativeCorestriction_ambientClass S A p a'
  rw [ha] at htrans
  rw [← htrans]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
