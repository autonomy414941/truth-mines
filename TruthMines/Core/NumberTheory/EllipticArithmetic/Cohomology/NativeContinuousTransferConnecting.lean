/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTransferCochain
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCoinducedExact

/-! Naturality of the genuine continuous connecting homomorphism with
respect to the native transfer, using the explicit cochain map. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section Tuple

universe u
variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [LocallyCompactSpace G]
variable (S : OpenSubgroup G) {A B : Rep.{u} k G}

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient functoriality already holds on the genuine transfer
cochain complexes, not just after passage to cohomology. -/
theorem continuousTransferTupleMap_natural (f : A ⟶ B) :
    tupleCoefficientMap (G := S) ((Rep.resFunctor S.toSubgroup.subtype).map f) ≫
      continuousTransferTupleMap S B =
      continuousTransferTupleMap S A ≫ tupleCoefficientMap f := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  funext v
  change (((continuousTransferTupleMap S B).f n
    ((tupleCoefficientMap (G := S) ((Rep.resFunctor S.toSubgroup.subtype).map f)).f n c)) :
      equivariantTupleSubmodule B G n).val v =
    (((tupleCoefficientMap f).f n ((continuousTransferTupleMap S A).f n c)) :
      equivariantTupleSubmodule B G n).val v
  rw [continuousTransferTupleMap_eval,tupleCoefficientMap_eval,continuousTransferTupleMap_eval]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [tupleCoefficientMap_eval]
  exact (Rep.hom_comm_apply f _ _).symm

end Tuple

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [LocallyCompactSpace G]
variable (S : OpenSubgroup G) (A : Rep.{0} k G)

local notation "AS" => openSubgroupRestricted S A

/-- On the existing native algebraic continuous cochain complex the
transport of the explicit tuple transfer is an actual cochain map. -/
def nativeContinuousTransferCochainMap :
    nativeDiscreteCochains (G := S) AS ⟶ nativeDiscreteCochains A :=
  (nativeContinuousTupleComplexIso (G := S) AS).hom ≫
    continuousTransferTupleMap S A ≫ (nativeContinuousTupleComplexIso A).inv

set_option backward.isDefEq.respectTransparency false in
/-- This native chain map induces the actual continuous corestriction. -/
theorem nativeContinuousTransferCochainMap_compare (n : ℕ)
    (x : continuousCohomology n (discreteTopRep AS)) :
    nativeDiscreteHomologyEquiv A n (continuousCorestriction S A n x) =
      homologyMap (nativeContinuousTransferCochainMap S A) n
        (nativeDiscreteHomologyEquiv (G := S) AS n x) := by
  let e := homologyMapIso (nativeContinuousTupleComplexIso A) n
  let eS := homologyMapIso (nativeContinuousTupleComplexIso (G := S) AS) n
  apply e.toLinearEquiv.injective
  have h := continuousTransferTupleMap_homology S A n x
  change e.hom (nativeDiscreteHomologyEquiv A n (continuousCorestriction S A n x)) =
    homologyMap (continuousTransferTupleMap S A) n (eS.hom
      (nativeDiscreteHomologyEquiv (G := S) AS n x)) at h
  change e.hom (nativeDiscreteHomologyEquiv A n (continuousCorestriction S A n x)) =
    e.hom (homologyMap (nativeContinuousTransferCochainMap S A) n
      (nativeDiscreteHomologyEquiv (G := S) AS n x))
  rw [h]
  unfold nativeContinuousTransferCochainMap
  rw [homologyMap_comp,homologyMap_comp]
  change homologyMap (continuousTransferTupleMap S A) n (eS.hom
      (nativeDiscreteHomologyEquiv (G := S) AS n x)) =
    e.hom (e.inv (homologyMap (continuousTransferTupleMap S A) n (eS.hom
      (nativeDiscreteHomologyEquiv (G := S) AS n x))))
  exact (congrArg (fun m => m (homologyMap (continuousTransferTupleMap S A) n
    (eS.hom (nativeDiscreteHomologyEquiv (G := S) AS n x)))) e.inv_hom_id).symm

variable {A} {B : Rep.{0} k G}

set_option backward.isDefEq.respectTransparency false in
private theorem nativeCochainTuple_natural {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] {M N : Rep.{0} k H}
    (f : M ⟶ N) :
    nativeDiscreteCochainMap f ≫ (nativeContinuousTupleComplexIso N).hom =
      (nativeContinuousTupleComplexIso M).hom ≫ tupleCoefficientMap f := by
  simp [tupleCoefficientMap,nativeContinuousTupleMap,nativeDiscreteCochainMap,algebraicNativeCochainMap]

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient naturality on the exact algebraic native cochain map. -/
theorem nativeContinuousTransferCochainMap_natural (f : A ⟶ B) :
    nativeDiscreteCochainMap (G := S) ((Rep.resFunctor S.toSubgroup.subtype).map f) ≫
      nativeContinuousTransferCochainMap S B =
      nativeContinuousTransferCochainMap S A ≫ nativeDiscreteCochainMap f := by
  let eA := nativeContinuousTupleComplexIso A
  let eB := nativeContinuousTupleComplexIso B
  let eAS := nativeContinuousTupleComplexIso (G := S) (openSubgroupRestricted S A)
  let eBS := nativeContinuousTupleComplexIso (G := S) (openSubgroupRestricted S B)
  let fS := (Rep.resFunctor S.toSubgroup.subtype).map f
  have hS := nativeCochainTuple_natural (H := S) fS
  have hG : tupleCoefficientMap f ≫ eB.inv =
      eA.inv ≫ nativeDiscreteCochainMap f := by
    have h := nativeCochainTuple_natural f
    apply (cancel_mono eB.hom).1
    rw [Category.assoc, eB.inv_hom_id, Category.comp_id, Category.assoc, h, ← Category.assoc,
      eA.inv_hom_id, Category.id_comp]
  change nativeDiscreteCochainMap fS ≫ eBS.hom ≫ continuousTransferTupleMap S B ≫ eB.inv =
    (eAS.hom ≫ continuousTransferTupleMap S A ≫ eA.inv) ≫ nativeDiscreteCochainMap f
  calc
    _ = (eAS.hom ≫ tupleCoefficientMap (G := S) fS) ≫
        continuousTransferTupleMap S B ≫ eB.inv := by
      rw [← hS]
      simp only [Category.assoc]
      rfl
    _ = eAS.hom ≫ (tupleCoefficientMap (G := S) fS ≫ continuousTransferTupleMap S B) ≫
        eB.inv := by simp only [Category.assoc]
    _ = eAS.hom ≫ (continuousTransferTupleMap S A ≫ tupleCoefficientMap f) ≫ eB.inv := by
      rw [continuousTransferTupleMap_natural S f]
    _ = eAS.hom ≫ continuousTransferTupleMap S A ≫ (tupleCoefficientMap f ≫ eB.inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [hG]; simp only [Category.assoc]

section Connecting

variable {X : ShortComplex (Rep.{0} k G)}
variable (hX : X.ShortExact)
    (hXB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
local notation "XS" => X.map (Rep.resFunctor S.toSubgroup.subtype)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Native corestriction commutes with the actual continuous connecting
homomorphism. Coinduction is exact, the Shapiro evaluation and trace
are maps of coefficient sequences, and the native connecting map
is natural under both. -/
theorem nativeContinuousConnecting_corestriction
    (hSX : (XS).ShortExact)
    (hSB : ∀ b : (XS).X₂, IsLocallyConstant (fun g : S => (XS).X₂.ρ g b))
    (n : ℕ) (x : continuousCohomology n (discreteTopRep (XS).X₃)) :
    continuousCorestriction S X.X₁ (n+1)
      (nativeContinuousConnecting (G := S) (X := XS) hSX hSB n x) =
      nativeContinuousConnecting hX hXB n (continuousCorestriction S X.X₃ n x) := by
  let XC := openCoinducedSequence S XS
  let hC : XC.ShortExact := openCoinducedSequence_shortExact S hSX
  let hCB : ∀ b : XC.X₂, IsLocallyConstant (fun g : G => XC.X₂.ρ g b) :=
    openCoinduced_orbit_locallyConstant S (XS).X₂ hSB
  let E₁ := continuousShapiroEquiv S (XS).X₁ (n+1)
  let E₃ := continuousShapiroEquiv S (XS).X₃ n
  let y := E₃.symm x
  have hy : continuousShapiroMap S (XS).X₃ n y = x := E₃.apply_symm_apply x
  have hs := nativeContinuousConnecting_group_natural (G := G) (H := S) (X := XC) (Y := XS)
    (openSubgroupInclusion S) hC hSX hCB hSB (openCoinducedSequenceEvaluation S XS) n y
  change E₁ (nativeContinuousConnecting hC hCB n y) =
    nativeContinuousConnecting (G := S) hSX hSB n (continuousShapiroMap S (XS).X₃ n y) at hs
  rw [hy] at hs
  have hinv : E₁.symm (nativeContinuousConnecting (G := S) hSX hSB n x) =
      nativeContinuousConnecting hC hCB n y := E₁.symm_apply_eq.mpr hs.symm
  have ht := nativeContinuousConnecting_natural hC hCB hX hXB
    (openCoinducedSequenceTrace S X) n y
  change nativeDiscreteCohomologyMap (openCoinducedTrace S X.X₁) (n+1)
      (E₁.symm (nativeContinuousConnecting (G := S) hSX hSB n x)) =
    nativeContinuousConnecting hX hXB n
      (nativeDiscreteCohomologyMap (openCoinducedTrace S X.X₃) n y)
  rw [hinv]
  exact ht

end Connecting

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
