/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleCoefficientFunctor

/-!
# Explicit continuous corestriction on homogeneous cochains

The normalized open-subgroup retract followed by actual coinduction
and its finite coefficient trace realizes the classical corestriction
cochain formula (NSW, §1.5, p. 48). The induced cohomology operation
is the native corestriction, not an independently chosen transfer.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [LocallyCompactSpace G]
variable (S : OpenSubgroup G) (A : Rep.{u} k G)


local notation "AS" => openSubgroupRestricted S A
local notation "C" => openCoinduced S AS

/-- The genuine classical transfer chain map on the native homogeneous
tuple complexes, using the already verified chain homotopy inverse in
Shapiro's lemma and the actual coefficient trace. -/
def continuousTransferTupleMap :
    equivariantTupleComplex AS S ⟶ equivariantTupleComplex A G :=
  openSubgroupTupleExtension S AS ≫ (coinducedTupleComplexIso S AS).inv ≫
    tupleCoefficientMap (openCoinducedTrace S A)

set_option backward.isDefEq.respectTransparency false in
/-- The standard finite cochain formula, with the normalized right
coset representatives and the actual equivariant retract. -/
theorem continuousTransferTupleMap_eval (n : ℕ)
    (c : equivariantTupleSubmodule AS S n) (v : Fin (n+1) → G) :
    letI := Fintype.ofFinite (G ⧸ S.toSubgroup)
    (((continuousTransferTupleMap S A).f n c : equivariantTupleSubmodule A G n).val v) =
      ∑ q : G ⧸ S.toSubgroup,
        A.ρ (rightCosetSection S q)⁻¹
          (c.val (fun i => openSubgroupRetract S (rightCosetSection S q * v i))) := by
  let := Fintype.ofFinite (G ⧸ S.toSubgroup)
  change (((tupleCoefficientMap (openCoinducedTrace S A)).f n
    ((coinducedTupleComplexIso S AS).inv.f n ((openSubgroupTupleExtension S AS).f n c)) :
      equivariantTupleSubmodule A G n).val v) = _
  rw [tupleCoefficientMap_eval]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native Shapiro map under the canonical homology comparisons. -/
theorem nativeContinuousTupleCohomologyEquiv_shapiro (n : ℕ)
    (x : continuousCohomology n (discreteTopRep C)) :
    nativeContinuousTupleCohomologyEquiv (G := S) AS n (continuousShapiroMap S AS n x) =
      homologyMap ((coinducedTupleComplexIso S AS).hom ≫ openSubgroupTupleRestriction S AS) n
        (nativeContinuousTupleCohomologyEquiv C n x) := by
  let U := forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)
  let g : homogeneousCochains.{u,u,u} (discreteTopRep C) ⟶
      homogeneousCochains.{u,u,u} (discreteTopRep AS) := continuousShapiroCochainMap S AS
  let h := (U.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  let e0 := (nativeContinuousTupleComplexIso C).hom
  let e1 := (nativeContinuousTupleComplexIso (G := S) AS).hom
  let e := (coinducedTupleComplexIso S AS).hom ≫ openSubgroupTupleRestriction S AS
  let iC := (((homogeneousCochains.{u,u,u} (discreteTopRep C)).sc n).mapHomologyIso U).inv
  let iA := (((homogeneousCochains.{u,u,u} (discreteTopRep AS)).sc n).mapHomologyIso U).inv
  have hn : U.map (homologyMap g n) ≫ iA = iC ≫ homologyMap h n :=
    ShortComplex.mapHomologyIso_inv_naturality (F := U)
      ((shortComplexFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map g)
  have hc : h ≫ e1 = e0 ≫ e := continuousShapiroCochainComparison S AS
  have hh : homologyMap h n ≫ homologyMap e1 n =
      homologyMap e0 n ≫ homologyMap e n := by
    rw [← homologyMap_comp, ← homologyMap_comp, hc]
  have he : U.map (homologyMap g n) ≫ iA ≫ homologyMap e1 n =
      iC ≫ homologyMap e0 n ≫ homologyMap e n := by
    rw [← Category.assoc, hn, Category.assoc, hh]
  exact congrArg (fun f => f x) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit chain transfer realizes the old native corestriction
in every continuous cohomology degree. -/
theorem continuousTransferTupleMap_homology (n : ℕ)
    (x : continuousCohomology n (discreteTopRep AS)) :
    nativeContinuousTupleCohomologyEquiv A n (continuousCorestriction S A n x) =
      homologyMap (continuousTransferTupleMap S A) n
        (nativeContinuousTupleCohomologyEquiv (G := S) AS n x) := by
  let y := (continuousShapiroEquiv S AS n).symm x
  let e := coinducedTupleComplexIso S AS
  let E := openSubgroupTupleHomotopyEquiv S AS
  let z := nativeContinuousTupleCohomologyEquiv C n y
  have hxy : continuousShapiroMap S AS n y = x :=
    (continuousShapiroEquiv S AS n).apply_symm_apply x
  have hsh := nativeContinuousTupleCohomologyEquiv_shapiro S A n y
  rw [hxy] at hsh
  change nativeContinuousTupleCohomologyEquiv (G := S) AS n x = homologyMap (e.hom ≫ E.hom) n z at hsh
  have hh : homologyMap (e.hom ≫ E.hom) n ≫ homologyMap (E.inv ≫ e.inv) n = 𝟙 _ := by
    have hE := E.homotopyHomInvId.homologyMap_eq n
    rw [homologyMap_id] at hE
    have hI : homologyMap e.hom n ≫ homologyMap e.inv n = 𝟙 _ := by
      rw [← homologyMap_comp, e.hom_inv_id, homologyMap_id]
    rw [← homologyMap_comp]
    have heq : (e.hom ≫ E.hom) ≫ (E.inv ≫ e.inv) =
        e.hom ≫ (E.hom ≫ E.inv) ≫ e.inv := by simp only [Category.assoc]
    rw [heq, homologyMap_comp, homologyMap_comp, hE, Category.id_comp]
    exact hI
  have hz : homologyMap (E.inv ≫ e.inv) n
      (nativeContinuousTupleCohomologyEquiv (G := S) AS n x) = z := by
    rw [hsh]
    exact congrArg (fun m => m z) hh
  change nativeContinuousTupleCohomologyEquiv A n (continuousCoinducedTraceMap S A n y) = _
  rw [nativeContinuousTupleCohomologyEquiv_natural]
  change homologyMap (tupleCoefficientMap (openCoinducedTrace S A)) n z =
    homologyMap (E.inv ≫ e.inv ≫ tupleCoefficientMap (openCoinducedTrace S A)) n
      (nativeContinuousTupleCohomologyEquiv (G := S) AS n x)
  rw [← Category.assoc,homologyMap_comp]
  change _ = homologyMap (tupleCoefficientMap (openCoinducedTrace S A)) n
    (homologyMap (E.inv ≫ e.inv) n (nativeContinuousTupleCohomologyEquiv (G := S) AS n x))
  rw [hz]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
