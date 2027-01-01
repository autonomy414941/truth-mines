/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedConeChange
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.GeometricSegreClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedProjectiveSquares

/-! # Flat pullback of the Segre class of any closed subscheme

Fulton, *Intersection Theory*, 2nd edition, Proposition 4.2(b).
The proof compares the actual projective cones, not their reduced supports. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X)
variable {K : Type u} [Field K]

private theorem pullFundamentalOver {A B : Scheme.{u}} (q : A ⟶ B)
    [LocallyOfFiniteType q] [QuasiCompact q] [Flat q]
    (s : B ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
    (t : A ⟶ Spec (.of K)) [LocallyOfFiniteType t] [QuasiCompact t] (e : q ≫ s = t)
    {r : ℕ} (h : FibersOfPureDimension q r) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.pull q s t e h (fieldFundamentalFamily s) = fieldFundamentalFamily t := by
  subst t
  exact flatPull_fundamentalFamily q s h

private theorem pullMomentOver {A B : Scheme.{u}} (q : A ⟶ B)
    [LocallyOfFiniteType q] [QuasiCompact q] [Flat q]
    (s : B ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (t : A ⟶ Spec (.of K)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] (e : q ≫ s = t)
    {r : ℕ} (h : FibersOfPureDimension q r) {L : B.Modules} {M : A.Modules}
    (hL : IsRankOneSchemeModule L) (hM : IsRankOneSchemeModule M)
    (eM : (Scheme.Modules.pullback q).obj L ≅ M) (i : ℕ) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.pull q s t e h ((Graded.cap s hL)^[i] (fieldFundamentalFamily s)) =
      (Graded.cap t hM)^[i] (fieldFundamentalFamily t) := by
  let := noetherianOverField s
  let := noetherianOverField t
  induction i with
  | zero => exact pullFundamentalOver q s t e h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← Graded.pull_cap,
      Graded.cap_iso t eM _ hM, ih]

variable [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  [IsSeparated f]
set_option quotPrecheck false
local notation "sZ" => I.subschemeι ≫ s
local notation "sT" => (I.comap f).subschemeι ≫ f ≫ s
local notation "πX" => exceptionalToOldCenter I
local notation "πY" => exceptionalToOldCenter (I.comap f)
local notation "j" => ChangeAmbient.centerMap f I
local notation "q" => segreCompletionMap I f

theorem geometricSegreMoment_flat {r : ℕ} (hr : FibersOfPureDimension f r) (i : ℕ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : LocallyOfFiniteType j := MorphismProperty.of_isPullback sq inferInstance
    letI : QuasiCompact j := MorphismProperty.of_isPullback sq inferInstance
    letI : Flat j := MorphismProperty.of_isPullback sq inferInstance
    Graded.pull j sZ sT (sq.w_assoc s).symm (ChowPush.pureDimension_of_cartesian sq hr)
      (geometricSegreMoment I s i) = geometricSegreMoment (I.comap f) (f ≫ s) i := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField sZ
  let := noetherianOverField sT
  let sq := ChangeAmbient.centerCartesian f I
  let : LocallyOfFiniteType j := MorphismProperty.of_isPullback sq inferInstance
  let : QuasiCompact j := MorphismProperty.of_isPullback sq inferInstance
  let : Flat j := MorphismProperty.of_isPullback sq inferInstance
  have hj := ChowPush.pureDimension_of_cartesian sq hr
  let S := (segreCompletionMap_cartesian I f).flip
  let := completionProper I
  let := completionProper (I.comap f)
  let : LocallyOfFiniteType q := MorphismProperty.of_isPullback S inferInstance
  let : QuasiCompact q := MorphismProperty.of_isPullback S inferInstance
  let : Flat q := MorphismProperty.of_isPullback S inferInstance
  let := noetherianOverField (πX ≫ sZ)
  let := noetherianOverField (πY ≫ sT)
  have hq := ChowPush.pureDimension_of_cartesian S hj
  have eq : q ≫ πX ≫ sZ = πY ≫ sT := by
    rw [← Category.assoc,segreCompletionMap_over,Category.assoc,(sq.w_assoc s).symm]
  let a := (Graded.cap (πX ≫ sZ) (completionHyperplane_isLine I))^[i] (fieldFundamentalFamily (πX ≫ sZ))
  exact (Graded.proper_flat_square S sZ sT (sq.w_assoc s).symm (πX ≫ sZ) rfl
    (πY ≫ sT) rfl eq hj hq a).symm.trans (congrArg (Graded.push πY sT (πY ≫ sT) rfl)
      (pullMomentOver q (πX ≫ sZ) (πY ≫ sT) eq hq (completionHyperplane_isLine I)
        (completionHyperplane_isLine (I.comap f)) (segreCompletionMap_line I f) i))

/-- Flat pullback carries every component of the genuine integral Segre class
to the component shifted by the relative dimension. Neither center has to be
reduced, equidimensional or regularly embedded. -/
theorem segreClass_flat {r : ℕ} (hr : FibersOfPureDimension f r) (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : LocallyOfFiniteType j := MorphismProperty.of_isPullback sq inferInstance
    letI : QuasiCompact j := MorphismProperty.of_isPullback sq inferInstance
    letI : Flat j := MorphismProperty.of_isPullback sq inferInstance
    fieldFlatChowPull j sZ sT (sq.w_assoc s).symm (ChowPush.pureDimension_of_cartesian sq hr)
      p (p+r) rfl (segreClass I s p) = segreClass (I.comap f) (f ≫ s) (p+r) := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField sZ
  let := noetherianOverField sT
  let := completionProper I
  let := completionProper (I.comap f)
  let sq := ChangeAmbient.centerCartesian f I
  let : LocallyOfFiniteType j := MorphismProperty.of_isPullback sq inferInstance
  let : QuasiCompact j := MorphismProperty.of_isPullback sq inferInstance
  let : Flat j := MorphismProperty.of_isPullback sq inferInstance
  let hj := ChowPush.pureDimension_of_cartesian sq hr
  let pull := fieldFlatChowPull j sZ sT (sq.w_assoc s).symm hj p (p+r) rfl
  let F := ConeSegre.relevantPowers (πX ≫ sZ) p ∪ ConeSegre.relevantPowers (πY ≫ sT) (p+r)
  change pull _ = _
  rw [segreClass_component, segreClass_component,
    geometricSegreClass_eq_sum I s p F Finset.subset_union_left,
    geometricSegreClass_eq_sum (I.comap f) (f ≫ s) (p+r) F Finset.subset_union_right,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (geometricSegreMoment_flat I f s hr i) (p+r)
  exact (Graded.pull_apply j sZ sT (sq.w_assoc s).symm hj (p+r) p rfl _).symm.trans h

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
