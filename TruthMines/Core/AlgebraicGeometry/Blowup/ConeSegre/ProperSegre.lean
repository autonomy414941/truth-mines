/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.FlatSegre
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.PureExceptionalTransfer
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveGradedConjugacy
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalChowCap

/-! # Proper transfer of the polarized cone moments -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X)
variable {K : Type u} [Field K]
set_option quotPrecheck false
local notation "j" => ChangeAmbient.centerMap f I
local notation "πX" => exceptionalToOldCenter I
local notation "πY" => exceptionalToOldCenter (I.comap f)
local notation "q" => segreCompletionMap I f

theorem segreCompletionMap_proper [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f] :
    IsProper (q) := by
  let : IsProper j := MorphismProperty.of_isPullback (ChangeAmbient.centerCartesian f I) inferInstance
  let := completionProper I
  let := completionProper (I.comap f)
  have H : IsProper (q ≫ πX) := by rw [segreCompletionMap_over]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) q πX inferInstance H

theorem pushCapIterate {A B : Scheme.{u}} [AlgebraicGeometry.IsNoetherian A]
    [AlgebraicGeometry.IsNoetherian B] (v : A ⟶ B) [IsProper v]
    (s : B ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
    (t : A ⟶ Spec (.of K)) [LocallyOfFiniteType t] [IsSeparated t] (e : v ≫ s = t)
    {L : B.Modules} {M : A.Modules} (hL : IsRankOneSchemeModule L) (hM : IsRankOneSchemeModule M)
    (eM : (Scheme.Modules.pullback v).obj L ≅ M) (a : Graded.Family t) (i : ℕ) :
    Graded.push v s t e ((Graded.cap t hM)^[i] a) = (Graded.cap s hL)^[i] (Graded.push v s t e a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let z := (Graded.cap t hM)^[i] a
    calc
      _ = Graded.push v s t e (Graded.cap t (isRankOneSchemeModule_pullback v hL) z) :=
        congrArg (Graded.push v s t e) (DFunLike.congr_fun (Graded.cap_iso t eM _ hM).symm z)
      _ = Graded.cap s hL (Graded.push v s t e z) := Graded.push_cap v s t e hL z
      _ = _ := congrArg (Graded.cap s hL) ih

private theorem pushCompSquare {A B C D : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]
    [AlgebraicGeometry.IsNoetherian C] [AlgebraicGeometry.IsNoetherian D]
    (u : A ⟶ B) (v : A ⟶ C) (i : B ⟶ D) (jj : C ⟶ D) [IsProper u] [IsProper v]
    [IsProper i] [IsProper jj] (sq : u ≫ i = v ≫ jj) (s : D ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (b : B ⟶ Spec (.of K)) [LocallyOfFiniteType b] (eb : i ≫ s = b)
    (c : C ⟶ Spec (.of K)) [LocallyOfFiniteType c] (ec : jj ≫ s = c)
    (t : A ⟶ Spec (.of K)) [LocallyOfFiniteType t] (eu : u ≫ b = t) (ev : v ≫ c = t)
    (a : Graded.Family t) :
    Graded.push i s b eb (Graded.push u b t eu a) = Graded.push jj s c ec (Graded.push v c t ev a) := by
  rw [Graded.push_comp,Graded.push_comp]
  congr 2

variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "sZ" => I.subschemeι ≫ s
local notation "sT" => (I.comap f).subschemeι ≫ f ≫ s

private theorem finiteTraceOver {A B : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]
    (v : A ⟶ B) [IsFinite v] [Flat v]
    (s : B ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (t : A ⟶ Spec (.of K)) [LocallyOfFiniteType t] (e : v ≫ s = t)
    (d : ℕ) (hd : ∀ y, v.finrank y = d) (p : ℤ) (a : ChowGroup (.ofField s) p) :
    ChowPush.properChowPushOver v s t e p
      (fieldFlatChowPull v s t e (ChowPush.quasiFinite_pureDimension_zero v) p p (by simp) a) = d • a := by
  subst t
  exact DFunLike.congr_fun (ChowPush.finiteFlat_chow_trace v s d hd p) a

/-- A finite locally free change of constant degree multiplies the genuine
Segre class of an arbitrary, possibly nonreduced or mixed-dimensional center
by that degree when it is pushed back to the original center. -/
theorem segreClass_finiteFlat [IsFinite f] [Flat f]
    (d : ℕ) (hd : ∀ x, f.finrank x = d) (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : IsFinite j := MorphismProperty.of_isPullback sq inferInstance
    ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
      (segreClass (I.comap f) (f ≫ s) p) = d • segreClass I s p := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField sZ
  let := noetherianOverField sT
  let sq := ChangeAmbient.centerCartesian f I
  let : IsFinite j := MorphismProperty.of_isPullback sq inferInstance
  let : Flat j := MorphismProperty.of_isPullback sq inferInstance
  have hr : ∀ z, (j).finrank z = d := fun z ↦
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq z).trans (hd _)
  have ef (v : ℤ) (ev : v = p + ((0 : ℕ) : ℤ)) :
      fieldFlatChowPull j sZ sT (sq.w_assoc s).symm (ChowPush.quasiFinite_pureDimension_zero j)
        p v ev (segreClass I s p) = segreClass (I.comap f) (f ≫ s) v := by
    subst v
    exact segreClass_flat I f s (ChowPush.quasiFinite_pureDimension_zero f) p
  exact (congrArg (ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p) (ef p (by simp)).symm).trans
    (finiteTraceOver j sZ sT (sq.w_assoc s).symm d hr p _)

/-- It suffices to compare the actual fundamental cycles *on* the two completed
cones. This reduction does not replace the proper transformation theorem with
an equality after mapping to the ambient scheme. -/
private theorem descent_of_cone_push [IsProper f] (c d : ℕ)
    (hc : letI := noetherianOverField s
          letI := noetherianOverField (f ≫ s)
          letI := completionProper I
          letI := completionProper (I.comap f)
          letI := segreCompletionMap_proper I f
          letI := noetherianOverField (πX ≫ sZ)
          letI := noetherianOverField (πY ≫ sT)
          ∀ e : q ≫ πX ≫ sZ = πY ≫ sT, c • Graded.push q (πX ≫ sZ) (πY ≫ sT) e
            (fieldFundamentalFamily (πY ≫ sT)) = d • fieldFundamentalFamily (πX ≫ sZ)) (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    c • ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
      (segreClass (I.comap f) (f ≫ s) p) = d • segreClass I s p := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField sZ
  let := noetherianOverField sT
  let sq := ChangeAmbient.centerCartesian f I
  let : IsProper j := MorphismProperty.of_isPullback sq inferInstance
  let := completionProper I
  let := completionProper (I.comap f)
  let := segreCompletionMap_proper I f
  let := noetherianOverField (πX ≫ sZ)
  let := noetherianOverField (πY ≫ sT)
  have eq : q ≫ πX ≫ sZ = πY ≫ sT := by
    rw [← Category.assoc,segreCompletionMap_over,Category.assoc,(sq.w_assoc s).symm]
  let hX := completionHyperplane_isLine I
  let hY := completionHyperplane_isLine (I.comap f)
  let P := Graded.push j sZ sT (sq.w_assoc s).symm
  have moment (i : ℕ) : c • P (geometricSegreMoment (I.comap f) (f ≫ s) i) = d • geometricSegreMoment I s i := by
    let a := (Graded.cap (πY ≫ sT) hY)^[i] (fieldFundamentalFamily (πY ≫ sT))
    change c • P (Graded.push πY sT (πY ≫ sT) rfl a) = _
    rw [show P (Graded.push πY sT (πY ≫ sT) rfl a) = _ from
      pushCompSquare πY q j πX (segreCompletionMap_over I f).symm sZ sT (sq.w_assoc s).symm
        (πX ≫ sZ) rfl (πY ≫ sT) rfl eq a]
    dsimp only [a]
    have mm (v : ℕ) (z : Graded.Family (πX ≫ sZ)) :
        (Graded.cap (πX ≫ sZ) hX)^[i] (v • z) = v • (Graded.cap (πX ≫ sZ) hX)^[i] z := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_nsmul]
    rw [pushCapIterate q _ _ eq hX hY (segreCompletionMap_line I f),←map_nsmul,←mm,hc eq,mm,map_nsmul]
    rfl
  let F := ConeSegre.relevantPowers (πX ≫ sZ) p ∪ ConeSegre.relevantPowers (πY ≫ sT) p
  let Q := ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
  change c • Q _ = d • _
  rw [segreClass_component,segreClass_component,
    geometricSegreClass_eq_sum I s p F Finset.subset_union_left,
    geometricSegreClass_eq_sum (I.comap f) (f ≫ s) p F Finset.subset_union_right,
    map_sum,Finset.smul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (moment i) p
local notation "L" => I.map (axisZero X)
local notation "T" => (I.comap f).map (axisZero Y)
omit [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] in
theorem affineExceptional_overField :
    (affineExceptionalIso I).hom ≫ πX ≫ sZ =
      divisorInBlowup L ≫ projection L ≫ affineTimeBase X ≫ s := by
  have HH := congrArg (fun m ↦ m ≫ affineTimeBase X ≫ s) (affineSegreProjection_over I)
  change affineExceptionalChange I ≫ πX ≫ sZ = _
  rw [←Category.assoc,affineExceptional_overCenter]
  simpa only [affineTimeBase,Category.assoc,axisZero_over_assoc] using HH.symm

/-- Proper transformation of every integral Chow component of the Segre class.
The ambient schemes may be reducible or nonreduced, and their pure dimensions
may differ. The integer degree is the degree on actual fundamental cycles. -/
theorem segreClass_proper_scaled [IsProper f] {m n : ℕ} (hp : PureFieldDimension s m)
    (hq : PureFieldDimension (f ≫ s) n) (c d : ℕ)
    (hd : letI := noetherianOverField s
          letI := noetherianOverField (f ≫ s)
          c • ChowPush.overPush f s (fundamentalCycle Y) = d • fundamentalCycle X) (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    c • ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
      (segreClass (I.comap f) (f ≫ s) p) =
        d • segreClass I s p := by
  apply descent_of_cone_push I f s c d _ p
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField (affineTimeBase X ≫ s)
  let := noetherianOverField (affineTimeBase Y ≫ f ≫ s)
  let := noetherianProjectionProper L
  let := noetherianProjectionProper T
  let := noetherianOverField (projection L ≫ affineTimeBase X ≫ s)
  let := noetherianOverField (projection T ≫ affineTimeBase Y ≫ f ≫ s)
  let := affineTimeBlowupMap_proper I f
  let sq := affineSegreMap_cartesianInBlowup I f
  let : IsProper (affineSegreMap I f) := MorphismProperty.of_isPullback sq inferInstance
  let := completionProper I
  let := completionProper (I.comap f)
  let := segreCompletionMap_proper I f
  intro e
  have sf : (affineExceptionalIso (I.comap f)).hom ≫ q = affineSegreMap I f ≫ (affineExceptionalIso I).hom := by
    simp [segreCompletionMap]
  exact Graded.pushFundamental_conjugate (affineExceptionalIso (I.comap f)) (affineExceptionalIso I)
    (affineSegreMap I f) q sf (πX ≫ sZ) (πY ≫ sT) e _ (affineExceptional_overField I s)
    c d (affine_exceptional_push_pure I f s hp hq c d hd)
/-- Integral-degree form without multiplying the source class. -/
theorem segreClass_proper [IsProper f] {m n : ℕ} (hp : PureFieldDimension s m)
    (hq : PureFieldDimension (f ≫ s) n) (d : ℕ)
    (hd : letI := noetherianOverField s
          letI := noetherianOverField (f ≫ s)
          ChowPush.overPush f s (fundamentalCycle Y) = d • fundamentalCycle X) (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
      (segreClass (I.comap f) (f ≫ s) p) =
        d • segreClass I s p := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  simpa only [one_smul] using segreClass_proper_scaled I f s hp hq 1 d (by simpa only [one_smul] using hd) p

open TopologicalSpace ChowPush
open scoped Classical
local instance {S₁ : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S₁] : Fintype (genericPoints S₁) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype

/-- Generic length times the actual residue field degree, summed over
the irreducible components (inseparability is not discarded). -/
def componentPushDegree (f : Y ⟶ X) [AlgebraicGeometry.IsNoetherian Y] : ℕ :=
  ∑ η : genericPoints Y, genericMultiplicity Y η.val * f.residueDegree η.val

private theorem pure_irreducible (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IrreducibleSpace X] :
    PureFieldDimension s ((CycleDimensionFunction.ofField s).dim (genericPoint X)).toNat := by
  intro η
  let x : X := η.val
  have hm : x ∈ genericPoints X := η.prop
  rw [genericPoints_eq_singleton] at hm
  have he : x = genericPoint X := hm
  change (CycleDimensionFunction.ofField s).dim x = _
  rw [he]
  exact (Int.toNat_of_nonneg (show 0 ≤ (CycleDimensionFunction.ofField s).dim (genericPoint X) from Int.natCast_nonneg _)).symm

theorem overPush_dominating_components (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [IrreducibleSpace X] (h : ∀ η : genericPoints Y, f η.val = genericPoint X) :
    ChowPush.overPush f s (fundamentalCycle Y) = componentPushDegree f • pointBasisOne X (genericPoint X) := by
  rw [fundamentalCycle_eq_sum_pointBasisOne (X:=Y),map_sum,componentPushDegree,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro η _
  rw [map_zsmul]
  change (_ : ℤ) • (nativePushHom f _ _ (pointBasisOne Y η.val)) = _
  rw [ChowPush.push_pointBasisOne f (.ofField (f ≫ s)) (.ofField s),ChowPush.field_mapCoeff_eq_residueDegree f s,h η]
  simp [mul_smul]


/-- The fundamental cycle of an irreducible scheme is weighted by its
actual generic length, which need not be one. -/
private theorem fundamental_irreducible [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] :
    fundamentalCycle X = genericMultiplicity X (genericPoint X) • pointBasisOne X (genericPoint X) := by
  classical
  ext x
  change fundamentalCycle X x = genericMultiplicity X (genericPoint X) • pointBasisOne X (genericPoint X) x
  by_cases h : x = genericPoint X
  · subst x
    simp [fundamentalCycle_apply,genericPoints_eq_singleton,pointBasisOne_apply]
  · simp [fundamentalCycle_apply,genericPoints_eq_singleton,pointBasisOne_apply,h,Ne.symm h]

/-- Denominator-free proper formula on every irreducible target. The generic
length on the left is essential on an everywhere thickened scheme: one must
not divide by it in an integral Chow group, which can have torsion. -/
theorem segreClass_proper_irreducible [IrreducibleSpace X] [IsProper f] {n : ℕ}
    (hq : PureFieldDimension (f ≫ s) n)
    (h : ∀ η : genericPoints Y, f η.val = genericPoint X) (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    genericMultiplicity X (genericPoint X) • ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
      (segreClass (I.comap f) (f ≫ s) p) =
        componentPushDegree f • segreClass I s p := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  apply segreClass_proper_scaled I f s (pure_irreducible s) hq
  rw [overPush_dominating_components f s h,fundamental_irreducible]
  exact smul_comm _ _ _

/-- Fulton's proper formula with the degree computed from the generic
points of a possibly reducible, nonreduced pure source. Each component
dominates the integral target. Positive-dimensional generic fibers contribute zero. -/
theorem segreClass_proper_components [IsIntegral X] [IsProper f] {n : ℕ}
    (hq : PureFieldDimension (f ≫ s) n)
    (h : ∀ η : genericPoints Y, f η.val = genericPoint X) (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
      (segreClass (I.comap f) (f ≫ s) p) =
        componentPushDegree f • segreClass I s p := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  apply segreClass_proper I f s (pure_irreducible s) hq
  rw [fundamentalCycle_eq_pointBasisOne X]
  exact overPush_dominating_components f s h

/-- For a proper dominant morphism of integral ambient schemes, the Segre
class of the inverse-image center pushes to the generic residue-field degree
times the original class, in the Chow group of the center itself.
The center is arbitrary; the map can be nonflat or inseparable. -/
theorem segreClass_proper_integral [IsIntegral X] [IsIntegral Y] [IsProper f] [IsDominant f] (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField sZ
    letI := noetherianOverField sT
    let sq := ChangeAmbient.centerCartesian f I
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    ChowPush.properChowPushOver j sZ sT (sq.w_assoc s).symm p
      (segreClass (I.comap f) (f ≫ s) p) =
        f.residueDegree (genericPoint Y) • segreClass I s p := by
  apply segreClass_proper I f s (pure_irreducible s) (pure_irreducible (f ≫ s))
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  rw [fundamentalCycle_eq_pointBasisOne,fundamentalCycle_eq_pointBasisOne]
  change nativePushHom _ _ _ _ = _
  rw [push_pointBasisOne,field_mapCoeff_eq_residueDegree,map_generic_of_dominant f]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
