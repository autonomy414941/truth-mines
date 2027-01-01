/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CyclePushFunctor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowLocalization

/-! # Descent of finite pushforward to native Chow groups
For every integral closed subscheme of the source, its map to its schematic
image is finite dominant and preserves dimension. The proper norm formula
then sends the full principal generator to the full principal generator of
the norm on that integral image. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Algebra

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- Quasifinite morphisms give genuine finite residue extensions at all
points, not only the closed points. -/
theorem finite_residue_of_quasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] (x : X) :
    (f.residueFieldMap x).hom.Finite := by
  let r := f.residueFieldMap x
  have : LocallyQuasiFinite (Spec.map r ≫ Y.fromSpecResidueField (f x)) := by
    rw [f.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  have : LocallyQuasiFinite (Spec.map r) := .of_comp _ (Y.fromSpecResidueField _)
  exact (IsFinite.SpecMap_iff r).mp (.of_locallyQuasiFinite _)

/-- The native field dimension is unchanged at a point of a quasifinite
morphism. Its proof accounts for arbitrary inseparability. -/
theorem fieldDimension_quasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (x : X) :
    (CycleDimensionFunction.ofField (f ≫ s)).dim x = (CycleDimensionFunction.ofField s).dim (f x) := by
  let L := Y.residueField (f x)
  let E := X.residueField x
  let : Algebra K L := (pointScalar s (f x)).hom.toAlgebra
  let : Algebra K E := (pointScalar (f ≫ s) x).hom.toAlgebra
  let : Algebra L E := (f.residueFieldMap x).hom.toAlgebra
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (pointScalar_comp f s x).symm)
  have : Module.Finite L E := finite_residue_of_quasiFinite f x
  have hc : trdeg K E = trdeg K L := by
    rw [← trdeg_add_eq K L (A := E),trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic L E),add_zero]
  exact congrArg (fun d : Cardinal ↦ (d.toNat : ℤ)) hc

/-- The native pushforward on homogeneous cycles. No finite fibre condition
is needed: the dimension filter discards every point where dimension drops. -/
def gradedPush [CompactSpace X] (f : X ⟶ Y) [QuasiCompact f]
    (δ : CycleDimensionFunction X) (ε : CycleDimensionFunction Y) (k : ℤ) :
    degreeCycles δ k →+ degreeCycles ε k where
  toFun v := ⟨nativePushHom f δ.dim ε.dim v.1,by
    intro y hy
    change (∑ᶠ x ∈ f ⁻¹' {y}, v.1 x * (AlgebraicCycle.mapCoeff f δ.dim ε.dim x : ℤ)) ≠ 0 at hy
    obtain ⟨x,hxy,hm⟩ := exists_ne_zero_of_finsum_mem_ne_zero hy
    have hv : v.1 x ≠ 0 := fun h ↦ hm (by rw [h,zero_mul])
    have he : δ.dim x = ε.dim (f x) := by
      by_contra h
      exact hm (by simp [AlgebraicCycle.mapCoeff,h])
    exact (congrArg ε.dim (show f x = y from hxy).symm).trans (he.symm.trans ((mem_degreeCycles _ _ _).mp v.2 x hv))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

/-- The reduced integral schematic image of a proper integral
presentation, used as a genuine target generator. -/
def imageSubscheme {W : Scheme.{u}} [IsIntegral W] (g : W ⟶ Y) [QuasiCompact g] :
    IntegralSubscheme Y where
  carrier := g.image
  inclusion := g.imageι
  integral := integral_scheme_image g

/-- A closed inclusion's native field dimensions are exactly the pullback
of ambient dimensions, so its push on a principal divisor is unchanged. -/
theorem push_closed_principal [_root_.AlgebraicGeometry.IsNoetherian Y]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (W : IntegralSubscheme Y)
    (z : W.carrier.functionField) : nativePushHom W.inclusion
      (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim (CycleDimensionFunction.ofField s).dim
        (principalCycle z) = W.divisor z := by
  rw [← ofField_onClosed W.inclusion s]
  exact (W.divisor_eq_nativeMap (CycleDimensionFunction.ofField s) z).symm

/-- A finite morphism sends every rational equivalence generator to an
actual generator on its integral schematic image. -/
theorem finite_push_generator [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    {c : degreeCycles (.ofField (f ≫ s)) k} (hc : IsRationalGenerator _ k c) :
    IsRationalGenerator (.ofField s) k (gradedPush f _ _ k c) := by
  obtain ⟨W,hw,z,hz,rfl⟩ := hc
  let g := W.inclusion ≫ f
  let I := imageSubscheme g
  let t : W.carrier ⟶ I.carrier := g.toImage
  let j : I.carrier ⟶ Y := I.inclusion
  have he : t ≫ j = g := g.toImage_imageι
  have : IsDominant t := inferInstanceAs (IsDominant g.toImage)
  have : IsFinite (t ≫ j) := he ▸ inferInstanceAs (IsFinite g)
  have : IsFinite t := IsFinite.of_comp t j
  have hη : j (genericPoint I.carrier) = g (genericPoint W.carrier) := by
    rw [← map_generic_of_dominant t]
    exact congrArg (fun h : W.carrier ⟶ Y ↦ h (genericPoint W.carrier)) he
  have hI : (CycleDimensionFunction.ofField s).dim (j (genericPoint I.carrier)) = k + 1 := by
    rw [hη]
    exact (fieldDimension_quasiFinite f s (W.inclusion (genericPoint W.carrier))).symm.trans hw
  have ht : (CycleDimensionFunction.ofField (t ≫ j ≫ s)).dim (genericPoint W.carrier) =
      (CycleDimensionFunction.ofField (j ≫ s)).dim (genericPoint I.carrier) := by
    rw [fieldDimension_quasiFinite,map_generic_of_dominant t]
  let n := schemeFieldNorm t z
  refine ⟨I,hI,n,schemeFieldNorm_ne_zero t hz,Subtype.ext ?_⟩
  change nativePushHom f (CycleDimensionFunction.ofField (f ≫ s)).dim (CycleDimensionFunction.ofField s).dim
    (W.divisor z) = I.divisor n
  rw [← push_closed_principal (f ≫ s) W z,nativePushHom_comp_ofField]
  have hdiv := proper_push_principal_of_equal_dimension t (j ≫ s) ht z hz
  change nativePushHom t _ _ (principalCycle z) = principalCycle n at hdiv
  have hc := nativePushHom_comp_ofField t j s (principalCycle z)
  rw [hdiv] at hc
  have hj := push_closed_principal s I n
  have composed := hc.symm.trans hj
  simpa only [← Category.assoc,he,g] using composed

/-- Finite pushforward on native Chow groups, for arbitrary finite-type
Noetherian schemes over the common field. -/
def finiteChowPush [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ) :
    ChowGroup (.ofField (f ≫ s)) k →+ ChowGroup (.ofField s) k :=
  QuotientAddGroup.map _ _ (gradedPush f _ _ k) ((AddSubgroup.closure_le _).mpr
    fun _ hc ↦ AddSubgroup.subset_closure (finite_push_generator f s k hc))

@[simp] theorem finiteChowPush_mk [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    (c : degreeCycles (.ofField (f ≫ s)) k) :
    finiteChowPush f s k ((QuotientAddGroup.mk' _) c) =
      (QuotientAddGroup.mk' _) (gradedPush f _ _ k c) := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
