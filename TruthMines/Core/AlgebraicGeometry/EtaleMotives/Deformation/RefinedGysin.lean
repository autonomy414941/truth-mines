/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedConeEmbedding
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SubvarietySpecialization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.PureConeFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleHomotopy
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperChowPush

/-! # The refined Gysin homomorphism of a regular closed immersion
Fulton, *Intersection Theory*, second edition, §6.2: specialize to the normal
cone of the actual inverse image; push into the pullback of the parent's
normal bundle; undo the flat pullback along that vector bundle. All Chow
groups have integral coefficients. Only the test scheme carries a field structure;
none is required of the original ambient scheme. Nothing asserts that a nonflat base
change preserves regularity. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  (s : Y ⟶ Spec (.of k))
local notation "sY" => s
local notation "J" => I.comap f
local notation "sZ" => Scheme.IdealSheafData.subschemeι (I.comap f) ≫ (sY)
local notation "ιC" => globalConeInclusion (J)
local notation "sC" => (ιC) ≫ globalToOriginal (J) ≫ (sY)
local notation "E" => pulledConormal f I
local notation "H" => pulledFrames f I c h
local notation "π" => pulledNormalProjection f I c h
local notation "sV" => (π) ≫ (sZ)
local notation "eC" => refinedConeEmbedding f I c h
theorem refinedConeEmbedding_over_field : (eC) ≫ (sV) = (sC) := by
  rw [refinedConeEmbedding_over_assoc,← Category.assoc,normalConeToCenter_ambient,Category.assoc]

variable [_root_.AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local instance centerNoetherian {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T] (K : T.IdealSheafData) :
    _root_.AlgebraicGeometry.IsNoetherian K.subscheme := noetherian_of_immersion K.subschemeι
local instance bundleNoetherian {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
    (F : T.Modules) (r : ℕ) (v : HasLocalFrames F r) : _root_.AlgebraicGeometry.IsNoetherian (VectorTotalSpace.total F r v) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (VectorTotalSpace.projection F r v)
  have : CompactSpace (VectorTotalSpace.total F r v) := (quasiCompact_iff_compactSpace (VectorTotalSpace.projection F r v)).mp inferInstance
  exact {}


/-- The actual closed push of the specialization in the ambient pulled normal bundle. -/
def coneClassInNormalBundle (n : ℤ) :
    ChowGroup (.ofField (sY)) n →+ ChowGroup (.ofField (sV)) n :=
  (ChowPush.properChowPushOver (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s) n).comp
    (specializationToNormalCone (sY) (J) n)

/-- Fulton §6.2. The degree minus c refined Gysin map for any test scheme Y;
the codomain is the Chow group of the actual scheme-theoretic inverse image. -/
def refinedGysin (p : ℤ) :
    ChowGroup (.ofField (sY)) (p+c) →+ ChowGroup (.ofField (sZ)) p :=
  (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).symm.toAddMonoidHom.comp
    (coneClassInNormalBundle f I c h s (p+c))

/-- Pulling the refined intersection back along the geometric normal bundle
recovers exactly the push of the specialization, not just a representative. -/
theorem flatPull_refinedGysin (p : ℤ) (a : ChowGroup (.ofField (sY)) (p+c)) :
    chowFlatPull (π) (sZ) (VectorTotalSpace.pureFibers (E) c (H)) p (refinedGysin f I c h s p a) =
      coneClassInNormalBundle f I c h s (p+c) a := by
  change (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p) ((VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).symm _) = _
  exact AddEquiv.apply_symm_apply ..

/-- Uniqueness on the inverse-image centre, including excess-dimension
and empty-fibre situations. -/
theorem eq_refinedGysin_iff (p : ℤ) (a : ChowGroup (.ofField (sY)) (p+c))
    (b : ChowGroup (.ofField (sZ)) p) :
    b = refinedGysin f I c h s p a ↔
      chowFlatPull (π) (sZ) (VectorTotalSpace.pureFibers (E) c (H)) p b =
        coneClassInNormalBundle f I c h s (p+c) a := by
  rw [←flatPull_refinedGysin f I c h s p a]
  exact (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).injective.eq_iff.symm

/-- A class lifted to the deformation may be used without any transversality
or proper-intersection hypothesis: cut by the true time parameter, push the
result into the pulled normal bundle, and invert vector-bundle homotopy. -/
theorem refinedGysin_of_lift (p : ℤ) (a : ChowGroup (.ofField (sY)) (p+c))
    (b : ChowGroup (.ofField (globalToOriginal (J) ≫ (sY))) ((p+c)+1))
    (lift : openChowRestrict (productInclusion (J) (sY)) (.ofField (globalToOriginal (J) ≫ (sY))) ((p+c)+1) b =
      pullToPunctured (sY) (J) (p+c) a) :
    refinedGysin f I c h s p a = (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).symm
      (ChowPush.properChowPushOver (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s) (p+c)
        (specializeAmbientClass (sY) (J) (p+c) b)) := by
  exact congrArg (fun x ↦ (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).symm
     (ChowPush.properChowPushOver (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s) (p+c) x))
    (specializationToNormalCone_of_lift (sY) (J) (p+c) a b lift)

/-- There is always a deformation lift; the evaluation rule is not conditional
on an extra lifting hypothesis. -/
theorem refinedGysin_exists_lift (p : ℤ) (a : ChowGroup (.ofField (sY)) (p+c)) :
    ∃ b, openChowRestrict (productInclusion (J) (sY)) (.ofField (globalToOriginal (J) ≫ (sY))) ((p+c)+1) b =
      pullToPunctured (sY) (J) (p+c) a ∧
      refinedGysin f I c h s p a = (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).symm
        (ChowPush.properChowPushOver (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s) (p+c)
          (specializeAmbientClass (sY) (J) (p+c) b)) := by
  obtain ⟨b,l,_⟩ := specializationToNormalCone_exists_lift (sY) (J) (p+c) a
  exact ⟨b,l,refinedGysin_of_lift f I c h s p a b l⟩

private theorem pull_after_iso_push {A B : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A]
    [_root_.AlgebraicGeometry.IsNoetherian B] (t : A ⟶ B) [IsIso t] (v : B ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (w : A ⟶ Spec (.of k)) [LocallyOfFiniteType w] (e : t ≫ v = w)
    (p : ℤ) (a : ChowGroup (.ofField w) p) :
    fieldFlatChowPull t v w e (pureDimension_openOverField t v) p p (by simp)
      (ChowPush.properChowPushOver t v w e p a) = a := by
  subst w
  have sur := (fieldFlatChowPull_surjective_iff (j := t) v (t ≫ v) rfl (pureDimension_openOverField t v) p p (by simp)).mpr
    ((chowGenerated_iff_surjective t v _).mp (ChowGenerated.iso (asIso t) v) p)
  obtain ⟨b,rfl⟩ := sur a
  exact congrArg (fieldFlatChowPull t v _ rfl (pureDimension_openOverField t v) p p (by simp))
    (ProjectiveSpace.push_pull_of_iso t v p b)

/-- With a flat test morphism the geometric cone *is* the base-changed
bundle. Pullback of the refined class to this cone is precisely the original
specialization there; no information is lost by the intervening embedding. -/
theorem pull_refinedGysin_to_cone [IsIso (refinedConeEmbedding f I c h)] (p : ℤ) (a : ChowGroup (.ofField (sY)) (p+c)) :
    fieldFlatChowPull (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s)
      (pureDimension_openOverField (eC) (sV)) (p+c) (p+c) (by simp)
      (chowFlatPull (π) (sZ) (VectorTotalSpace.pureFibers (E) c (H)) p (refinedGysin f I c h s p a)) =
      specializationToNormalCone (sY) (J) (p+c) a := by
  rw [flatPull_refinedGysin]
  exact pull_after_iso_push (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s) (p+c)
    (specializationToNormalCone (sY) (J) (p+c) a)

/-- Fulton's prescription on the integral cycle [V]: close the actual V × Gₘ,
cut it at zero with scheme-theoretic multiplicities, push into the pulled
bundle and invert flat pullback. This describes the image of every cycle
generator and does not assume the intersection has the expected dimension. -/
theorem refinedGysin_subvariety (p : ℤ) (V : IntegralSubscheme Y)
    (hv : (CycleDimensionFunction.ofField (sY)).dim (V.inclusion (genericPoint V.carrier)) = p+c) :
    ∃ hc : closureTimeCycle (sY) (J) (puncturedSubvarietyPoint (sY) V) ∈ degreeCycles (.ofField (sC)) (p+c),
      refinedGysin f I c h s p (QuotientAddGroup.mk
        (⟨pointBasisOne Y (V.inclusion (genericPoint V.carrier)),pointBasisOne_mem_degree _ _ _ hv⟩ :
          degreeCycles (.ofField (sY)) (p+c))) =
      (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).symm
        (ChowPush.properChowPushOver (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s) (p+c)
          (QuotientAddGroup.mk (⟨closureTimeCycle (sY) (J) (puncturedSubvarietyPoint (sY) V),hc⟩ :
            degreeCycles (.ofField (sC)) (p+c)))) := by
  obtain ⟨hc,q⟩ := specializationToNormalCone_subvariety (sY) (J) V (p+c) hv
  exact ⟨hc,congrArg (fun z ↦ (VectorTotalSpace.chowHomotopy (E) (sZ) c (H) p).symm
    (ChowPush.properChowPushOver (eC) (sV) (sC) (refinedConeEmbedding_over_field f I c h s) (p+c) z)) q⟩


private theorem iso_push_of_pulled_class {A B : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A]
    [_root_.AlgebraicGeometry.IsNoetherian B] (t : A ⟶ B) [IsIso t] (v : B ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (w : A ⟶ Spec (.of k)) [LocallyOfFiniteType w] (e : t ≫ v = w)
    (p : ℤ) (b : ChowGroup (.ofField v) p) :
    ChowPush.properChowPushOver t v w e p
      (fieldFlatChowPull t v w e (pureDimension_openOverField t v) p p (by simp) b) = b := by
  subst w
  exact ProjectiveSpace.push_pull_of_iso t v p b

/-- Fundamental-cycle normalization when the actual cone fills the pulled
normal bundle (in particular for a flat test). Both sides retain scheme-
theoretic fibre multiplicities. Only purity in the degrees of the two
displayed fundamental classes is required; the centre need not be reduced. -/
theorem refinedGysin_fundamental [IsIso (refinedConeEmbedding f I c h)]
    (p : ℤ) (hy : fundamentalCycle Y ∈ degreeCycles (.ofField (sY)) (p+c))
    (hw : fundamentalCycle (J).subscheme ∈ degreeCycles (.ofField (sZ)) p) :
    refinedGysin f I c h s p (QuotientAddGroup.mk (⟨fundamentalCycle Y,hy⟩ : degreeCycles (.ofField (sY)) (p+c))) =
      QuotientAddGroup.mk (⟨fundamentalCycle (J).subscheme,hw⟩ : degreeCycles (.ofField (sZ)) p) := by
  let w : degreeCycles (.ofField (sZ)) p := ⟨_,hw⟩
  let v := fiberPullGraded (π) (sZ) (VectorTotalSpace.pureFibers (E) c (H)) p w
  have ev : v.val = fundamentalCycle (pulledNormalBundle f I c h) := fiberPullCycle_fundamental (π)
  let e := refinedConeEmbedding_over_field f I c h s
  let hr := pureDimension_openOverField (eC) (sV)
  let b := fiberPullGradedCompatible (eC) (sV) (sC) e hr (p+c) (p+c) (by simp) v
  have eb : b.val = fundamentalCycle (globalNormalCone (J)) := by
    change fiberPullCycle (eC) v.val = _
    rw [ev,fiberPullCycle_fundamental]
  obtain ⟨hc,hs⟩ := specializationToNormalCone_fundamental_pure (sY) (J) (p+c) hy
  have hb : b = ⟨fundamentalCycle (globalNormalCone (J)),hc⟩ := Subtype.ext eb
  symm
  apply (eq_refinedGysin_iff f I c h s p _ _).mpr
  change QuotientAddGroup.mk v = ChowPush.properChowPushOver (eC) (sV) (sC) e (p+c)
    (specializationToNormalCone (sY) (J) (p+c) _)
  rw [hs,←hb]
  exact (iso_push_of_pulled_class (eC) (sV) (sC) e (p+c) (QuotientAddGroup.mk v)).symm


/-- A surjective test with pure r-dimensional fibres detects the degree of a cycle.
For each base point choose a component of the actual nonempty fibre. Its generic
multiplicity is a strictly positive length, so a nonzero coefficient survives. -/
theorem fiberPullCycle_reflects_degree {A B : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A]
    [_root_.AlgebraicGeometry.IsNoetherian B] (q : A ⟶ B) [LocallyOfFiniteType q] [QuasiCompact q]
    (sur : Function.Surjective q) (v : B ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (w : A ⟶ Spec (.of k)) [LocallyOfFiniteType w] (e : q ≫ v = w)
    {r : ℕ} (hr : FibersOfPureDimension q r) (p : ℤ) (a : AlgebraicCycle B ℤ)
    (hd : fiberPullCycle q a ∈ degreeCycles (.ofField w) (p+r)) :
    a ∈ degreeCycles (.ofField v) p := by
  subst w
  apply (mem_degreeCycles _ _ _).mpr
  intro y hy
  obtain ⟨x,hx⟩ := sur y
  let t := (q.fiberHomeo y).symm ⟨x,hx⟩
  let z := genericPoints.ofComponent (α := q.fiber y)
    ⟨irreducibleComponent t,irreducibleComponent_mem_irreducibleComponents t⟩
  let := fiber_noetherian q y
  have ey : q (q.fiberι y z.val) = y := (q.fiberHomeo y z.val).property
  have hm : fiberPointCycle q y (q.fiberι y z.val) ≠ 0 := by
    rw [fiberPointCycle_at]
    exact_mod_cast (genericMultiplicity_pos z.property).ne'
  have hd' := (mem_degreeCycles _ _ _).mp hd (q.fiberι y z.val) (by
    rw [fiberPullCycle_at,ey]; exact mul_ne_zero hy hm)
  have hb := fieldDimension_at_fiber_component q v hr y z
  omega

/-- In the flat (or more generally cone-transverse) integral case the expected
degree on the *entire* centre is a consequence, not an auxiliary purity input. -/
theorem refinedGysin_fundamental_of_integral [IsIntegral Y] [IsIso (refinedConeEmbedding f I c h)]
    (p : ℤ) (hy : fundamentalCycle Y ∈ degreeCycles (.ofField (sY)) (p+c)) :
    ∃ hw : fundamentalCycle (J).subscheme ∈ degreeCycles (.ofField (sZ)) p,
      refinedGysin f I c h s p (QuotientAddGroup.mk (⟨fundamentalCycle Y,hy⟩ : degreeCycles (.ofField (sY)) (p+c))) =
        QuotientAddGroup.mk (⟨fundamentalCycle (J).subscheme,hw⟩ : degreeCycles (.ofField (sZ)) p) := by
  obtain ⟨hc,_⟩ := specializationToNormalCone_fundamental (sY) (J) (p+c) hy
  have hv : fundamentalCycle (pulledNormalBundle f I c h) ∈ degreeCycles (.ofField (sV)) (p+c) := by
    apply fiberPullCycle_reflects_degree (eC) (eC).surjective (sV) (sC) (refinedConeEmbedding_over_field f I c h s)
      (pureDimension_openOverField (eC) (sV))
    simpa only [fiberPullCycle_fundamental,Nat.cast_zero,add_zero] using hc
  have sur : Function.Surjective (π) := by
    let z := (VectorTotalSpace.Universal.homOverEquivPullback (f:=𝟙 (J).subscheme) (H)).symm 0
    intro x
    exact ⟨z.val x,congrArg (fun l : (J).subscheme ⟶ (J).subscheme ↦ l x) z.property⟩
  have hw : fundamentalCycle (J).subscheme ∈ degreeCycles (.ofField (sZ)) p := by
    apply fiberPullCycle_reflects_degree (π) sur (sZ) (sV) rfl (VectorTotalSpace.pureFibers (E) c (H))
    simpa only [fiberPullCycle_fundamental] using hv
  exact ⟨hw,refinedGysin_fundamental f I c h s p hy hw⟩

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
