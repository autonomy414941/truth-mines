/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProductComponentDimension
public import TruthMines.Core.Geometry.EtaleMotives.StalkComponents
public import TruthMines.Core.Geometry.EtaleMotives.FieldCycleDimension
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The dimension of every component of a product of integral varieties

The proof is local on both factors, using actual affine charts over the
specified field. The residue transcendence degree at each component generic
point is the sum of the degrees at the two generic points.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Algebra
open scoped TensorProduct
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- On an integral affine scheme the generic point has the transcendence degree
 of the coordinate domain over its ground field. -/
theorem affine_generic_trdeg (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] :
    pointTranscendenceDegree (Spec.map (CommRingCat.ofHom (algebraMap K R))) (genericPoint (Spec (.of R))) =
      trdeg K R := by
  rw [pointTranscendenceDegree_affine, genericPoint_eq_bot_of_affine]
  exact (trdeg_primeResidueField K (⊥ : PrimeSpectrum R)).trans (AlgEquiv.quotientBot K R).trdeg_eq

set_option backward.isDefEq.respectTransparency false in
private theorem affine_component_trdeg (R S : CommRingCat.{u}) [IsDomain R] [IsDomain S]
    (f : Spec R ⟶ Spec (.of K)) (g : Spec S ⟶ Spec (.of K)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (z : (pullback f g : Scheme.{u})) (hz : z ∈ genericPoints (pullback f g : Scheme.{u})) :
    pointTranscendenceDegree (pullback.fst f g ≫ f) z =
      pointTranscendenceDegree f (genericPoint (Spec R)) + pointTranscendenceDegree g (genericPoint (Spec S)) := by
  obtain ⟨φ,rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  obtain ⟨ψ,rfl : Spec.map ψ = g⟩ := Spec.homEquiv.symm.surjective g
  have hf : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  have hg : RingHom.FiniteType ψ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom,ψ.hom]
  let e := pullbackSpecIso K R S
  let p : PrimeSpectrum (R ⊗[K] S) := e.hom z
  have hp : p.asIdeal ∈ minimalPrimes (R ⊗[K] S) := by
    rw [← Ideal.height_eq_zero_iff, idealHeight_eq_coheight]
    exact le_antisymm ((image_coheight_le_of_flat e.hom z).trans (coheight_eq_zero_of_component_generic hz).le) bot_le
  have ee : e.inv ≫ pullback.fst (Spec.map φ) (Spec.map ψ) ≫ Spec.map φ =
      Spec.map (CommRingCat.ofHom (algebraMap K (R ⊗[K] S))) := by
    rw [← Category.assoc,show e.inv ≫ pullback.fst (Spec.map φ) (Spec.map ψ) =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[K] S))) from pullbackSpecIso_inv_fst' K R S,
      ← Spec.map_comp]
    congr 1
  have hpt : e.inv (e.hom z) = z := congrArg (fun h : pullback (Spec.map φ) (Spec.map ψ) ⟶ _ ↦ h z) e.hom_inv_id
  calc _ = pointTranscendenceDegree (e.inv ≫ pullback.fst (Spec.map φ) (Spec.map ψ) ≫ Spec.map φ) (e.hom z) := by
             rw [← pointTranscendenceDegree_open e.inv (pullback.fst (Spec.map φ) (Spec.map ψ) ≫ Spec.map φ), hpt]
       _ = trdeg K p.asIdeal.ResidueField := by rw [ee,pointTranscendenceDegree_affine]; rfl
       _ = trdeg K (R ⊗[K] S ⧸ p.asIdeal) := trdeg_primeResidueField K p
       _ = trdeg K R + trdeg K S := trdeg_minimal_component_tensor K R S p.asIdeal hp
       _ = _ := congrArg₂ (·+·) (affine_generic_trdeg (K := K) R).symm (affine_generic_trdeg (K := K) S).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Every irreducible component of a scheme-theoretic product of integral
locally finite-type schemes over a field has the sum of the dimensions.
Neither product irreducibility nor product reducedness is required. -/
theorem product_component_pointTranscendenceDegree [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (z : (pullback f g : Scheme.{u})) (hz : z ∈ genericPoints (pullback f g : Scheme.{u})) :
    pointTranscendenceDegree (pullback.fst f g ≫ f) z =
      pointTranscendenceDegree f (genericPoint X) + pointTranscendenceDegree g (genericPoint Y) := by
  let x := pullback.fst f g z
  let y := pullback.snd f g z
  let j := X.affineOpenCover.f (X.affineOpenCover.idx x)
  let k := Y.affineOpenCover.f (Y.affineOpenCover.idx y)
  have hx : x ∈ Set.range j := X.affineOpenCover.covers x
  have hy : y ∈ Set.range k := Y.affineOpenCover.covers y
  let m := pullback.map (j ≫ f) (k ≫ g) f g j k (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have hm : IsOpenImmersion m := MorphismProperty.pullbackMap (P := (@IsOpenImmersion : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsOpenImmersion j)) (inferInstanceAs (IsOpenImmersion k)) rfl rfl
  obtain ⟨w,hw⟩ : z ∈ Set.range m := by
    rw [show Set.range m = _ from Scheme.Pullback.range_map ..]
    exact ⟨hx,hy⟩
  have hr : Nonempty (Spec (X.affineOpenCover.X (X.affineOpenCover.idx x))) := ⟨hx.choose⟩
  have hs : Nonempty (Spec (Y.affineOpenCover.X (Y.affineOpenCover.idx y))) := ⟨hy.choose⟩
  have hR := isIntegral_of_isOpenImmersion j
  have hS := isIntegral_of_isOpenImmersion k
  have hR' := (affine_isIntegral_iff _).mp hR
  have hS' := (affine_isIntegral_iff _).mp hS
  have hwg : w ∈ genericPoints _ := by
    rw [mem_genericPoints_iff_coheight_zero]
    have h0 := coheight_eq_zero_of_component_generic hz
    rw [← hw] at h0
    exact (coheight_zero_image_iff m w).mp h0
  have cf : m ≫ pullback.fst f g ≫ f = pullback.fst (j ≫ f) (k ≫ g) ≫ j ≫ f := by
    rw [← Category.assoc,show m ≫ pullback.fst f g = _ from pullback.lift_fst .., Category.assoc]
  rw [← hw,pointTranscendenceDegree_open,cf,affine_component_trdeg _ _ _ _ w hwg,
    ← pointTranscendenceDegree_open, ← pointTranscendenceDegree_open,
    genericPoint_eq_of_isOpenImmersion j, genericPoint_eq_of_isOpenImmersion k]

end TruthMines.Core.Geometry.EtaleMotives
