/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldExtensionComponents
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProductCycleGrading
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullBaseChange

/-! # Geometric components and pure dimension under arbitrary base change -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Algebra
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {k L : Type u} [Field k] [Field L]

set_option backward.isDefEq.respectTransparency false in
private theorem affine_fieldExtension_component (A : CommRingCat.{u})
    (g : Spec A ⟶ Spec (.of k)) [LocallyOfFiniteType g] (φ : CommRingCat.of k ⟶ .of L)
    (z : (pullback (Spec.map φ) g : Scheme.{u}))
    (hz : z ∈ genericPoints (pullback (Spec.map φ) g : Scheme.{u})) :
    pointTranscendenceDegree (pullback.fst (Spec.map φ) g) z =
      pointTranscendenceDegree g (pullback.snd (Spec.map φ) g z) := by
  obtain ⟨ψ,rfl : Spec.map ψ = g⟩ := Spec.homEquiv.symm.surjective g
  have hA : RingHom.FiniteType ψ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom,ψ.hom]
  let e := pullbackSpecIso k L A
  let p : PrimeSpectrum (L ⊗[k] A) := e.hom z
  have hp : p.asIdeal ∈ minimalPrimes (L ⊗[k] A) := by
    rw [← Ideal.height_eq_zero_iff, idealHeight_eq_coheight]
    exact le_antisymm ((image_coheight_le_of_flat e.hom z).trans
      (coheight_eq_zero_of_component_generic hz).le) bot_le
  let i := Algebra.TensorProduct.includeRight (A := L) (R := k) (B := A)
  let q := PrimeSpectrum.comap i.toRingHom p
  have hpt : e.inv (e.hom z) = z :=
    congrArg (fun h : pullback (Spec.map φ) (Spec.map ψ) ⟶ _ ↦ h z) e.hom_inv_id
  have hq : q = pullback.snd (Spec.map φ) (Spec.map ψ) z :=
    congrArg (fun h : pullback (Spec.map φ) (Spec.map ψ) ⟶ _ ↦ h z) (pullbackSpecIso_hom_snd k L A)
  calc
    _ = pointTranscendenceDegree (e.inv ≫ pullback.fst (Spec.map φ) (Spec.map ψ)) (e.hom z) := by
      rw [← pointTranscendenceDegree_open, hpt]
    _ = trdeg L p.asIdeal.ResidueField := by
      rw [show e.inv ≫ pullback.fst (Spec.map φ) (Spec.map ψ) = _ from pullbackSpecIso_inv_fst' k L A,
        pointTranscendenceDegree_affine]; rfl
    _ = trdeg L ((L ⊗[k] A) ⧸ p.asIdeal) := trdeg_primeResidueField L p
    _ = trdeg k (A ⧸ q.asIdeal) := trdeg_component_tensor_any k L A _ hp
    _ = trdeg k q.asIdeal.ResidueField := (trdeg_primeResidueField k q).symm
    _ = _ := by rw [← hq,pointTranscendenceDegree_affine]


set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The relative dimension of a component survives an arbitrary extension
of ground fields, on any locally finite-type scheme over a field. -/
theorem fieldExtension_component {X : Scheme.{u}} (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (φ : CommRingCat.of k ⟶ .of L) (z : (pullback (Spec.map φ) g : Scheme.{u}))
    (hz : z ∈ genericPoints (pullback (Spec.map φ) g : Scheme.{u})) :
    pointTranscendenceDegree (pullback.fst (Spec.map φ) g) z =
      pointTranscendenceDegree g (pullback.snd (Spec.map φ) g z) := by
  let x := pullback.snd (Spec.map φ) g z
  let j := X.affineOpenCover.f (X.affineOpenCover.idx x)
  let m : pullback (Spec.map φ) (j ≫ g) ⟶ pullback (Spec.map φ) g :=
    pullback.map _ _ _ _ (𝟙 (Spec (.of L))) j (𝟙 (Spec (.of k)))
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  have hm : IsOpenImmersion m := MorphismProperty.pullbackMap (P := (@IsOpenImmersion : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsOpenImmersion (𝟙 (Spec (.of L))))) (inferInstanceAs (IsOpenImmersion j)) (Category.id_comp _).symm rfl
  obtain ⟨w,hwz⟩ : z ∈ Set.range m := by
    rw [show Set.range m = _ from Scheme.Pullback.range_map ..]
    exact ⟨⟨_,rfl⟩,X.affineOpenCover.covers x⟩
  have hw : w ∈ genericPoints _ :=
    (mem_genericPoints_iff_coheight_zero _).mpr ((coheight_zero_image_iff m w).mp
      (coheight_eq_zero_of_component_generic (hwz.symm ▸ hz)))
  have cf : m ≫ pullback.fst (Spec.map φ) g = pullback.fst (Spec.map φ) (j ≫ g) := by
    exact (pullback.lift_fst ..).trans (Category.comp_id _)
  have cs : m ≫ pullback.snd (Spec.map φ) g = pullback.snd (Spec.map φ) (j ≫ g) ≫ j := pullback.lift_snd ..
  rw [← hwz,pointTranscendenceDegree_open m,cf,affine_fieldExtension_component _ _ _ w hw,
    ← Scheme.Hom.comp_apply,cs,Scheme.Hom.comp_apply,pointTranscendenceDegree_open j]

set_option backward.isDefEq.respectTransparency.types false in
/-- The same comparison in a specified Cartesian presentation, not only
the chosen fibre product. -/
theorem fieldExtension_component_of_isPullback {X P : Scheme.{u}}
    {t : P ⟶ Spec (.of L)} {b : P ⟶ X} {g : X ⟶ Spec (.of k)}
    {φ : CommRingCat.of k ⟶ .of L} (sq : IsPullback t b (Spec.map φ) g)
    [LocallyOfFiniteType g] (z : P) (hz : z ∈ genericPoints P) :
    pointTranscendenceDegree t z = pointTranscendenceDegree g (b z) := by
  let e := sq.isoPullback.hom
  have hg : e z ∈ genericPoints _ :=
    (mem_genericPoints_iff_coheight_zero _).mpr ((coheight_zero_image_iff e z).mpr
      (coheight_eq_zero_of_component_generic hz))
  have hf : e ≫ pullback.fst (Spec.map φ) g = t := sq.isoPullback_hom_fst
  have hs : e ≫ pullback.snd (Spec.map φ) g = b := sq.isoPullback_hom_snd
  rw [← hf,← pointTranscendenceDegree_open e,fieldExtension_component g φ _ hg,
    ← Scheme.Hom.comp_apply,hs]

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual relative dimension is stable under *arbitrary* base change.
In particular no finite-residue-extension or closed immersion hypothesis
is imposed on the other morphism of this square. -/
theorem pureDimension_of_cartesian {P T X Z : Scheme.{u}}
    {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}
    (sq : IsPullback l s j i) [LocallyOfFiniteType j] [LocallyOfFiniteType s]
    {r : ℕ} (hr : FibersOfPureDimension j r) : FibersOfPureDimension s r := by
  intro z w
  let F := fiberComparison sq z
  let S := isPullback_fiberToSpecResidueField_of_isPullback sq z
  have hφ : _root_.AlgebraicGeometry.Flat (Spec.map (i.residueFieldMap z)) := by
    apply _root_.AlgebraicGeometry.Flat.SpecMap_iff.mpr
    let := (i.residueFieldMap z).hom.toAlgebra
    exact (inferInstance : Module.Flat (X.residueField (i z)) (Z.residueField z))
  have hF : _root_.AlgebraicGeometry.Flat F := MorphismProperty.of_isPullback S.flip hφ
  have hg : F w.val ∈ genericPoints _ :=
    (mem_genericPoints_iff_coheight_zero _).mpr
      (le_antisymm ((image_coheight_le_of_flat F w.val).trans
        (coheight_eq_zero_of_component_generic w.prop).le) bot_le)
  have h := @fieldExtension_component_of_isPullback (X.residueField (i z)) (Z.residueField z) _ _
    (j.fiber (i z)) (s.fiber z) (s.fiberToSpecResidueField z) F (j.fiberToSpecResidueField (i z))
    (i.residueFieldMap z) S.flip (fiber_locallyOfFiniteType j _) w.val w.prop
  exact (congrArg (fun c : Cardinal ↦ (c.toNat : ℤ)) h).trans (hr (i z) ⟨_,hg⟩)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
