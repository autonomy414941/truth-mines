/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceCoordinates

/-! # The functor of points of a vector bundle
In the convention of the relative spectrum of the symmetric algebra, the
linear function on a test scheme is obtained by pulling back the degree-one
coordinates. Conversely, these linear functions uniquely determine the
morphism. The two maps are inverse on actual scheme morphisms over the base,
with no flatness, affineness or separation condition on the test scheme. -/

open CategoryTheory Opposite _root_.AlgebraicGeometry SymmetricAlgebra TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
open Projectivization Projectivization.ChangeBase
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} {E : X.Modules} {d : ℕ} (he : HasLocalFrames E d)
variable {f : Y ⟶ X} (g : Y ⟶ total E d he) (hg : g ≫ projection E d he = f)

def restrictForm : E ⟶ directStructure f :=
  hg ▸ (universalForm E d he ≫ (Scheme.Modules.pushforward (projection E d he)).map
    (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
  (Scheme.Modules.pushforwardComp g (projection E d he)).hom.app _)

/-- Compute the universal form pulled to any open of a test scheme. -/
theorem restrictForm_on {g : Y ⟶ total E d he} (hg : g ≫ projection E d he = f) (U : FramedAffine E d) (v : sectionModule E d U) (W : Y.Opens) (hW : W ≤ f ⁻¹ᵁ U.val.val) :
    Y.presheaf.map (homOfLE hW).op ((restrictForm he g hg).app U.val.val v) =
    g.appLE (chartDomain E d he U) W
      (show W ≤ g ⁻¹ᵁ chartDomain E d he U from by change W ≤ (g ≫ projection E d he) ⁻¹ᵁ U.val.val; rwa [hg])
      (generatorOn E d he U v) := by
  subst f
  change Y.presheaf.map (homOfLE hW).op (g.app _ ((universalForm E d he).app _ v)) = _
  rw [universalForm_app]
  rfl

theorem restrictForm_appLE (A : Pair f E d) (v : sectionModule E d A.target) :
    localRes A ((restrictForm he g hg).app A.target.val.val v) =
    g.appLE (chartDomain E d he A.target) A.source.val
      (show A.source.val ≤ g ⁻¹ᵁ chartDomain E d he A.target from hg ▸ A.property)
      (generatorOn E d he A.target v) := by
  exact restrictForm_on he hg A.target v A.source.val A.property

theorem pair_ring_detect {A : Pair f E d} (φ : CommRingCat.of
    (SymmetricAlgebra (sectionRing E d A.target) (sectionModule E d A.target)) ⟶ Γ(Y,A.source.val))
    (eq : A.source.property.fromSpec ≫ g = Spec.map φ ≫ chartIn E d he A.target) :
    pairLiftRing (restrictForm he g hg) A = φ.hom := by
  subst f
  let U := A.target
  let a := A.source
  have read := affineChartRead_overLE g a.property.fromSpec (chartIn E d he U)
    (chartDomain E d he U) a.val A.property a.property.opensRange_fromSpec (chartRange E d he U) φ eq
  rw [affineChartRead_fromSpec, Category.comp_id] at read
  apply RingHom.ext
  intro z
  induction z using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [pairLift_scalar]
    have eqb : a.property.fromSpec ≫ (g ≫ projection E d he) =
        Spec.map (CommRingCat.ofHom (algebraMap (sectionRing E d U) (SymmetricAlgebra _ (sectionModule E d U))) ≫ φ) ≫ U.val.property.fromSpec := by
      rw [←Category.assoc,eq,Category.assoc,Spec.map_comp,Category.assoc]
      exact congrArg (Spec.map φ ≫ ·) ((affineChart_isPullback E d he U).w.symm.trans (Category.assoc _ _ _))
    have sc := affineChartRead_overLE (g ≫ projection E d he) a.property.fromSpec U.val.property.fromSpec
      U.val.val a.val A.property a.property.opensRange_fromSpec U.val.property.opensRange_fromSpec _ eqb
    rw [affineChartRead_fromSpec,affineChartRead_fromSpec,Category.comp_id,Category.id_comp] at sc
    exact congrArg (fun (ψ : _ ⟶ Γ(Y,a.val)) ↦ ψ r) sc
  | ι v =>
    rw [pairLift_ι,restrictForm_appLE]
    exact (congrArg (fun (ψ : _ ⟶ Γ(Y,a.val)) ↦ ψ (generatorOn E d he U v)) read).trans
      (congrArg (fun z ↦ φ z) (chartRead_generator E d he U v))
  | mul _ _ ha hb => simp [map_mul,ha,hb]
  | add _ _ ha hb => simp [map_add,ha,hb]

theorem lift_restrictForm : lift (restrictForm he g hg) he = g := by
  apply (pairCover f E d he).hom_ext
  intro A
  let U := A.target
  let a := A.source
  let j := chartIn E d he U
  have incl : Set.range (a.property.fromSpec ≫ g) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    change g (a.property.fromSpec z) ∈ j.opensRange
    rw [show j.opensRange = chartDomain E d he U from chartRange E d he U]
    have hz : a.property.fromSpec z ∈ a.val := by
      exact a.property.opensRange_fromSpec.le ⟨z,rfl⟩
    have hz' := A.property hz
    change (g ≫ projection E d he) (a.property.fromSpec z) ∈ U.val.val
    rw [hg]
    exact hz'
  let k := IsOpenImmersion.lift j (a.property.fromSpec ≫ g) incl
  let φ := (Scheme.Spec.preimage k).unop
  have eφ : Spec.map φ = k := Scheme.Spec.map_preimage _
  have eq : a.property.fromSpec ≫ g = Spec.map φ ≫ j := by rw [eφ]; exact (IsOpenImmersion.lift_fac _ _ _).symm
  have det := pair_ring_detect he g hg φ eq
  change a.val.ι ≫ lift (restrictForm he g hg) he = a.val.ι ≫ g
  rw [lift_on_pair]
  change (a.property.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (pairLiftRing _ A))) ≫ j = _
  rw [det,Category.assoc]
  change a.property.isoSpec.hom ≫ Spec.map φ ≫ j = _
  rw [←eq,←Category.assoc]
  rw [show a.property.isoSpec.hom ≫ a.property.fromSpec = a.val.ι from
    (Iso.hom_inv_id_assoc _ _)]


theorem pairLiftRing_injective_on_equal_maps {α β : E ⟶ directStructure f}
    (h : lift α he = lift β he) (A : Pair f E d) : pairLiftRing α A = pairLiftRing β A := by
  have hA : localLift α he A = localLift β he A :=
    (lift_on_pair α he A).symm.trans ((congrArg (A.source.val.ι ≫ ·) h).trans (lift_on_pair β he A))
  have k := (cancel_mono (chartIn E d he A.target)).mp hA
  have t : Spec.map (CommRingCat.ofHom (pairLiftRing α A)) =
      Spec.map (CommRingCat.ofHom (pairLiftRing β A)) :=
    (cancel_epi A.source.property.isoSpec.hom).mp k
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective t)

theorem lift_injective : Function.Injective (fun α : E ⟶ directStructure f ↦ lift α he) := by
  intro α β h
  have on : ∀ U : FramedAffine E d, α.app U.val.val = β.app U.val.val := by
    intro U
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro v
    apply TopCat.Presheaf.IsSheaf.section_ext (F := Y.presheaf) Y.sheaf.property (U := op (f ⁻¹ᵁ U.val.val))
    intro y hy
    obtain ⟨V,hV,hyV,hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy
    let A : Pair f E d := ⟨(⟨V,hV⟩,U),hVU⟩
    refine ⟨V,hVU,hyV,?_⟩
    exact (pairLift_ι α A v).symm.trans ((congrArg (fun φ ↦ φ (ι (sectionRing E d U) _ v))
      (pairLiftRing_injective_on_equal_maps he h A)).trans (pairLift_ι β A v))
  let N := directStructure f
  have eq : α.mapPresheaf = β.mapPresheaf :=
    TopCat.Sheaf.hom_ext E.presheaf (⟨N.presheaf,N.isSheaf⟩ : TopCat.Sheaf Ab X)
      (isBasis_framedAffines E d he) on
  apply Scheme.Modules.hom_ext
  intro W
  exact congrArg (fun (l : E.presheaf ⟶ N.presheaf) ↦ l.app (op W)) eq

/-- The quotient-convention abelian cone represents linear forms over every test scheme. -/
def homOverEquiv : {g : Y ⟶ total E d he // g ≫ projection E d he = f} ≃
    (E ⟶ directStructure f) where
  toFun g := restrictForm he g.val g.property
  invFun α := ⟨lift α he, lift_over α he⟩
  left_inv g := Subtype.ext (lift_restrictForm he g.val g.property)
  right_inv α := lift_injective he (lift_restrictForm he (lift α he) (lift_over α he))

/-- The same representing equivalence in terms of linear forms on the test scheme. -/
def homOverEquivPullback : {g : Y ⟶ total E d he // g ≫ projection E d he = f} ≃
    ((Scheme.Modules.pullback f).obj E ⟶ SheafOfModules.unit Y.ringCatSheaf) :=
  (homOverEquiv he).trans ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E _).symm

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
