/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ZeroSectionProjectiveClass
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
/-! # The zero section in the affine vector bundle

The scalar quotient section of the projective completion lies inside its
honest affine chart. Its lift is a closed immersion with left inverse the
structural projection, in every rank over an arbitrary base scheme. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
open Projectivization Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem infinity_eq_quotient : infinity E d he =
    Projectivization.Quotient.map (augmented_hasLocalFrames E d he) he (biprod.fst : augmented E ⟶ E) := by
  apply (Relative.gluing E d he).cover.hom_ext
  intro U
  let B : Quotient.Index (augmented E) E (d+1) d := ⟨augmentOpen E d U,U.property⟩
  rw [show (Relative.gluing E d he).cover.f U ≫ infinity E d he = _ from chart_infinity E d he U]
  change infinityChart E d he U = chartIn E d he B.src ≫ Projectivization.Quotient.map (augmented_hasLocalFrames E d he) he (biprod.fst : augmented E ⟶ E)
  rw [Quotient.map_on_chart (augmented_hasLocalFrames E d he) he (biprod.fst : augmented E ⟶ E) B]
  rfl

private theorem rankOneGeneratorOpen (R : Type u) [CommRing R] :
    Proj.basicOpen (gradedPiece R R) (ι R R 1) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v,hv⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ v : R, Proj.basicOpen (gradedPiece R R) (ι R R v) from by
    rw [generator_cover]; trivial)
  have h : ι R R v = algebraMap R _ v * ι R R 1 := by simpa [Algebra.smul_def] using (ι R R).map_smul v (1:R)
  apply (show Proj.basicOpen (gradedPiece R R) (ι R R v) ≤ Proj.basicOpen (gradedPiece R R) (ι R R 1) from ?_) hv
  rw [h,Proj.basicOpen_mul]
  exact inf_le_right

private abbrev O := SheafOfModules.unit X.ringCatSheaf
private theorem hO : HasLocalFrames (O (X:=X)) 1 := (hasLocalFrames_one _).mpr (isRankOneSchemeModule_of_globalFrame (.refl _))

private def scalarIndex (U : FramedAffine E d) : Quotient.Index (augmented E) O (d+1) 1 :=
  ⟨augmentOpen E d U,⊤,le_top,⟨biproductUniqueIso _⟩⟩

private theorem chart_scalar_open (U : FramedAffine E d) (y : affineProjectivization Γ(X,U.val.val) Γ(X,U.val.val)) :
    Quotient.chart (augmented_hasLocalFrames E d he) hO (biprod.snd : augmented E ⟶ O) (scalarIndex E d U) y ∈
      (openOn E d U).opensRange := by
  rw [openOn_range]
  let R := Γ(X,U.val.val)
  let b := augmentedSections E U.val.val
  change y ∈ Proj.basicOpen (gradedPiece R R)
    (linearGraded (Quotient.sections (biprod.snd : augmented E ⟶ O) U.val.val) (scalarCoordinate b))
  rw [scalarCoordinate,linearGraded_generator]
  have e : (Quotient.sections (biprod.snd : augmented E ⟶ O) U.val.val) (b.symm (0,1)) = (1 : Γ(X,U.val.val)) :=
    congrArg Prod.snd (b.apply_symm_apply (0,1))
  rw [e]
  change y ∈ Proj.basicOpen (gradedPiece R R) (ι R R 1)
  rw [rankOneGeneratorOpen]
  trivial

set_option maxHeartbeats 500000 in
theorem completionZero_in_open : Set.range (completionZero E d he) ⊆ Set.range (affineEmbedding E d he) := by
  rintro _ ⟨x,rfl⟩
  let P := Relative.projection O 1 (hO (X:=X))
  let t := inv P x
  have et : P t = x := by change (inv P ≫ P) x = x; rw [IsIso.inv_hom_id]; rfl
  obtain ⟨_,⟨U,rfl⟩,hx,_⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_framedAffines E d he) (Opens.mem_top x)
  let B := scalarIndex E d U
  have hm : t ∈ (chartIn O 1 hO B.src).opensRange := by rw [chartRange]; change P t ∈ U.val.val; rwa [et]
  obtain ⟨y,hy⟩ := hm
  let q := (biprod.snd : augmented E ⟶ O)
  have hmap := Quotient.map_on_chart (augmented_hasLocalFrames E d he) hO q B
  have hxy : completionZero E d he x =
      completionChart E d he U ((Quotient.chart (augmented_hasLocalFrames E d he) hO q B) y) := by
    change (Projectivization.Quotient.map (augmented_hasLocalFrames E d he) hO q) t = _
    rw [←hy]
    exact congrArg (fun a : affineProjectivization Γ(X,U.val.val) Γ(X,U.val.val) ⟶ completion E d he ↦ a y) hmap
  rw [hxy]
  exact (Set.ext_iff.mp (range_of_pullback_square (affineEmbedding_cartesian E d he U)) _).mp (chart_scalar_open E d he U y)

def affineZero : X ⟶ total E d he := IsOpenImmersion.lift (affineEmbedding E d he) (completionZero E d he) (completionZero_in_open E d he)

@[reassoc (attr := simp)] theorem affineZero_comp : affineZero E d he ≫ affineEmbedding E d he = completionZero E d he :=
  IsOpenImmersion.lift_fac _ _ _

instance : IsClosedImmersion (affineZero E d he) := by
  have : IsClosedImmersion (affineZero E d he ≫ affineEmbedding E d he) := by rw [affineZero_comp]; infer_instance
  exact IsClosedImmersion.of_comp (affineZero E d he) (affineEmbedding E d he)

@[reassoc (attr := simp)] theorem affineZero_over : affineZero E d he ≫ projection E d he = 𝟙 X := by
  rw [←affineEmbedding_over,←Category.assoc,affineZero_comp,completionZero_over]


open HomogeneousLocalization

private abbrev unitVariable (R : Type u) [CommRing R] := ι R R 1

private theorem unitVariable_mem (R : Type u) [CommRing R] :
    unitVariable R ∈ gradedPiece R R 1 := by
  simpa only [unitVariable,gradedPiece,pow_one] using LinearMap.mem_range_self (ι R R) (1:R)

private abbrev unitEval (R : Type u) [CommRing R] : SymmetricAlgebra R R →ₐ[R] R :=
  SymmetricAlgebra.lift LinearMap.id

private theorem unitEval_one (R : Type u) [CommRing R] : unitEval R (unitVariable R) = 1 :=
  SymmetricAlgebra.lift_ι_apply _ _

private abbrev unitPoint (R : Type u) [CommRing R] : Spec (.of R) ⟶ affineProjectivization R R :=
  Spec.map (CommRingCat.ofHom (chartAtOne (unitVariable R) (unitEval R).toRingHom (unitEval_one R))) ≫
    Proj.awayι _ _ (unitVariable_mem R) zero_lt_one

private abbrev coordinatesZero (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    Spec (.of R) ⟶ affineModel R M :=
  Spec.map (CommRingCat.ofHom (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R M →ₐ[R] R).toRingHom)

private theorem scalarPoint_chart (U : FramedAffine E d) :
    let B := scalarIndex E d U
    unitPoint Γ(X,U.val.val) ≫ Quotient.chart (augmented_hasLocalFrames E d he) hO
      (biprod.snd : augmented E ⟶ O) B =
      coordinatesZero Γ(X,U.val.val) Γ(E,U.val.val) ≫ openOn E d U := by
  let R := Γ(X,U.val.val)
  let M := Γ(E,U.val.val)
  let W := Γ(augmented E,U.val.val)
  let e := augmentedSections E U.val.val
  let q := Quotient.sections (biprod.snd : augmented E ⟶ O) U.val.val
  let g := linearGraded q
  let A : SymmetricAlgebra R M →ₐ[R] R := SymmetricAlgebra.algebraMapInv
  have qeq (w : W) : q w = (e w).2 := rfl
  have ht : g (scalarCoordinate e) = unitVariable R := by
    rw [scalarCoordinate,linearGraded_generator,qeq,e.apply_symm_apply]; rfl
  have H (v : SymmetricAlgebra R W) : unitEval R (g v) = A (scalarEvaluation e v) := by
    induction v using SymmetricAlgebra.induction with
    | algebraMap a =>
      rw [linearGraded_scalar]
      exact ((unitEval R).commutes a).trans
        ((congrArg A ((scalarEvaluation e).commutes a)).trans (A.commutes a)).symm
    | ι w =>
      rw [linearGraded_generator,scalarEvaluation_generator,map_add,AlgHom.commutes]
      rw [show A (ι R M (e w).1) = 0 from SymmetricAlgebra.algebraMapInv_ι _,zero_add]
      exact (SymmetricAlgebra.lift_ι_apply _ _).trans (qeq w)
    | add x y hx hy => simp only [map_add,hx,hy]
    | mul x y hx hy => simp only [map_mul,hx,hy]
  dsimp only
  change (Spec.map (CommRingCat.ofHom _) ≫ Proj.awayι _ _ _ _) ≫ Proj.map g _ =
    Spec.map (CommRingCat.ofHom A.toRingHom) ≫ Spec.map (CommRingCat.ofHom (scalarChartMap e)) ≫ Proj.awayι _ _ _ _
  rw [Category.assoc]
  apply ProjectiveSpace.square_on_away g _ (scalarCoordinate_mem e) (unitVariable_mem R) zero_lt_one ht
  intro n x hx
  exact (chartAtOne_mk (unitVariable R) (unitEval R).toRingHom (unitEval_one R) (unitVariable_mem R) n
    (g x) (g.map_mem hx)).trans ((H x).trans (congrArg A (scalarChartMap_mk e n x hx)).symm)

/-- On every genuine affine frame of E the geometric zero section is precisely
Spec of the symmetric algebra augmentation: every linear coordinate is zero. -/
theorem affineZero_on_chart (U : FramedAffine E d) :
    (U.val.property.isoSpec.inv ≫ U.val.val.ι) ≫ affineZero E d he =
      Spec.map (CommRingCat.ofHom
        (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra Γ(X,U.val.val) Γ(E,U.val.val) →ₐ[Γ(X,U.val.val)] Γ(X,U.val.val)).toRingHom) ≫ affineIn E d he U := by
  let b := U.val.property.isoSpec.inv ≫ U.val.val.ι
  let z := coordinatesZero Γ(X,U.val.val) Γ(E,U.val.val)
  let B := scalarIndex E d U
  let q := (biprod.snd : augmented E ⟶ O)
  let γ := Projectivization.Quotient.map (augmented_hasLocalFrames E d he) hO q
  let P := Relative.projection O 1 (hO (X:=X))
  let w := unitPoint Γ(X,U.val.val) ≫ chartIn O 1 hO B.src
  have eq : w ≫ γ = (z ≫ affineIn E d he U) ≫ affineEmbedding E d he := by
    dsimp only [w,γ]
    rw [Category.assoc,Quotient.map_on_chart _ _ q B,←Category.assoc,scalarPoint_chart E d he U,
      Category.assoc,Category.assoc,chart_affineEmbedding]
    rfl
  have zb : (z ≫ affineIn E d he U) ≫ projection E d he = b := by
    rw [Category.assoc,←(affineChart_isPullback E d he U).w]
    change z ≫ (affineProjection ≫ _) ≫ _ = _
    simp only [Category.assoc]
    rw [←Category.assoc]
    have h : z ≫ affineProjection = 𝟙 _ := by
      change (Spec.map _ ≫ Spec.map _) = _
      rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
      exact congrArg (fun t ↦ Spec.map (CommRingCat.ofHom t)) (RingHom.ext (fun _ ↦ AlgHom.commutes _ _)) |>.trans (Scheme.Spec.map_id _)
    rw [h,Category.id_comp]
  have hp : w ≫ P = b := by
    calc
      _ = (w ≫ γ) ≫ completionProjection E d he :=
        (congrArg (w ≫ ·) (Projectivization.Quotient.map_over (augmented_hasLocalFrames E d he) hO q)).symm.trans
          (Category.assoc w γ _).symm
      _ = _ := by
        rw [eq,Category.assoc (z ≫ affineIn E d he U),affineEmbedding_over]
        exact zb
  apply (cancel_mono (affineEmbedding E d he)).mp
  rw [Category.assoc,affineZero_comp]
  change b ≫ inv P ≫ γ = _
  rw [←hp,Category.assoc,IsIso.hom_inv_id_assoc]
  exact eq

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
