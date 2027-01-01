/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalQuotient

/-! # The tautological epimorphism π*E → O(1)

The proof is local on the actual projectivization, not the false assertion
that arbitrary global sections lift. On a standard open where the chosen
degree-one vector is nonvanishing it generates the twisting line. -/

open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry SymmetricAlgebra TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- It suffices for a sheaf morphism to be surjective on all opens contained
in a neighborhood of each point. This does not assert surjectivity on arbitrary opens. -/
theorem epi_of_local_section_lifts {X : Scheme.{u}} {M N : X.Modules} (q : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ W : X.Opens, W ≤ U → Function.Surjective (q.app W)) :
    Epi q := by
  choose U hx hsur using h
  constructor
  intro K f g e
  apply Scheme.Modules.hom_ext; intro V
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro y
  let W (x : X) := V ⊓ U x
  let j (x : X) := Opens.infLELeft V (U x)
  let F : TopCat.Sheaf Ab X := ⟨K.presheaf,K.isSheaf⟩
  apply F.eq_of_locally_eq' W V j (fun x hV ↦ Opens.mem_iSup.mpr ⟨x,hV,hx x⟩)
  intro x
  change K.val.map (j x).op (f.val.app (op V) y) = K.val.map (j x).op (g.val.app (op V) y)
  rw [← PresheafOfModules.naturality_apply,← PresheafOfModules.naturality_apply]
  obtain ⟨z,hz⟩ := hsur x (W x) inf_le_right (N.val.map (j x).op y)
  have he := congrArg (fun m : M ⟶ K ↦ m.app (W x) z) e
  change f.app (W x) (q.app (W x) z) = g.app (W x) (q.app (W x) z) at he
  rw [hz] at he
  exact he


variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
/-- The local value of the tautological map is the homogeneous linear
polynomial of the input vector even after restriction on the total scheme. -/
theorem tautologicalQuotient_localValue (U : FramedAffine E d) (v : sectionModule E d U)
    (W : (projectivization E d he).Opens) (hW : W ≤ vertical E d he U) :
    component E d he U W ((tautologicalQuotient E d he).app W
      (((Scheme.Modules.pullback (projection E d he)).obj E).presheaf.map (homOfLE hW).op
        (pullModuleSection (projection E d he) E U.val.val v))) = rawSection E d he U W v := by
  let q := tautologicalQuotient E d he
  let t := limit.π (twistDiagram E d he 1) (op U)
  let V := vertical E d he U
  let b := pullModuleSection (projection E d he) E U.val.val v
  have hn := congrArg (fun f : Γ((Scheme.Modules.pullback (projection E d he)).obj E,V) ⟶
    Γ((twistDiagram E d he 1).obj (op U),W) ↦ f b) ((q ≫ t).mapPresheaf.naturality (homOfLE hW).op)
  refine hn.trans ?_
  change ((twistDiagram E d he 1).obj (op U)).presheaf.map (homOfLE hW).op
    (component E d he U V (q.app V b)) = _
  rw [show q.app V b = _ from tautologicalQuotient_section E d he U v,basisComponent_eval]
  rfl

abbrev standardGeneratorOpen (U : FramedAffine E d) (v : sectionModule E d U) :
    (projectivization E d he).Opens := (chartIn E d he U) ''ᵁ
      Proj.basicOpen (gradedPiece (sectionRing E d U) (sectionModule E d U)) (ι (sectionRing E d U) _ v)

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem standardGeneratorCovers (x : projectivization E d he) :
    ∃ (U : FramedAffine E d) (v : sectionModule E d U), x ∈ standardGeneratorOpen E d he U v := by
  obtain ⟨A,⟨U,rfl⟩,hA,_⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_framedAffines E d he)
    (Opens.mem_top (projection E d he x))
  let j := chartIn E d he U
  have hx : x ∈ j.opensRange := (chartRange E d he U).symm ▸ hA
  obtain ⟨y,rfl⟩ := hx
  let G := gradedPiece (sectionRing E d U) (sectionModule E d U)
  have hy : y ∈ ⨆ v : sectionModule E d U, Proj.basicOpen G (ι (sectionRing E d U) _ v) := by
    rw [generator_cover]; trivial
  obtain ⟨v,hv⟩ := Opens.mem_iSup.mp hy
  let D := Proj.basicOpen G (ι (sectionRing E d U) _ v)
  exact ⟨U,v,y,hv,rfl⟩

/-- On opens where the direct image identifies sections and scalars, a single
generating image on the chart suffices for sectionwise surjectivity. -/
theorem surjectiveThroughChart {Y Z : Scheme.{u}} {M N : Z.Modules} (q : M ⟶ N)
    (j : Y ⟶ Z) (L : Y.Modules) (t : N ⟶ (Scheme.Modules.pushforward j).obj L) (W : Z.Opens)
    (ht : IsIso (t.app W)) (hj : IsIso (j.app W)) (b : Γ(M,W))
    (hb : ∀ z : Γ(L,j ⁻¹ᵁ W), ∃ r : Γ(Y,j ⁻¹ᵁ W), r •
      (show Γ(L,j ⁻¹ᵁ W) from t.app W (q.app W b)) = z) :
    Function.Surjective (q.app W) := by
  intro z
  obtain ⟨r,hr⟩ := hb (t.app W z)
  obtain ⟨s,hs⟩ := (ConcreteCategory.bijective_of_isIso (j.app W)).surjective r
  refine ⟨s • b,(ConcreteCategory.bijective_of_isIso (t.app W)).injective ?_⟩
  rw [q.app_smul,t.app_smul]
  change j.app W s • (show Γ(L,j ⁻¹ᵁ W) from t.app W (q.app W b)) = _
  rw [hs]; exact hr

/-- A homogeneous linear element generates the positive twist wherever it is invertible. -/
theorem linearSection_spans {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G] (m : G 1)
    (V : (Proj G).Opens) (h : V ≤ Proj.basicOpen G m.val) (z : Γ(ProjTwist.moduleSheaf G 1,V)) :
    ∃ r : Γ(Proj G,V), r • (show Γ(ProjTwist.moduleSheaf G 1,V) from
      ProjTwist.polynomialSection G 1 (op V) m) = z := by
  obtain ⟨r,hr⟩ := (ProjTwist.scaleOn_bijective G 1 (op V) m h).surjective z
  have hm : (⟨m.val^1,ProjTwist.power_degree G 1 m⟩ : G 1) = m := Subtype.ext (pow_one _)
  exact ⟨r,by rwa [hm] at hr⟩

theorem standardGeneratorPreimage {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
    (V : Y.Opens) (W : Z.Opens) (hW : W ≤ j ''ᵁ V) : W ≤ j.opensRange ∧ j ⁻¹ᵁ W ≤ V := by
  constructor
  · intro x hx
    obtain ⟨p,_,hp⟩ := hW hx
    exact ⟨p,hp⟩
  · intro x hx
    obtain ⟨p,hp,e⟩ := hW hx
    exact j.isOpenEmbedding.injective e ▸ hp

/-- The local criterion on a graded chart, separated from any particular
construction of the bundle or its total space. -/
theorem surjectiveOnLinearChart {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G] (m : G 1)
    {Z : Scheme.{u}} {M N : Z.Modules} (j : Proj G ⟶ Z) (q : M ⟶ N)
    (t : N ⟶ (Scheme.Modules.pushforward j).obj (ProjTwist.moduleSheaf G 1)) (W : Z.Opens)
    (ht : IsIso (t.app W)) (hj : IsIso (j.app W)) (hd : j ⁻¹ᵁ W ≤ Proj.basicOpen G m.val)
    (b : Γ(M,W)) (hb : (show Γ(ProjTwist.moduleSheaf G 1,j ⁻¹ᵁ W) from t.app W (q.app W b)) =
      ProjTwist.polynomialSection G 1 (op (j ⁻¹ᵁ W)) m) : Function.Surjective (q.app W) := by
  apply surjectiveThroughChart q j (ProjTwist.moduleSheaf G 1) t W ht hj b
  intro z
  rw [hb]
  exact linearSection_spans G m _ hd z

theorem standardGeneratorSurjective (U : FramedAffine E d) (v : sectionModule E d U)
    (W : (projectivization E d he).Opens) (hW : W ≤ standardGeneratorOpen E d he U v) :
    Function.Surjective ((tautologicalQuotient E d he).app W) := by
  let j := chartIn E d he U
  let G := gradedPiece (sectionRing E d U) (sectionModule E d U)
  let m := degreeOne E d U v
  obtain ⟨inc,hd⟩ := standardGeneratorPreimage j (Proj.basicOpen G m.val) W hW
  have ht : W ≤ vertical E d he U := inc.trans (chartRange E d he U).le
  exact surjectiveOnLinearChart G m j (tautologicalQuotient E d he)
    (limit.π (twistDiagram E d he 1) (op U)) W
    (chartProjection_isIsoOn E d he 1 U W inc) (j.isIso_app W inc) hd
    _ (tautologicalQuotient_localValue E d he U v W ht)

/-- Grothendieck's positive tautological line is a genuine quotient of π*E. -/
instance epi_tautologicalQuotient : Epi (tautologicalQuotient E d he) := by
  apply epi_of_local_section_lifts (X := projectivization E d he)
    (M := (Scheme.Modules.pullback (projection E d he)).obj E) (N := twist E d he 1) (tautologicalQuotient E d he)
  intro x
  obtain ⟨U,v,h⟩ := standardGeneratorCovers E d he x
  exact ⟨_,h,standardGeneratorSurjective E d he U v⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
