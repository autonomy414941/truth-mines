/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AffineTimeScalar
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalChartComparison
/-! # The affine time coordinate in the exceptional ideal line
The normalization is forced by the injection into functions on the
blowup, where the coordinate is still visible. Restricting first to the
exceptional scheme as a function would incorrectly give zero. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "K" => I.map (axisZero X)
local notation "L" => center (I.ideal U)
local notation "D" => divisorInBlowup K
local notation "B" => affineTimeReesChart I U
local notation "Z" => exceptionalEmbedding L
abbrev ambientι {Y : Scheme.{u}} (A : Y.IdealSheafData) :=
  kernel.ι (idealRestriction A.subschemeι)

/-- The marked ideal section includes as the original time coordinate. -/
theorem markedTimeInIdeal_function :
    Scheme.Modules.Hom.app (X := scheme K) (ambientι (D).ker) ⊤ (markedTimeInIdeal I) =
      timeOnAffineBlowup I := by
  let F := sectionEval (scheme K) ⊤
  let a := F.mapIso (ambientIdealIsKernel D)
  let b := moduleKernelSections (idealRestriction D) ⊤
  let u := (a ≪≫ b).inv ⟨timeOnAffineBlowup I,exceptional_time_zero I⟩
  have h1 := moduleKernelSections_ι (idealRestriction D) ⊤
  have h2 := F.congr_map (ambientIdealIsKernel_ι D)
  rw [Functor.map_comp] at h2
  have h3 : a.hom ≫ b.hom ≫ ModuleCat.ofHom ((F.map (idealRestriction D)).hom.ker.subtype) =
      F.map (ambientι (D).ker) := by rw [h1]; exact h2
  change (F.map (ambientι (D).ker)) u = _
  rw [←h3]
  change ((a ≪≫ b).hom ((a ≪≫ b).inv _)).val = _
  rw [Iso.inv_hom_id_apply]

private theorem markOfComparison {Y T : Scheme.{u}} (j : T ⟶ Y)
    {P Q : Y.Modules} {F : T.Modules} (g : P ≅ Q) (f : F ⟶ SheafOfModules.unit T.ringCatSheaf)
    (s : Γ(P,⊤)) (m : Γ(Q,⊤)) (b : Γ(F,⊤)) (v : Γ(T,⊤)) (u : Γ(Y,⊤))
    (w : Q ⟶ SheafOfModules.unit Y.ringCatSheaf) (gm : g.hom.app ⊤ s = m)
    (inject : Function.Injective (f.app ⊤)) (im : w.app ⊤ m = u)
    (read : j.appTop u = v) (fb : f.app ⊤ b = v)
    (localChart : ∃ z : (Scheme.Modules.pullback j).obj Q ≅ F, ∀ x : Γ(Q,⊤),
      f.app ⊤ (z.hom.app ⊤ (pullModuleSection j Q ⊤ x)) = j.appTop (w.app ⊤ x)) :
    ∃ z : (Scheme.Modules.pullback j).obj P ≅ F, z.hom.app ⊤ (pullModuleSection j P ⊤ s) = b := by
  obtain ⟨z,hz⟩ := localChart
  refine ⟨(Scheme.Modules.pullback j).mapIso g ≪≫ z,inject ?_⟩
  change f.app ⊤ (z.hom.app ⊤ (((Scheme.Modules.pullback j).map g.hom).app ⊤
    (pullModuleSection j P ⊤ s))) = _
  have hm : ((Scheme.Modules.pullback j).map g.hom).app ⊤ (pullModuleSection j P ⊤ s) =
      pullModuleSection j Q ⊤ m :=
    (pullModuleSection_natural j g.hom ⊤ s).symm.trans (congrArg (pullModuleSection j Q ⊤) gm)
  rw [hm,hz,im,read,fb]

private theorem affinePositive_injective {R : Type u} [CommRing R] (J : Ideal R) :
    Function.Injective (Scheme.Modules.Hom.app (X := overAffine J) (positiveTwistToStructure J) ⊤) := by
  have : Mono (positiveTwistToStructure J) := by rw [←exceptionalIdealIso_ι]; infer_instance
  let F := sectionEval (overAffine J) ⊤
  exact (ModuleCat.mono_iff_injective (F.map (positiveTwistToStructure J))).mp inferInstance

private theorem affineTimeRead :
    (B).appTop (timeOnAffineBlowup I) = regularScalar L (Polynomial.X : Polynomial Γ(X,U.val)) ⊤ :=
  (timeOnBlowup_affine_coordinate I U).trans (blowupProjection_appTop_scalar L _)

private theorem positiveTimeSection_to_ideal :
    Scheme.Modules.Hom.app (X := scheme K) (exceptionalIdealLineIso K).hom ⊤ (positiveTimeSection I) = markedTimeInIdeal I :=
  ((sectionEval (scheme K) ⊤).mapIso (exceptionalIdealLineIso K)).inv_hom_id_apply (markedTimeInIdeal I)

private theorem affineIdealChart_over {Y : Scheme.{u}} (A : Y.IdealSheafData)
    {R : Type u} [CommRing R] (J : Ideal R) (j : overAffine J ⟶ Y) [IsOpenImmersion j]
    (q : A.comap j = (exceptionalEmbedding J).ker) :
    ∃ z : (Scheme.Modules.pullback j).obj (ambientIdealModule A) ≅ ProjTwist.moduleSheaf (reesPiece J) 1,
      ∀ x : Γ(ambientIdealModule A,⊤), (positiveTwistToStructure J).app ⊤
        (Scheme.Modules.Hom.app (X := overAffine J) z.hom ⊤
          (pullModuleSection j (ambientIdealModule A) ⊤ x)) =
        j.appTop (Scheme.Modules.Hom.app (X := Y) (ambientι A) ⊤ x) :=
  @idealCoordinateChart_exists Y (overAffine J) (projectivizedNormal J) A j inferInstance
    (exceptionalEmbedding J) inferInstance q (ProjTwist.moduleSheaf (reesPiece J) 1)
    (exceptionalIdealIso J) (positiveTwistToStructure J) (exceptionalIdealIso_ι J)

private theorem affineMarkOfIdeal {Y : Scheme.{u}} (A : Y.IdealSheafData)
    {R : Type u} [CommRing R] (J : Ideal R) (j : overAffine (center J) ⟶ Y) [IsOpenImmersion j]
    (q : A.comap j = (exceptionalEmbedding (center J)).ker)
    (P : Y.Modules) (g : P ≅ ambientIdealModule A)
    (s : Γ(P,⊤)) (m : Γ(ambientIdealModule A,⊤)) (u : Γ(Y,⊤))
    (gm : g.hom.app ⊤ s = m) (im : Scheme.Modules.Hom.app (X := Y) (ambientι A) ⊤ m = u)
    (read : j.appTop u = regularScalar (center J) (Polynomial.X : Polynomial R) ⊤) :
    ∃ z : (Scheme.Modules.pullback j).obj P ≅ ProjTwist.moduleSheaf (reesPiece (center J)) 1,
      Scheme.Modules.Hom.app (X := overAffine (center J)) z.hom ⊤
        (pullModuleSection j P ⊤ s) = reesTimeSection J :=
  @markOfComparison Y (overAffine (center J)) j P (ambientIdealModule A)
    (ProjTwist.moduleSheaf (reesPiece (center J)) 1) g (positiveTwistToStructure (center J))
    s m (reesTimeSection J) (regularScalar (center J) (Polynomial.X : Polynomial R) ⊤)
    u (ambientι A) gm (affinePositive_injective (center J)) im read (reesTimeSection_to_function J)
    (@affineIdealChart_over Y A (Polynomial R) _ (center J) j inferInstance q)

/-- The local line comparison exists with its actual mark. -/
theorem reesAffineMarked_exists :
    ∃ z : (Scheme.Modules.pullback B).obj (reesTwist K 1) ≅ ProjTwist.moduleSheaf (reesPiece L) 1,
      Scheme.Modules.Hom.app (X := overAffine L) z.hom ⊤
        (pullModuleSection B (reesTwist K 1) ⊤ (positiveTimeSection I)) = reesTimeSection (I.ideal U) :=
  @affineMarkOfIdeal (scheme K) (D).ker Γ(X,U.val) _ (I.ideal U) B (affineTimeReesChart_open I U)
    (affineTimeReesChart_ideal I U) (reesTwist K 1) (exceptionalIdealLineIso K)
    (positiveTimeSection I) (markedTimeInIdeal I) (timeOnAffineBlowup I)
    (positiveTimeSection_to_ideal I) (markedTimeInIdeal_function I) (affineTimeRead I U)
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
