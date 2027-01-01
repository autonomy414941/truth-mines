/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RefinedConeMoments
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TopChernQuotientInduction

/-! # Refined intersection with an arbitrary test scheme via geometric Segre classes

Fulton, *Intersection Theory*, second edition, Proposition 6.1(a).
The output lives on the true inverse-image scheme and not merely on its ambient.
The normal bundle is V(g*I/I²); the signs below come from the conormal
generators in the quotient convention, not from the geometric Segre class. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives ProjectiveSpace Projectivization Projectivization.Relative NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
variable {K : Type u} [Field K] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))]
local notation "J" => I.comap f
local notation "g" => ChangeAmbient.centerMap f I
local notation "E" => conormalModule I
local notation "hE" => he I c h
local notation "F" => pulledConormal f I
local notation "hF" => pulledFrames f I c h
local notation "q" => pulledNormalProjection f I c h
local notation "π" => VectorTotalSpace.completionProjection F c hF
local notation "p₀" => exceptionalToOldCenter J
local notation "γ" => completedRefinedCone f I c h
local notation "sZ" => (J).subschemeι ≫ s
local notation "sP" => π ≫ sZ
local notation "sD" => p₀ ≫ sZ
local notation "sV" => q ≫ sZ
local notation "sC" => globalConeInclusion J ≫ globalToOriginal J ≫ s
local notation "A" => VectorTotalSpace.augmented F
local notation "ha" => VectorTotalSpace.augmented_hasLocalFrames F c hF
local notation "H" => isPolarizedBundle A c ha sZ
local notation "M" => twist A (c+1) ha 1
local notation "hM" => IsPolarizedBundle.rankOne c K π sZ M H
local notation "U" => pulledFiniteOpen g E c hE
local notation "v" => refinedConeEmbedding f I c h
local notation "T" => Graded.cap sP hM
local notation "C" => chowChernFamily F sZ c hF
local notation "P" => Graded.push π sZ sP rfl

/-- In all degrees the embedded affine cone is recovered by the signed
moments of its projective completion. Its ambient need not be pure. -/
theorem affine_normal_cone_chern_moments :
    letI := noetherianOverField s
    letI := noetherianOverField sZ
    letI := noetherianOverField sV
    letI := noetherianOverField sC
    Graded.push v sV sC (refinedConeEmbedding_over_field f I c h s) (fieldFundamentalFamily sC) =
      Graded.pull q sZ sV rfl (VectorTotalSpace.pureFibers F c hF)
        (∑ i : Fin (c+1), ((-1:ℤ)^i.val) • C i.val (geometricSegreMoment J s (c-i.val))) := by
  classical
  let := noetherianOverField s
  let := noetherianOverField sZ
  let : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
  let := completionProper J
  let : IsProper π := ((H).proper_flat _ _ _ _ _).1
  let : Flat π := ((H).proper_flat _ _ _ _ _).2
  let := noetherianOverField sP
  let := noetherianOverField sD
  let := noetherianOverField sV
  let := noetherianOverField sC
  let := completedRefinedCone_proper f I c h s
  have e := completedRefinedCone_toCenter f I c h =≫ sZ
  have eu := pulledFiniteOpen_base g E c hE =≫ sZ
  simp only [Category.assoc] at e eu
  rw [←finite_restriction_pushed_cone f I c h s e eu,
    signedCompletionMoments_pulled g E c hE sZ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pushed_normal_cone_moment f I c h s]

/-- The refined Gysin of the full fundamental cycle of the test is the
component of the product of the total normal Chern class with the *actual*
Segre class of its inverse-image center. The pure test may be nonreduced;
neither flat base change nor regularity of that center is required. -/
theorem refinedGysin_fundamental_segre {d : ℕ} (hp : PureFieldDimension s d) (p : ℤ)
    (hd : p+c=d) :
    letI := noetherianOverField s
    letI := noetherianOverField sZ
    refinedGysin f I c h s p (fieldFundamentalFamily s (p+c)) =
      (∑ i : Fin (c+1), ((-1:ℤ)^i.val) • C i.val (geometricSegreClass J s)) p := by
  classical
  let := noetherianOverField s
  let := noetherianOverField sZ
  let := noetherianOverField sV
  let := noetherianOverField sC
  let m := fun i : Fin (c+1) ↦ geometricSegreMoment J s (c-i.val)
  have hm : (∑ i : Fin (c+1), ((-1:ℤ)^i.val) • C i.val (m i)) p =
      (∑ i : Fin (c+1), ((-1:ℤ)^i.val) • C i.val (geometricSegreClass J s)) p := by
    simp only [Finset.sum_apply,Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply chowChernFamily_at_congr
    have eq : p+(i.val:ℤ) = (d:ℤ)-((c-i.val:ℕ):ℤ) := by have := i.isLt; omega
    rw [eq,segreClass_pure_component J s hp]
  rw [←hm]
  symm
  apply (eq_refinedGysin_iff f I c h s p _ _).mpr
  have hy : fundamentalCycle Y ∈ degreeCycles (.ofField s) (p+c) :=
    fundamentalCycle_mem_of_genericDegree _ _ (fun z ↦ (hp z).trans hd.symm)
  obtain ⟨hc,hs⟩ := specializationToNormalCone_fundamental_pure s J (p+c) hy
  have hyp : fieldFundamentalFamily s (p+c) = QuotientAddGroup.mk (⟨_,hy⟩ : degreeCycles (.ofField s) (p+c)) :=
    congrArg QuotientAddGroup.mk (cycleDimensionPart_of_homogeneous _ _ ⟨_,hy⟩)
  have hcp : fieldFundamentalFamily sC (p+c) = QuotientAddGroup.mk (⟨_,hc⟩ : degreeCycles (.ofField sC) (p+c)) :=
    congrArg QuotientAddGroup.mk (cycleDimensionPart_of_homogeneous _ _ ⟨_,hc⟩)
  rw [hyp]
  change _ = ChowPush.properChowPushOver v sV sC (refinedConeEmbedding_over_field f I c h s) (p+c)
    (specializationToNormalCone s J (p+c) (QuotientAddGroup.mk (⟨_,hy⟩ : degreeCycles (.ofField s) (p+c))))
  rw [hs,←hcp]
  have Hc := congrFun (affine_normal_cone_chern_moments f I c h s) (p+c)
  rw [Graded.pull_apply _ _ _ _ _ (p+c) p rfl] at Hc
  exact Hc.symm
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
