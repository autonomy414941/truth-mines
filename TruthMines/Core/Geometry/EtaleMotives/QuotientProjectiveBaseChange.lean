/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.RelativeProjectiveQuotient
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveChangeBase
public import TruthMines.Core.Geometry.EtaleMotives.ComposedModuleSectionPullback

/-! # Arbitrary base change of the closed embedding of a quotient projective bundle

Both orders induce the same map on each homogeneous generator. This identifies
the actual closed subscheme, not merely its support or its class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace.Opens SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
open Relative
universe u
variable {X Y : Scheme.{u}} (a : X ⟶ Y) {E F : Y.Modules} {e f : ℕ}
variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (q : E ⟶ F) [Epi q]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance : Epi ((Scheme.Modules.pullback a).map q) := by
  let _ := (Scheme.Modules.pullbackPushforwardAdjunction a).isLeftAdjoint
  infer_instance

variable (A : Index E F e f) (V : X.affineOpens) (hV : V.val ≤ a ⁻¹ᵁ A.tgt.val.val)
private abbrev leftPair : ChangeBase.Pair a E e := ⟨(V,A.tgt),hV⟩
private abbrev rightPair : ChangeBase.Pair a F f := ⟨(V,A.src),hV⟩
private abbrev pulledIndex : Index ((Scheme.Modules.pullback a).obj E) ((Scheme.Modules.pullback a).obj F) e f :=
  ⟨(leftPair a A V hV).framed,(rightPair a A V hV).framed.property⟩

omit [Epi q] in
private theorem generator_square :
    ((rightPair a A V hV).graded).comp (linearGraded (sections q A.tgt.val.val)) =
      (linearGraded (sections ((Scheme.Modules.pullback a).map q) V.val)).comp
        ((leftPair a A V hV).graded) := by
  apply DFunLike.ext
  intro z
  change (rightPair a A V hV).graded (linearGraded _ z) =
    linearGraded (sections ((Scheme.Modules.pullback a).map q) V.val) ((leftPair a A V hV).graded z)
  induction z using SymmetricAlgebra.induction with
  | algebraMap r => rw [linearGraded_scalar,ChangeBase.Pair.graded_scalar,ChangeBase.Pair.graded_scalar,linearGraded_scalar]
  | ι v =>
    rw [linearGraded_generator,ChangeBase.Pair.graded_generator,ChangeBase.Pair.graded_generator,linearGraded_generator]
    exact congrArg (ι _ _) (pullSections_natural a q A.tgt.val.val V.val hV v).symm
  | add _ _ l r => simp [map_add,l,r]
  | mul _ _ l r => simp [map_mul,l,r]

private theorem chart_square :
    chart (HasLocalFrames.pullback a he) (HasLocalFrames.pullback a hf) ((Scheme.Modules.pullback a).map q)
      (pulledIndex a A V hV) ≫ (leftPair a A V hV).chartMap =
      (rightPair a A V hV).chartMap ≫ chart he hf q A := by
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  exact (generator_square a q A V hV).symm

/-- The quotient embedding is natural in the underlying scheme. -/
@[reassoc] theorem changeBase_comm :
    map (HasLocalFrames.pullback a he) (HasLocalFrames.pullback a hf) ((Scheme.Modules.pullback a).map q) ≫
      ChangeBase.map a E e he = ChangeBase.map a F f hf ≫ map he hf q := by
  apply Scheme.hom_ext_of_forall
  intro z
  let y := projection ((Scheme.Modules.pullback a).obj F) f (HasLocalFrames.pullback a hf) z
  obtain ⟨_,⟨A,rfl⟩,hy,_⟩ := isBasis_iff_nbhd.mp (index_basis he hf) (mem_top (a y))
  obtain ⟨W,hW,hw,hV⟩ := isBasis_iff_nbhd.mp X.isBasis_affineOpens (show y ∈ a ⁻¹ᵁ A.tgt.val.val from hy)
  let V : X.affineOpens := ⟨W,hW⟩
  let C := pulledIndex a A V hV
  let j := chartIn ((Scheme.Modules.pullback a).obj F) f (HasLocalFrames.pullback a hf) C.src
  refine ⟨j.opensRange,?_,?_⟩
  · rw [show j.opensRange = _ from chartRange _ _ _ C.src]
    exact hw
  · rw [← j.isoOpensRange_inv_comp]
    simp only [Category.assoc]
    apply congrArg (j.isoOpensRange.inv ≫ ·)
    change chartIn _ _ _ C.src ≫ _ ≫ _ = chartIn _ _ _ (rightPair a A V hV).framed ≫ _ ≫ _
    rw [map_on_chart_assoc]
    rw [show chartIn _ _ _ C.tgt ≫ ChangeBase.map a E e he = _ from
      ChangeBase.map_on_chart a E e he (leftPair a A V hV)]
    rw [show chartIn _ _ _ (rightPair a A V hV).framed ≫ ChangeBase.map a F f hf ≫ _ = _ from
      ChangeBase.map_on_chart_assoc a F f hf (rightPair a A V hV) _]
    rw [map_on_chart]
    simp only [← Category.assoc]
    rw [chart_square a he hf q A V hV]

/-- The square of canonical closed immersions is Cartesian for arbitrary base change. -/
theorem changeBase_cartesian :
    IsPullback (map (HasLocalFrames.pullback a he) (HasLocalFrames.pullback a hf)
      ((Scheme.Modules.pullback a).map q)) (ChangeBase.map a F f hf) (ChangeBase.map a E e he) (map he hf q) := by
  apply IsPullback.of_right _ (changeBase_comm a he hf q) (ChangeBase.cartesian a E e he).flip
  rw [map_over, map_over]
  exact (ChangeBase.cartesian a F f hf).flip

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
