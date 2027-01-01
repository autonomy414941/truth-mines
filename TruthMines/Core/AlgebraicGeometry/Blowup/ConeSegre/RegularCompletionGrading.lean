/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalRegularCone
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalRegular

/-! # Grading of the geometric normal-bundle isomorphism on every framed affine

The isomorphism here is the actual one induced by the universal conormal
section. We do not assume an unframed identification of all sections with
a prescribed list of generators. Each normal homogeneous piece has
homogeneous lifts; bijectivity and uniqueness of graded components
then identify its image in both directions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SymmetricAlgebra
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  (U : X.affineOpens) (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "J" => I.ideal U
local notation "A" => Γ(I.subscheme,centerOpen I U)
local notation "M" => Γ(conormalModule I,centerOpen I U)
local notation "q" => comparisonRing I c h U b

/-- Bijectivity on an arbitrary framed affine, not only on one equipped
with chosen regular-sequence coordinates. -/
theorem framedBijective : Function.Bijective q := by
  let := regularConeMap_isIso I c h
  have : IsIso (Spec.map q) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme)
      (coneMap_cartesian I c h U b).flip inferInstance
  have : IsIso (Scheme.Spec.map (q).op) := this
  have : IsIso (q).op := isIso_of_reflects_iso _ Scheme.Spec
  have : IsIso q := isIso_of_op q
  exact ConcreteCategory.bijective_of_isIso q

theorem liftInitial (a : J) : ∃ m : M, q (ι A M m) = normalLinearInitial J a := by
  let y := (idealModuleOnAffine I U).inv a
  refine ⟨pullModuleSection I.subschemeι (ambientIdealModule I) U.val y,?_⟩
  rw [comparison_on_initial]
  have eq : idealVal I U y = a :=
    congrArg (fun (l : ModuleCat.of Γ(X,U.val) J ⟶ ModuleCat.of Γ(X,U.val) J) ↦ l a)
      (idealModuleOnAffine I U).inv_hom_id
  rw [eq]

theorem liftNormalPiece (n : ℕ) (v : normalRing J)
    (hv : v ∈ normalHomogeneous J n) :
    ∃ x ∈ gradedPiece A M n, q x = v := by
  rw [← normalHomogeneous_pow] at hv
  induction hv using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨algebraMap A _ (I.subschemeι.app U.val w),?_,comparison_on_scalar I c h U b w⟩
    change _ ∈ (ι A M).range^0
    rw [pow_zero,Submodule.mem_one]; exact ⟨_,rfl⟩
  | add x y n hx hy ihx ihy =>
    obtain ⟨a,ha,ea⟩ := ihx
    obtain ⟨d,hd,ed⟩ := ihy
    exact ⟨a+d,(gradedPiece A M n).add_mem ha hd,by rw [map_add,ea,ed]⟩
  | mem_mul x hx n y hy ih =>
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨i,rfl⟩ := (J).toCotangent_surjective t
    obtain ⟨m,hm⟩ := liftInitial I c h U b i
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨ι A M m * z,?_,?_⟩
    · change _ ∈ (ι A M).range^(n+1)
      rw [pow_succ']; exact Submodule.mul_mem_mul ⟨m,rfl⟩ hz
    · rw [map_mul,hm,he]; rfl

/-- Coordinate-ring isomorphism attached to the geometric map and chosen affine chart. -/
def framedEquiv : algSource I U ≃+* normalRing J :=
  RingEquiv.ofBijective (q).hom (framedBijective I c h U b)

def inverseGraded : normalHomogeneous J →+*ᵍ gradedPiece A M where
  __ := (framedEquiv I c h U b).symm.toRingHom
  map_mem := by
    intro n v hv
    obtain ⟨x,hx,h1⟩ := liftNormalPiece I c h U b n v hv
    change (framedEquiv I c h U b).symm v ∈ _
    change framedEquiv I c h U b x = v at h1
    rw [←h1,RingEquiv.symm_apply_apply]
    exact hx

theorem inverse_preserves_piece
    {B D σ τ : Type u} [CommRing B] [CommRing D] [SetLike σ B] [AddSubmonoidClass σ B]
    [SetLike τ D] [AddSubmonoidClass τ D] {G : ℕ → σ} {H : ℕ → τ}
    [GradedRing G] [GradedRing H] (e : B ≃+* D) (g : H →+*ᵍ G)
    (hg : ∀ y, g y = e.symm y) (n : ℕ) (x : B) (hx : x ∈ G n) : e x ∈ H n := by
  have h1 := g.map_directSumDecompose (x := e x) (i := n)
  rw [hg,hg,RingEquiv.symm_apply_apply,DirectSum.decompose_of_mem_same _ hx] at h1
  have he : (DirectSum.decompose H (e x) n).val = e x := e.symm_apply_eq.mp h1
  exact he ▸ (DirectSum.decompose H (e x) n).prop

/-- The actual geometric comparison commutes with every homogeneous component,
before adding the additional degree-one coordinate. -/
def regularChartGraded : gradedPiece A M →+*ᵍ normalHomogeneous J where
  __ := (q).hom
  map_mem := by
    intro n x hx
    exact inverse_preserves_piece (G := gradedPiece A M) (H := normalHomogeneous J)
      (framedEquiv I c h U b) (inverseGraded I c h U b) (fun _ ↦ rfl) n x hx

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
