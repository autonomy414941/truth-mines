/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ReesTwistDiagram
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveHyperplaneChern
public import Mathlib.Topology.Sets.OpenCover
public import TruthMines.Core.AlgebraicGeometry.Blowup.Functorial
public import TruthMines.Core.Geometry.EtaleMotives.ProperCurvePrincipalDegree
public import TruthMines.Core.Geometry.EtaleMotives.PointCycleExpansion

/-! # Integrality of the blowup of an integral scheme outside a proper closed centre -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TruthMines.Core.Geometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
open scoped TruthMines.Core.AlgebraicGeometry.Blowup

theorem overAffine_integral {R : Type u} [CommRing R] [IsDomain R] (I : Ideal R) (h : I ≠ ⊥) :
    IsIntegral (overAffine I) := by
  obtain ⟨a,ha,hn⟩ := I.ne_bot_iff.mp h
  let b : I := ⟨a,ha⟩
  apply ProjTwist.integral_of_positive_form (reesPiece I) Nat.zero_lt_one ⟨parameter I b,parameter_mem I b⟩
  intro he
  apply hn
  have h := congrArg (fun z : reesAlgebra I ↦ z.val.coeff 1) he
  simpa [parameter,reesMonomial,b] using h

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)
local notation "η" => genericPoint X
private abbrev Good := {U : X.affineOpens // Nonempty U.val}
private theorem on_nonempty_chart (hI : η ∉ I.support) (U : Good (X := X)) :
    IsIntegral (overAffine (I.ideal U.val)) := by
  have : Nonempty U.val.val := U.prop
  have : IsDomain Γ(X,U.val.val) := IsIntegral.component_integral _
  apply overAffine_integral
  intro hz
  apply hI
  have he := nonemptyPointGenericOpen U.val.val U.prop
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem he,hz,X.mem_zeroLocus_iff]
  intro a ha
  have ha' : a = 0 := ha
  subst a
  simp

omit [IsIntegral X] in
private theorem chart_range (U : X.affineOpens) :
    (reesChartIn I U).opensRange = projection I ⁻¹ᵁ U.val :=
  ((relativeReesData I).toBase_preimage_eq_opensRange_ι U).symm.trans
    (congrArg (fun A : X.Opens ↦ projection I ⁻¹ᵁ A) (Scheme.Opens.opensRange_ι U.val))

private def integralChartCover : (scheme I).OpenCover where
  I₀ := Good (X := X)
  X U := overAffine (I.ideal U.val)
  f U := reesChartIn I U.val
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,inferInstance⟩
    obtain ⟨A,hA,hx,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show projection I x ∈ (⊤ : X.Opens) from trivial)
    refine ⟨⟨⟨A,hA⟩,⟨⟨projection I x,hx⟩⟩⟩,?_⟩
    change x ∈ (reesChartIn I ⟨A,hA⟩).opensRange
    rw [chart_range]; exact hx

private theorem integral_overlap (hI : η ∉ I.support) (U V : Good (X := X)) :
    ¬Disjoint (reesChartIn I U.val).opensRange (reesChartIn I V.val).opensRange := by
  have hx : η ∈ U.val.val ⊓ V.val.val :=
    ⟨nonemptyPointGenericOpen _ U.prop,nonemptyPointGenericOpen _ V.prop⟩
  obtain ⟨A,hA,ha,hAV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  let W : Good (X := X) := ⟨⟨A,hA⟩,⟨⟨η,ha⟩⟩⟩
  let T := overAffine (I.ideal W.val)
  let z : T := (on_nonempty_chart I hI W).nonempty.some
  let b := reesChartIn I W.val z
  have hz : projection I b ∈ A := (chart_range I W.val).le ⟨z,rfl⟩
  have hUV := hAV hz
  intro hd
  rw [chart_range,chart_range] at hd
  exact hd.le_bot (show b ∈ (projection I ⁻¹ᵁ U.val.val) ⊓ (projection I ⁻¹ᵁ V.val.val) from ⟨hUV.1,hUV.2⟩)

/-- A blowup along an arbitrary closed subscheme missing the generic point is
integral. No regularity or purity of the centre, and no Noetherian hypothesis,
is used. -/
theorem integral_of_generic_outside (hI : η ∉ I.support) : IsIntegral (scheme I) := by
  let C := integralChartCover I
  have h (i : C.I₀) : IsIntegral (C.X i) := on_nonempty_chart I hI i
  have (i : C.I₀) : IsReduced (C.X i) := @isReduced_of_isIntegral _ (h i)
  have : IsReduced (scheme I) := IsReduced.of_openCover _ C
  have : PreirreducibleSpace (scheme I) := by
    apply PreirreducibleSpace.of_isOpenCover _ C.isOpenCover_opensRange
    · intro i
      have : IrreducibleSpace (C.X i) := @irreducibleSpace_of_isIntegral _ (h i)
      exact (C.f i).isoOpensRange.hom.surjective.preirreducibleSpace (C.f i).isoOpensRange.hom.continuous
    · intro i j _; exact integral_overlap I hI i j
  obtain ⟨A,hA,hη,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show η ∈ (⊤ : X.Opens) from trivial)
  let a : Good (X := X) := ⟨⟨A,hA⟩,⟨⟨η,hη⟩⟩⟩
  have : Nonempty (scheme I) := (h a).nonempty.map (C.f a)
  have : IrreducibleSpace (scheme I) := ⟨this⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _
open ChowPush

/-- The generic point and multiplicity of a blowup outside the center are the
original generic point and degree one, including over imperfect fields. -/
theorem projection_generic_degree (hI : η ∉ I.support) :
    letI := integral_of_generic_outside I hI
    projection I (genericPoint (scheme I)) = η ∧
      (projection I).residueDegree (genericPoint (scheme I)) = 1 := by
  let := integral_of_generic_outside I hI
  let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
  let : Nonempty U := ⟨⟨η,hI⟩⟩
  let : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  let p := projection I
  let a := pullback.fst p U.ι
  let b := pullback.snd p U.ι
  let : IsIso b := isIso_off_center I U (fun z ↦ z.prop)
  let : Nonempty (pullback p U.ι : Scheme.{u}) := ⟨inv b (⟨η,hI⟩ : U)⟩
  let : IsIntegral (pullback p U.ι) := isIntegral_of_isOpenImmersion a
  let z := genericPoint (pullback p U.ι : Scheme.{u})
  have sq : a ≫ p = b ≫ U.ι := pullback.condition
  have hz : a z = genericPoint (scheme I) := genericPoint_eq_of_isOpenImmersion a
  have hg : b z = genericPoint U := genericPoint_eq_of_isOpenImmersion b
  have he := congrArg (fun g : pullback p U.ι ⟶ X ↦ g z) sq
  change p (a z) = U.ι (b z) at he
  have hd := congrArg (fun g : pullback p U.ι ⟶ X ↦ g.residueDegree z) sq
  rw [scheme_residueDegree_comp,scheme_residueDegree_comp,residueDegree_of_surjective_stalk a,
    residueDegree_of_surjective_stalk b,residueDegree_of_surjective_stalk U.ι,mul_one,mul_one,hz] at hd
  exact ⟨by simpa only [hz,hg,genericPoint_eq_of_isOpenImmersion] using he,hd⟩

/-- On underlying integral cycles a blowup at a nowhere-generic centre is
birational of degree one; the Chow quotient is not needed. -/
theorem projection_push_fundamental {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian (scheme I)]
    (hI : η ∉ I.support) (hp : IsProper (projection I)) :
    overPush (projection I) s (fundamentalCycle (scheme I)) = fundamentalCycle X := by
  let := integral_of_generic_outside I hI
  obtain ⟨he,hd⟩ := projection_generic_degree I hI
  rw [fundamentalCycle_eq_pointBasisOne,fundamentalCycle_eq_pointBasisOne]
  change nativePushHom _ _ _ _ = _
  rw [push_pointBasisOne,field_mapCoeff_eq_residueDegree,hd,he,one_smul]
omit [IsIntegral X] in
/-- Over a point outside the centre the fibre contains at most one point. -/
theorem projection_inj_outside {x y : scheme I} (e : projection I x = projection I y)
    (hx : projection I x ∉ I.support) : x = y := by
  let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
  let p := projection I
  let a := pullback.fst p U.ι
  let b := pullback.snd p U.ι
  let : IsIso b := isIso_off_center I U (fun z ↦ z.prop)
  have hr : Set.range a = p ⁻¹' Set.range U.ι :=
    range_of_pullback_square (IsPullback.of_hasPullback p U.ι)
  have aa : x ∈ Set.range a := hr.ge ⟨⟨p x,hx⟩,rfl⟩
  have bb : y ∈ Set.range a := hr.ge ⟨⟨p y,e ▸ hx⟩,rfl⟩
  obtain ⟨x,rfl⟩ := aa
  obtain ⟨y,rfl⟩ := bb
  apply congrArg a
  apply b.injective
  apply U.ι.isOpenEmbedding.injective
  have w (z : (pullback p U.ι : Scheme.{u})) : p (a z) = U.ι (b z) :=
    congrArg (fun g : pullback p U.ι ⟶ X ↦ g z) pullback.condition
  exact (w x).symm.trans (e.trans (w y))
end TruthMines.Core.AlgebraicGeometry.Blowup
end
