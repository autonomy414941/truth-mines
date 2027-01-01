/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineMapZeroBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveQuotientHyperplane
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeQuotientTwist
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundle

/-! # The intrinsic section cutting out a quotient projective bundle

The universal quotient π*E → O(1) evaluates the inclusion of the kernel
line L. Its zero ideal, a priori defined with an arbitrary tensor inverse
of π*L, agrees on every chart with the homogeneous projective ideal. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SchemeLineInverse
theorem generatesLine_iso {Y : Scheme.{u}} {L N : Y.Modules} (e : L ≅ N)
    (v : Γ(L,⊤)) (hv : GeneratesLine v) : GeneratesLine (e.hom.app ⊤ v) := by
  intro U a
  have H := hv U (openFramePostcompose e.symm a)
  rw [openFrameEquiv_postcompose] at H
  rw [←hom_on_restricted_section e.hom]
  exact H

theorem generatesLine_pulledFrame {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens}
    (a : OpenModuleFrame M U) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    GeneratesLine (pullSections f U ⊤ h (openFrameEquiv a le_rfl 1)) := by
  intro W c
  change IsUnit ((openFrameEquiv c le_rfl).symm
    (((Scheme.Modules.pullback f).obj M).presheaf.map _ (restrictedPullGenerator f a ⊤ h)))
  rw [restrictedPullGenerator_res]
  exact pullFrameCoordinate_isUnit f a c W (le_top.trans h) le_rfl

theorem generatesLine_double {C P X : Scheme.{u}} (j : C ⟶ P) (π : P ⟶ X)
    {L : X.Modules} {U : X.Opens} (a : OpenModuleFrame L U) (h : ⊤ ≤ j ⁻¹ᵁ (π ⁻¹ᵁ U)) :
    GeneratesLine (pullSections j (π ⁻¹ᵁ U) ⊤ h (pullModuleSection π L U (openFrameEquiv a le_rfl 1))) := by
  let v := openFrameEquiv a (le_refl U) 1
  have H := generatesLine_iso ((Scheme.Modules.pullbackComp j π).symm.app L)
    (pullSections (j ≫ π) U ⊤ h v) (generatesLine_pulledFrame (j ≫ π) a h)
  change GeneratesLine (((Scheme.Modules.pullbackComp j π).inv.app L).app ⊤ (pullSections (j ≫ π) U ⊤ h v)) at H
  rw [pullSections_comp_inv j π L U (π ⁻¹ᵁ U) ⊤ le_rfl h,pullSections_full] at H
  exact H
end SchemeLineInverse

namespace Projectivization.Quotient
open Relative
variable {X : Scheme.{u}} (S : ShortComplex X.Modules) (h : S.ShortExact)
variable {e f : ℕ} (he : HasLocalFrames S.X₂ e) (hf : HasLocalFrames S.X₃ f)
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- The kernel line maps to the tautological quotient of E, without
choosing a splitting of the sequence on X. -/
abbrev hyperplaneMap :
    (Scheme.Modules.pullback (projection S.X₂ e he)).obj S.X₁ ⟶ twist S.X₂ e he 1 :=
  (Scheme.Modules.pullback (projection S.X₂ e he)).map S.f ≫ tautologicalQuotient S.X₂ e he

theorem hyperplaneMap_on_chart {U : X.Opens} (L : OpenModuleFrame S.X₁ U)
    (A : Index S.X₂ S.X₃ e f) (ha : A.tgt.val.val ≤ U)
    (hj : ⊤ ≤ (chartIn S.X₂ e he A.tgt) ⁻¹ᵁ (projection S.X₂ e he ⁻¹ᵁ A.tgt.val.val)) :
    let j := chartIn S.X₂ e he A.tgt
    let π := projection S.X₂ e he
    let T := twistOnChart S.X₂ e he 1 A.tgt
    let u := openFrameEquiv L ha 1
    let v := pullSections j (π ⁻¹ᵁ A.tgt.val.val) ⊤ hj (pullModuleSection π S.X₁ A.tgt.val.val u)
    T.hom.app ⊤ (((Scheme.Modules.pullback j).map (hyperplaneMap S he)).app ⊤ v) =
      ProjTwist.polynomialSection _ 1 (op ⊤) (degreeOne S.X₂ e A.tgt (equationVector S L ha)) := by
  dsimp only
  let j := chartIn S.X₂ e he A.tgt
  let π := projection S.X₂ e he
  let u := openFrameEquiv L ha 1
  change ((Scheme.Modules.pullback j).map ((Scheme.Modules.pullback π).map S.f ≫ tautologicalQuotient S.X₂ e he) ≫
    (twistOnChart S.X₂ e he 1 A.tgt).hom).app ⊤ _ = _
  rw [Functor.map_comp,Category.assoc,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
    pullSections_natural j,←pullModuleSection_natural]
  exact twistOnChart_quotient_restricted S.X₂ e he A.tgt (equationVector S L ha) ⊤ hj

variable [_root_.AlgebraicGeometry.IsNoetherian (projectivization S.X₂ e he)]

theorem hyperplaneIdeal_on_chart (hL : IsRankOneSchemeModule S.X₁)
    (D : SchemeLineInverse ((Scheme.Modules.pullback (projection S.X₂ e he)).obj S.X₁))
    {U : X.Opens} (L : OpenModuleFrame S.X₁ U) (A : Index S.X₂ S.X₃ e f) (ha : A.tgt.val.val ≤ U) :
    letI := h.epi_g
    (sectionZeroIdeal (isRankOneSchemeModule_tensor (twist_isLine S.X₂ e he 1) D.line)
      (D.mapSection (hyperplaneMap S he))).comap (chartIn S.X₂ e he A.tgt) =
        (chart he hf S.g A).ker := by
  let _ := h.epi_g
  let j := chartIn S.X₂ e he A.tgt
  have : _root_.AlgebraicGeometry.IsNoetherian (affineProjectivization (sectionRing S.X₂ e A.tgt) (sectionModule S.X₂ e A.tgt)) := noetherian_of_immersion j
  have : _root_.AlgebraicGeometry.IsNoetherian ((gluing S.X₂ e he).cover.X A.tgt) := noetherian_of_immersion j
  let π := projection S.X₂ e he
  let B := twist S.X₂ e he 1
  let T := twistOnChart S.X₂ e he 1 A.tgt
  let P := (Scheme.Modules.pullback π).obj S.X₁
  have hP := isRankOneSchemeModule_pullback π hL
  have hP' := isRankOneSchemeModule_pullback j hP
  let D' := schemeLineInverseOf hP'
  have hj : ⊤ ≤ j ⁻¹ᵁ (π ⁻¹ᵁ A.tgt.val.val) := by
    intro x _
    change j x ∈ (projection S.X₂ e he ⁻¹ᵁ A.tgt.val.val)
    rw [←chartRange]
    exact ⟨x,rfl⟩
  let v := pullSections j (π ⁻¹ᵁ A.tgt.val.val) ⊤ hj
    (pullModuleSection π S.X₁ A.tgt.val.val (openFrameEquiv L ha 1))
  have hv : SchemeLineInverse.GeneratesLine v := by
    have H := SchemeLineInverse.generatesLine_double j π (restrictOpenModuleFrame L ha) hj
    rw [openFrameEquiv_restrictFrame] at H
    exact H
  let β := (Scheme.Modules.pullback j).map (hyperplaneMap S he)
  let hB := twist_isLine S.X₂ e he 1
  let hB' := isRankOneSchemeModule_pullback j hB
  let pol := ProjTwist.isLine _ (degreeOne S.X₂ e A.tgt) (generator_cover _ _) 1
  rw [D.mapSection_zero_comap j D' (hyperplaneMap S he) hP hB,D'.mapSection_zero_of_generator β hP' hB' v hv,
    SchemeLineInverse.sectionIdeal_iso T hB' pol,hyperplaneMap_on_chart S he L A ha hj]
  exact chart_zero_ideal S h he hf L A ha

/-- For a short exact sequence with a line kernel, its quotient projective
bundle is cut out scheme-theoretically by the canonical section of
O(1) ⊗ π*L⁻¹. This equality retains all nilpotent structure. -/
theorem hyperplaneIdeal (hL : IsRankOneSchemeModule S.X₁)
    (D : SchemeLineInverse ((Scheme.Modules.pullback (projection S.X₂ e he)).obj S.X₁)) :
    letI := h.epi_g
    sectionZeroIdeal (isRankOneSchemeModule_tensor (twist_isLine S.X₂ e he 1) D.line)
      (D.mapSection (hyperplaneMap S he)) = (map he hf S.g).ker := by
  let _ := h.epi_g
  let P := projectivization S.X₂ e he
  let π := projection S.X₂ e he
  let I := sectionZeroIdeal (isRankOneSchemeModule_tensor (twist_isLine S.X₂ e he 1) D.line)
    (D.mapSection (hyperplaneMap S he))
  let J := (map he hf S.g).ker
  let frame (x : P) := pointFrame hL (π x)
  have chooseChart (x : P) : ∃ A : Index S.X₂ S.X₃ e f, π x ∈ A.tgt.val.val ∧ A.tgt.val.val ≤ (frame x).U := by
    obtain ⟨_,⟨A,rfl⟩,hA,hV⟩ := Opens.isBasis_iff_nbhd.mp (index_basis he hf) (mem_pointFrame hL (π x))
    exact ⟨A,hA,hV⟩
  let A (x : P) := (chooseChart x).choose
  let j (x : P) := chartIn S.X₂ e he (A x).tgt
  apply idealSheaf_eq_of_comap_cover (fun x : P ↦ (j x).opensRange) (fun x ↦ ⟨x,?_⟩) I J
  · intro x
    let a := A x
    let i := j x
    have hj : I.comap i = J.comap i :=
      (hyperplaneIdeal_on_chart S h he hf hL D (frame x).frame a (chooseChart x).choose_spec.2).trans
        (ker_comap_open_square _ _ _ _ (chart_cartesian he hf S.g a)).symm
    change I.comap i.opensRange.ι = J.comap i.opensRange.ι
    rw [← i.isoOpensRange_inv_comp,Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp,hj]
  · change x ∈ (chartIn S.X₂ e he (A x).tgt).opensRange
    rw [chartRange]
    exact (chooseChart x).choose_spec.1

end Projectivization.Quotient
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
