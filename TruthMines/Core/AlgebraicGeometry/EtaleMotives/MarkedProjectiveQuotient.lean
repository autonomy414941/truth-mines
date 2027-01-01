/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveQuotientPolarization

/-! # The marked universal line of a quotient projectivization

On P(F), both marked lines receive the same pulled sections of E. On
common affine frames the comparison is the homogeneous map of the quotient.
Faithfulness on the cover and the two effective epimorphisms then identify
the actual line bundles globally. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
open Relative
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (q : E ⟶ F) [Epi q]
variable [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem hom_ext_double {C P X : Scheme.{u}} (j : C ⟶ P) (π : P ⟶ X)
    {E : X.Modules} {N : C.Modules} {B U : X.Opens} {d : ℕ}
    (b : OpenVectorFrame E B d) (hb : U ≤ B) (hj : ⊤ ≤ j ⁻¹ᵁ (π ⁻¹ᵁ U))
    (m n : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback π).obj E) ⟶ N)
    (hh : ∀ W (v : Γ(E,U)), m.app W (pullSections j _ W (le_top.trans hj) (pullModuleSection π E U v)) =
      n.app W (pullSections j _ W (le_top.trans hj) (pullModuleSection π E U v))) : m = n := by
  apply (cancel_epi ((Scheme.Modules.pullbackComp j π).inv.app E)).mp
  apply hom_ext_on_frame_sections (j ≫ π) b hb hj
  intro W v
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  rw [pullSections_comp_inv j π E U (π ⁻¹ᵁ U) W le_rfl (le_top.trans hj),pullSections_full]
  exact hh W v

private theorem target_generator (U : X.Opens) (v : Γ(E,U)) :
    let γ := map he hf q
    let π := projection F f hf
    let ρ := projection E e he
    ∀ hb : π ⁻¹ᵁ U ≤ γ ⁻¹ᵁ (ρ ⁻¹ᵁ U),
    (targetQuotient he hf q).app (π ⁻¹ᵁ U) (pullModuleSection π E U v) =
      pullSections γ (ρ ⁻¹ᵁ U) (π ⁻¹ᵁ U) hb
        ((tautologicalQuotient E e he).app (ρ ⁻¹ᵁ U) (pullModuleSection ρ E U v)) := by
  dsimp only
  intro hb
  let γ := map he hf q
  let π := projection F f hf
  let ρ := projection E e he
  have h0 : ((Scheme.Modules.pullbackCongr (map_over he hf q).symm).hom.app E).app (π ⁻¹ᵁ U) (pullModuleSection π E U v) =
      pullSections (γ ≫ ρ) U (π ⁻¹ᵁ U) hb v := by
    exact (pullSections_full π E U v) ▸ pullSections_congr (map_over he hf q).symm E U (π ⁻¹ᵁ U) le_rfl hb v
  simp only [targetQuotient,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  rw [h0,pullSections_comp_inv γ ρ E U (ρ ⁻¹ᵁ U) (π ⁻¹ᵁ U) le_rfl hb,pullSections_full]
  exact pullSections_natural γ (tautologicalQuotient E e he) (ρ ⁻¹ᵁ U) (π ⁻¹ᵁ U) hb (pullModuleSection ρ E U v)

theorem comparison_on_chart (A : Index E F e f) :
    (Scheme.Modules.pullback (chartIn F f hf A.src)).map (targetQuotient he hf q) ≫ (localPolarization he hf q 1 A).hom =
    (Scheme.Modules.pullback (chartIn F f hf A.src)).map (sourceQuotient hf q) := by
  let γ := map he hf q
  let π := projection F f hf
  let ρ := projection E e he
  let j := chartIn F f hf A.src
  let i := chartIn E e he A.tgt
  let a := chart he hf q A
  let U := A.tgt.val.val
  let B := ρ ⁻¹ᵁ U
  let P := π ⁻¹ᵁ U
  let J := i ⁻¹ᵁ B
  let ty := twistOnChart E e he 1 A.tgt
  let tx := twistOnChart F f hf 1 A.src
  let qy := tautologicalQuotient E e he
  let qx := tautologicalQuotient F f hf
  let k := (ChartPath.pathIso j γ a i (map_on_chart he hf q A)).hom.app (twist E e he 1)
  have hj : ⊤ ≤ j ⁻¹ᵁ P := by
    intro x _
    change j x ∈ (projection F f hf ⁻¹ᵁ A.src.val.val)
    rw [← chartRange]
    exact ⟨x,rfl⟩
  have hb : P ≤ γ ⁻¹ᵁ B := by
    change π ⁻¹ᵁ U ≤ (γ ≫ ρ) ⁻¹ᵁ U
    rw [show γ ≫ ρ = π from map_over he hf q]
  have ha : ⊤ ≤ a ⁻¹ᵁ J := by
    intro x _
    change i (a x) ∈ B
    rw [←show γ (j x) = i (a x) from congrArg (fun m : _ ⟶ projectivization E e he ↦ m x) (map_on_chart he hf q A)]
    exact hb (hj (Opens.mem_top x))
  apply (cancel_mono tx.hom).mp
  change ((_ ≫ k ≫ (Scheme.Modules.pullback a).map ty.hom ≫ (chartTwist he hf q 1 A).hom ≫ tx.inv) ≫ tx.hom) = _
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply hom_ext_double j π A.tgt.property.choose_spec.2.some A.tgt.property.choose_spec.1 hj
  intro W v
  let w : W ≤ j ⁻¹ᵁ P := le_top.trans hj
  let t : W ≤ a ⁻¹ᵁ J := le_top.trans ha
  let n := pullModuleSection π E U v
  let n' := pullModuleSection ρ E U v
  let yy := qy.app B n'
  have hy : ty.hom.app J (pullSections i B J le_rfl yy) = ProjTwist.polynomialSection _ 1 (op J) (degreeOne E e A.tgt v) := by
    rw [←pullSections_natural i qy B J le_rfl n']
    exact twistOnChart_quotient_restricted E e he A.tgt v J le_rfl
  have hx : ((Scheme.Modules.pullback j).map (sourceQuotient hf q) ≫ tx.hom).app W
      (pullSections j P W w n) =
        ProjTwist.polynomialSection _ 1 (op W) (degreeOne F f A.src (sections q U v)) := by
    change (((Scheme.Modules.pullback j).map ((Scheme.Modules.pullback π).map q ≫ qx)) ≫ tx.hom).app W _ = _
    rw [Functor.map_comp,Category.assoc,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
      pullSections_natural j,←pullModuleSection_natural]
    exact twistOnChart_quotient_restricted F f hf A.src (sections q U v) W w
  apply Eq.trans _ hx.symm
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  have hh0 := pullSections_natural j (targetQuotient he hf q) P W w n
  have hh1 := target_generator he hf q U v hb
  change (targetQuotient he hf q).app P n = pullSections γ B P hb yy at hh1
  rw [hh1] at hh0
  change (chartTwist he hf q 1 A).hom.app W (((Scheme.Modules.pullback a).map ty.hom).app W
    (k.app W (((Scheme.Modules.pullback j).map (targetQuotient he hf q)).app W (pullSections j P W w n)))) = _
  rw [hh0]
  have hh := pullSections_square j γ a i (map_on_chart he hf q A) (twist E e he 1) B P J W hb le_rfl w t yy
  change k.app W _ = _ at hh
  rw [hh,pullSections_natural a ty.hom J W t,hy]
  exact chartTwist_generator he hf q A J W t v

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
