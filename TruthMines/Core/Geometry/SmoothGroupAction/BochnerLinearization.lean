/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.SmoothGroupAction.AveragedChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Bochner's linearization theorem

For a smooth action of an arbitrary compact Lie group on a finite-dimensional
smooth real manifold, a fixed point has an invariant smooth coordinate
neighborhood equivariantly diffeomorphic to an invariant neighborhood of zero
in its actual tangent representation. The coordinate map is normalized to
have identity derivative in the native chart.

Reference: Duistermaat and Kolk, *Lie Groups*, §2.2 ("Bochner's Linearization
Theorem"); S. Bochner, "Compact Groups of Differentiable Transformations",
*Annals of Mathematics* 46 (1945), 372–381.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.SmoothGroupAction

variable {G M E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [ChartedSpace F G] [hG : IsManifold (𝓘(ℝ,F)) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M]
  [MulAction G M] [hAct : ContMDiffSMul (𝓘(ℝ,F)) (𝓘(ℝ,E)) ∞ G M]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] hG in
include hAct in
/-- The actual derivative at a fixed point is invertible, with the derivative
of the inverse group element giving its inverse. -/
theorem fixedPointDerivative_isInvertible (p : M) (hfix : ∀ g : G, g • p = p) (g : G) :
    (fixedPointDerivative (E:=E) p g).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=fixedPointDerivative (E:=E) p g⁻¹)
  · rw [← fixedPointDerivative_mul (F:=F) p hfix g g⁻¹,mul_inv_cancel,
      fixedPointDerivative_one (F:=F) p hfix]
  · rw [← fixedPointDerivative_mul (F:=F) p hfix g⁻¹ g,inv_mul_cancel,
      fixedPointDerivative_one (F:=F) p hfix]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] hG in
include hAct in
/-- The actual tangent representation of the compact group at its fixed point,
as a homomorphism into the unit group of the continuous endomorphisms. -/
def fixedPointRepresentation (p : M) (hfix : ∀ g : G, g • p = p) :
    G →* (E →L[ℝ] E)ˣ where
  toFun g := {
    val := fixedPointDerivative (E:=E) p g
    inv := fixedPointDerivative (E:=E) p g⁻¹
    val_inv := by
      change (fixedPointDerivative (E:=E) p g).comp (fixedPointDerivative p g⁻¹) =
        ContinuousLinearMap.id ℝ E
      rw [← fixedPointDerivative_mul (F:=F) p hfix g g⁻¹,mul_inv_cancel,
        fixedPointDerivative_one (F:=F) p hfix]
    inv_val := by
      change (fixedPointDerivative (E:=E) p g⁻¹).comp (fixedPointDerivative p g) =
        ContinuousLinearMap.id ℝ E
      rw [← fixedPointDerivative_mul (F:=F) p hfix g⁻¹ g,inv_mul_cancel,
        fixedPointDerivative_one (F:=F) p hfix] }
  map_one' := Units.ext (fixedPointDerivative_one (E:=E) (F:=F) p hfix)
  map_mul' g h := by
    apply Units.ext
    exact fixedPointDerivative_mul (E:=E) (F:=F) p hfix g h

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] hG in
include hAct in
@[simp] theorem fixedPointRepresentation_coe (p : M) (hfix : ∀ g : G, g • p = p) (g : G) :
    ((fixedPointRepresentation (E:=E) (F:=F) p hfix g : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
      fixedPointDerivative p g := rfl

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] hG [IsManifold (𝓘(ℝ,E)) ∞ M] in
include hAct in
/-- Identification of the chart derivative with the native manifold derivative,
including the model-space identifications of its tangent spaces. -/
theorem mfderiv_fixedPoint (p : M) (hfix : ∀ g : G, g • p = p) (g : G) :
    mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (fun x : M => g • x) p =
      (tangentSpaceCastModel (𝓘(ℝ,E)) (g • p)).symm ∘L
        (fixedPointDerivative (E:=E) p g) ∘L tangentSpaceCastModel (𝓘(ℝ,E)) p := by
  have hd : MDifferentiableAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) (fun x : M => g • x) p :=
    (ContMDiffSMul.contMDiff_const_smul (I:=𝓘(ℝ,F)) (I':=𝓘(ℝ,E)) (n:=∞) g).mdifferentiable
      (by simp) p
  rw [mfderiv,ite_eq_left hd]
  simp only [writtenInExtChartAt,hfix g,extChartAt_coe,extChartAt_coe_symm,
    modelWithCornersSelf_coe,Function.id_comp,Set.range_id,fderivWithin_univ]
  rfl

omit [T2Space G] in
include hAct hG in
/-- Bochner's linearization theorem for actual smooth compact Lie group
actions, with smooth inverse, invariant source and target, and the
differentiated action on the model vector space. No invariant metric,
slice, or local conjugacy is assumed. -/
theorem bochner_linearization (p : M) (hfix : ∀ g : G, g • p = p) :
    ∃ e : OpenPartialHomeomorph M E,
      p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e e.source ∧
      ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e.symm e.target ∧
      (∀ g : G, MapsTo (fun x : M => g • x) e.source e.source) ∧
      (∀ g : G, MapsTo (fixedPointDerivative (E:=E) p g) e.target e.target) ∧
      (∀ (g : G) ⦃x : M⦄, x ∈ e.source →
        e (g • x) = fixedPointDerivative (E:=E) p g (e x)) ∧
      HasFDerivAt (fun u : E => e ((chartAt E p).symm u))
        (ContinuousLinearMap.id ℝ E) (chartAt E p p) := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure
    (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts G)
  let _ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let _ : Measure.IsMulLeftInvariant μ := inferInstanceAs
    (Measure.IsMulLeftInvariant (Measure.haarMeasure _))
  let _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul
    (I:=𝓘(ℝ,F)) (I':=𝓘(ℝ,E)) ∞
  let U := chartActionDomain (E:=E) G p
  let u₀ := chartAt E p p
  let φ := averagedChart μ (E:=E) p
  have hU : IsOpen U := chartActionDomain_open p
  have hu₀ : u₀ ∈ U := chartActionDomain_mem_fixed p hfix
  have hφ : ContDiffOn ℝ ∞ φ U := (smooth_averagedChart (F:=F) μ p hfix).1
  have hzero : φ u₀ = 0 := averagedChart_at_fixed μ p hfix
  have hd : HasFDerivAt φ (ContinuousLinearMap.id ℝ E) u₀ :=
    hasFDerivAt_averagedChart_fixed (F:=F) μ p hfix
  have hd' : HasFDerivAt φ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) u₀ := hd
  let ψ := (hφ.contDiffAt (hU.mem_nhds hu₀)).toOpenPartialHomeomorph φ hd' (by simp)
  have hψ₀ : u₀ ∈ ψ.source :=
    (hφ.contDiffAt (hU.mem_nhds hu₀)).mem_toOpenPartialHomeomorph_source hd' (by simp)
  let W := U ∩ {u : E | (fderiv ℝ φ u).IsInvertible}
  have hW : IsOpen W :=
    (hφ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hw₀ : u₀ ∈ W := by
    refine ⟨hu₀,?_⟩
    change (fderiv ℝ φ u₀).IsInvertible
    rw [hd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv (f:=ContinuousLinearEquiv.refl ℝ E)
  let ψ' := ψ.restrOpen W hW
  have hψ'₀ : u₀ ∈ ψ'.source := ⟨hψ₀,hw₀⟩
  have hforward : ContDiffOn ℝ ∞ ψ' ψ'.source :=
    hφ.mono (fun u hu => hu.2.1)
  have hinverse : ContDiffOn ℝ ∞ ψ'.symm ψ'.target := by
    intro y hy
    have hx : ψ'.symm y ∈ ψ'.source := ψ'.map_target hy
    obtain ⟨L,hL⟩ := hx.2.2
    have hcd : ContDiffAt ℝ ∞ φ (ψ'.symm y) := hφ.contDiffAt (hU.mem_nhds hx.2.1)
    have hD : HasFDerivAt φ (L : E →L[ℝ] E) (ψ'.symm y) := by
      rw [hL]
      exact (hcd.differentiableAt (by simp)).hasFDerivAt
    exact (ψ'.contDiffAt_symm hy hD hcd).contDiffWithinAt
  let c := chartAt E p
  let e₀ := c.trans ψ'
  have hp₀ : p ∈ e₀.source := ⟨mem_chart_source E p,hψ'₀⟩
  have hfor₀ : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e₀ e₀.source :=
    hforward.contMDiffOn.comp
      ((contMDiffOn_chart (I:=𝓘(ℝ,E)) (n:=∞) (x:=p)).mono (fun x hx => hx.1))
      (fun x hx => hx.2)
  have hinv₀ : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e₀.symm e₀.target :=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (n:=∞) (x:=p)).comp
      (hinverse.contMDiffOn.mono (fun y hy => hy.1)) (fun y hy => hy.2)
  let V := invariantCore G e₀.source
  have hV : IsOpen V := isOpen_invariantCore G e₀.open_source
  have hpV : p ∈ V := fixed_mem_invariantCore G hp₀ hfix
  let e := e₀.restrOpen V hV
  have hsV : e.source = V := inter_eq_right.mpr (invariantCore_subset G _)
  have hpe : p ∈ e.source := hsV.symm ▸ hpV
  have hfor : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e e.source :=
    hfor₀.mono (fun x hx => hx.1)
  have hinv : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e.symm e.target :=
    hinv₀.mono (fun y hy => hy.1)
  have hsource (g : G) : MapsTo (fun x : M => g • x) e.source e.source := by
    intro x hx
    rw [hsV] at hx ⊢
    exact smul_mem_invariantCore G hx g
  have heq (g : G) (x : M) (hx : x ∈ e.source) :
      e (g • x) = fixedPointDerivative (E:=E) p g (e x) := by
    have hxs : x ∈ e₀.source := hx.1
    have hxu : c x ∈ U := hxs.2.2.1
    have he := averagedChart_equivariant (F:=F) μ p hfix g hxu
    rw [chartAction,c.left_inv hxs.1] at he
    exact he
  refine ⟨e,hpe,hzero,hfor,hinv,hsource,?_,fun g x hx => heq g x hx,?_⟩
  · intro g y hy
    have hx := e.map_target hy
    have hm := e.map_source (hsource g hx)
    rw [heq g (e.symm y) hx,e.right_inv hy] at hm
    exact hm
  · have he : (fun u => e (c.symm u)) =ᶠ[𝓝 u₀] φ := by
      filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source E p))] with u hu
      change φ (c (c.symm u)) = φ u
      rw [c.right_inv hu]
    exact hd.congr_of_eventuallyEq he

end TruthMines.Core.Geometry.SmoothGroupAction
