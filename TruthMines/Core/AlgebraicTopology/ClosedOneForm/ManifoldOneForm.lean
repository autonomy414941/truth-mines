/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TruthMines.Core.AlgebraicTopology.ClosedOneForm.LocallyExact
public import TruthMines.Core.AlgebraicTopology.ClosedOneForm.PoincareLemma
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothForm

/-!
# Closed 1-Forms, Local Exactness, Line Integrals, and Periods on Smooth Manifolds

This module develops closed and exact `1`-forms on boundaryless smooth manifolds modeled on
arbitrary real normed spaces (J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218,
Springer, 2013, Chapter 11: Theorem 11.39, Theorem 11.42, Corollary 11.50).

A `1`-form (covector field) on a boundaryless manifold `M` with model `I : ModelWithCorners ℝ E H`
(`[I.Boundaryless]`) is represented directly as a dependent section
`ω : (x : M) → TangentSpace I x →L[ℝ] ℝ`, matching the exact codomain of Mathlib's
`mfderiv I 𝓘(ℝ, ℝ) f x`. This covector-field presentation handles arbitrary boundaryless models `I`
and finite regularity `C^n` (`1 ≤ n ≤ ∞`). When `I = 𝓘(ℝ, E)` and `n = ∞`, Section
`SmoothFormBridge` establishes the canonical equivalence with `TruthMines.Core.AlgebraicGeometry.Hodge`'s
`CoefficientFormField E M ℝ 1`, `chartForm`, `coefficientSmoothFormSubmodule E M ℝ 1`, and
`CoefficientSmoothForm.exteriorDerivative`.

## Main Definitions and Results

* `chartOneForm`: pullback `(extChartAt I p)⁻¹* ω : E → (E →L[ℝ] ℝ)` of a `1`-form into a chart.
* `IsSmoothOneForm` and `IsClosedOneForm`: chart-independent smoothness (`C^n`) and closedness
  (`dω = 0`, bridged to Mathlib's `extDeriv` and verified chart-independent via `extDeriv_pullback`).
* `isClosedOneForm_of_hasMFDerivAt`: every exact `C¹` `1`-form on `M` is closed.
* `exists_localPrimitive_of_isClosedOneForm` and `exists_smooth_localPrimitive_of_isClosedOneForm`:
  **Local Exactness of Closed `1`-Forms** (Lee, Corollary 11.50) via coordinate balls and the
  star-shaped Poincaré lemma.
* `manifoldLocallyExactSystem` and `manifoldPathIntegral`: canonical line integral of a closed
  `1`-form along any continuous path `γ : Path a b`, homotopy invariance, and agreement with
  `∫ t in 0..1, ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))` along `C¹` curves
  (`manifoldPathIntegral_eq_integral`), plus the **Fundamental Theorem for Line Integrals**
  (`integral_mfderiv_comp_eq_sub`, Lee, Theorem 11.39).
* `manifoldPeriodHom` and `manifoldPeriodHomAb`: the period homomorphism
  `FundamentalGroup M x₀ →* Multiplicative ℝ` factoring through `Abelianization`.
* `isExact_iff_periodHom_eq_one` and `isExact_iff_pathIndependent`: **Exactness Criterion**
  (Lee, Theorem 11.42): on a path-connected boundaryless smooth manifold `M`, a smooth closed
  `1`-form is globally exact if and only if all of its periods vanish.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.ClosedOneForm

open Filter MeasureTheory Set
open scoped Manifold Topology

section ManifoldDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Coordinate pullback of a `1`-form `ω : (x : M) → TangentSpace I x →L[ℝ] ℝ` along the inverse
of the extended chart at `p : M` on a boundaryless manifold (`[I.Boundaryless]`). -/
noncomputable def chartOneForm (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (ω : (x : M) → TangentSpace I x →L[ℝ] ℝ) (p : M) (y : E) : E →L[ℝ] ℝ :=
  (ω ((extChartAt I p).symm y)).comp
    ((mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)

/-- A `1`-form `ω` on a boundaryless manifold `M` is `C^n` if its pullback into every extended
chart is `C^n` on the chart target. -/
def IsSmoothOneForm (I : ModelWithCorners ℝ E H) [I.Boundaryless] (n : WithTop ℕ∞)
    (ω : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ p : M, ContDiffOn ℝ n (chartOneForm I ω p) (extChartAt I p).target

/-- A `1`-form `ω` on a boundaryless manifold `M` is closed if its coordinate pullback in every
extended chart has vanishing exterior derivative `extDeriv`. Note that Mathlib's `extDeriv`
defaults to `0` at points where the coordinate pullback is not differentiable, so `IsClosedOneForm`
is mathematically meaningful alongside `IsSmoothOneForm I n ω` for `1 ≤ n`. -/
def IsClosedOneForm (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (ω : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ p : M, ∀ y ∈ (extChartAt I p).target, extDeriv (toAltOneForm (chartOneForm I ω p)) y = 0

lemma IsSmoothOneForm.of_le {n m : WithTop ℕ∞} {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I n ω) (hmn : m ≤ n) : IsSmoothOneForm I m ω :=
  fun p => (hω p).of_le hmn

end ManifoldDefs

section ManifoldCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

lemma mdifferentiableAt_extChartAt_symm_of_boundaryless {p : M} {y : E}
    (hy : y ∈ (extChartAt I p).target) :
    MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm y := by
  have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := p) hy
  rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h

lemma contMDiffAt_extChartAt_symm_of_boundaryless {p : M} {y : E}
    (hy : y ∈ (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, E) I (⊤ : ℕ∞) (extChartAt I p).symm y := by
  have h := contMDiffWithinAt_extChartAt_symm_target (I := I) (n := (⊤ : ℕ∞)) (x := p) hy
  exact h.contMDiffAt (extChartAt_target_mem_nhds' hy)

lemma mfderiv_extChartAt_symm_comp_mfderiv_extChartAt {p x : M}
    (hx : x ∈ (extChartAt I p).source) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x)).comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x) = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := p) hx
  rwa [I.range_eq_univ, mfderivWithin_univ] at h

omit [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] in
private lemma apply_tangentSpaceCast (ω : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    {x y : M} (h : x = y) (v : TangentSpace I x) :
    ω y (tangentSpaceCast I x y v) = ω x v := by
  subst h
  rfl

private lemma oneForm_comp_mfderiv_extChartAt_symm_comp_mfderiv_extChartAt
    (ω : (x : M) → TangentSpace I x →L[ℝ] ℝ) {p x : M}
    (hx : x ∈ (extChartAt I p).source) (v : TangentSpace I x) :
    ω ((extChartAt I p).symm (extChartAt I p x))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x v)) = ω x v := by
  have h1 : mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x v) = v :=
    congrArg (fun L => L v) (mfderiv_extChartAt_symm_comp_mfderiv_extChartAt hx)
  have hpt : (extChartAt I p).symm (extChartAt I p x) = x := (extChartAt I p).left_inv hx
  generalize hq : (extChartAt I p).symm (extChartAt I p x) = q at h1 hpt ⊢
  subst hpt
  exact congrArg (ω q) h1

omit [I.Boundaryless] in
lemma isOpen_extChartAt_preimage_ball (p : M) (r : ℝ) :
    IsOpen ((extChartAt I p).source ∩ (extChartAt I p) ⁻¹' Metric.ball (extChartAt I p p) r) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcont : ContinuousAt (extChartAt I p) x :=
    (contMDiffAt_extChartAt' (I := I) (n := (⊤ : ℕ∞)) (by simpa using hx.1)).continuousAt
  exact Filter.inter_mem ((isOpen_extChartAt_source p).mem_nhds hx.1)
    (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hx.2))

/-- Local chart-change formula for `chartOneForm`: on a neighborhood of any `y` in the overlap
of charts at `p` and `q`, `chartOneForm I ω p` is the pullback of `chartOneForm I ω q` along the
smooth transition map `φ = extChartAt I q ∘ (extChartAt I p).symm`. -/
lemma chartOneForm_eventuallyEq_pullback (ω : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    {p q : M} {y : E} (hy : y ∈ (extChartAt I p).target)
    (hq : (extChartAt I p).symm y ∈ (extChartAt I q).source) :
    chartOneForm I ω p =ᶠ[𝓝 y] fun z =>
      (chartOneForm I ω q (extChartAt I q ((extChartAt I p).symm z))).comp
        (fderiv ℝ (fun u => extChartAt I q ((extChartAt I p).symm u)) z) := by
  let cp := extChartAt I p
  let cq := extChartAt I q
  let φ : E → E := fun z => cq (cp.symm z)
  have hopen_p : IsOpen cp.target := isOpen_extChartAt_target p
  have hcont_symm : ContinuousAt cp.symm y :=
    (contMDiffAt_extChartAt_symm_of_boundaryless hy).continuousAt
  have hopen_q : IsOpen cq.source := isOpen_extChartAt_source q
  have hnhds : cp.target ∩ cp.symm ⁻¹' cq.source ∈ 𝓝 y :=
    Filter.inter_mem (hopen_p.mem_nhds hy) (hcont_symm.preimage_mem_nhds (hopen_q.mem_nhds hq))
  filter_upwards [hnhds] with z hz
  rcases hz with ⟨hzp, hzq⟩
  have hφz : φ z ∈ cq.target := cq.map_source hzq
  have hcont_z : ContinuousAt cp.symm z :=
    (contMDiffAt_extChartAt_symm_of_boundaryless hzp).continuousAt
  have hsymm_eq : cp.symm =ᶠ[𝓝 z] fun u => cq.symm (φ u) := by
    filter_upwards [hcont_z.preimage_mem_nhds (hopen_q.mem_nhds hzq)] with u hu
    exact (cq.left_inv hu).symm
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ z :=
    (mdifferentiableAt_extChartAt (I := I) (x := q) (by simpa [cq] using hzq)).comp z
      (mdifferentiableAt_extChartAt_symm_of_boundaryless hzp)
  have hcq_symm_mdiff : MDifferentiableAt 𝓘(ℝ, E) I cq.symm (φ z) :=
    mdifferentiableAt_extChartAt_symm_of_boundaryless hφz
  have hcomp_deriv : HasMFDerivAt 𝓘(ℝ, E) I (fun u => cq.symm (φ u)) z
      ((mfderiv 𝓘(ℝ, E) I cq.symm (φ z)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z)) :=
    hcq_symm_mdiff.hasMFDerivAt.comp z hφ_mdiff.hasMFDerivAt
  have hcp_mfderiv : mfderiv 𝓘(ℝ, E) I cp.symm z =
      (tangentSpaceCast I (cq.symm (φ z)) (cp.symm z)).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, E) I cq.symm (φ z)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z)) := by
    rw [hsymm_eq.mfderiv_eq, hcomp_deriv.mfderiv]
  have hpt : cq.symm (φ z) = cp.symm z := cq.left_inv hzq
  ext v
  simp only [chartOneForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hcp_mfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hφ_eval : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z ((NormedSpace.fromTangentSpace z).symm v) =
      (NormedSpace.fromTangentSpace (φ z)).symm (fderiv ℝ φ z v) := by
    rw [mfderiv_eq_fderiv]
    simp
  rw [hφ_eval]
  exact apply_tangentSpaceCast ω hpt _

/-- Smoothness of a `1`-form on `M` (for `n ≤ ∞`) can be checked at the center of every extended
chart. -/
theorem isSmoothOneForm_iff_contDiffAt {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞))
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsSmoothOneForm I n ω ↔
      ∀ p : M, ContDiffAt ℝ n (chartOneForm I ω p) (extChartAt I p p) := by
  constructor
  · intro h p
    exact (h p).contDiffAt (extChartAt_target_mem_nhds p)
  · intro h p y hy
    let q : M := (extChartAt I p).symm y
    have hq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
    have hev := chartOneForm_eventuallyEq_pullback ω hy hq
    let φ : E → E := fun z => extChartAt I q ((extChartAt I p).symm z)
    have hφ_sm : ContDiffAt ℝ (⊤ : ℕ∞) φ y := by
      have h1 : ContMDiffAt I 𝓘(ℝ, E) (⊤ : ℕ∞) (extChartAt I q) q := contMDiffAt_extChartAt
      have h2 : ContMDiffAt 𝓘(ℝ, E) I (⊤ : ℕ∞) (extChartAt I p).symm y :=
        contMDiffAt_extChartAt_symm_of_boundaryless hy
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp y h2)
    have hφy : φ y = extChartAt I q q := rfl
    have h1 : ContDiffAt ℝ n (fun z => chartOneForm I ω q (φ z)) y := by
      have hq_sm : ContDiffAt ℝ n (chartOneForm I ω q) (φ y) := hφy ▸ h q
      exact hq_sm.comp y (hφ_sm.of_le hn)
    have h2 : ContDiffAt ℝ n (fderiv ℝ φ) y := by
      have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ φ) y := hφ_sm.fderiv_right (by simp)
      exact hdf.of_le hn
    have hcomp : ContDiffAt ℝ n (fun z => (chartOneForm I ω q (φ z)).comp (fderiv ℝ φ z)) y :=
      (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E) (G := ℝ)).contDiff.contDiffAt.comp y
        (h1.prodMk h2)
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Closedness of a `C¹` `1`-form on `M` is chart-independent and can be checked at the center of
every extended chart (via Mathlib's `extDeriv_pullback`). -/
theorem isClosedOneForm_iff_at {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) :
    IsClosedOneForm I ω ↔
      ∀ p : M, extDeriv (toAltOneForm (chartOneForm I ω p)) (extChartAt I p p) = 0 := by
  constructor
  · intro h p
    exact h p (extChartAt I p p) (mem_extChartAt_target p)
  · intro h p y hy
    let q : M := (extChartAt I p).symm y
    have hq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
    have hev := chartOneForm_eventuallyEq_pullback ω hy hq
    let φ : E → E := fun z => extChartAt I q ((extChartAt I p).symm z)
    have hev_alt : toAltOneForm (chartOneForm I ω p) =ᶠ[𝓝 y] fun z =>
        (toAltOneForm (chartOneForm I ω q) (φ z)).compContinuousLinearMap (fderiv ℝ φ z) := by
      filter_upwards [hev] with z hz
      ext v
      change chartOneForm I ω p z (v 0) = _
      rw [hz]
      rfl
    rw [hev_alt.extDeriv_eq]
    have hφ_sm : ContDiffAt ℝ (⊤ : ℕ∞) φ y := by
      have h1 : ContMDiffAt I 𝓘(ℝ, E) (⊤ : ℕ∞) (extChartAt I q) q := contMDiffAt_extChartAt
      have h2 : ContMDiffAt 𝓘(ℝ, E) I (⊤ : ℕ∞) (extChartAt I p).symm y :=
        contMDiffAt_extChartAt_symm_of_boundaryless hy
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp y h2)
    have hωq_diff : DifferentiableAt ℝ (toAltOneForm (chartOneForm I ω q)) (φ y) := by
      have hd : DifferentiableAt ℝ (chartOneForm I ω q) (extChartAt I q q) :=
        ((hω q).contDiffAt (extChartAt_target_mem_nhds q)).differentiableAt one_ne_zero
      exact differentiableAt_toAltOneForm_iff.mpr hd
    rw [extDeriv_pullback hωq_diff (hφ_sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) (by simp)]
    have hzero : extDeriv (toAltOneForm (chartOneForm I ω q)) (φ y) = 0 := h q
    rw [hzero]
    ext v
    rfl

/-- Pullback of an exact `1`-form `df` into an extended chart equals the Fréchet derivative of
`f ∘ (extChartAt I p).symm`. -/
lemma chartOneForm_of_hasMFDerivAt {f : M → ℝ} {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {U : Set M} (hf : ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x))
    {p : M} {y : E} (hy : y ∈ (extChartAt I p).target)
    (hmem : (extChartAt I p).symm y ∈ U) :
    HasFDerivAt (fun z => f ((extChartAt I p).symm z)) (chartOneForm I ω p y) y := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) f ((extChartAt I p).symm y) (ω ((extChartAt I p).symm y)) :=
    hf _ hmem
  have h2 : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I p).symm y
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y) :=
    (mdifferentiableAt_extChartAt_symm_of_boundaryless hy).hasMFDerivAt
  have hcomp : HasFDerivAt (fun z => f ((extChartAt I p).symm z))
      ((ω ((extChartAt I p).symm y)).comp (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y)) y :=
    (h1.comp y h2).hasFDerivAt
  have hL : ((ω ((extChartAt I p).symm y)).comp (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y) :
      E →L[ℝ] ℝ) = chartOneForm I ω p y := by
    ext v
    rfl
  exact hL ▸ hcomp

/-- Converse to local exactness: every exact `C¹` `1`-form on a boundaryless smooth manifold is
closed. -/
theorem isClosedOneForm_of_hasMFDerivAt {f : M → ℝ} {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hf : ∀ x : M, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x))
    (hω : IsSmoothOneForm I 1 ω) :
    IsClosedOneForm I ω := by
  intro p y hy
  have hfd : ∀ z ∈ (extChartAt I p).target,
      HasFDerivAt (fun u => f ((extChartAt I p).symm u)) (chartOneForm I ω p z) z :=
    fun z hz => chartOneForm_of_hasMFDerivAt (fun x _ => hf x) hz (Set.mem_univ _)
  exact extDeriv_toAltOneForm_eq_zero_of_hasFDerivAt
    (Filter.eventually_of_mem (extChartAt_target_mem_nhds' hy) hfd)
    (((hω p).contDiffAt (extChartAt_target_mem_nhds' hy)).differentiableAt one_ne_zero)

/-- Any two local primitives of the same `1`-form on an open subset `U ⊆ M` differ by a locally
constant function on `U`. -/
theorem isLocallyConstant_sub_of_hasMFDerivAt {U : Set M} (hU : IsOpen U)
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ} {f₁ f₂ : M → ℝ}
    (hf₁ : ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f₁ x (ω x))
    (hf₂ : ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f₂ x (ω x)) :
    IsLocallyConstant (fun p : U => f₁ p.1 - f₂ p.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  let c := extChartAt I p.1
  have hcont_symm : ContinuousAt c.symm (c p.1) :=
    (contMDiffAt_extChartAt_symm_of_boundaryless (mem_extChartAt_target p.1)).continuousAt
  have hp_in_U : c.symm (c p.1) ∈ U := by
    rw [c.left_inv (mem_extChartAt_source p.1)]
    exact p.2
  have hnhds_y : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c p.1) :=
    Filter.inter_mem (extChartAt_target_mem_nhds p.1)
      (hcont_symm.preimage_mem_nhds (hU.mem_nhds hp_in_U))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds_y
  have hcont_c : ContinuousAt c p.1 :=
    (contMDiffAt_extChartAt (I := I) (n := (⊤ : ℕ∞)) (x := p.1)).continuousAt
  have hW_nhds : c.source ∩ c ⁻¹' Metric.ball (c p.1) r ∈ 𝓝 p.1 :=
    Filter.inter_mem (extChartAt_source_mem_nhds p.1)
      (hcont_c.preimage_mem_nhds (Metric.ball_mem_nhds (c p.1) hr))
  have hmem : (Subtype.val ⁻¹' (c.source ∩ c ⁻¹' Metric.ball (c p.1) r) : Set U) ∈ 𝓝 p :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW_nhds
  filter_upwards [hmem] with q hq
  have hfd1 : ∀ z ∈ Metric.ball (c p.1) r,
      HasFDerivAt (fun u => f₁ (c.symm u)) (chartOneForm I ω p.1 z) z :=
    fun z hz => chartOneForm_of_hasMFDerivAt hf₁ (hball hz).1 (hball hz).2
  have hfd2 : ∀ z ∈ Metric.ball (c p.1) r,
      HasFDerivAt (fun u => f₂ (c.symm u)) (chartOneForm I ω p.1 z) z :=
    fun z hz => chartOneForm_of_hasMFDerivAt hf₂ (hball hz).1 (hball hz).2
  have hlc := isLocallyConstant_sub_of_hasFDerivAt Metric.isOpen_ball hfd1 hfd2
  have hconn : IsPreconnected (Set.univ : Set (Metric.ball (c p.1) r)) :=
    (isPreconnected_iff_preconnectedSpace.mp (convex_ball (c p.1) r).isPreconnected).isPreconnected_univ
  have heq := hlc.apply_eq_of_isPreconnected hconn
    (Set.mem_univ ⟨c q.1, hq.2⟩) (Set.mem_univ ⟨c p.1, Metric.mem_ball_self hr⟩)
  dsimp only at heq
  rw [c.left_inv hq.1, c.left_inv (mem_extChartAt_source p.1)] at heq
  exact heq

/-- **Local Exactness of Closed `1`-Forms (Smooth Version)**
(J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Ch. 11, Corollary 11.50):
Every point `p` of a boundaryless smooth manifold `M` has an open path-connected neighborhood `U`
on which a smooth closed `1`-form `ω` admits a smooth local primitive `f` (`df = ω` on `U`). -/
theorem exists_smooth_localPrimitive_of_isClosedOneForm
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I (⊤ : ℕ∞) ω) (hclosed : IsClosedOneForm I ω) (p : M) :
    ∃ (U : Set M) (f : M → ℝ),
      IsOpen U ∧ IsPathConnected U ∧ p ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f U ∧
      ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x) := by
  let c := extChartAt I p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target p) (c p) (mem_extChartAt_target p)
  have hω_ball : ContDiffOn ℝ (⊤ : ℕ∞) (chartOneForm I ω p) (Metric.ball (c p) r) :=
    (hω p).mono hball
  have hcl_ball : ∀ y ∈ Metric.ball (c p) r, extDeriv (toAltOneForm (chartOneForm I ω p)) y = 0 :=
    fun y hy => hclosed p y (hball hy)
  obtain ⟨g, hg_sm, _, hg_fd⟩ := poincareLemma_ball hr hω_ball hcl_ball
  let U : Set M := c.source ∩ c ⁻¹' Metric.ball (c p) r
  let f : M → ℝ := fun x => g (c x)
  have hU_open : IsOpen U := isOpen_extChartAt_preimage_ball (I := I) p r
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩
  have hU_eq_img : U = c.symm '' Metric.ball (c p) r := by
    ext x
    constructor
    · rintro ⟨hx_src, hx_ball⟩
      exact ⟨c x, hx_ball, c.left_inv hx_src⟩
    · rintro ⟨y, hy_ball, rfl⟩
      refine ⟨c.map_target (hball hy_ball), ?_⟩
      change c (c.symm y) ∈ Metric.ball (c p) r
      rwa [c.right_inv (hball hy_ball)]
  have hU_pconn : IsPathConnected U := by
    rw [hU_eq_img]
    have hball_pc : IsPathConnected (Metric.ball (c p) r) :=
      (convex_ball (c p) r).isPathConnected ⟨c p, Metric.mem_ball_self hr⟩
    exact hball_pc.image' ((contMDiffOn_extChartAt_symm (I := I) (n := (⊤ : ℕ∞)) p).continuousOn.mono hball)
  have hf_sm : ContMDiffOn I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f U := by
    intro x hx
    have hcx : c x ∈ Metric.ball (c p) r := hx.2
    have hg_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) g (c x) :=
      contMDiffAt_iff_contDiffAt.mpr (hg_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hcx))
    have hc_at : ContMDiffAt I 𝓘(ℝ, E) (⊤ : ℕ∞) c x :=
      contMDiffAt_extChartAt' (by simpa [c] using hx.1)
    exact (hg_at.comp x hc_at).contMDiffWithinAt
  have hf_deriv : ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x) := by
    intro x hx
    have hg_at : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (c x)
        ((chartOneForm I ω p (c x)).comp
          (NormedSpace.fromTangentSpace (c x)).toContinuousLinearMap) :=
      (hg_fd (c x) hx.2).hasMFDerivAt
    have hc_at : HasMFDerivAt I 𝓘(ℝ, E) c x (mfderiv I 𝓘(ℝ, E) c x) :=
      (mdifferentiableAt_extChartAt (I := I) (x := p) (by simpa [c] using hx.1)).hasMFDerivAt
    have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ) f x
        (((chartOneForm I ω p (c x)).comp
            (NormedSpace.fromTangentSpace (c x)).toContinuousLinearMap).comp
          (mfderiv I 𝓘(ℝ, E) c x)) :=
      hg_at.comp x hc_at
    have hL : ((chartOneForm I ω p (c x)).comp
        (NormedSpace.fromTangentSpace (c x)).toContinuousLinearMap).comp
        (mfderiv I 𝓘(ℝ, E) c x) = ω x := by
      ext v
      exact oneForm_comp_mfderiv_extChartAt_symm_comp_mfderiv_extChartAt ω hx.1 v
    exact hL ▸ hcomp
  exact ⟨U, f, hU_open, hU_pconn, hpU, hf_sm, hf_deriv⟩

/-- **Local Exactness of Closed `C¹` `1`-Forms** (Lee, Corollary 11.50, `C¹` version):
Every point `p ∈ M` has an open path-connected neighborhood `U` on which a `C¹` closed `1`-form
admits a `C²` local primitive `f` (`ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U` and
`HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x)` on `U`). -/
theorem exists_localPrimitive_of_isClosedOneForm
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω) (p : M) :
    ∃ (U : Set M) (f : M → ℝ),
      IsOpen U ∧ IsPathConnected U ∧ p ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U ∧
      ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x) := by
  let c := extChartAt I p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target p) (c p) (mem_extChartAt_target p)
  have hω_ball : ContDiffOn ℝ 1 (chartOneForm I ω p) (Metric.ball (c p) r) :=
    (hω p).mono hball
  have hcl_ball : ∀ y ∈ Metric.ball (c p) r, extDeriv (toAltOneForm (chartOneForm I ω p)) y = 0 :=
    fun y hy => hclosed p y (hball hy)
  have hsym_ball : ∀ y ∈ Metric.ball (c p) r, ∀ v w,
      fderiv ℝ (chartOneForm I ω p) y v w = fderiv ℝ (chartOneForm I ω p) y w v :=
    fun y hy => (extDeriv_toAltOneForm_eq_zero_iff
      ((hω_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero)).mp
      (hcl_ball y hy)
  obtain ⟨g, hg_fd⟩ := (convex_ball (c p) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (hω_ball.differentiableOn one_ne_zero) hsym_ball
  let U : Set M := c.source ∩ c ⁻¹' Metric.ball (c p) r
  let f : M → ℝ := fun x => g (c x)
  have hU_open : IsOpen U := isOpen_extChartAt_preimage_ball (I := I) p r
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩
  have hU_eq_img : U = c.symm '' Metric.ball (c p) r := by
    ext x
    constructor
    · rintro ⟨hx_src, hx_ball⟩
      exact ⟨c x, hx_ball, c.left_inv hx_src⟩
    · rintro ⟨y, hy_ball, rfl⟩
      refine ⟨c.map_target (hball hy_ball), ?_⟩
      change c (c.symm y) ∈ Metric.ball (c p) r
      rwa [c.right_inv (hball hy_ball)]
  have hU_pconn : IsPathConnected U := by
    rw [hU_eq_img]
    have hball_pc : IsPathConnected (Metric.ball (c p) r) :=
      (convex_ball (c p) r).isPathConnected ⟨c p, Metric.mem_ball_self hr⟩
    exact hball_pc.image' ((contMDiffOn_extChartAt_symm (I := I) (n := (⊤ : ℕ∞)) p).continuousOn.mono hball)
  have hf_deriv : ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x) := by
    intro x hx
    have hg_at : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (c x)
        ((chartOneForm I ω p (c x)).comp
          (NormedSpace.fromTangentSpace (c x)).toContinuousLinearMap) :=
      (hg_fd (c x) hx.2).hasMFDerivAt
    have hc_at : HasMFDerivAt I 𝓘(ℝ, E) c x (mfderiv I 𝓘(ℝ, E) c x) :=
      (mdifferentiableAt_extChartAt (I := I) (x := p) (by simpa [c] using hx.1)).hasMFDerivAt
    have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ) f x
        (((chartOneForm I ω p (c x)).comp
            (NormedSpace.fromTangentSpace (c x)).toContinuousLinearMap).comp
          (mfderiv I 𝓘(ℝ, E) c x)) :=
      hg_at.comp x hc_at
    have hL : ((chartOneForm I ω p (c x)).comp
        (NormedSpace.fromTangentSpace (c x)).toContinuousLinearMap).comp
        (mfderiv I 𝓘(ℝ, E) c x) = ω x := by
      ext v
      exact oneForm_comp_mfderiv_extChartAt_symm_comp_mfderiv_extChartAt ω hx.1 v
    exact hL ▸ hcomp
  have hg_c2 : ContDiffOn ℝ 2 g (Metric.ball (c p) r) := by
    have hiff := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := g) (n := (1 : ℕ∞)) (s := Metric.ball (c p) r) Metric.isOpen_ball
    have h11 : ((1 : ℕ∞) + 1 : WithTop ℕ∞) = 2 := by norm_cast
    rw [← h11]
    refine hiff.mpr ⟨fun y hy => (hg_fd y hy).differentiableAt.differentiableWithinAt,
      fun h => (WithTop.coe_ne_top h).elim, ?_⟩
    exact hω_ball.congr fun y hy => (hg_fd y hy).fderiv
  have hf_c2 : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U := by
    intro x hx
    have hcx : c x ∈ Metric.ball (c p) r := hx.2
    have hg_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 g (c x) :=
      contMDiffAt_iff_contDiffAt.mpr (hg_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hcx))
    have hc_at : ContMDiffAt I 𝓘(ℝ, E) 2 c x :=
      (contMDiffAt_extChartAt' (I := I) (n := (⊤ : ℕ∞)) (by simpa [c] using hx.1)).of_le (by simp)
    exact (hg_at.comp x hc_at).contMDiffWithinAt
  exact ⟨U, f, hU_open, hU_pconn, hpU, hf_c2, hf_deriv⟩

end ManifoldCharts

section ManifoldIntegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- Canonical `LocallyExactSystem` associated to a `C¹` closed `1`-form on a boundaryless smooth
manifold `M`: admissible local primitives are all pairs `(U, f)` with `U` open and `df = ω` on `U`. -/
noncomputable def manifoldLocallyExactSystem
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω) :
    LocallyExactSystem M where
  IsLocalPrimitive U f := IsOpen U ∧ ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x)
  isOpen_of_isLocalPrimitive h := h.1
  exists_local x := by
    obtain ⟨U, f, hU, _, hxU, _, hf⟩ := exists_localPrimitive_of_isClosedOneForm hω hclosed x
    exact ⟨U, f, hxU, hU, hf⟩
  locallyConstant_sub hU hV :=
    isLocallyConstant_sub_of_hasMFDerivAt (hU.1.inter hV.1)
      (fun x hx => hU.2 x hx.1) (fun x hx => hV.2 x hx.2)

/-- Line integral of a `C¹` closed `1`-form `ω` on `M` along an arbitrary continuous path
`γ : Path a b`. -/
noncomputable def manifoldPathIntegral
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    {a b : M} (γ : Path a b) : ℝ :=
  (manifoldLocallyExactSystem hω hclosed).pathIntegral γ

@[simp]
theorem manifoldPathIntegral_refl {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω) (a : M) :
    manifoldPathIntegral hω hclosed (Path.refl a) = 0 :=
  (manifoldLocallyExactSystem hω hclosed).pathIntegral_refl a

theorem manifoldPathIntegral_trans {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    {a b c : M} (γ₁ : Path a b) (γ₂ : Path b c) :
    manifoldPathIntegral hω hclosed (γ₁.trans γ₂) =
      manifoldPathIntegral hω hclosed γ₁ + manifoldPathIntegral hω hclosed γ₂ :=
  (manifoldLocallyExactSystem hω hclosed).pathIntegral_trans γ₁ γ₂

theorem manifoldPathIntegral_symm {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    {a b : M} (γ : Path a b) :
    manifoldPathIntegral hω hclosed γ.symm = - manifoldPathIntegral hω hclosed γ :=
  (manifoldLocallyExactSystem hω hclosed).pathIntegral_symm γ

/-- Homotopy invariance of line integrals of closed `1`-forms on smooth manifolds. -/
theorem manifoldPathIntegral_eq_of_homotopic {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    {a b : M} {γ₀ γ₁ : Path a b} (h : Path.Homotopic γ₀ γ₁) :
    manifoldPathIntegral hω hclosed γ₀ = manifoldPathIntegral hω hclosed γ₁ :=
  (manifoldLocallyExactSystem hω hclosed).pathIntegral_eq_of_homotopic h

/-- Evaluation of `manifoldPathIntegral` when `ω` has a primitive `f` on an open set containing
`Set.range γ`. -/
theorem manifoldPathIntegral_of_hasMFDerivAt {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    {U : Set M} (hU : IsOpen U) {f : M → ℝ} (hf : ∀ x ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x))
    {a b : M} (γ : Path a b) (hγ : Set.range γ ⊆ U) :
    manifoldPathIntegral hω hclosed γ = f b - f a :=
  (manifoldLocallyExactSystem hω hclosed).pathIntegral_of_isLocalPrimitive γ ⟨hU, hf⟩ hγ

omit [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] in
/-- Chain rule for the derivative of `f ∘ Γ` along a differentiable curve `Γ : ℝ → M`. -/
lemma hasDerivAt_comp_curve {f : M → ℝ} {Γ : ℝ → M} {t : ℝ}
    {L : TangentSpace I (Γ t) →L[ℝ] ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ, ℝ) f (Γ t) L)
    (hΓ : MDifferentiableAt 𝓘(ℝ, ℝ) I Γ t) :
    HasDerivAt (f ∘ Γ) (L (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))) t := by
  have hcomp : HasFDerivAt (f ∘ Γ) (L.comp (mfderiv 𝓘(ℝ, ℝ) I Γ t)) t :=
    (hf.comp t hΓ.hasMFDerivAt).hasFDerivAt
  exact hcomp.hasDerivAt

/-- Continuity of `t ↦ ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))` along a `C¹` curve `Γ : ℝ → M`. -/
lemma continuousOn_oneForm_along_curve
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hω : IsSmoothOneForm I 1 ω)
    {Γ : ℝ → M} {a b : ℝ} (hΓ : ∀ t ∈ Set.Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 Γ t) :
    ContinuousOn (fun t => ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))) (Set.Icc a b) := by
  intro t₀ ht₀
  let p := Γ t₀
  let c := extChartAt I p
  have hΓ_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 Γ t₀ := hΓ t₀ ht₀
  have hcΓ_sm : ContDiffAt ℝ 1 (c ∘ Γ) t₀ := by
    have hc_at : ContMDiffAt I 𝓘(ℝ, E) 1 c p := contMDiffAt_extChartAt
    exact contMDiffAt_iff_contDiffAt.mp (hc_at.comp t₀ hΓ_at)
  have hsrc_nhds : Γ ⁻¹' c.source ∈ 𝓝 t₀ :=
    hΓ_at.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds p)
  have hcont_chart : ContinuousAt (fun t => chartOneForm I ω p (c (Γ t))) t₀ := by
    have h1 : ContinuousAt (chartOneForm I ω p) ((c ∘ Γ) t₀) :=
      ((hω p).contDiffAt (extChartAt_target_mem_nhds p)).continuousAt
    exact h1.comp (f := c ∘ Γ) hcΓ_sm.continuousAt
  have hcont_vel : ContinuousAt (fun t => fderiv ℝ (c ∘ Γ) t 1) t₀ :=
    (ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.continuousAt.comp
      (hcΓ_sm.continuousAt_fderiv one_ne_zero)
  have hcont_eval : ContinuousAt (fun t => chartOneForm I ω p (c (Γ t)) (fderiv ℝ (c ∘ Γ) t 1)) t₀ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.continuousAt.comp
      (hcont_chart.prodMk hcont_vel)
  have hcongr : ∀ t ∈ Set.Icc a b ∩ Γ ⁻¹' c.source,
      ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1)) = chartOneForm I ω p (c (Γ t)) (fderiv ℝ (c ∘ Γ) t 1) := by
    rintro t ⟨ht_Icc, ht_src⟩
    have ht_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I Γ t := (hΓ t ht_Icc).mdifferentiableAt one_ne_zero
    have hc_mdiff : MDifferentiableAt I 𝓘(ℝ, E) c (Γ t) :=
      mdifferentiableAt_extChartAt (I := I) (x := p) (by simpa [c] using ht_src)
    have hcomp : HasFDerivAt (c ∘ Γ)
        ((NormedSpace.fromTangentSpace (c (Γ t))).toContinuousLinearMap.comp
          ((mfderiv I 𝓘(ℝ, E) c (Γ t)).comp
            ((mfderiv 𝓘(ℝ, ℝ) I Γ t).comp
              (NormedSpace.fromTangentSpace t).symm.toContinuousLinearMap))) t :=
      (hc_mdiff.hasMFDerivAt.comp t ht_mdiff.hasMFDerivAt).hasFDerivAt
    have hval : fderiv ℝ (c ∘ Γ) t 1 =
        NormedSpace.fromTangentSpace (c (Γ t)) (mfderiv I 𝓘(ℝ, E) c (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))) :=
      congrArg (fun L : ℝ →L[ℝ] E => L 1) hcomp.fderiv
    simp only [chartOneForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hval, ContinuousLinearEquiv.symm_apply_apply]
    exact (oneForm_comp_mfderiv_extChartAt_symm_comp_mfderiv_extChartAt ω ht_src
      (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))).symm
  refine (hcont_eval.continuousWithinAt).congr_of_eventuallyEq ?_ (hcongr t₀ ⟨ht₀, mem_extChartAt_source p⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsrc_nhds] with t ht1 ht2
  exact hcongr t ⟨ht1, ht2⟩

omit [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] in
/-- **Fundamental Theorem for Line Integrals on Smooth Manifolds**
(J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Ch. 11, Theorem 11.39):
If `f : M → ℝ` is `C¹` and `Γ : ℝ → M` is `C¹` on `[a, b]`, then
`∫ t in a..b, df_{Γ(t)}(Γ'(t)) = f(Γ(b)) - f(Γ(a))`. -/
theorem integral_mfderiv_comp_eq_sub
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {Γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hΓ : ∀ t ∈ Set.Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 Γ t) :
    ∫ t in a..b, mfderiv I 𝓘(ℝ, ℝ) f (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1)) = f (Γ b) - f (Γ a) := by
  let g : ℝ → ℝ := fun t =>
    NormedSpace.fromTangentSpace (f (Γ t)) (mfderiv I 𝓘(ℝ, ℝ) f (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1)))
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (f ∘ Γ) (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_comp_curve (hf.mdifferentiable one_ne_zero (Γ t)).hasMFDerivAt
      ((hΓ t ht).mdifferentiableAt one_ne_zero)
  have hcont : ContinuousOn g (Set.Icc a b) := by
    intro t₀ ht₀
    have hcomp_sm : ContDiffAt ℝ 1 (f ∘ Γ) t₀ :=
      contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt (x := Γ t₀)).comp t₀ (hΓ t₀ ht₀))
    have hcont_d : ContinuousAt (fun t => fderiv ℝ (f ∘ Γ) t 1) t₀ :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
        (hcomp_sm.continuousAt_fderiv one_ne_zero)
    have hcont_d' : ContinuousWithinAt (fun t => fderiv ℝ (f ∘ Γ) t 1) (Set.Icc a b) t₀ :=
      hcont_d.continuousWithinAt
    have heq : ∀ t ∈ Set.Icc a b, g t = fderiv ℝ (f ∘ Γ) t 1 := by
      intro t ht
      have hd := hderiv t (by rwa [Set.uIcc_of_le hab])
      calc g t = deriv (f ∘ Γ) t := hd.deriv.symm
        _ = fderiv ℝ (f ∘ Γ) t 1 := fderiv_apply_one_eq_deriv.symm
    exact hcont_d'.congr heq (heq t₀ ht₀)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)

/-- **Agreement with Classical `C¹` Line Integrals**:
For any `C¹` closed `1`-form `ω` on `M` and any `C¹` curve `Γ : ℝ → M` representing a path
`γ : Path (Γ 0) (Γ 1)` (`∀ t : unitInterval, γ t = Γ t`), the subdivision path integral agrees
with the classical interval integral `∫ t in 0..1, ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))`. -/
theorem manifoldPathIntegral_eq_integral
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    {Γ : ℝ → M} (hΓ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I 1 Γ t)
    (γ : Path (Γ 0) (Γ 1)) (hγ : ∀ t : unitInterval, γ t = Γ t) :
    manifoldPathIntegral hω hclosed γ =
      ∫ t in (0 : ℝ)..1, ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1)) := by
  let S := manifoldLocallyExactSystem hω hclosed
  obtain ⟨P⟩ := exists_adaptedPartition S γ
  rw [manifoldPathIntegral, S.pathIntegral_eq_sum P]
  have hcont_all : ContinuousOn (fun t => ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ((NormedSpace.fromTangentSpace t).symm 1))) (Set.Icc 0 1) :=
    continuousOn_oneForm_along_curve hω hΓ
  have hseg : ∀ k : Fin P.n,
      P.f k (γ (P.t k.succ)) - P.f k (γ (P.t k.castSucc)) =
        ∫ s in (P.t k.castSucc : ℝ)..(P.t k.succ : ℝ), ω (Γ s) (mfderiv 𝓘(ℝ, ℝ) I Γ s ((NormedSpace.fromTangentSpace s).symm 1)) := by
    intro k
    have hle : (P.t k.castSucc : ℝ) ≤ P.t k.succ := P.monotone (Fin.castSucc_le_succ k)
    have hderiv : ∀ s ∈ Set.uIcc (P.t k.castSucc : ℝ) (P.t k.succ : ℝ),
        HasDerivAt (fun u => P.f k (Γ u)) (ω (Γ s) (mfderiv 𝓘(ℝ, ℝ) I Γ s ((NormedSpace.fromTangentSpace s).symm 1))) s := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (unitInterval.nonneg _) hs.1, le_trans hs.2 (unitInterval.le_one _)⟩
      let sUnit : unitInterval := ⟨s, hsI⟩
      have hmemU : Γ s ∈ P.U k := by
        rw [← hγ sUnit]
        exact P.subset_cover k ⟨sUnit, hs, rfl⟩
      exact hasDerivAt_comp_curve ((P.isLocalPrimitive k).2 (Γ s) hmemU)
        ((hΓ s hsI).mdifferentiableAt one_ne_zero)
    have hint : IntervalIntegrable (fun s => ω (Γ s) (mfderiv 𝓘(ℝ, ℝ) I Γ s ((NormedSpace.fromTangentSpace s).symm 1))) volume
        (P.t k.castSucc : ℝ) (P.t k.succ : ℝ) := by
      refine (hcont_all.mono ?_).intervalIntegrable_of_Icc hle
      intro s hs
      exact ⟨le_trans (unitInterval.nonneg _) hs.1, le_trans hs.2 (unitInterval.le_one _)⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hγ, hγ]
  unfold AdaptedPartition.sum
  rw [Finset.sum_congr rfl fun k _ => hseg k]
  let a : ℕ → ℝ := fun k => if hk : k < P.n + 1 then (P.t ⟨k, hk⟩ : ℝ) else 1
  have hsum_eq : ∑ k : Fin P.n,
      (∫ s in (P.t k.castSucc : ℝ)..(P.t k.succ : ℝ), ω (Γ s) (mfderiv 𝓘(ℝ, ℝ) I Γ s ((NormedSpace.fromTangentSpace s).symm 1))) =
      ∑ k ∈ Finset.range P.n, ∫ s in a k..a (k + 1), ω (Γ s) (mfderiv 𝓘(ℝ, ℝ) I Γ s ((NormedSpace.fromTangentSpace s).symm 1)) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => ∫ s in a k..a (k + 1), ω (Γ s) (mfderiv 𝓘(ℝ, ℝ) I Γ s ((NormedSpace.fromTangentSpace s).symm 1))) P.n]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [a, Nat.lt_succ_of_lt k.isLt, Nat.succ_lt_succ k.isLt, dite_true]
    rfl
  rw [hsum_eq, intervalIntegral.sum_integral_adjacent_intervals]
  · have ha0 : a 0 = 0 := by simp [a, P.start_eq]
    have han : a P.n = 1 := by
      have hlast : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
      simp [a, hlast, P.end_eq]
    rw [ha0, han]
  · intro k hk
    have hle : a k ≤ a (k + 1) := by
      simp only [a, Nat.lt_succ_of_lt hk, Nat.succ_lt_succ hk, dite_true]
      exact P.monotone (Nat.le_succ k)
    refine (hcont_all.mono ?_).intervalIntegrable_of_Icc hle
    intro s hs
    have h0 : 0 ≤ a k := by
      simp only [a, Nat.lt_succ_of_lt hk, dite_true]
      exact unitInterval.nonneg _
    have h1 : a (k + 1) ≤ 1 := by
      simp only [a, Nat.succ_lt_succ hk, dite_true]
      exact unitInterval.le_one _
    exact ⟨le_trans h0 hs.1, le_trans hs.2 h1⟩

end ManifoldIntegration

section ManifoldPeriods

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The real-valued period of a `C¹` closed `1`-form `ω` on `g ∈ π₁(M, x₀)`. -/
noncomputable def manifoldPeriod
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    (x₀ : M) (g : FundamentalGroup M x₀) : ℝ :=
  (manifoldLocallyExactSystem hω hclosed).period x₀ g

/-- The **Period Homomorphism** `π₁(M, x₀) →* Multiplicative ℝ` of a `C¹` closed `1`-form `ω`
on a boundaryless smooth manifold `M`. -/
noncomputable def manifoldPeriodHom
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    (x₀ : M) : FundamentalGroup M x₀ →* Multiplicative ℝ :=
  (manifoldLocallyExactSystem hω hclosed).periodHom x₀

/-- Factorization of the period homomorphism through the abelianization
`Abelianization (FundamentalGroup M x₀)`. -/
noncomputable def manifoldPeriodHomAb
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    (x₀ : M) : Abelianization (FundamentalGroup M x₀) →* Multiplicative ℝ :=
  (manifoldLocallyExactSystem hω hclosed).periodHomAb x₀

@[simp]
theorem manifoldPeriodHom_apply {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω)
    (x₀ : M) (g : FundamentalGroup M x₀) :
    manifoldPeriodHom hω hclosed x₀ g = Multiplicative.ofAdd (manifoldPeriod hω hclosed x₀ g) :=
  rfl

theorem manifoldPeriodHomAb_comp_of {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω) (x₀ : M) :
    (manifoldPeriodHomAb hω hclosed x₀).comp Abelianization.of =
      manifoldPeriodHom hω hclosed x₀ :=
  (manifoldLocallyExactSystem hω hclosed).periodHomAb_comp_of x₀

/-- **Exactness Criterion for Smooth Closed `1`-Forms**
(closed-form / period variant of J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218,
Ch. 11, Theorem 11.42 and Ch. 17, Theorem 17.17):
On a path-connected boundaryless smooth manifold `M`, a smooth closed `1`-form `ω` is globally
exact (`∃ f, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, mfderiv I 𝓘(ℝ, ℝ) f x = ω x`) if and only if its
period homomorphism vanishes identically. -/
theorem isExact_iff_periodHom_eq_one [PathConnectedSpace M]
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I (⊤ : ℕ∞) ω) (hclosed : IsClosedOneForm I ω) (x₀ : M) :
    (∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧ ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f x = ω x) ↔
      manifoldPeriodHom (hω.of_le (by simp)) hclosed x₀ = 1 := by
  let hω1 : IsSmoothOneForm I 1 ω := hω.of_le (by simp)
  let S := manifoldLocallyExactSystem hω1 hclosed
  constructor
  · rintro ⟨f, hf_sm, hf_deriv⟩
    rw [manifoldPeriodHom, S.periodHom_eq_one_iff]
    intro g
    change S.pathIntegralQuot g.toPath = 0
    refine Quotient.inductionOn g.toPath fun γ => ?_
    have hmem : S.IsLocalPrimitive Set.univ f :=
      ⟨isOpen_univ, fun x _ => by
        rw [← hf_deriv x]
        exact (hf_sm.mdifferentiable (by simp) x).hasMFDerivAt⟩
    rw [S.pathIntegralQuot_mk, S.pathIntegral_of_isLocalPrimitive γ hmem (Set.subset_univ _), sub_self]
  · intro hper
    let F : M → ℝ := S.globalPrimitive x₀
    have hloc : ∀ x : M, ∃ (W : Set M) (f : M → ℝ) (c : ℝ),
        IsOpen W ∧ x ∈ W ∧ ContMDiffOn I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f W ∧
        (∀ y ∈ W, HasMFDerivAt I 𝓘(ℝ, ℝ) f y (ω y)) ∧
        ∀ y ∈ W, F y = f y + c := by
      intro x
      obtain ⟨U, f, hU_open, hU_pc, hxU, hf_sm, hf_deriv⟩ :=
        exists_smooth_localPrimitive_of_isClosedOneForm hω hclosed x
      refine ⟨U, f, F x - f x, hU_open, hxU, hf_sm, hf_deriv, ?_⟩
      exact S.globalPrimitive_eq_local_add_const hper ⟨hU_open, hf_deriv⟩ Set.Subset.rfl hU_pc hxU
    refine ⟨F, ?_, ?_⟩
    · intro x
      obtain ⟨W, f, c, hW_open, hxW, hf_sm, _, hFeq⟩ := hloc x
      have hev : F =ᶠ[𝓝 x] fun y => f y + c := Filter.eventually_of_mem (hW_open.mem_nhds hxW) hFeq
      have hf_at : ContMDiffAt I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun y => f y + c) x :=
        (hf_sm.contMDiffAt (hW_open.mem_nhds hxW)).add contMDiffAt_const
      exact (hf_at.congr_of_eventuallyEq hev).contMDiffWithinAt
    · intro x
      obtain ⟨W, f, c, hW_open, hxW, _, hf_deriv, hFeq⟩ := hloc x
      have hev : F =ᶠ[𝓝 x] fun y => f y + c := Filter.eventually_of_mem (hW_open.mem_nhds hxW) hFeq
      have hconst : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun _ : M => c) x (0 : TangentSpace I x →L[ℝ] ℝ) :=
        hasMFDerivAt_const c x
      have hf_at : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => f y + c) x
          (ω x + (0 : TangentSpace I x →L[ℝ] ℝ)) :=
        (hf_deriv x hxW).add hconst
      rw [add_zero] at hf_at
      exact (hf_at.congr_of_eventuallyEq hev).mfderiv

/-- Equivalent form of `isExact_iff_periodHom_eq_one` in terms of vanishing real periods on
`FundamentalGroup M x₀`. -/
theorem isExact_iff_period_eq_zero [PathConnectedSpace M]
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I (⊤ : ℕ∞) ω) (hclosed : IsClosedOneForm I ω) (x₀ : M) :
    (∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧ ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f x = ω x) ↔
      ∀ g : FundamentalGroup M x₀, manifoldPeriod (hω.of_le (by simp)) hclosed x₀ g = 0 := by
  rw [isExact_iff_periodHom_eq_one hω hclosed x₀, manifoldPeriodHom,
    (manifoldLocallyExactSystem (hω.of_le (by simp)) hclosed).periodHom_eq_one_iff]
  rfl

/-- Equivalent form of `isExact_iff_periodHom_eq_one` in terms of path-independence (conservativity)
of line integrals (Lee, Theorem 11.42). -/
theorem isExact_iff_pathIndependent [PathConnectedSpace M]
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I (⊤ : ℕ∞) ω) (hclosed : IsClosedOneForm I ω) :
    (∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧ ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f x = ω x) ↔
      ∀ {a b : M} (γ₁ γ₂ : Path a b),
        manifoldPathIntegral (hω.of_le (by simp)) hclosed γ₁ =
          manifoldPathIntegral (hω.of_le (by simp)) hclosed γ₂ := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  rw [isExact_iff_periodHom_eq_one hω hclosed x₀]
  exact ((manifoldLocallyExactSystem (hω.of_le (by simp)) hclosed).pathIndependent_iff_periodHom_eq_one
    x₀).symm

end ManifoldPeriods


section SmoothFormBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Convert a covector field `ω : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ` to a real-valued
`1`-form field `TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientFormField E M ℝ 1`. -/
noncomputable def toAltOneFormField
    (ω : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientFormField E M ℝ 1 :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (ω x)

/-- Convert a real-valued `1`-form field `TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientFormField E M ℝ 1`
to a covector field `(x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ`. -/
noncomputable def fromAltOneFormField
    (α : TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientFormField E M ℝ 1) :
    (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  fun x =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (α x)

@[simp]
lemma toAltOneFormField_apply (ω : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (x : M) (v : Fin 1 → E) :
    toAltOneFormField ω x v = ω x (v 0) :=
  rfl

@[simp]
lemma fromAltOneFormField_apply
    (α : TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientFormField E M ℝ 1) (x : M) (v : E) :
    fromAltOneFormField α x v = α x (fun _ => v) :=
  rfl

@[simp]
lemma fromAltOneFormField_toAltOneFormField (ω : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    fromAltOneFormField (toAltOneFormField ω) = ω := by
  funext x
  ext v
  rfl

@[simp]
lemma toAltOneFormField_fromAltOneFormField
    (α : TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientFormField E M ℝ 1) :
    toAltOneFormField (fromAltOneFormField α) = α := by
  funext x
  ext v
  have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Fin.eq_zero i]
  change α x (fun _ => v 0) = α x v
  rw [hv]

/-- For `I = 𝓘(ℝ, E)`, the alternating chart pullback `toAltOneForm (chartOneForm 𝓘(ℝ, E) ω p)`
agrees identically with `TruthMines.Core.AlgebraicGeometry.Hodge.chartForm (toAltOneFormField ω) p`. -/
theorem toAltOneForm_chartOneForm_eq_chartForm
    (ω : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (p : M) :
    toAltOneForm (chartOneForm 𝓘(ℝ, E) ω p) =
      TruthMines.Core.AlgebraicGeometry.Hodge.chartForm (toAltOneFormField ω) p := by
  funext y
  ext v
  rfl

/-- For `I = 𝓘(ℝ, E)`, smoothness (`IsSmoothOneForm 𝓘(ℝ, E) (⊤ : ℕ∞)`) is equivalent to membership
in `TruthMines.Core.AlgebraicGeometry.Hodge.coefficientSmoothFormSubmodule E M ℝ 1`. -/
theorem isSmoothOneForm_iff_mem_coefficientSmoothFormSubmodule
    (ω : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    IsSmoothOneForm 𝓘(ℝ, E) (⊤ : ℕ∞) ω ↔
      toAltOneFormField ω ∈ TruthMines.Core.AlgebraicGeometry.Hodge.coefficientSmoothFormSubmodule E M ℝ 1 := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have htarget : ∀ p : M, (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := fun p => by
    simp [extChartAt]
  constructor
  · intro h p
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e (chartOneForm 𝓘(ℝ, E) ω p y)) (chartAt E p).target :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        (by simpa [htarget p] using h p)
    have heq : (fun y => e (chartOneForm 𝓘(ℝ, E) ω p y)) =
        TruthMines.Core.AlgebraicGeometry.Hodge.chartForm (toAltOneFormField ω) p :=
      toAltOneForm_chartOneForm_eq_chartForm ω p
    simpa [heq] using hcomp
  · intro h p
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => e.symm (TruthMines.Core.AlgebraicGeometry.Hodge.chartForm (toAltOneFormField ω) p y))
        (chartAt E p).target :=
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn (h p)
    have heq : (fun y => e.symm (TruthMines.Core.AlgebraicGeometry.Hodge.chartForm (toAltOneFormField ω) p y)) =
        chartOneForm 𝓘(ℝ, E) ω p := by
      rw [← toAltOneForm_chartOneForm_eq_chartForm ω p]
      exact fromAltOneForm_toAltOneForm (chartOneForm 𝓘(ℝ, E) ω p)
    simpa [htarget p, heq] using hcomp

/-- For a smooth real-valued `1`-form `α : CoefficientSmoothForm E M ℝ 1` on a smooth manifold
modeled on `𝓘(ℝ, E)`, closedness `IsClosedOneForm 𝓘(ℝ, E) (fromAltOneFormField α.field)` is
equivalent to vanishing of `TruthMines.Core.AlgebraicGeometry.Hodge`'s intrinsic exterior derivative
`α.exteriorDerivative.field = 0`. -/
theorem isClosedOneForm_iff_exteriorDerivative_eq_zero [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
    (α : TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientSmoothForm E M ℝ 1) :
    IsClosedOneForm 𝓘(ℝ, E) (fromAltOneFormField α.field) ↔ α.exteriorDerivative.field = 0 := by
  have htarget : ∀ p : M, (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := fun p => by
    simp [extChartAt]
  have hchart : ∀ p : M,
      toAltOneForm (chartOneForm 𝓘(ℝ, E) (fromAltOneFormField α.field) p) =
        TruthMines.Core.AlgebraicGeometry.Hodge.chartForm α.field p := fun p => by
    rw [toAltOneForm_chartOneForm_eq_chartForm, toAltOneFormField_fromAltOneFormField]
  constructor
  · intro hclosed
    funext p
    ext v
    let y : E := chartAt E p p
    have hy : y ∈ (chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
    have h0 : TruthMines.Core.AlgebraicGeometry.Hodge.chartForm α.exteriorDerivative.field p y = 0 := by
      change TruthMines.Core.AlgebraicGeometry.Hodge.chartForm
        (TruthMines.Core.AlgebraicGeometry.Hodge.exteriorDerivativeField α) p y = 0
      rw [TruthMines.Core.AlgebraicGeometry.Hodge.chartForm_exteriorDerivativeField α p hy, ← hchart p]
      exact hclosed p y (by simpa [htarget p] using hy)
    let w : Fin 2 → E := fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p : M → E) p (v i)
    have h0w : TruthMines.Core.AlgebraicGeometry.Hodge.chartForm α.exteriorDerivative.field p y w = 0 := by
      simp [h0]
    rw [TruthMines.Core.AlgebraicGeometry.Hodge.chartForm_apply] at h0w
    have hinv : (chartAt E p).symm y = p := (chartAt E p).left_inv (mem_chart_source E p)
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E p).symm : E → M) y).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p : M → E) p) = ContinuousLinearMap.id ℝ E :=
      mfderiv_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (mem_extChartAt_source p)
    have hvec : (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E p).symm : E → M) y (w i)) = v := by
      funext i
      exact congrArg (fun L => L (v i)) hcomp
    rw [hvec, hinv] at h0w
    exact h0w
  · intro hd p y hy
    have hy' : y ∈ (chartAt E p).target := by simpa [htarget p] using hy
    have hd' : TruthMines.Core.AlgebraicGeometry.Hodge.exteriorDerivativeField α = 0 := hd
    rw [hchart p, ← TruthMines.Core.AlgebraicGeometry.Hodge.chartForm_exteriorDerivativeField α p hy', hd']
    ext v
    rfl

end SmoothFormBridge

end TruthMines.Core.AlgebraicTopology.ClosedOneForm
