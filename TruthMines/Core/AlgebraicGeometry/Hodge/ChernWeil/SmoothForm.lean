module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smooth differential forms on a manifold

Forms are fields of native continuous alternating maps on the tangent
spaces. Smoothness is tested by pulling these fields back through the
actual manifold charts. The chart coordinates of a form are determined
by its values on tangent spaces, and not by a choice of extension off
a chart.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Filter IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

@[expose] public section

/-- An alternating tensor field with values in a real normed space on the actual tangent spaces
of a real manifold. -/
abbrev CoefficientFormField (E M F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :=
  (x : M) → (TangentSpace 𝓘(ℝ, E) x) [⋀^Fin k]→L[ℝ] F

/-- The original complex-valued form field, a specialization of the coefficient type. -/
abbrev FormField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :=
  CoefficientFormField E M ℂ k

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull a form field back to the model space using a genuine chart inverse. -/
def chartForm {k : ℕ} (alpha : CoefficientFormField E M F k) (x : M) (y : E) :
    E [⋀^Fin k]→L[ℝ] F :=
  (alpha ((chartAt E x).symm y)).compContinuousLinearMap
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) ((chartAt E x).symm : E → M) y)

@[simp]
theorem chartForm_apply {k : ℕ} (alpha : CoefficientFormField E M F k) (x : M) (y : E)
    (v : Fin k → E) :
    chartForm alpha x y v =
      alpha ((chartAt E x).symm y)
        (fun i => mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) ((chartAt E x).symm : E → M) y (v i)) :=
  rfl


/-- Pullback into a fixed actual chart as a real-linear map on form fields. -/
def chartFormLinear {k : ℕ} (x : M) :
    CoefficientFormField E M F k →ₗ[ℝ] (E → E [⋀^Fin k]→L[ℝ] F) where
  toFun alpha := chartForm alpha x
  map_add' a b := by
    funext y
    exact ContinuousAlternatingMap.ext (fun _ => rfl)
  map_smul' c a := by
    funext y
    exact ContinuousAlternatingMap.ext (fun _ => rfl)

@[simp]
theorem chartFormLinear_apply {k : ℕ} (x : M) (alpha : CoefficientFormField E M F k) :
    chartFormLinear x alpha = chartForm alpha x :=
  rfl

/-- Actual smooth forms are a real submodule of the native tangent fields:
smoothness means smooth coordinate expressions in every genuine chart. -/
def coefficientSmoothFormSubmodule (E M F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) : Submodule ℝ (CoefficientFormField E M F k) where
  carrier := {alpha | ∀ x : M, ContDiffOn ℝ ∞ (chartForm alpha x) (chartAt E x).target}
  zero_mem' := by
    intro x
    change ContDiffOn ℝ ∞ (chartFormLinear x (0 : CoefficientFormField E M F k)) (chartAt E x).target
    rw [map_zero]
    exact contDiffOn_const
  add_mem' := by
    intro a b ha hb x
    change ContDiffOn ℝ ∞ (chartFormLinear x (a + b)) (chartAt E x).target
    rw [map_add]
    exact (ha x).add (hb x)
  smul_mem' := by
    intro c a ha x
    change ContDiffOn ℝ ∞ (chartFormLinear x (c • a)) (chartAt E x).target
    rw [map_smul]
    exact contDiffOn_const.smul (ha x)

/-- Genuine smooth forms with arbitrary real normed coefficients. -/
abbrev CoefficientSmoothForm (E M F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) : Type _ :=
  ↥(coefficientSmoothFormSubmodule E M F k)

/-- The original complex smooth-form submodule. -/
abbrev smoothFormSubmodule (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :=
  coefficientSmoothFormSubmodule E M ℂ k

/-- The original complex-valued smooth differential forms. -/
abbrev SmoothForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) : Type _ :=
  CoefficientSmoothForm E M ℂ k

/-- Values of a smooth form on the actual tangent spaces. -/
abbrev CoefficientSmoothForm.field {k : ℕ} (alpha : CoefficientSmoothForm E M F k) : CoefficientFormField E M F k :=
  alpha.val

/-- The coordinate expression of a smooth form is smooth on each chart. -/
theorem CoefficientSmoothForm.smooth_chart {k : ℕ} (alpha : CoefficientSmoothForm E M F k) (x : M) :
    ContDiffOn ℝ ∞ (chartForm alpha.field x) (chartAt E x).target :=
  alpha.property x

@[ext]
theorem CoefficientSmoothForm.ext {k : ℕ} {alpha beta : CoefficientSmoothForm E M F k}
    (h : alpha.field = beta.field) : alpha = beta :=
  Subtype.ext h

/-- Smooth forms have a smooth representative at each point of an open chart. -/
theorem CoefficientSmoothForm.contDiffAt_chartForm {k : ℕ} (alpha : CoefficientSmoothForm E M F k) (x : M)
    {y : E} (hy : y ∈ (chartAt E x).target) :
    ContDiffAt ℝ ∞ (chartForm alpha.field x) y :=
  (alpha.smooth_chart x y hy).contDiffAt ((chartAt E x).open_target.mem_nhds hy)

/-- The actual coordinate change from the chart at `z` to the chart at `x`. -/
def chartTransition (x z : M) : OpenPartialHomeomorph E E :=
  (chartAt E z).symm.trans (chartAt E x)

omit [NormedSpace ℝ E] in
theorem chartTransition_source {x z : M} {y : E}
    (h : y ∈ (chartTransition (E := E) x z).source) :
    y ∈ (chartAt E z).target ∧ (chartAt E z).symm y ∈ (chartAt E x).source := by
  simpa [chartTransition, OpenPartialHomeomorph.trans_source] using h


/-- Complex-valued specialization of the native field API. -/
abbrev SmoothForm.field {k : ℕ} (alpha : SmoothForm E M k) : FormField E M k :=
  CoefficientSmoothForm.field alpha

theorem SmoothForm.smooth_chart {k : ℕ} (alpha : SmoothForm E M k) (x : M) :
    ContDiffOn ℝ ∞ (chartForm alpha.field x) (chartAt E x).target :=
  CoefficientSmoothForm.smooth_chart alpha x

@[ext]
theorem SmoothForm.ext {k : ℕ} {alpha beta : SmoothForm E M k}
    (h : alpha.field = beta.field) : alpha = beta :=
  CoefficientSmoothForm.ext h

theorem SmoothForm.contDiffAt_chartForm {k : ℕ} (alpha : SmoothForm E M k) (x : M)
    {y : E} (hy : y ∈ (chartAt E x).target) :
    ContDiffAt ℝ ∞ (chartForm alpha.field x) y :=
  CoefficientSmoothForm.contDiffAt_chartForm alpha x hy


variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual change of coordinates is smooth at every point of its domain. -/
theorem contMDiffAt_chartTransition {x z : M} {y : E}
    (h : y ∈ (chartTransition (E := E) x z).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartTransition (E := E) x z) y := by
  obtain ⟨hz, hx⟩ := chartTransition_source h
  have h₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x)
      ((chartAt E z).symm y) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx
  have h₂ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hz
  exact h₁.comp y h₂

theorem contDiffAt_chartTransition {x z : M} {y : E}
    (h : y ∈ (chartTransition (E := E) x z).source) :
    ContDiffAt ℝ ∞ (chartTransition (E := E) x z) y :=
  contMDiffAt_iff_contDiffAt.mp (contMDiffAt_chartTransition h)

/-- Smoothness of the native exterior derivative in a coordinate chart. -/
theorem contDiffAt_flatExteriorDerivative {k : ℕ} {alpha : E → E [⋀^Fin k]→L[ℝ] F}
    {y : E} (h : ContDiffAt ℝ ∞ alpha y) : ContDiffAt ℝ ∞ (extDeriv alpha) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ alpha) y := h.fderiv_right (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).contDiff.contDiffAt.comp y hd

/-- The coordinate expressions of an actual tangent tensor field agree on
chart overlaps by pullback along the genuine coordinate change. -/
theorem chartForm_transition {k : ℕ} (alpha : CoefficientFormField E M F k)
    {x z : M} {y : E} (h : y ∈ (chartTransition (E := E) x z).source) :
    chartForm alpha z y =
      (chartForm alpha x (chartTransition (E := E) x z y)).compContinuousLinearMap
        (fderiv ℝ (chartTransition (E := E) x z : E → E) y) := by
  let g : E → E := chartTransition (E := E) x z
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g y :=
    contMDiffAt_chartTransition h
  have hyx : g y ∈ (chartAt E x).target :=
    (chartAt E x).map_source (chartTransition_source h).2
  have hi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((chartAt E x).symm : E → M) (g y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hyx
  have heq : ((chartAt E x).symm : E → M) ∘ g =ᶠ[𝓝 y] ((chartAt E z).symm : E → M) := by
    filter_upwards [(chartTransition (E := E) x z).open_source.mem_nhds h] with w hw
    exact (chartAt E x).left_inv (chartTransition_source hw).2
  have hpoint : (chartAt E x).symm (g y) = (chartAt E z).symm y :=
    heq.eq_of_nhds
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp y (hi.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd
  refine ContinuousAlternatingMap.ext (fun v => ?_)
  simp only [chartForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change alpha ((chartAt E z).symm y)
      (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E z).symm : E → M) y (v i)) =
    alpha ((chartAt E x).symm (g y))
      (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E x).symm : E → M) (g y)
        (fderiv ℝ g y (v i)))
  rw [hpoint]
  congr 1
  funext i
  exact (DFunLike.congr_fun hd (v i)).symm

/-- The tangent field obtained by computing the native exterior derivative
in a chart and pushing it to the actual tangent space at its center. -/
def exteriorDerivativeField {k : ℕ} (alpha : CoefficientSmoothForm E M F k) : CoefficientFormField E M F (k + 1) :=
  fun x =>
    (extDeriv (chartForm alpha.field x) (chartAt E x x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x)

/-- The tangent definition of the derivative agrees with the native local
exterior derivative in every chart, not just in the selected chart. -/
theorem chartForm_exteriorDerivativeField {k : ℕ} (alpha : CoefficientSmoothForm E M F k)
    (x : M) {y : E} (hy : y ∈ (chartAt E x).target) :
    chartForm (exteriorDerivativeField alpha) x y = extDeriv (chartForm alpha.field x) y := by
  let z : M := (chartAt E x).symm y
  let g : E → E := chartTransition (E := E) z x
  have hz : z ∈ (chartAt E z).source := mem_chart_source E z
  have hg : y ∈ (chartTransition (E := E) z x).source := by
    rw [chartTransition, OpenPartialHomeomorph.trans_source]
    exact ⟨hy, hz⟩
  have heq : chartForm alpha.field x =ᶠ[𝓝 y]
      (fun u => (chartForm alpha.field z (g u)).compContinuousLinearMap (fderiv ℝ g u)) := by
    filter_upwards [(chartTransition (E := E) z x).open_source.mem_nhds hg] with w hw
    exact chartForm_transition alpha.field hw
  have hi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((chartAt E x).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E z : M → E) z :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hz
  have hf : fderiv ℝ g y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E z : M → E) z).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E x).symm : E → M) y) := by
    have hd := mfderiv_comp y (hc.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact hd
  have hlocal : DifferentiableAt ℝ (chartForm alpha.field z) (g y) :=
    (alpha.contDiffAt_chartForm z ((chartAt E z).map_source hz)).differentiableAt (by simp)
  rw [heq.extDeriv_eq, extDeriv_pullback hlocal (contDiffAt_chartTransition hg) (by simp),
    hf]
  exact ContinuousAlternatingMap.ext (fun _ => rfl)

/-- The genuine exterior derivative of a smooth differential form. -/
def CoefficientSmoothForm.exteriorDerivative {k : ℕ} (alpha : CoefficientSmoothForm E M F k) : CoefficientSmoothForm E M F (k + 1) :=
  ⟨exteriorDerivativeField alpha, fun x => by
    have h : ContDiffOn ℝ ∞ (extDeriv (chartForm alpha.field x)) (chartAt E x).target :=
      fun _ hy => (contDiffAt_flatExteriorDerivative
        (alpha.contDiffAt_chartForm x hy)).contDiffWithinAt
    exact h.congr (fun _ hy => chartForm_exteriorDerivativeField alpha x hy)⟩

/-- The actual smooth exterior derivative squares to zero. -/
theorem CoefficientSmoothForm.exteriorDerivative_exteriorDerivative {k : ℕ} (alpha : CoefficientSmoothForm E M F k) :
    alpha.exteriorDerivative.exteriorDerivative.field = 0 := by
  funext x
  let y := chartAt E x x
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have h : chartForm alpha.exteriorDerivative.field x =ᶠ[𝓝 y] extDeriv (chartForm alpha.field x) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hy] with z hz
    exact chartForm_exteriorDerivativeField alpha x hz
  change (extDeriv (chartForm alpha.exteriorDerivative.field x) y).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x) = 0
  rw [h.extDeriv_eq, extDeriv_extDeriv_apply (alpha.contDiffAt_chartForm x hy) (by simp)]
  exact ContinuousAlternatingMap.ext (fun _ => rfl)
/-- The existing complex exterior derivative is the coefficient
exterior derivative at F = ℂ. -/
abbrev SmoothForm.exteriorDerivative {k : ℕ} (alpha : SmoothForm E M k) : SmoothForm E M (k+1) :=
  CoefficientSmoothForm.exteriorDerivative alpha

theorem SmoothForm.exteriorDerivative_exteriorDerivative {k : ℕ} (alpha : SmoothForm E M k) :
    alpha.exteriorDerivative.exteriorDerivative.field = 0 :=
  CoefficientSmoothForm.exteriorDerivative_exteriorDerivative alpha

end

end

end TruthMines.Core.AlgebraicGeometry.Hodge
