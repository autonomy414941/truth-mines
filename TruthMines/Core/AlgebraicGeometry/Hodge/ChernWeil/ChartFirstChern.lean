module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorDegreeTwo
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HodgeCircleType
import Mathlib.Data.Fin.VecNotation

/-!
# The degree-two Chern trace on the actual manifold

The global trace transgression identifies the local Chern curvature traces
with the normalized de Rham first Chern class of the same native bundle.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle Filter IsManifold Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem derivativeField_apply_center {k : ℕ}
    (a : SmoothForm E M k) (x : M) (w : Fin (k+1) → E) :
    a.exteriorDerivative.field x w = extDeriv (chartForm a.field x) (chartAt E x x) w := by
  have hcenter : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := x)
  change ((extDeriv (chartForm a.field x) (chartAt E x x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x)) w = _
  rw [hcenter]
  rfl

private theorem zeroForm_exteriorDerivative_center
    (p : SmoothForm E M 0) (x : M) (u : E) :
    p.exteriorDerivative.field x (fun _ => u) =
      fderiv ℝ (fun y => p.field ((chartAt E x).symm y) Fin.elim0) (chartAt E x x) u := by
  let y := chartAt E x x
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  rw [derivativeField_apply_center, extDeriv_apply
    ((p.contDiffAt_chartForm x hy).differentiableAt (by simp)), Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 2
  funext q
  rw [chartForm_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- The exterior derivative of a covector field, evaluated on a pair of vectors. -/
theorem extDeriv_oneCovector {L : E → E →L[ℝ] ℂ} {x u v : E}
    (hL : DifferentiableAt ℝ L x) :
    extDeriv (fun y => WeightedBundleCharts.oneCovector (L y)) x ![u,v] =
      fderiv ℝ (fun y => L y v) x u - fderiv ℝ (fun y => L y u) x v := by
  let A := (WeightedBundleCharts.oneCovector (E := E)).toContinuousLinearEquiv
  have hA : DifferentiableAt ℝ (fun y => A (L y)) x := A.differentiableAt.comp x hL
  change extDeriv (fun y => A (L y)) x ![u,v] = _
  rw [extDeriv_apply hA, Fin.sum_univ_two]
  have h0 : (fun y => A (L y) ((0 : Fin 2).removeNth (![u,v]))) = fun y => L y v := rfl
  have h1 : (fun y => A (L y) ((1 : Fin 2).removeNth (![u,v]))) = fun y => L y u := rfl
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem chartInverse_nhds_open {s : Set M} (hs : IsOpen s) {x : M} (he : x ∈ s) :
    ∀ᶠ y in 𝓝 (chartAt E x x), y ∈ (chartAt E x).target ∧ (chartAt E x).symm y ∈ s := by
  have hy : chartAt E x x ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hxe : (chartAt E x).symm (chartAt E x x) ∈ s := by
    rwa [(chartAt E x).left_inv (mem_chart_source E x)]
  filter_upwards [(chartAt E x).open_target.mem_nhds hy,
    (chartAt E x).continuousAt_symm hy (hs.mem_nhds hxe)] with y hy' he'
  exact ⟨hy',he'⟩

/-- An exterior derivative represents the zero de Rham class. -/
theorem deRhamClass_exteriorDerivative_toClosed {k : ℕ} (β : SmoothForm E M k) :
    deRhamClass (exteriorDerivativeToClosed k β) = 0 := by
  let _ : AddCommGroup ↥(closedForms (E := E) (M := M) (k + 1)) :=
    Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M (k + 1)) (closedForms (k + 1))
  rw [← deRhamClass_zero (k + 1), deRhamClass_eq_iff]
  have he : exteriorDerivativeToClosed k β - (0 : ↥(closedForms (E := E) (M := M) (k + 1))) =
      exteriorDerivativeToClosed k β := by
    apply Subtype.ext
    change (exteriorDerivativeToClosed k β).val - (0 : SmoothForm E M (k + 1)) =
      (exteriorDerivativeToClosed k β).val
    exact sub_zero (exteriorDerivativeToClosed k β).val
  erw [he]
  exact ⟨β,rfl⟩

namespace WeightedBundleCharts

variable [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

local notation "Charts" => WeightedBundleCharts (E := E) (κ := κ) V
local notation "Frame" => Trivialization (κ → ℂ) (π (κ → ℂ) V)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)] in
private theorem projectorCurvature_one_in_frame (c : Charts ι) (e : Frame) [MemTrivializationAtlas e]
    {x : M} (he : x ∈ e.baseSet) (u v : E) :
    let U := c.frameInclusion e ∘ (chartAt E x).symm
    let W := c.frameRetraction e ∘ (chartAt E x).symm
    let y := chartAt E x x
    (SmoothFormMatrix.projectorCurvatureForm c.projector 1).field x ![u,v] =
      Matrix.trace ((U y * W y) * (fderiv ℝ (fun q => U q * W q) y u *
        fderiv ℝ (fun q => U q * W q) y v - fderiv ℝ (fun q => U q * W q) y v *
        fderiv ℝ (fun q => U q * W q) y u)) := by
  dsimp only
  let U := c.frameInclusion e ∘ (chartAt E x).symm
  let W := c.frameRetraction e ∘ (chartAt E x).symm
  let y := chartAt E x x
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hx : (chartAt E x).symm y = x := (chartAt E x).left_inv (mem_chart_source E x)
  have he' : (chartAt E x).symm y ∈ e.baseSet := hx.symm ▸ he
  have hU : ContDiffAt ℝ ∞ U y := c.contDiffAt_chartFrameInclusion e hy he'
  have hW : ContDiffAt ℝ ∞ W y := c.contDiffAt_chartFrameRetraction e hy he'
  have hp := (contDiffAt_rectangularMatrix_mul hU hW).differentiableAt (by simp)
  have eP : c.projector.map (evalDegreeZero x) = U y * W y := by
    ext1 i j
    simpa only [Matrix.map_apply, evalDegreeZero_apply, U, W, Function.comp_apply, hx] using
      (c.frameInclusion_mul_frameRetraction e he i j).symm
  have eD (w : E) :
      (SmoothFormMatrix.exteriorDerivative c.projector).map (evalForm x (fun _ : Fin 1 => w)) =
        fderiv ℝ (fun q => U q * W q) y w := by
    ext1 i j
    have heq :
        (fun q => (c.projector i j).field ((chartAt E x).symm q) Fin.elim0) =ᶠ[𝓝 y]
          (fun q => (U q * W q) i j) :=
      (chartInverse_nhds_open e.open_baseSet he).mono
        (fun _ hq => (c.frameInclusion_mul_frameRetraction e hq.2 i j).symm)
    simp only [Matrix.map_apply, SmoothFormMatrix.exteriorDerivative_apply, evalForm_apply]
    erw [zeroForm_exteriorDerivative_center, heq.fderiv_eq (𝕜 := ℝ)]
    exact fderiv_matrix_entry hp i j
  rw [SmoothFormMatrix.projectorCurvatureForm_one_field c.projector c.isProjector, eP, eD u, eD v]

/-- In the chosen frame, the unnormalized degree-two projector trace plus
the exterior derivative of the descended correction is the trace of
the genuine Chern curvature. -/
theorem firstChern_corrected_field (c : Charts ι) (e : Frame) [MemTrivializationAtlas e]
    {x : M} (he : x ∈ e.baseSet) (u v : E) :
    let y := chartAt E x x
    (SmoothFormMatrix.projectorCurvatureForm c.projector 1 +
      (c.globalChernTraceDifference).exteriorDerivative).field x ![u,v] =
        Matrix.trace (chernLocalCurvature (c.chartGram e x) (fun q => (c.chartGram e x q)⁻¹) y u v) := by
  dsimp only
  let U := c.frameInclusion e ∘ (chartAt E x).symm
  let W := c.frameRetraction e ∘ (chartAt E x).symm
  let y := chartAt E x x
  let H := c.chartGram e x
  let Hi := fun q => (H q)⁻¹
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hx : (chartAt E x).symm y = x := (chartAt E x).left_inv (mem_chart_source E x)
  have he' : (chartAt E x).symm y ∈ e.baseSet := hx.symm ▸ he
  have hU : ContDiffAt ℝ ∞ U y := c.contDiffAt_chartFrameInclusion e hy he'
  have hW : ContDiffAt ℝ ∞ W y := c.contDiffAt_chartFrameRetraction e hy he'
  have hH : ContDiffAt ℝ ∞ H y := contDiffAt_gram hU
  have hHi : ContDiffAt ℝ ∞ Hi y := contDiffAt_gram_inverse hU _ (c.frameRetraction_mul_frameInclusion e he')
  have hleft : (fun q => W q * U q) =ᶠ[𝓝 y] (fun _ => 1) :=
    (chartInverse_nhds_open e.open_baseSet he).mono (fun _ hq => c.frameRetraction_mul_frameInclusion e hq.2)
  have hβ := (contDiffAt_connectionTraceDifference hU hW hH hHi).differentiableAt (by simp)
  have hchart :
      chartForm (c.globalChernTraceDifference).field x =ᶠ[𝓝 y] fun q =>
        oneCovector (connectionTraceDifference U W H Hi q) :=
    (chartInverse_nhds_open e.open_baseSet he).mono (fun _ hq => c.chartForm_globalChernTraceDifference e hq.1 hq.2)
  change (SmoothFormMatrix.projectorCurvatureForm c.projector 1).field x ![u,v] +
    (c.globalChernTraceDifference).exteriorDerivative.field x ![u,v] =
      Matrix.trace (chernLocalCurvature H Hi y u v)
  erw [derivativeField_apply_center (c.globalChernTraceDifference) x (![u,v] : Fin 2 → E),
    hchart.extDeriv_eq, extDeriv_oneCovector hβ]
  erw [traceDifference_antisym_deriv hU hW hH hHi hleft, c.projectorCurvature_one_in_frame e he u v]
  abel

/-- The genuine closed degree-two trace before Chern normalization. -/
def correctedFirstChernTrace (c : Charts ι) : ↥(closedForms (E := E) (M := M) 2) :=
  (⟨SmoothFormMatrix.projectorCurvatureForm c.projector 1,
    LinearMap.mem_ker.mpr (SmoothFormMatrix.projectorCurvatureForm_closed c.isProjector 1)⟩ :
    ↥(closedForms (E := E) (M := M) 2)) +
  exteriorDerivativeToClosed 1 c.globalChernTraceDifference

/-- The normalized closed Chern representative, built from the genuine
projector trace and its exact transgression. -/
def holomorphicFirstChernClosedForm (c : Charts ι) : ↥(closedForms (E := E) (M := M) 2) :=
  closedWedge (closedConstantZeroForm (SmoothFormMatrix.chernNormalization 1)) c.correctedFirstChernTrace

private theorem correctedFirstChernTrace_class (c : Charts ι) :
    deRhamClass c.correctedFirstChernTrace =
      deRhamClass (⟨SmoothFormMatrix.projectorCurvatureForm c.projector 1,
        LinearMap.mem_ker.mpr (SmoothFormMatrix.projectorCurvatureForm_closed c.isProjector 1)⟩ :
        ↥(closedForms (E := E) (M := M) 2)) := by
  have hExact := deRhamClass_exteriorDerivative_toClosed c.globalChernTraceDifference
  rw [correctedFirstChernTrace, deRhamClass_add, hExact, add_zero]

/-- The actual closed Chern form represents the existing smooth bundle
Chern character in degree two. -/
theorem holomorphicFirstChernClosedForm_class (c : Charts ι) :
    deRhamClass c.holomorphicFirstChernClosedForm = c.chernComponent 1 := by
  rw [holomorphicFirstChernClosedForm, c.chernComponent_eq_projector,
    SmoothFormMatrix.projectorChernClass_eq, SmoothFormMatrix.projectorChernClosedForm_one_eq_normalized,
    ← deRhamCup_class, ← deRhamCup_class, correctedFirstChernTrace_class]

/-- Values of the closed first Chern representative: the normalized corrected
curvature trace. -/
theorem holomorphicFirstChernClosedForm_field (c : Charts ι) (x : M) (w : Fin 2 → E) :
    c.holomorphicFirstChernClosedForm.val.field x w =
      SmoothFormMatrix.chernNormalization 1 * c.correctedFirstChernTrace.val.field x w := by
  rw [holomorphicFirstChernClosedForm, closedWedge_val, closedConstantZeroForm_val]
  have hw : w ∘ finCongr (Nat.zero_add 2) = w := by
    funext i
    rfl
  have h := wedge_degreeZero_field (constantZeroForm (SmoothFormMatrix.chernNormalization 1))
    c.correctedFirstChernTrace.val x w
  erw [hw] at h
  simpa only [constantZeroForm_apply] using h

/-- The closed first Chern representative has Hodge circle type (1,1). -/
theorem holomorphicFirstChernClosedForm_type11 (c : Charts ι) :
    c.holomorphicFirstChernClosedForm.val.HasHodgeType 1 := by
  apply SmoothForm.hasHodgeType11_of_complexStructure
  intro x u v
  let e := trivializationAt (κ → ℂ) V x
  let _ : MemTrivializationAtlas e :=
    inferInstanceAs (MemTrivializationAtlas (trivializationAt (κ → ℂ) V x))
  let y := chartAt E x x
  let U := c.frameInclusion e ∘ (chartAt E x).symm
  let W := c.frameRetraction e ∘ (chartAt E x).symm
  let H := c.chartGram e x
  let Hi := fun q => (H q)⁻¹
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt (κ → ℂ) V x
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hxy : (chartAt E x).symm y = x := (chartAt E x).left_inv (mem_chart_source E x)
  have he' : (chartAt E x).symm y ∈ e.baseSet := hxy.symm ▸ he
  have hVU : W y * U y = 1 := c.frameRetraction_mul_frameInclusion e he'
  have hU : ContDiffAt ℝ ∞ U y := c.contDiffAt_chartFrameInclusion e hy he'
  have hH : ContDiffAt ℝ ∞ H y := contDiffAt_gram hU
  have hHi : ContDiffAt ℝ ∞ Hi y := contDiffAt_gram_inverse hU _ hVU
  have hl : (fun t => Hi t * H t) =ᶠ[𝓝 y] (fun _ => 1) := by
    refine (chartInverse_nhds_open e.open_baseSet he).mono fun t ht => ?_
    have hVU' : W t * U t = 1 := c.frameRetraction_mul_frameInclusion e ht.2
    exact Matrix.nonsing_inv_mul (H t) ((Matrix.isUnit_iff_isUnit_det _).mp
      (gram_isUnit_of_leftInverse (U t) (W t) hVU'))
  have hr : H y * Hi y = 1 := Matrix.mul_nonsing_inv (H y) ((Matrix.isUnit_iff_isUnit_det _).mp
    (gram_isUnit_of_leftInverse (U y) (W y) hVU))
  have hp (a b : E) : Matrix.vecCons a (fun _ : Fin 1 => b) = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  erw [hp (Complex.I • u) (Complex.I • v), hp u v, c.holomorphicFirstChernClosedForm_field,
    c.holomorphicFirstChernClosedForm_field]
  change SmoothFormMatrix.chernNormalization 1 *
      (SmoothFormMatrix.projectorCurvatureForm c.projector 1 +
        c.globalChernTraceDifference.exteriorDerivative).field x ![Complex.I • u, Complex.I • v] =
    SmoothFormMatrix.chernNormalization 1 *
      (SmoothFormMatrix.projectorCurvatureForm c.projector 1 +
        c.globalChernTraceDifference.exteriorDerivative).field x ![u,v]
  rw [c.firstChern_corrected_field e he, c.firstChern_corrected_field e he,
    chernLocalCurvature_type11_of_smooth hH hHi hl hr]

end WeightedBundleCharts
end
end TruthMines.Core.AlgebraicGeometry.Hodge
