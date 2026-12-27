/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Point-normal frames and the first jet of the actual inverse metric

A tangent value extends to a smooth local field with zero whole
covariant derivative at the given point. A basis extended this way
remains a basis near the point, and the genuine Gram matrix and its
inverse have zero first derivative there under metric compatibility.
Neither local parallel fields nor a particular metric signature or
finite dimension is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.NormalFrame
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M

/-- Prescribe the value and cancel the full first covariant derivative
by one affine model-space field, pulled back by the actual chart. -/
theorem exists_normal_extension
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {p : M} (hp : p ∈ c.source) (u : TangentSpace I₀ p) :
    ∃ X : Fld, X p = u ∧ D X p = 0 ∧ CMDiff[c.source] ∞ (T% X) := by
  let b := Module.finBasis ℝ E
  let v := mvfderiv I₀ c p u
  let Γ := AtlasChart.connectionSymbol b c D p
  let w : (q : E) → TangentSpace I₀ q := fun z => v - Γ v (z-c p)
  let X : Fld := VectorField.mpullback I₀ I₀ c w
  have hw : ContDiff ℝ ∞ w := contDiff_const.sub ((Γ v).contDiff.comp (contDiff_id.sub contDiff_const))
  have hx : CMDiff[c.source] ∞ (T% X) := by
    intro q hq
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt.mpr hw.contDiffAt).mpullback_vectorField_preimage
      (contMDiffAt_of_mem_maximalAtlas hc hq) (AtlasChart.deriv_invertible c hc hq) (by simp)).contMDiffWithinAt
  have hvel (q : M) (hq : q ∈ c.source) : AtlasConnection.coordinateVelocity c X q = w (c q) :=
    (AtlasChart.deriv_invertible c hc hq).self_apply_inverse (w (c q))
  have hwp : w (c p) = v := by simp [w]
  have xv : X p = u := by
    obtain ⟨J,hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
    apply J.injective
    change J.toContinuousLinearMap (X p) = J.toContinuousLinearMap u
    rw [hJ]
    exact (hvel p hp).trans hwp
  have hwder : HasFDerivAt w (-(Γ v)) (c p) := by
    change HasFDerivAt ((fun _ : E => v) - (Γ v) ∘ (fun z => z - c p)) _ _
    simpa only [ContinuousLinearMap.comp_id,zero_sub,id_eq] using ((hasFDerivAt_const v (c p)).sub
      ((Γ v).hasFDerivAt.comp (c p) ((hasFDerivAt_id (c p)).sub_const (c p))))
  have he : AtlasConnection.coordinateVelocity c X =ᶠ[𝓝 p] w ∘ c := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact hvel q hq
  have hder (t : TangentSpace I₀ p) : mvfderiv I₀ (AtlasConnection.coordinateVelocity c X) p t =
      -(Γ v (mvfderiv I₀ c p t)) := by
    change (mfderiv I₀ 𝓘(ℝ,E) (AtlasConnection.coordinateVelocity c X) p) t = _
    rw [he.mfderiv_eq]
    change mvfderiv I₀ (w ∘ c) p t = _
    rw [mvfderiv_comp_apply (g := w) (f := (c : M → E)) p
      hwder.differentiableAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp))]
    rw [mvfderiv_eq_fderiv,hwder.fderiv]
    rfl
  refine ⟨X,xv,?_,hx⟩
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨J,hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
  apply J.injective
  change J.toContinuousLinearMap (D X p t) = J.toContinuousLinearMap 0
  rw [hJ, map_zero, AtlasChart.projected_covariant_action_vec b c hc D hp X
    (((hx p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)),
    hder t,hvel p hp,hwp,neg_add_cancel]

/-- A normal pair of extensions makes the whole metric first jet vanish. -/
theorem pairField_zero_firstJet (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)) (hg : g.Compatible D)
    {p : M} (X Y : PseudoRiemannianMetric.TangentField I₀ M)
    (hX : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent (fun q => TotalSpace.mk' E q (X q)) p) (hY : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent (fun q => TotalSpace.mk' E q (Y q)) p)
    (zX : D X p = 0) (zY : D Y p = 0) : HasMFDerivAt I₀ 𝓘(ℝ,ℝ) (g.pairField X Y) p 0 := by
  have z : mfderiv I₀ 𝓘(ℝ,ℝ) (g.pairField X Y) p = 0 := by
    ext t
    simpa [zX,zY] using hg p X Y hX hY t
  rw [←z]
  exact (g.pairField_mdifferentiableAt X Y p hX hY).hasMFDerivAt

open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

omit [IsManifold I₀ ∞ M] in
private theorem matrix_zero_jet {p : M} (G : M → Mat)
    (h : ∀ i j : ι, HasMFDerivAt I₀ 𝓘(ℝ,ℝ) (fun q => G q i j) p 0) :
    HasMFDerivAt I₀ 𝓘(ℝ,Mat) G p 0 := by
  classical
  let u (i j : ι) : ℝ →L[ℝ] Mat :=
    (Matrix.singleLinearMap ℝ i j : ℝ →ₗ[ℝ] Mat).toContinuousLinearMap
  let f (i j : ι) : M → Mat := fun q => u i j (G q i j)
  have part (i j : ι) : HasMFDerivAt I₀ 𝓘(ℝ,Mat) (f i j) p 0 := by
    simpa [f,Function.comp_def] using ((u i j).hasFDerivAt.hasMFDerivAt.comp p (h i j))
  have row (i : ι) : HasMFDerivAt I₀ 𝓘(ℝ,Mat) (∑ j : ι, f i j) p 0 := by
    simpa only [Finset.sum_const_zero] using
      (HasMFDerivAt.sum (t := Finset.univ) (f := f i) (f' := fun _ => 0) (fun j _ => part i j))
  have all : HasMFDerivAt I₀ 𝓘(ℝ,Mat) (∑ i : ι, ∑ j : ι, f i j) p 0 := by
    simpa only [Finset.sum_const_zero] using
      (HasMFDerivAt.sum (t := Finset.univ) (f := fun i => ∑ j : ι, f i j)
        (f' := fun _ => 0) (fun i _ => row i))
  have e : (∑ i : ι, ∑ j : ι, f i j) = G := by
    funext q
    simp only [Finset.sum_apply]
    exact (Matrix.matrix_eq_sum_single (G q)).symm
  rwa [e] at all

omit [IsManifold I₀ ∞ M] in
theorem inverse_matrix_zero_jet {p : M} (G : M → Mat) (hu : IsUnit (G p))
    (h : ∀ i j : ι, HasMFDerivAt I₀ 𝓘(ℝ,ℝ) (fun q => G q i j) p 0)
    (i j : ι) : HasMFDerivAt I₀ 𝓘(ℝ,ℝ) (fun q => (G q)⁻¹ i j) p 0 := by
  have f := matrix_zero_jet G h
  have v : DifferentiableAt ℝ (Ring.inverse : Mat → Mat) (G p) := differentiableAt_inverse hu
  have iv : HasMFDerivAt I₀ 𝓘(ℝ,Mat) (fun q => (G q)⁻¹) p 0 := by
    have e : (fun q : M => (G q)⁻¹) = fun q : M => Ring.inverse (G q) := funext fun q => Matrix.nonsing_inv_eq_ringInverse (G q)
    rw [e]
    simpa only [Function.comp_def,ContinuousLinearMap.comp_zero] using
      (v.hasFDerivAt.hasMFDerivAt.comp p f)
  let proj : Mat →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap
  change HasMFDerivAt I₀ 𝓘(ℝ,ℝ) (fun q => proj ((G q)⁻¹)) p 0
  simpa only [Function.comp_def,ContinuousLinearMap.comp_zero] using (proj.hasFDerivAt.hasMFDerivAt.comp p iv)



/-- No multiplication/differentiation of a frame identity valid at just one
point: the columns remain a genuine basis nearby, and the inverse Gram matrix
may vary there, but its first jet vanishes at the base point. -/
theorem moving_frame_metric (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)) (hg : g.Compatible D)
    {p : M} (b : Module.Basis (ι) ℝ (TangentSpace I₀ p))
    (F : ι → PseudoRiemannianMetric.TangentField I₀ M)
    (hb : ∀ i, F i p = b i)
    (hf : ∀ i, MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent (fun q => TotalSpace.mk' E q (F i q)) p)
    (hz : ∀ i, D (F i) p = 0) :
    let G : M → Mat := fun q i j => g.form q (F i q) (F j q)
    (∀ᶠ q in 𝓝 p, ∃ B : Module.Basis (ι) ℝ (TangentSpace I₀ q), ∀ i, B i = F i q) ∧
      ∀ i j : ι, HasMFDerivAt I₀ 𝓘(ℝ,ℝ) (fun q => (G q)⁻¹ i j) p 0 := by
  classical
  let G : M → Mat := fun q i j => g.form q (F i q) (F j q)
  have ge : G p = ChartMetricGram.gram g p b := by
    ext i j
    simp [G,ChartMetricGram.gram,hb]
  have unit : IsUnit (G p) := ge ▸ ChartMetricGram.gram_unit g p b
  have entries (i j : ι) : HasMFDerivAt I₀ 𝓘(ℝ,ℝ) (fun q => G q i j) p 0 :=
    pairField_zero_firstJet g D hg (F i) (F j) (hf i) (hf j) (hz i) (hz j)
  refine ⟨?_, inverse_matrix_zero_jet G unit entries⟩
  have detp : (G p).det ≠ 0 := (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit))
  have cont : ContinuousAt (fun q => (G q).det) p :=
    ((continuous_id.matrix_det : Continuous (fun A : Mat => A.det)).continuousAt.comp (matrix_zero_jet G entries).continuousAt)
  filter_upwards [cont.eventually_ne detp] with q hq
  let L : TangentSpace I₀ q →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (g.form q (F i q)).toLinearMap
  have ind : LinearIndependent ℝ (fun i => F i q) :=
    LinearIndependent.of_comp L (Matrix.linearIndependent_cols_of_det_ne_zero hq)
  have dimq : Fintype.card (ι) = Module.finrank ℝ (TangentSpace I₀ q) := by
    change Fintype.card ι = Module.finrank ℝ E
    exact (Module.finrank_eq_card_basis b).symm
  rcases isEmpty_or_nonempty ι with he|hn
  · letI := he
    exact ⟨b,fun i => isEmptyElim i⟩
  · letI := hn
    exact ⟨basisOfLinearIndependentOfCardEqFinrank ind dimq,fun i =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ind dimq) i⟩



end TruthMines.Core.Geometry.Lorentzian.NormalFrame
