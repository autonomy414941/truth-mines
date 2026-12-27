module

public import TruthMines.Results.UntwistedSelfSimilarFillIn.HomotheticKostantMaxwell
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart
import TruthMines.Core.Geometry.Lorentzian.CurvatureDerivativeTensorial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# One-Sided Slice Transgression Rigidity, Interior Timelikeness, Straightness, and Flatness

Proves Parts 1–3 of `Claim.untwistedFillInRigidity` on any compact Hausdorff smooth spacelike
3-manifold with boundary `(S, 𝓡∂ 3)` immersed as a one-sided causal untwisted homothetic fill-in
`(ι, N)` in a 4-dimensional Lorentzian manifold `(M, g)` satisfying `Ric(g) = 0` and `ℒ_K g = 2 g`
on an open one-sided region `W ⊇ ι((𝓡∂ 3).interior S)`:

1. Smooth induced Riemannian metric `inducedSliceMetric` and transgression vector field
   `transgressionField` (`h(V, w) = transgressionBilin g D K (ι x) (dι_x w) (N x)`) on `(S, 𝓡∂ 3)`.
2. Boundary tangency `IsTangentialVector x (V x)` along `∂S` via density-extended homothetic
   decomposition on `ι(S)` and `transgression_normal_pairing_eq_zero`.
3. Interior divergence identity `metricDivergence h V x₀ = 4 * T[ω](N x₀, K (ι x₀))` via a local
   bump-blended Euclidean chart Riemannian metric, `metricDivergence_eq_covDivergence`, Weingarten
   symmetry cancellation against `transgressionBilin_skew`, and
   `transgression_spatial_rate_eq_four_maxwellStress`.
4. Global divergence integration (`global_divergence_eq_zero_of_boundary_tangent`) yielding
   `T[ω](N, K) = 0` on `S`, strict interior timelikeness `g(K, K) < 0` on `(𝓡∂ 3).interior S`,
   slice straightness `ω = 0` and `D K = id` on `ι(S)`, and slice curvature vanishing
   `curvatureTensor D hs ht = 0` on `ι(S)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle FiberBundle Filter MeasureTheory Set
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace TruthMines.Results.UntwistedSelfSimilarFillIn

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Core.Geometry.Lorentzian.TraceContraction

section InducedSliceAndTransgression

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (2 + 1)) S]
  [IsManifold (𝓡∂ (2 + 1)) ∞ S]

local notation "I₀" => 𝓘(ℝ, E)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (2 + 1)
local notation "H∂" => EuclideanHalfSpace (2 + 1)
local notation "Fld" => PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M
local notation "Conn" => CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)

/-- Rank-one continuous bilinear basis element `(u, w) ↦ u i * w j` on `Euc3`. -/
private def euc3RankOneBilin (i j : Fin (2 + 1)) : Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)

private theorem euc3_bilin_decomp (B : Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ) :
    B = ∑ i : Fin (2 + 1), ∑ j : Fin (2 + 1),
      (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • euc3RankOneBilin i j := by
  ext u w
  have hu : u = ∑ i : Fin (2 + 1), u i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  have hw : w = ∑ j : Fin (2 + 1), w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hu, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, euc3RankOneBilin, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  ring

private theorem contMDiffAt_real_mul
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X]
    {f₁ f₂ : X → ℝ} {x₀ : X}
    (hf₁ : ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ f₁ x₀) (hf₂ : ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ f₂ x₀) :
    ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => f₁ x * f₂ x) x₀ :=
  (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => p.1 * p.2) (f₁ x₀, f₂ x₀) from
    contDiff_mul.contMDiff.contMDiffAt).comp x₀ (hf₁.prodMk_space hf₂)

/-- Smoothness of the matrix inverse `x ↦ (G x)⁻¹` on any manifold `(X, IX)` when each entry of `G`
is smooth at `x₀` and `IsUnit (G x₀).det`, proved via Cramer's rule `G⁻¹ = (det G)⁻¹ • adjugate G`. -/
private theorem contMDiffAt_matrix_inv_entry
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X]
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : X → Matrix n n ℝ) {x₀ : X}
    (hG : ∀ i j : n, ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => G x i j) x₀)
    (hdet : (G x₀).det ≠ 0) (i j : n) :
    ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => (G x)⁻¹ i j) x₀ := by
  have hpoly_det : ∀ (M' : X → Matrix n n ℝ),
      (∀ r s : n, ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => M' x r s) x₀) →
      ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => (M' x).det) x₀ := by
    intro M' hM'
    have hfn : (fun x => (M' x).det) =
        fun x => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ k : n, M' x (σ k) k := by
      funext x
      simp [Matrix.det_apply']
    rw [hfn]
    refine ContMDiffAt.sum fun σ _ => ?_
    have hprod : ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => ∏ k : n, M' x (σ k) k) x₀ := by
      classical
      induction (Finset.univ : Finset n) using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact contMDiffAt_const (c := (1 : ℝ))
      | @insert a s ha ih =>
        have hfn_p : (fun x => ∏ k ∈ insert a s, M' x (σ k) k) =
            (fun x => M' x (σ a) a * ∏ k ∈ s, M' x (σ k) k) := by
          funext x; exact Finset.prod_insert ha
        rw [hfn_p]
        exact contMDiffAt_real_mul (hM' (σ a) a) ih
    exact contMDiffAt_real_mul
      (contMDiffAt_const (c := (Equiv.Perm.sign σ : ℝ))) hprod
  have hdet_sm : ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => (G x).det) x₀ := hpoly_det G hG
  have hadj_sm : ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => (G x).adjugate i j) x₀ := by
    have hfn : (fun x => (G x).adjugate i j) =
        fun x => (Matrix.updateRow (G x) j (Pi.single (M := fun _ : n => ℝ) i (1 : ℝ))).det := by
      funext x; rw [Matrix.adjugate_apply]
    rw [hfn]
    refine hpoly_det _ fun r s => ?_
    by_cases hrj : r = j
    · subst hrj
      simp only [Matrix.updateRow_self]
      exact contMDiffAt_const (I := IX) (I' := 𝓘(ℝ, ℝ)) (x := x₀)
        (c := Pi.single (M := fun _ : n => ℝ) i (1 : ℝ) s)
    · simp only [Matrix.updateRow_ne hrj]
      exact hG r s
  have hinv_det : ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun x => ((G x).det)⁻¹) x₀ :=
    (show ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Inv.inv (G x₀).det from
      (contDiffAt_inv ℝ hdet).contMDiffAt).comp x₀ hdet_sm
  have hfn_inv : (fun x => (G x)⁻¹ i j) = fun x => ((G x).det)⁻¹ * (G x).adjugate i j := by
    funext x
    simp [Matrix.inv_def, smul_eq_mul]
  rw [hfn_inv]
  exact contMDiffAt_real_mul hinv_det hadj_sm

/-- Trivialization frame field `x ↦ (trivializationAt Euc3 (TangentSpace I∂) x₀).symm x u` around
any point `x₀ : S` (interior or boundary). -/
private def sliceTrivField (x₀ : S) (u : Euc3) (x : S) : TangentSpace I∂ x :=
  (trivializationAt Euc3 (TangentSpace I∂) x₀).symm x u

private theorem sliceTrivField_contMDiffAt (x₀ : S) (u : Euc3) :
    ContMDiffAt I∂ (I∂).tangent ∞ (T% (sliceTrivField x₀ u)) x₀ := by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  let tr := trivializationAt Euc3 (TangentSpace I∂) x₀
  have hx₀_b : x₀ ∈ tr.baseSet := mem_baseSet_trivializationAt Euc3 (TangentSpace I∂) x₀
  have hev : (fun y => (tr ⟨y, sliceTrivField x₀ u y⟩).2) =ᶠ[𝓝 x₀] fun _ => u := by
    filter_upwards [tr.open_baseSet.mem_nhds hx₀_b] with y hy
    exact congrArg Prod.snd (tr.apply_mk_symm hy u)
  exact (contMDiffAt_const (c := u) :
    ContMDiffAt I∂ 𝓘(ℝ, Euc3) ∞ (fun _ : S => u) x₀).congr_of_eventuallyEq hev

/-- Induced bilinear form `(ι* g)_x(u, w) = g_{ι x}(dι_x u, dι_x w)` on `T_x S`. -/
def inducedSliceForm (g : LorentzianMetric I₀ M) (ι : S → M) (x : S) :
    TangentSpace I∂ x →L[ℝ] TangentSpace I∂ x →L[ℝ] ℝ :=
  (g.form (ι x)).bilinearComp (mfderiv I∂ I₀ ι x) (mfderiv I∂ I₀ ι x)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold (𝓡∂ (2 + 1)) ∞ S] in
theorem inducedSliceForm_apply (g : LorentzianMetric I₀ M) (ι : S → M) (x : S)
    (u w : TangentSpace I∂ x) :
    inducedSliceForm g ι x u w =
      g.form (ι x) (mfderiv I∂ I₀ ι x u) (mfderiv I∂ I₀ ι x w) := rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem push_slice_field_contMDiffAt
    {ι : S → M} (hι : ContMDiff I∂ I₀ ∞ ι)
    {V_S : (x : S) → TangentSpace I∂ x} {x₀ : S}
    (hV : ContMDiffAt I∂ (I∂).tangent ∞ (T% V_S) x₀) :
    ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞
      (fun x => TotalSpace.mk' E (ι x) (mfderiv I∂ I₀ ι x (V_S x))) x₀ := by
  have htm : ContMDiffAt (I∂).tangent (𝓘(ℝ, E)).tangent ∞ (tangentMap I∂ I₀ ι) ⟨x₀, V_S x₀⟩ :=
    (hι.contMDiffAt (x := x₀)).contMDiffAt_tangentMap (by simp)
  exact htm.comp x₀ hV

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Smooth induced Riemannian metric `h = ι* g` on `(S, 𝓡∂ 3)`. -/
def inducedSliceMetric (g : LorentzianMetric I₀ M) {ι : S → M}
    (hι : ContMDiff I∂ I₀ ∞ ι)
    (hsp : ∀ (x : S) (v : TangentSpace I∂ x), v ≠ 0 → 0 < g.sliceFlat I∂ ι x v v) :
    PseudoRiemannianMetric I∂ S where
  form := inducedSliceForm g ι
  smooth_form := by
    intro x₀
    rw [Bundle.contMDiffAt_section]
    let tr := trivializationAt Euc3 (TangentSpace I∂) x₀
    have hx₀_b : x₀ ∈ tr.baseSet := mem_baseSet_trivializationAt Euc3 (TangentSpace I∂) x₀
    let C : S → Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ := fun x =>
      (trivializationAt (Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ)
        (fun y : S => TangentSpace I∂ y →L[ℝ] TangentSpace I∂ y →L[ℝ] ℝ)
        x₀ ⟨x, inducedSliceForm g ι x⟩).2
    have hC_apply : ∀ᶠ x in 𝓝 x₀, ∀ u w : Euc3,
        C x u w = inducedSliceForm g ι x (sliceTrivField x₀ u x) (sliceTrivField x₀ w x) := by
      filter_upwards [tr.open_baseSet.mem_nhds hx₀_b] with x hx u w
      change ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I∂) (Euc3 →L[ℝ] ℝ)
        (fun y => TangentSpace I∂ y →L[ℝ] ℝ) x₀ x x₀ x (inducedSliceForm g ι x) u w = _
      rw [inCoordinates_apply_eq₂ hx hx
        (show x ∈ (trivializationAt ℝ (fun _ : S => ℝ) x₀).baseSet from trivial)]
      simp [sliceTrivField]
    have hC_entry : ∀ i j : Fin (2 + 1),
        ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
          (fun x => C x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x₀ := by
      intro i j
      have hpu := push_slice_field_contMDiffAt hι
        (sliceTrivField_contMDiffAt x₀ (EuclideanSpace.single i 1))
      have hpw := push_slice_field_contMDiffAt hι
        (sliceTrivField_contMDiffAt x₀ (EuclideanSpace.single j 1))
      have hg_comp := (g.smooth_form (ι x₀)).comp x₀ (hι.contMDiffAt (x := x₀))
      have hp := hg_comp.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hpu hpw
      have hsc : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
          (fun x => inducedSliceForm g ι x
            (sliceTrivField x₀ (EuclideanSpace.single i 1) x)
            (sliceTrivField x₀ (EuclideanSpace.single j 1) x)) x₀ := by
        change ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
          (fun x => g.form (ι x)
            (mfderiv I∂ I₀ ι x (sliceTrivField x₀ (EuclideanSpace.single i 1) x))
            (mfderiv I∂ I₀ ι x (sliceTrivField x₀ (EuclideanSpace.single j 1) x))) x₀
        simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
          (Bundle.contMDiffAt_totalSpace.mp hp).2
      exact hsc.congr_of_eventuallyEq (hC_apply.mono fun x hx =>
        hx (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    have hC_decomp : C = fun x => ∑ i : Fin (2 + 1), ∑ j : Fin (2 + 1),
        (C x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • euc3RankOneBilin i j := by
      funext x; exact euc3_bilin_decomp (C x)
    change ContMDiffAt I∂ _ ∞ C x₀
    rw [hC_decomp]
    exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      (hC_entry i j).smul (contMDiffAt_const (I := I∂) (I' := 𝓘(ℝ, Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ))
        (x := x₀) (c := euc3RankOneBilin i j))
  symmetric x u w := g.symmetric (ι x) _ _
  nondegenerate x := by
    intro u w heq
    by_contra hne
    have hpos : 0 < inducedSliceForm g ι x (u - w) (u - w) :=
      hsp x (u - w) (sub_ne_zero.mpr hne)
    have hzero : inducedSliceForm g ι x (u - w) = 0 := by
      rw [map_sub, heq, sub_self]
    rw [hzero, zero_apply] at hpos
    exact lt_irrefl 0 hpos

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem inducedSliceMetric_isRiemannian (g : LorentzianMetric I₀ M) {ι : S → M}
    (hι : ContMDiff I∂ I₀ ∞ ι)
    (hsp : ∀ (x : S) (v : TangentSpace I∂ x), v ≠ 0 → 0 < g.sliceFlat I∂ ι x v v) :
    IsRiemannian (inducedSliceMetric g hι hsp) :=
  fun x v hv => by
    change 0 < g.sliceFlat I∂ ι x v v
    exact hsp x v hv

omit [IsManifold (𝓡∂ (2 + 1)) ∞ S] in
/-- Smoothness of `x ↦ transgressionBilin g D K (ι x) (Y_M x) (Z_M x)` along `ι : S → M` for any
two smooth pullback tangent fields `Y_M, Z_M` along `ι`, assuming `K` is smooth on an open
neighborhood `U ⊇ range ι`. -/
private theorem transgressionBilin_along_contMDiffAt
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U : Set M} (hU : IsOpen U) (hK : CMDiff[U] ∞ (T% K))
    {ι : S → M} (hι : ContMDiff I∂ I₀ ∞ ι) (hrange : Set.range ι ⊆ U)
    {Y_M Z_M : (x : S) → TangentSpace I₀ (ι x)} {x₀ : S}
    (hY : ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (Y_M x)) x₀)
    (hZ : ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (Z_M x)) x₀) :
    ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
      (fun x => transgressionBilin g D K (ι x) (Y_M x) (Z_M x)) x₀ := by
  let p₀ := ι x₀
  have hp₀U : p₀ ∈ U := hrange ⟨x₀, rfl⟩
  let c := chartAt E p₀
  have hc_at : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀c : p₀ ∈ c.source := mem_chart_source E p₀
  let bE := Module.finBasis ℝ E
  let ιE := Fin (Module.finrank ℝ E)
  let X_M : ιE → Fld := fun r => AtlasChart.field c (bE r)
  have hXM_at (r : ιE) : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% (X_M r)) p₀ :=
    AtlasChart.field_smooth c hc_at (bE r) hp₀c
  have hKM_at : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% K) p₀ :=
    (hK p₀ hp₀U).contMDiffAt (hU.mem_nhds hp₀U)
  have hK_along :
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (K (ι x))) x₀ :=
    hKM_at.comp x₀ hι.contMDiffAt
  have hXM_along (r : ιE) :
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (X_M r (ι x))) x₀ :=
    (hXM_at r).comp x₀ hι.contMDiffAt
  have hpair_along : ∀ {A_M B_M : (x : S) → TangentSpace I₀ (ι x)},
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (A_M x)) x₀ →
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (B_M x)) x₀ →
      ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => g.form (ι x) (A_M x) (B_M x)) x₀ := by
    intro A_M B_M hA hB
    have hgf := (g.smooth_form p₀).comp x₀ hι.contMDiffAt
    have hp := hgf.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hA hB
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      (Bundle.contMDiffAt_totalSpace.mp hp).2
  have hω_along : ∀ {A_M B_M : (x : S) → TangentSpace I₀ (ι x)},
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (A_M x)) x₀ →
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (B_M x)) x₀ →
      ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
        (fun x => homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (A_M x) (B_M x)) x₀ := by
    intro A_M B_M hA hB
    have hDK_at := (covAction_contMDiffAt D hs hU hp₀U K hK).comp x₀ hι.contMDiffAt
    have h1 := hpair_along (hDK_at.clm_bundle_apply hA) hB
    have h2 := hpair_along (hDK_at.clm_bundle_apply hB) hA
    have hsub : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
        (fun x => (1 / 2 : ℝ) *
          (g.form (ι x) (D K (ι x) (A_M x)) (B_M x) -
            g.form (ι x) (D K (ι x) (B_M x)) (A_M x))) x₀ := by
      simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
        ((contMDiffAt_const (I := I∂) (I' := 𝓘(ℝ, ℝ)) (x := x₀) (c := (1 / 2 : ℝ))).smul
          (h1.sub h2))
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
      (homotheticBivector_apply g.toPseudoRiemannianMetric D K (ι x) (A_M x) (B_M x)).symm)
  -- Local Gram matrix `G_M x r s = g(X_M r (ι x), X_M s (ι x))` and its smooth inverse.
  let G_M : S → Matrix ιE ιE ℝ := fun x r s => g.form (ι x) (X_M r (ι x)) (X_M s (ι x))
  have hGM_sm (r s : ιE) : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => G_M x r s) x₀ :=
    hpair_along (hXM_along r) (hXM_along s)
  obtain ⟨bt₀, hbt₀, _⟩ := AtlasChart.tangentBasis_of_chart bE c hc_at hp₀c
  have hGM_eq : G_M x₀ = ChartMetricGram.gram g.toPseudoRiemannianMetric p₀ bt₀ := by
    ext r s; simp [G_M, ChartMetricGram.gram, X_M, hbt₀, p₀]
  have hGM_det : (G_M x₀).det ≠ 0 := by
    rw [hGM_eq]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit g.toPseudoRiemannianMetric p₀ bt₀)).ne_zero
  have hGMinv_sm (r s : ιE) : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => (G_M x)⁻¹ r s) x₀ :=
    contMDiffAt_matrix_inv_entry G_M hGM_sm hGM_det r s
  have hstress_along : ∀ {A_M : (x : S) → TangentSpace I₀ (ι x)},
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (A_M x)) x₀ →
      ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
        (fun x => maxwellStress g (ι x)
          (homotheticBivector g.toPseudoRiemannianMetric D K (ι x)) (K (ι x)) (A_M x)) x₀ := by
    intro A_M hA
    let expr : S → ℝ := fun x =>
      (∑ r : ιE, ∑ s : ιE, (G_M x)⁻¹ s r *
        homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (K (ι x)) (X_M r (ι x)) *
        homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (A_M x) (X_M s (ι x))) -
      (1 / 4 : ℝ) * g.form (ι x) (K (ι x)) (A_M x) *
        (∑ r : ιE, ∑ s : ιE, ∑ r' : ιE, ∑ s' : ιE,
          (G_M x)⁻¹ r' r * (G_M x)⁻¹ s' s *
          homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (X_M r (ι x)) (X_M s (ι x)) *
          homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (X_M r' (ι x)) (X_M s' (ι x)))
    have hexpr_sm : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ expr x₀ := by
      refine (ContMDiffAt.sum fun r _ => ContMDiffAt.sum fun s _ =>
        contMDiffAt_real_mul
          (contMDiffAt_real_mul (hGMinv_sm s r) (hω_along hK_along (hXM_along r)))
          (hω_along hA (hXM_along s))).sub ?_
      have hq : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
          (fun x => (1 / 4 : ℝ) * g.form (ι x) (K (ι x)) (A_M x)) x₀ := by
        simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
          ((contMDiffAt_const (I := I∂) (I' := 𝓘(ℝ, ℝ)) (x := x₀) (c := (1 / 4 : ℝ))).smul
            (hpair_along hK_along hA))
      exact contMDiffAt_real_mul hq (ContMDiffAt.sum fun r _ => ContMDiffAt.sum fun s _ =>
        ContMDiffAt.sum fun r' _ => ContMDiffAt.sum fun s' _ =>
          contMDiffAt_real_mul
            (contMDiffAt_real_mul
              (contMDiffAt_real_mul (hGMinv_sm r' r) (hGMinv_sm s' s))
              (hω_along (hXM_along r) (hXM_along s)))
            (hω_along (hXM_along r') (hXM_along s')))
    have hev : expr =ᶠ[𝓝 x₀]
        fun x => maxwellStress g (ι x)
          (homotheticBivector g.toPseudoRiemannianMetric D K (ι x)) (K (ι x)) (A_M x) := by
      filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hp₀c)] with x hx
      obtain ⟨bt, hbt, _⟩ := AtlasChart.tangentBasis_of_chart bE c hc_at hx
      have hG_bt : ChartMetricGram.gram g.toPseudoRiemannianMetric (ι x) bt = G_M x := by
        ext r s; simp [ChartMetricGram.gram, G_M, X_M, hbt]
      dsimp only [maxwellStress, expr]
      rw [traceContraction_product_in_basis g.toPseudoRiemannianMetric (ι x) bt,
        bivectorNormSq_in_moving_basis g (ι x) bt, hG_bt]
      simp only [hbt, X_M]
      rfl
    exact hexpr_sm.congr_of_eventuallyEq hev.symm
  dsimp only [transgressionBilin]
  exact (contMDiffAt_real_mul (hpair_along hK_along hY) (hstress_along hZ)).sub
    (contMDiffAt_real_mul (hstress_along hY) (hpair_along hK_along hZ))

/-- Transgression 1-form `w ↦ transgressionBilin g D K (ι x) (dι_x w) (N x)` on `T_x S`. -/
def transgressionOneForm (g : LorentzianMetric I₀ M) (D : Conn) (K : Fld)
    (ι : S → M) (N : (x : S) → TangentSpace I₀ (ι x)) (x : S) :
    TangentSpace I∂ x →L[ℝ] ℝ :=
  let hbiv := homotheticBivector g.toPseudoRiemannianMetric D K (ι x)
  let cN := maxwellStress g (ι x) hbiv (K (ι x)) (N x)
  let gN := g.form (ι x) (K (ι x)) (N x)
  let dι := mfderiv I∂ I₀ ι x
  let Lk : TangentSpace I∂ x →L[ℝ] ℝ := (g.form (ι x) (K (ι x))).comp dι
  let Lt_lin : TangentSpace I∂ x →ₗ[ℝ] ℝ :=
    { toFun := fun w => maxwellStress g (ι x) hbiv (K (ι x)) (dι w)
      map_add' := fun w₁ w₂ => by
        dsimp only [maxwellStress]
        rw [dι.map_add, (g.form (ι x) (K (ι x))).map_add, hbiv.map_add]
        have htr :
            traceContraction (g.toPseudoRiemannianMetric.musical (ι x)).symm
              (fun a c => hbiv (K (ι x)) a * (hbiv (dι w₁) + hbiv (dι w₂)) c) =
            traceContraction (g.toPseudoRiemannianMetric.musical (ι x)).symm
              (fun a c => hbiv (K (ι x)) a * hbiv (dι w₁) c) +
            traceContraction (g.toPseudoRiemannianMetric.musical (ι x)).symm
              (fun a c => hbiv (K (ι x)) a * hbiv (dι w₂) c) := by
          unfold traceContraction
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp only [add_apply]; ring
        rw [htr]
        ring
      map_smul' := fun r w => by
        dsimp only [maxwellStress, RingHom.id_apply, smul_eq_mul]
        rw [dι.map_smul, (g.form (ι x) (K (ι x))).map_smul, hbiv.map_smul, smul_eq_mul]
        have htr :
            traceContraction (g.toPseudoRiemannianMetric.musical (ι x)).symm
              (fun a c => hbiv (K (ι x)) a * (r • hbiv (dι w)) c) =
            r * traceContraction (g.toPseudoRiemannianMetric.musical (ι x)).symm
              (fun a c => hbiv (K (ι x)) a * hbiv (dι w) c) := by
          unfold traceContraction
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp only [smul_apply, smul_eq_mul]; ring
        rw [htr]
        ring }
  cN • Lk - gN • Lt_lin.toContinuousLinearMap

omit [CompleteSpace E] [IsManifold (𝓡∂ (2 + 1)) ∞ S] in
theorem transgressionOneForm_apply (g : LorentzianMetric I₀ M) (D : Conn) (K : Fld)
    (ι : S → M) (N : (x : S) → TangentSpace I₀ (ι x)) (x : S)
    (w : TangentSpace I∂ x) :
    transgressionOneForm g D K ι N x w =
      transgressionBilin g D K (ι x) (mfderiv I∂ I₀ ι x w) (N x) := by
  simp only [transgressionOneForm, transgressionBilin, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul]
  ring

/-- The raised transgression vector field `V` on `(S, 𝓡∂ 3)` defined by
`h_x(V x, w) = transgressionBilin g D K (ι x) (dι_x w) (N x)`. -/
def transgressionField (g : LorentzianMetric I₀ M) (D : Conn) (K : Fld)
    {ι : S → M} (hι : ContMDiff I∂ I₀ ∞ ι)
    (hsp : ∀ (x : S) (v : TangentSpace I∂ x), v ≠ 0 → 0 < g.sliceFlat I∂ ι x v v)
    (N : (x : S) → TangentSpace I₀ (ι x)) (x : S) : TangentSpace I∂ x :=
  ((inducedSliceMetric g hι hsp).musical x).symm (transgressionOneForm g D K ι N x)

omit [CompleteSpace E] in
theorem transgressionField_pair (g : LorentzianMetric I₀ M) (D : Conn) (K : Fld)
    {ι : S → M} (hι : ContMDiff I∂ I₀ ∞ ι)
    (hsp : ∀ (x : S) (v : TangentSpace I∂ x), v ≠ 0 → 0 < g.sliceFlat I∂ ι x v v)
    (N : (x : S) → TangentSpace I₀ (ι x)) (x : S) (w : TangentSpace I∂ x) :
    (inducedSliceMetric g hι hsp).form x (transgressionField g D K hι hsp N x) w =
      transgressionBilin g D K (ι x) (mfderiv I∂ I₀ ι x w) (N x) := by
  let h := inducedSliceMetric g hι hsp
  have hev := congrArg (fun L : Module.Dual ℝ (TangentSpace I∂ x) => L w)
    ((h.musical x).apply_symm_apply (transgressionOneForm g D K ι N x).toLinearMap)
  exact hev.trans (transgressionOneForm_apply g D K ι N x w)

/-- Global `C^∞` smoothness of `transgressionField` across all of `(S, 𝓡∂ 3)` (interior and
boundary). -/
theorem transgressionField_smooth (g : LorentzianMetric I₀ M) (D : Conn)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M} {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N) :
    ContMDiff I∂ (I∂).tangent ∞
      (T% (transgressionField g D K hF.smooth_immersion hF.spacelike N)) := by
  intro x₀
  let h := inducedSliceMetric g hF.smooth_immersion hF.spacelike
  let tr := trivializationAt Euc3 (TangentSpace I∂) x₀
  have hx₀_b : x₀ ∈ tr.baseSet := mem_baseSet_trivializationAt Euc3 (TangentSpace I∂) x₀
  let T_S : Fin (2 + 1) → (x : S) → TangentSpace I∂ x := fun i =>
    sliceTrivField x₀ (EuclideanSpace.single i 1)
  have hTS_at (i : Fin (2 + 1)) : ContMDiffAt I∂ (I∂).tangent ∞ (T% (T_S i)) x₀ :=
    sliceTrivField_contMDiffAt x₀ (EuclideanSpace.single i 1)
  let G_S : S → Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ := fun x i j =>
    h.form x (T_S i x) (T_S j x)
  have hGS_sm (i j : Fin (2 + 1)) : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => G_S x i j) x₀ := by
    have hpi := push_slice_field_contMDiffAt hF.smooth_immersion (hTS_at i)
    have hpj := push_slice_field_contMDiffAt hF.smooth_immersion (hTS_at j)
    have hgf := (g.smooth_form (ι x₀)).comp x₀ hF.smooth_immersion.contMDiffAt
    have hp := hgf.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hpi hpj
    change ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
      (fun x => g.form (ι x) (mfderiv I∂ I₀ ι x (T_S i x)) (mfderiv I∂ I₀ ι x (T_S j x))) x₀
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      (Bundle.contMDiffAt_totalSpace.mp hp).2
  let bE3 : Module.Basis (Fin (2 + 1)) ℝ Euc3 :=
    (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis
  let bt_x : ∀ {x : S}, x ∈ tr.baseSet → Module.Basis (Fin (2 + 1)) ℝ (TangentSpace I∂ x) :=
    fun {x} hx => bE3.map (tr.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
  have hbt_apply : ∀ {x : S} (hx : x ∈ tr.baseSet) (i : Fin (2 + 1)),
      bt_x hx i = T_S i x := by
    intro x hx i
    change (tr.continuousLinearEquivAt ℝ x hx).symm ((EuclideanSpace.basisFun (Fin (2 + 1)) ℝ) i) =
      T_S i x
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hGS_det : (G_S x₀).det ≠ 0 := by
    have hG_eq : G_S x₀ = ChartMetricGram.gram h x₀ (bt_x hx₀_b) := by
      ext i j; simp [G_S, ChartMetricGram.gram, hbt_apply hx₀_b]
    rw [hG_eq]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit h x₀ (bt_x hx₀_b))).ne_zero
  have hGSinv_sm (i j : Fin (2 + 1)) : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => (G_S x)⁻¹ i j) x₀ :=
    contMDiffAt_matrix_inv_entry G_S hGS_sm hGS_det i j
  let α_S : Fin (2 + 1) → S → ℝ := fun j x =>
    transgressionBilin g D K (ι x) (mfderiv I∂ I₀ ι x (T_S j x)) (N x)
  have hα_sm (j : Fin (2 + 1)) : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (α_S j) x₀ :=
    transgressionBilin_along_contMDiffAt g D hs hF.open_smooth_nbhd hF.smooth_field
      hF.smooth_immersion hF.range_subset
      (push_slice_field_contMDiffAt hF.smooth_immersion (hTS_at j))
      (hF.smooth_normal.contMDiffAt (x := x₀))
  let cV : Fin (2 + 1) → S → ℝ := fun i x => ∑ j : Fin (2 + 1), (G_S x)⁻¹ i j * α_S j x
  have hcV_sm (i : Fin (2 + 1)) : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (cV i) x₀ :=
    ContMDiffAt.sum fun j _ => contMDiffAt_real_mul (hGSinv_sm i j) (hα_sm j)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hvec_sm : ContMDiffAt I∂ 𝓘(ℝ, Euc3) ∞
      (fun x => ∑ i : Fin (2 + 1), cV i x • EuclideanSpace.single i (1 : ℝ)) x₀ :=
    ContMDiffAt.sum fun i _ =>
      (hcV_sm i).smul (contMDiffAt_const (I := I∂) (I' := 𝓘(ℝ, Euc3)) (x := x₀)
        (c := EuclideanSpace.single i (1 : ℝ)))
  refine hvec_sm.congr_of_eventuallyEq ?_
  filter_upwards [tr.open_baseSet.mem_nhds hx₀_b] with x hx
  let V := transgressionField g D K hF.smooth_immersion hF.spacelike N
  have hG_eq : ChartMetricGram.gram h x (bt_x hx) = G_S x := by
    ext i j; simp [G_S, ChartMetricGram.gram, hbt_apply hx]
  have hV_sum : V x = ∑ i : Fin (2 + 1), cV i x • T_S i x := by
    conv_lhs => rw [← (bt_x hx).sum_equivFun (V x)]
    rw [← ChartMetricGram.raise_components h x (bt_x hx) (V x), hG_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbt_apply hx i]
    congr 1
    simp only [cV, Matrix.mulVec, dotProduct, α_S]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbt_apply hx j, transgressionField_pair]
  have hlin : (tr ⟨x, V x⟩).2 = tr.continuousLinearMapAt ℝ x (V x) := by
    rw [Trivialization.continuousLinearMapAt_apply, tr.coe_linearMapAt_of_mem hx]
  rw [hlin, hV_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  have hti : tr.continuousLinearMapAt ℝ x (T_S i x) = (tr ⟨x, T_S i x⟩).2 := by
    rw [Trivialization.continuousLinearMapAt_apply, tr.coe_linearMapAt_of_mem hx]
  rw [hti]
  exact congrArg Prod.snd (tr.apply_mk_symm hx (EuclideanSpace.single i 1))

end InducedSliceAndTransgression

section BoundaryTangency

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (2 + 1)) S]
  [IsManifold (𝓡∂ (2 + 1)) ∞ S]

local notation "I₀" => 𝓘(ℝ, E)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (2 + 1)
local notation "H∂" => EuclideanHalfSpace (2 + 1)
local notation "Fld" => PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M
local notation "Conn" => CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)

/-- By continuity of `D K` on `U ⊇ range ι` and density of `(𝓡∂ 3).interior S` in `S`, the
homothetic decomposition `g(D_u K, v) = g(u, v) + ω(u, v)` extends from `W ⊇ ι(interior S)` to
every point `ι x` (`x : S`), including the boundary `∂S`. -/
theorem covDeriv_homothetic_decomp_on_slice
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M} {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N)
    (x₀ : S) (u v : TangentSpace I₀ (ι x₀)) :
    g.form (ι x₀) (D K (ι x₀) u) v =
      g.form (ι x₀) u v + homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀) u v := by
  let p₀ := ι x₀
  let c := chartAt E p₀
  have hc_at : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀c : p₀ ∈ c.source := mem_chart_source E p₀
  let A : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ u)
  let B : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ v)
  have hAp : A p₀ = u := by
    apply (AtlasChart.deriv_invertible c hc_at hp₀c).injective
    exact AtlasChart.push_field c hc_at _ hp₀c
  have hBp : B p₀ = v := by
    apply (AtlasChart.deriv_invertible c hc_at hp₀c).injective
    exact AtlasChart.push_field c hc_at _ hp₀c
  let Ω_M : Set M := U ∩ c.source
  have hΩ_M : IsOpen Ω_M := hF.open_smooth_nbhd.inter c.open_source
  let Ω_S : Set S := ι ⁻¹' Ω_M
  have hΩ_S : IsOpen Ω_S := hΩ_M.preimage hF.smooth_immersion.continuous
  have hx₀_Ω : x₀ ∈ Ω_S := ⟨hF.range_subset ⟨x₀, rfl⟩, hp₀c⟩
  let f₁ : S → ℝ := fun x => g.form (ι x) (D K (ι x) (A (ι x))) (B (ι x))
  let f₂ : S → ℝ := fun x =>
    g.form (ι x) (A (ι x)) (B (ι x)) +
      homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (A (ι x)) (B (ι x))
  have hf₁_cont : ContinuousOn f₁ Ω_S := by
    intro x hx
    have hA_at := AtlasChart.field_smooth c hc_at (mvfderiv I₀ c p₀ u) hx.2
    have hB_at := AtlasChart.field_smooth c hc_at (mvfderiv I₀ c p₀ v) hx.2
    have hp_sm := pair_covDeriv_contMDiffAt g.toPseudoRiemannianMetric D hs
      hF.open_smooth_nbhd hx.1 K hF.smooth_field A B hA_at hB_at
    exact (hp_sm.continuousAt.comp hF.smooth_immersion.continuous.continuousAt).continuousWithinAt
  have hf₂_cont : ContinuousOn f₂ Ω_S := by
    intro x hx
    have hA_at := AtlasChart.field_smooth c hc_at (mvfderiv I₀ c p₀ u) hx.2
    have hB_at := AtlasChart.field_smooth c hc_at (mvfderiv I₀ c p₀ v) hx.2
    have hpair_at : ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (fun q => g.form q (A q) (B q)) (ι x) := by
      have hp := (g.smooth_form (ι x)).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
        hA_at hB_at
      simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
        (Bundle.contMDiffAt_totalSpace.mp hp).2
    have hω_at := homotheticBivector_field_contMDiffAt g.toPseudoRiemannianMetric D hs
      hF.open_smooth_nbhd hx.1 K hF.smooth_field A B hA_at hB_at
    exact ((hpair_at.add hω_at).continuousAt.comp
      hF.smooth_immersion.continuous.continuousAt).continuousWithinAt
  have heq_int : Set.EqOn f₁ f₂ (Ω_S ∩ I∂.interior S) := by
    intro x ⟨_, hx_int⟩
    have hιW : ι x ∈ W := hF.interior_image_subset ⟨x, hx_int, rfl⟩
    exact covDeriv_homothetic_decomp_on g.toPseudoRiemannianMetric D hc ht
      hF.open_interior_region hF.homothetic_on_interior hιW (A (ι x)) (B (ι x))
  have hd : Dense (I∂.interior S) := (admissibleModel_halfSpace (N := S)).dense_interior
  have heq_all : f₁ x₀ = f₂ x₀ :=
    Set.EqOn.of_subset_closure heq_int hf₁_cont hf₂_cont inter_subset_left
      (hd.open_subset_closure_inter hΩ_S) hx₀_Ω
  simpa only [f₁, f₂, p₀, hAp, hBp] using heq_all

omit [CompleteSpace E] [IsManifold (𝓡∂ (2 + 1)) ∞ S] in
/-- In ambient dimension `4`, any vector orthogonal to the unit timelike normal `N x` lies in the
`3`-dimensional image `mfderiv I∂ I₀ ι x '' univ`. -/
theorem slice_orth_normal_eq_range_mfderiv
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M)
    {ι : S → M}
    (hsp : ∀ (x : S) (v : TangentSpace I∂ x), v ≠ 0 → 0 < g.sliceFlat I∂ ι x v v)
    {N : (x : S) → TangentSpace I₀ (ι x)}
    (hN_unit : ∀ x : S, g.form (ι x) (N x) (N x) = -1)
    (hN_orth : ∀ (x : S) (v : TangentSpace I∂ x), g.form (ι x) (N x) (mfderiv I∂ I₀ ι x v) = 0)
    (x : S) (w : TangentSpace I₀ (ι x)) :
    g.form (ι x) (N x) w = 0 ↔ ∃ v : TangentSpace I∂ x, mfderiv I∂ I₀ ι x v = w := by
  constructor
  · intro hw
    let L_ι : TangentSpace I∂ x →ₗ[ℝ] TangentSpace I₀ (ι x) := (mfderiv I∂ I₀ ι x).toLinearMap
    have hL_inj : Function.Injective L_ι := by
      intro v₁ v₂ heq
      by_contra hne
      have hpos : 0 < g.sliceFlat I∂ ι x (v₁ - v₂) (v₁ - v₂) :=
        hsp x (v₁ - v₂) (sub_ne_zero.mpr hne)
      have h0 : mfderiv I∂ I₀ ι x (v₁ - v₂) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr heq
      unfold LorentzianMetric.sliceFlat at hpos
      simp [h0] at hpos
    let L_N : TangentSpace I₀ (ι x) →ₗ[ℝ] ℝ := (g.form (ι x) (N x)).toLinearMap
    have hsub : LinearMap.range L_ι ≤ LinearMap.ker L_N := by
      rintro _ ⟨v, rfl⟩
      exact hN_orth x v
    have hdim_S : Module.finrank ℝ (TangentSpace I∂ x) = 3 := by
      change Module.finrank ℝ Euc3 = 3
      exact finrank_euclideanSpace_fin
    have hdim_M : Module.finrank ℝ (TangentSpace I₀ (ι x)) = 4 := hdim
    have hrank_P : Module.finrank ℝ (LinearMap.range L_ι) = 3 :=
      (LinearMap.finrank_range_of_inj hL_inj).trans hdim_S
    have hrange_N : LinearMap.range L_N = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨(-r) • N x, ?_⟩
      change g.form (ι x) (N x) ((-r) • N x) = r
      rw [map_smul, smul_eq_mul, hN_unit x]
      ring
    have hrank_Q : Module.finrank ℝ (LinearMap.ker L_N) = 3 := by
      have hsum := LinearMap.finrank_range_add_finrank_ker L_N
      rw [hrange_N, finrank_top, Module.finrank_self, hdim_M] at hsum
      omega
    have hPQ : LinearMap.range L_ι = LinearMap.ker L_N :=
      Submodule.eq_of_le_of_finrank_eq hsub (hrank_P.trans hrank_Q.symm)
    have hw_ker : w ∈ LinearMap.ker L_N := hw
    rw [← hPQ] at hw_ker
    exact hw_ker
  · rintro ⟨v, rfl⟩
    exact hN_orth x v

/-- For any Riemannian metric `h` on `(S, 𝓡∂ 3)`, a tangent vector `v` at a boundary point `x` is
tangential to `∂S` if and only if it is `h`-orthogonal to `outwardUnitNormal h x`. -/
theorem isTangentialVector_iff_orth_outwardUnitNormal
    (h : PseudoRiemannianMetric I∂ S) (hR : IsRiemannian h)
    {x : S} (hbd : I∂.IsBoundaryPoint x) (v : TangentSpace I∂ x) :
    IsTangentialVector x v ↔ h.form x (outwardUnitNormal h x) v = 0 := by
  have hnn : HasNonNullBoundary h := hasNonNullBoundary_of_isRiemannian h hR
  have hν : IsOutwardUnitNormal h x (outwardUnitNormal h x) :=
    outwardUnitNormal_spec h hnn hbd
  constructor
  · intro hv
    exact hν.2.1 v hv
  · intro horth
    let ν := outwardUnitNormal h x
    let e := chartAt H∂ x
    have he : e ∈ IsManifold.maximalAtlas I∂ ∞ S := IsManifold.chart_mem_maximalAtlas x
    have hx : x ∈ e.source := mem_chart_source H∂ x
    have hν0_neg : (chartCoordEquiv he hx ν).ofLp 0 < 0 := hν.2.2.2 e he hx
    let c₀ : ℝ := (chartCoordEquiv he hx v).ofLp 0 / (chartCoordEquiv he hx ν).ofLp 0
    let w : TangentSpace I∂ x := v - c₀ • ν
    have hw_tan : IsTangentialVector x w := by
      rw [isTangentialVector_iff_chart he hx hbd]
      change (chartCoordEquiv he hx (v - c₀ • ν)).ofLp 0 = 0
      rw [map_sub, map_smul]
      dsimp [c₀]
      have hne : (chartCoordEquiv he hx ν).ofLp 0 ≠ 0 := hν0_neg.ne
      change (chartCoordEquiv he hx v).ofLp 0 -
        ((chartCoordEquiv he hx v).ofLp 0 / (chartCoordEquiv he hx ν).ofLp 0) *
          (chartCoordEquiv he hx ν).ofLp 0 = 0
      rw [div_mul_cancel₀ _ hne, sub_self]
    have hνν : h.form x ν ν = 1 := boundarySign_eq_one_of_isRiemannian h hR hbd
    have hνw : h.form x ν w = 0 := hν.2.1 w hw_tan
    have hc₀ : c₀ = 0 := by
      have hv_decomp : v = w + c₀ • ν := by simp [w]
      have hp : h.form x ν v = h.form x ν w + c₀ * h.form x ν ν := by
        conv_lhs => rw [hv_decomp]
        rw [map_add, map_smul, smul_eq_mul]
      rw [horth, hνw, hνν, zero_add, mul_one] at hp
      exact hp.symm
    have hvw : v = w := by simp [w, hc₀]
    rwa [hvw]

/-- Along `∂S`, `transgressionField` is everywhere tangent to the boundary (`IsTangentialVector`),
so its directed boundary flux vanishes identically. -/
theorem transgressionField_boundary_tangent
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M} {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N) :
    ∀ x : S, I∂.IsBoundaryPoint x →
      IsTangentialVector x
        (transgressionField g D K hF.smooth_immersion hF.spacelike N x) := by
  intro x₀ hbd
  let h := inducedSliceMetric g hF.smooth_immersion hF.spacelike
  have hR : IsRiemannian h := inducedSliceMetric_isRiemannian g hF.smooth_immersion hF.spacelike
  let V := transgressionField g D K hF.smooth_immersion hF.spacelike N
  rw [isTangentialVector_iff_orth_outwardUnitNormal h hR hbd]
  rw [h.symmetric x₀ (outwardUnitNormal h x₀) (V x₀), transgressionField_pair]
  let ν := outwardUnitNormal h x₀
  let e₁ := mfderiv I∂ I₀ ι x₀ ν
  have hN_norm : g.form (ι x₀) (N x₀) (N x₀) = -1 := hF.unit_timelike_normal x₀
  have he₁_norm : g.form (ι x₀) e₁ e₁ = 1 :=
    boundarySign_eq_one_of_isRiemannian h hR hbd
  have hNe₁ : g.form (ι x₀) (N x₀) e₁ = 0 := hF.normal_orth x₀ ν
  -- Every `w ∈ {N x₀, e₁}⊥` has the form `dι_{x₀} v` with `IsTangentialVector x₀ v`.
  have horth_to_tan : ∀ w : TangentSpace I₀ (ι x₀),
      g.form (ι x₀) (N x₀) w = 0 → g.form (ι x₀) e₁ w = 0 →
      ∃ v : TangentSpace I∂ x₀, IsTangentialVector x₀ v ∧ mfderiv I∂ I₀ ι x₀ v = w := by
    intro w hNw he₁w
    obtain ⟨v, rfl⟩ := (slice_orth_normal_eq_range_mfderiv hdim g hF.spacelike
      hF.unit_timelike_normal hF.normal_orth x₀ w).mp hNw
    refine ⟨v, ?_, rfl⟩
    exact (isTangentialVector_iff_orth_outwardUnitNormal h hR hbd v).mpr he₁w
  -- Differentiate `g(K, K) = 0` along a boundary curve tangent to `v` to show `ω(K, dι v) = 0`.
  have hωK_tan : ∀ (v : TangentSpace I∂ x₀), IsTangentialVector x₀ v →
      homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀)
        (K (ι x₀)) (mfderiv I∂ I₀ ι x₀ v) = 0 := by
    intro v hv_tan
    let e := chartAt H∂ x₀
    have he : e ∈ IsManifold.maximalAtlas I∂ ∞ S := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀ : x₀ ∈ e.source := mem_chart_source H∂ x₀
    let y₀ : Euc3 := e.extend I∂ x₀
    have hy₀_0 : y₀ 0 = 0 := (isBoundaryPoint_iff_extend_zero he hx₀).mp hbd
    let y'₀ : Euc2 := halfSpaceProj 2 y₀
    have hy'₀_emb : halfSpaceEmbedding 2 y'₀ = y₀ := halfSpaceEmbedding_proj_of_zero hy₀_0
    have hy'₀_dom : y'₀ ∈ boundaryDom e := by
      show halfSpaceEmbedding 2 y'₀ ∈ (e.extend I∂).target
      rw [hy'₀_emb]
      exact (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hx₀)
    have hv0 : (chartCoordEquiv he hx₀ v).ofLp 0 = 0 :=
      (isTangentialVector_iff_chart he hx₀ hbd v).mp hv_tan
    let u' : Euc2 := halfSpaceProj 2 (chartCoordEquiv he hx₀ v)
    have hu'_emb : halfSpaceEmbedding 2 u' = chartCoordEquiv he hx₀ v :=
      halfSpaceEmbedding_proj_of_zero hv0
    let α_line : ℝ → Euc3 := fun t => halfSpaceEmbedding 2 (y'₀ + t • u')
    have hα0 : α_line 0 = y₀ := by simp [α_line, hy'₀_emb]
    have hα_range : ∀ t : ℝ, α_line t ∈ range I∂ := fun t =>
      halfSpaceEmbedding_mem_range 2 (y'₀ + t • u')
    have hα_cd : ContDiff ℝ ∞ α_line :=
      (halfSpaceEmbedding 2).contDiff.comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hα_deriv : HasDerivAt α_line (halfSpaceEmbedding 2 u') 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y'₀ + t • u') u' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u').const_add y'₀
      exact (halfSpaceEmbedding 2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    let γ_S : ℝ → S := fun t => (e.extend I∂).symm (α_line t)
    have hγ0 : γ_S 0 = x₀ := by
      dsimp [γ_S]
      rw [hα0]
      exact (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hx₀)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I∂ γ_S 0 := by
      have hsymm : ContMDiffWithinAt 𝓘(ℝ, Euc3) I∂ ∞ (e.extend I∂).symm (range I∂) y₀ :=
        contMDiffWithinAt_extend_symm_range he
          ((e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hx₀))
      have hα_cm : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc3) ∞ α_line univ 0 :=
        (show ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc3) ∞ α_line 0 from
          hα_cd.contMDiff.contMDiffAt).contMDiffWithinAt
      have hcomp := (hα0 ▸ hsymm).comp 0 hα_cm (fun t _ => hα_range t)
      exact (contMDiffWithinAt_univ.mp hcomp).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    let one_t : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have hγ_vel : mfderiv 𝓘(ℝ, ℝ) I∂ γ_S 0 one_t = v := by
      apply (chartCoordEquiv he hx₀).injective
      change mfderiv I∂ 𝓘(ℝ, Euc3) (e.extend I∂) x₀ (mfderiv 𝓘(ℝ, ℝ) I∂ γ_S 0 one_t) =
        chartCoordEquiv he hx₀ v
      have he_md : MDifferentiableAt I∂ 𝓘(ℝ, Euc3) (e.extend I∂) (γ_S 0) :=
        hγ0.symm ▸ ((e.contMDiffOn_extend (I := I∂) he).contMDiffAt
          (e.open_source.mem_nhds hx₀)).mdifferentiableAt (by simp)
      have hch := congrArg (fun L => L one_t) (mfderiv_comp (0 : ℝ) he_md hγ_md)
      rw [hγ0] at hch
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc3) ((e.extend I∂) ∘ γ_S) 0 one_t =
        mfderiv I∂ 𝓘(ℝ, Euc3) (e.extend I∂) x₀ (mfderiv 𝓘(ℝ, ℝ) I∂ γ_S 0 one_t) at hch
      rw [← hch]
      have hev_line : ((e.extend I∂) ∘ γ_S) =ᶠ[𝓝 (0 : ℝ)] α_line := by
        have hcont_line : Continuous (fun t : ℝ => y'₀ + t • u') :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hnh : (fun t : ℝ => y'₀ + t • u') ⁻¹' boundaryDom e ∈ 𝓝 (0 : ℝ) :=
          hcont_line.continuousAt.preimage_mem_nhds
            ((isOpen_boundaryDom e).mem_nhds (by simpa using hy'₀_dom))
        filter_upwards [hnh] with t ht
        exact (e.extend I∂).right_inv ht
      rw [hev_line.mfderiv_eq, mfderiv_eq_fderiv]
      change fderiv ℝ α_line 0 (1 : ℝ) = chartCoordEquiv he hx₀ v
      rw [hα_deriv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul, hu'_emb]
    -- Along `γ_S`, `g(K, K) = 0` near `t = 0`.
    let f_KK : M → ℝ := g.toPseudoRiemannianMetric.pairField K K
    have hp₀U : ι x₀ ∈ U := hF.range_subset ⟨x₀, rfl⟩
    have hK_md : MDiffAt (T% K) (ι x₀) :=
      ((hF.smooth_field (ι x₀) hp₀U).contMDiffAt
        (hF.open_smooth_nbhd.mem_nhds hp₀U)).mdifferentiableAt (by simp)
    have hfKK_md : MDiffAt f_KK (ι x₀) :=
      g.toPseudoRiemannianMetric.pairField_mdifferentiableAt K K (ι x₀) hK_md hK_md
    have hι_md : MDifferentiableAt I∂ I₀ ι x₀ :=
      (hF.smooth_immersion.contMDiffAt (x := x₀)).mdifferentiableAt (by simp)
    have hzero_ev : (f_KK ∘ ι ∘ γ_S) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hcont_line : Continuous (fun t : ℝ => y'₀ + t • u') :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnh : (fun t : ℝ => y'₀ + t • u') ⁻¹' boundaryDom e ∈ 𝓝 (0 : ℝ) :=
        hcont_line.continuousAt.preimage_mem_nhds
          ((isOpen_boundaryDom e).mem_nhds (by simpa using hy'₀_dom))
      filter_upwards [hnh] with t ht
      have hsrc : γ_S t ∈ e.source :=
        (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target ht
      have hbd_t : I∂.IsBoundaryPoint (γ_S t) := by
        rw [isBoundaryPoint_iff_extend_zero he hsrc, (e.extend I∂).right_inv ht]
        exact halfSpaceEmbedding_zero 2 _
      exact hF.boundary_null (γ_S t) hbd_t
    have hrate0 : mfderiv I₀ 𝓘(ℝ, ℝ) f_KK (ι x₀) (mfderiv I∂ I₀ ι x₀ v) = 0 := by
      have h1 := mfderiv_comp (0 : ℝ) (hγ0.symm ▸ (hfKK_md.comp x₀ hι_md)) hγ_md
      have h2 := mfderiv_comp x₀ hfKK_md hι_md
      have happ := congrArg (fun L => L one_t) h1
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f_KK ∘ ι ∘ γ_S) 0 one_t =
        mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) (γ_S 0) (mfderiv 𝓘(ℝ, ℝ) I∂ γ_S 0 one_t) at happ
      have hstep : mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) (γ_S 0) (mfderiv 𝓘(ℝ, ℝ) I∂ γ_S 0 one_t) =
          mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) x₀ v :=
        congrArg (fun p : Σ y : S, TangentSpace I∂ y =>
          mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) p.1 p.2)
          (show (⟨γ_S 0, mfderiv 𝓘(ℝ, ℝ) I∂ γ_S 0 one_t⟩ : Σ y : S, TangentSpace I∂ y) = ⟨x₀, v⟩
            from Sigma.ext hγ0 (heq_of_eq hγ_vel))
      rw [hstep] at happ
      have happ2 := congrArg (fun L => L v) h2
      change mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) x₀ v =
        mfderiv I₀ 𝓘(ℝ, ℝ) f_KK (ι x₀) (mfderiv I∂ I₀ ι x₀ v) at happ2
      rw [← happ2, ← happ, hzero_ev.mfderiv_eq, mfderiv_const]
      rfl
    have hleib := hc (ι x₀) K K hK_md hK_md (mfderiv I∂ I₀ ι x₀ v)
    rw [hrate0] at hleib
    have hDK_zero : g.form (ι x₀) (D K (ι x₀) (mfderiv I∂ I₀ ι x₀ v)) (K (ι x₀)) = 0 := by
      change 0 = g.form (ι x₀) (D K (ι x₀) (mfderiv I∂ I₀ ι x₀ v)) (K (ι x₀)) +
        g.form (ι x₀) (D K (ι x₀) (mfderiv I∂ I₀ ι x₀ v)) (K (ι x₀)) at hleib
      linarith
    have hdec := covDeriv_homothetic_decomp_on_slice g D hc ht hs hF x₀
      (mfderiv I∂ I₀ ι x₀ v) (K (ι x₀))
    have hKv0 : g.form (ι x₀) (mfderiv I∂ I₀ ι x₀ v) (K (ι x₀)) = 0 := by
      rw [g.symmetric (ι x₀) _ (K (ι x₀))]
      exact hF.boundary_untwisted x₀ v hv_tan
    have hω_vK : homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀)
        (mfderiv I∂ I₀ ι x₀ v) (K (ι x₀)) = 0 := by
      rw [hDK_zero, hKv0, zero_add] at hdec
      exact hdec.symm
    rw [homotheticBivector_skew, hω_vK, neg_zero]
  have hflux0 := transgression_normal_pairing_eq_zero g hdim
    (homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀))
    (homotheticBivector_skew g.toPseudoRiemannianMetric D K (ι x₀))
    hN_norm he₁_norm hNe₁
    (fun w hNw he₁w => by
      obtain ⟨v, hv_tan, rfl⟩ := horth_to_tan w hNw he₁w
      exact hF.boundary_untwisted x₀ v hv_tan)
    (fun w hNw he₁w => by
      obtain ⟨v, hv_tan, rfl⟩ := horth_to_tan w hNw he₁w
      exact hωK_tan v hv_tan)
  -- Match `transgressionBilin g D K (ι x₀) e₁ (N x₀)` with `-(-g(K, N) T[ω](K, e₁) + g(K, e₁) T[ω](N, K))`.
  have hTsym : maxwellStress g (ι x₀) (homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀))
      (N x₀) (K (ι x₀)) =
      maxwellStress g (ι x₀) (homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀))
      (K (ι x₀)) (N x₀) := by
    obtain ⟨b, _, hf⟩ := ObserverFrame.observer_basis_signed g hdim hN_norm
    dsimp only [maxwellStress]
    rw [single_contraction_in_signed_basis g b hf _ (N x₀) (K (ι x₀)),
      single_contraction_in_signed_basis g b hf _ (K (ι x₀)) (N x₀),
      g.symmetric (ι x₀) (N x₀) (K (ι x₀))]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => by ring) rfl
  dsimp only [transgressionBilin]
  rw [← hTsym]
  linarith

end BoundaryTangency

section InteriorDivergence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I₀" => 𝓘(ℝ, E)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (2 + 1)
local notation "H∂" => EuclideanHalfSpace (2 + 1)
local notation "Fld" => PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M
local notation "Conn" => CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)

/-- Pullback covariant derivative of a `c_M`-coordinate vector field `Z : Euc3 → E` along a local
immersion `φ_M : Euc3 → E` at `y₀`. -/
private def covAlong (D : Conn) (c_M : OpenPartialHomeomorph M E)
    (φ_M : Euc3 → E) (y₀ : Euc3) (Z : Euc3 → E) (u : Euc3) : E :=
  fderiv ℝ Z y₀ u +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c_M D (c_M.symm (φ_M y₀))
      (Z y₀) (fderiv ℝ φ_M y₀ u)

/-- Leibniz rule for `AtlasChart.metricInChart` pulled back along `φ_M : Euc3 → E`. -/
private theorem metricInChart_along_fderiv
    (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D)
    (c_M : OpenPartialHomeomorph M E) (hcM_at : c_M ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {φ_M : Euc3 → E} {y₀ : Euc3} (hy₀_t : φ_M y₀ ∈ c_M.target)
    (hφ : DifferentiableAt ℝ φ_M y₀)
    {Z₁ Z₂ : Euc3 → E} (hZ₁ : DifferentiableAt ℝ Z₁ y₀) (hZ₂ : DifferentiableAt ℝ Z₂ y₀)
    (u : Euc3) :
    fderiv ℝ (fun y => AtlasChart.metricInChart g c_M (φ_M y) (Z₁ y) (Z₂ y)) y₀ u =
      AtlasChart.metricInChart g c_M (φ_M y₀) (covAlong D c_M φ_M y₀ Z₁ u) (Z₂ y₀) +
      AtlasChart.metricInChart g c_M (φ_M y₀) (Z₁ y₀) (covAlong D c_M φ_M y₀ Z₂ u) := by
  let g_c := AtlasChart.metricInChart g c_M
  have hg_c : DifferentiableAt ℝ g_c (φ_M y₀) :=
    ((AtlasChart.metricInChart_smooth g c_M hcM_at).contDiffAt
      (c_M.open_target.mem_nhds hy₀_t)).differentiableAt (by simp)
  have hgφ : HasFDerivAt (g_c ∘ φ_M)
      ((fderiv ℝ g_c (φ_M y₀)).comp (fderiv ℝ φ_M y₀)) y₀ :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := g_c) (f := φ_M) y₀ hg_c.hasFDerivAt hφ.hasFDerivAt
  have h1 := hgφ.clm_apply hZ₁.hasFDerivAt
  have h2 := h1.clm_apply hZ₂.hasFDerivAt
  have hf := congrArg (fun L : Euc3 →L[ℝ] ℝ => L u) h2.fderiv
  change fderiv ℝ (fun y => g_c (φ_M y) (Z₁ y) (Z₂ y)) y₀ u = _ at hf
  rw [hf]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hrate := AtlasChart.metricInChart_compatible_rate g D hc c_M hcM_at hy₀_t
    (fderiv ℝ φ_M y₀ u) (Z₁ y₀) (Z₂ y₀)
  change (fderiv ℝ g_c (φ_M y₀) (fderiv ℝ φ_M y₀ u)) (Z₁ y₀) (Z₂ y₀) = _ at hrate
  have hsym : ∀ a b : E, g_c (φ_M y₀) a b = g_c (φ_M y₀) b a := fun a b =>
    g.symmetric (c_M.symm (φ_M y₀)) _ _
  rw [hrate, hsym _ (Z₁ y₀)]
  simp only [covAlong, Function.comp_apply, map_add, add_apply, g_c]
  ring

/-- If an ambient field `Y : Fld` satisfies `D Y p₀ = 0` (`p₀ = Φ y₀`), its `c_M`-coordinate
pullback along `Φ` has `covAlong = 0` at `y₀`. -/
private theorem covAlong_eq_zero_of_covDeriv_zero
    (D : Conn) (c_M : OpenPartialHomeomorph M E) (hcM_at : c_M ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {Φ : Euc3 → M} {y₀ : Euc3} (hΦ_md : MDifferentiableAt 𝓘(ℝ, Euc3) I₀ Φ y₀)
    (hp₀_cM : Φ y₀ ∈ c_M.source)
    {Y : Fld} (hY_md : MDiffAt (T% Y) (Φ y₀)) (zY : D Y (Φ y₀) = 0) (u : Euc3) :
    covAlong D c_M (c_M ∘ Φ) y₀ (fun y => AtlasConnection.coordinateVelocity c_M Y (Φ y)) u = 0 := by
  have hsymm : c_M.symm ((c_M ∘ Φ) y₀) = Φ y₀ := c_M.left_inv hp₀_cM
  have hvel_md : MDifferentiableAt I₀ I₀ (AtlasConnection.coordinateVelocity c_M Y) (Φ y₀) :=
    AtlasConnection.coordinateVelocity_mdifferentiable c_M hcM_at hp₀_cM Y hY_md
  have hZ_fd : HasFDerivAt (fun y => AtlasConnection.coordinateVelocity c_M Y (Φ y))
      ((mvfderiv I₀ (AtlasConnection.coordinateVelocity c_M Y) (Φ y₀)).comp
        (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀)) y₀ :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hvel_md.hasMFDerivAt.comp y₀ hΦ_md.hasMFDerivAt)
  have hZ_chain : fderiv ℝ (fun y => AtlasConnection.coordinateVelocity c_M Y (Φ y)) y₀ u =
      mvfderiv I₀ (AtlasConnection.coordinateVelocity c_M Y) (Φ y₀)
        (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀ u) := by
    rw [hZ_fd.fderiv]; rfl
  have hc_md : MDifferentiableAt I₀ I₀ c_M (Φ y₀) :=
    (contMDiffAt_of_mem_maximalAtlas hcM_at hp₀_cM).mdifferentiableAt (by simp)
  have hφ_fd : HasFDerivAt (c_M ∘ Φ)
      ((mvfderiv I₀ c_M (Φ y₀)).comp (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀)) y₀ :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hc_md.hasMFDerivAt.comp y₀ hΦ_md.hasMFDerivAt)
  have hφ_chain : fderiv ℝ (c_M ∘ Φ) y₀ u =
      mvfderiv I₀ c_M (Φ y₀) (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀ u) := by
    rw [hφ_fd.fderiv]; rfl
  have hproj := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ E) c_M hcM_at D
    hp₀_cM Y hY_md (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀ u)
  rw [zY, zero_apply, map_zero] at hproj
  dsimp only [covAlong]
  rw [hsymm, hZ_chain, hφ_chain]
  exact hproj.symm

/-- Torsion-free symmetry of `covAlong` on pushed-forward `C^∞` vector fields `U, W : Euc3 → Euc3`
whose Euclidean Lie bracket vanishes at `y₀`. -/
private theorem covAlong_pushforward_comm_of_bracket_zero
    (D : Conn) (ht : D.torsion = 0)
    (c_M : OpenPartialHomeomorph M E) (hcM_at : c_M ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {φ_M : Euc3 → E} {y₀ : Euc3} (hφ_cd : ContDiffAt ℝ ∞ φ_M y₀)
    (hp₀_cM : c_M.symm (φ_M y₀) ∈ c_M.source)
    {U W : Euc3 → Euc3} (hU : ContDiffAt ℝ ∞ U y₀) (hW : ContDiffAt ℝ ∞ W y₀)
    (hbr : fderiv ℝ W y₀ (U y₀) - fderiv ℝ U y₀ (W y₀) = 0) :
    covAlong D c_M φ_M y₀ (fun y => fderiv ℝ φ_M y (W y)) (U y₀) =
      covAlong D c_M φ_M y₀ (fun y => fderiv ℝ φ_M y (U y)) (W y₀) := by
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ_M) y₀ :=
    (hφ_cd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hdU : DifferentiableAt ℝ U y₀ := hU.differentiableAt (by simp)
  have hdW : DifferentiableAt ℝ W y₀ := hW.differentiableAt (by simp)
  have h1 := congrArg (fun L : Euc3 →L[ℝ] E => L (U y₀))
    (hdφ.hasFDerivAt.clm_apply hdW.hasFDerivAt).fderiv
  have h2 := congrArg (fun L : Euc3 →L[ℝ] E => L (W y₀))
    (hdφ.hasFDerivAt.clm_apply hdU.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ φ_M y (W y)) y₀ (U y₀) = _ at h1
  change fderiv ℝ (fun y => fderiv ℝ φ_M y (U y)) y₀ (W y₀) = _ at h2
  have hschwarz : (fderiv ℝ (fderiv ℝ φ_M) y₀ (U y₀)) (W y₀) =
      (fderiv ℝ (fderiv ℝ φ_M) y₀ (W y₀)) (U y₀) :=
    (hφ_cd.isSymmSndFDerivAt (by simp)) (U y₀) (W y₀)
  have hΓ_sym := AtlasChart.connectionSymbol_symmetric D ht c_M hcM_at hp₀_cM
    (fderiv ℝ φ_M y₀ (W y₀)) (fderiv ℝ φ_M y₀ (U y₀))
  have hbr_eq : fderiv ℝ W y₀ (U y₀) = fderiv ℝ U y₀ (W y₀) := sub_eq_zero.mp hbr
  dsimp only [covAlong]
  rw [h1, h2]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hschwarz, hbr_eq, hΓ_sym]

set_option maxHeartbeats 600000 in
/-- **Interior divergence of `transgressionField`**: at every interior point `x₀ ∈ (𝓡∂ 3).interior S`
of a one-sided causal untwisted homothetic fill-in `(S, ι, N)`,
`metricDivergence h V x₀ = 4 * maxwellStress g (ι x₀) (ω_{ι x₀}) (N x₀) (K (ι x₀))`. -/
theorem transgressionField_interior_divergence
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M}
    (hvac : ∀ p ∈ W, ricciTensor D hs ht p = 0)
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) S] [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N)
    {x₀ : S} (hx₀_int : I∂.IsInteriorPoint x₀) :
    metricDivergence (inducedSliceMetric g hF.smooth_immersion hF.spacelike)
      (transgressionField g D K hF.smooth_immersion hF.spacelike N) x₀ =
      4 * maxwellStress g (ι x₀)
        (homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀))
        (N x₀) (K (ι x₀)) := by
  let h := inducedSliceMetric g hF.smooth_immersion hF.spacelike
  have hR : IsRiemannian h := inducedSliceMetric_isRiemannian g hF.smooth_immersion hF.spacelike
  let V := transgressionField g D K hF.smooth_immersion hF.spacelike N
  have hV_sm : ContMDiff I∂ (I∂).tangent ∞ (T% V) := transgressionField_smooth g D hs hF
  let e := chartAt H∂ x₀
  have he : e ∈ IsManifold.maximalAtlas I∂ ∞ S := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_e : x₀ ∈ e.source := mem_chart_source H∂ x₀
  let y₀ : Euc3 := e.extend I∂ x₀
  have hy₀_int_t : y₀ ∈ interior (e.extend I∂).target :=
    ModelWithCorners.isInteriorPoint_iff.mp hx₀_int
  have hy₀_t : y₀ ∈ (e.extend I∂).target := interior_subset hy₀_int_t
  have hy₀_int_r : y₀ ∈ interior (range I∂) :=
    e.interior_extend_target_subset_interior_range hy₀_int_t
  have hrange_nhds : range I∂ ∈ 𝓝 y₀ :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hy₀_int_r) interior_subset
  have hleft₀ : (e.extend I∂).symm y₀ = x₀ :=
    (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hx₀_e)
  let p₀ : M := ι x₀
  have hp₀W : p₀ ∈ W := hF.interior_image_subset ⟨x₀, hx₀_int, rfl⟩
  have hp₀U : p₀ ∈ U := hF.range_subset ⟨x₀, rfl⟩
  let c_M := chartAt E p₀
  have hcM_at : c_M ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_cM : p₀ ∈ c_M.source := mem_chart_source E p₀
  let Φ : Euc3 → M := ι ∘ (e.extend I∂).symm
  have hΦ_y₀ : Φ y₀ = p₀ := by dsimp only [Φ, Function.comp_apply, p₀]; rw [hleft₀]
  have hsymm_sm : ∀ y ∈ interior (e.extend I∂).target,
      ContMDiffAt 𝓘(ℝ, Euc3) I∂ ∞ (e.extend I∂).symm y := fun y hy =>
    (contMDiffWithinAt_extend_symm_range he (interior_subset hy)).contMDiffAt
      (Filter.mem_of_superset
        (isOpen_interior.mem_nhds (e.interior_extend_target_subset_interior_range hy))
        interior_subset)
  have hΦ_sm : ∀ y ∈ interior (e.extend I∂).target,
      ContMDiffAt 𝓘(ℝ, Euc3) I₀ ∞ Φ y := fun y hy =>
    (hF.smooth_immersion.contMDiffAt (x := (e.extend I∂).symm y)).comp y (hsymm_sm y hy)
  have hΦ_contOn : ContinuousOn Φ (interior (e.extend I∂).target) :=
    fun y hy => (hΦ_sm y hy).continuousAt.continuousWithinAt
  let Ω₀ : Set Euc3 := interior (e.extend I∂).target ∩ Φ ⁻¹' (W ∩ (U ∩ c_M.source))
  have hΩ₀_open : IsOpen Ω₀ :=
    hΦ_contOn.isOpen_inter_preimage isOpen_interior
      (hF.open_interior_region.inter (hF.open_smooth_nbhd.inter c_M.open_source))
  have hy₀_Ω : y₀ ∈ Ω₀ := ⟨hy₀_int_t, by rw [mem_preimage, hΦ_y₀]; exact ⟨hp₀W, hp₀U, hp₀_cM⟩⟩
  -- 1. Bump-blended Euclidean Riemannian metric `h_Euc` and vector field `V_Euc` on `Euc3`.
  obtain ⟨χ, -, hχ_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Euc3)) y₀).mem_iff.mp
      (hΩ₀_open.mem_nhds hy₀_Ω)
  have hχ_cd : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  let G_blend : Euc3 → Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ := fun y i j =>
    χ y * chartGram h e y i j + (1 - χ y) * (if i = j then 1 else 0)
  have hGblend_cd (i j : Fin (2 + 1)) : ContDiff ℝ ∞ (fun y => G_blend y i j) := by
    refine ContDiff.add ?_ ((contDiff_const.sub hχ_cd).mul contDiff_const)
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω₀
    · have hgram_cd : ContDiffAt ℝ ∞ (fun z => chartGram h e z i j) y :=
        (chartGram_contDiffOn h he i j y (interior_subset hy.1)).contDiffAt
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hy.1) interior_subset)
      exact hχ_cd.contDiffAt.mul hgram_cd
    · have hnt : y ∉ tsupport χ := fun hts => hy (hχ_sub hts)
      have hev0 : (fun z => χ z * chartGram h e z i j) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnt] with z hz
        rw [show χ z = 0 from hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  let hEuc_form (y : Euc3) : Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ :=
    ∑ i : Fin (2 + 1), ∑ j : Fin (2 + 1), (G_blend y i j) • euc3RankOneBilin i j
  have hhEuc_apply (y u w : Euc3) :
      hEuc_form y u w = ∑ i : Fin (2 + 1), ∑ j : Fin (2 + 1), G_blend y i j * (u i * w j) := by
    simp only [hEuc_form, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      euc3RankOneBilin, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj,
      PiLp.proj_apply, smul_eq_mul]
  have hhEuc_pos (y v : Euc3) (hv : v ≠ 0) : 0 < hEuc_form y v v := by
    rw [hhEuc_apply]
    have hex : ∃ k : Fin (2 + 1), v k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext k; exact hall k
    obtain ⟨k₀, hk₀⟩ := hex
    have hsq_pos : 0 < ∑ i : Fin (2 + 1), v i * v i :=
      Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
        ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
    have hsplit :
        (∑ i : Fin (2 + 1), ∑ j : Fin (2 + 1), G_blend y i j * (v i * v j)) =
        χ y * (∑ i : Fin (2 + 1), ∑ j : Fin (2 + 1), chartGram h e y i j * (v i * v j)) +
          (1 - χ y) * (∑ i : Fin (2 + 1), v i * v i) := by
      simp only [G_blend, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdelta : (∑ j : Fin (2 + 1), (1 - χ y) * (if i = j then (1 : ℝ) else 0) * (v i * v j)) =
          (1 - χ y) * (v i * v i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [← hdelta, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    by_cases hχ0 : χ y = 0
    · rw [hχ0, zero_mul, zero_add, sub_zero, one_mul]; exact hsq_pos
    · have hχ_pos : 0 < χ y := lt_of_le_of_ne χ.nonneg (Ne.symm hχ0)
      have hy_Ω : y ∈ Ω₀ := hχ_sub (subset_tsupport _ hχ0)
      have hpd := chartGram_posDef_of_positive h hR he (interior_subset hy_Ω.1)
      let x_fs : Fin (2 + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm v.ofLp
      have hx_fs : x_fs ≠ 0 := fun h0 =>
        hv (by ext k; exact DFunLike.congr_fun h0 k)
      have hgram_pos := hpd.2 hx_fs
      have hfs_apply (i : Fin (2 + 1)) : x_fs i = v i := rfl
      have hgram_eq :
          (x_fs.sum fun i xi => x_fs.sum fun j xj => star xi * chartGram h e y i j * xj) =
            ∑ i : Fin (2 + 1), ∑ j : Fin (2 + 1), chartGram h e y i j * (v i * v j) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfs_apply i, hfs_apply j, star_trivial]
        ring
      rw [hgram_eq] at hgram_pos
      have h1_nonneg : 0 ≤ (1 - χ y) * ∑ i : Fin (2 + 1), v i * v i :=
        mul_nonneg (sub_nonneg.mpr χ.le_one) hsq_pos.le
      linarith [mul_pos hχ_pos hgram_pos]
  let h_Euc : PseudoRiemannianMetric 𝓘(ℝ, Euc3) Euc3 :=
    { form := hEuc_form
      smooth_form := by
        intro y
        rw [contMDiffAt_hom_bundle]
        refine ⟨contMDiffAt_id, ?_⟩
        have hcm_form : ContMDiffAt 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ) ∞ hEuc_form y :=
          ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
            (contMDiffAt_iff_contDiffAt.mpr (hGblend_cd i j).contDiffAt).smul
              (contMDiffAt_const (c := euc3RankOneBilin i j) :
                ContMDiffAt 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ) ∞ _ y)
        refine hcm_form.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
        ext u w
        have hbq : z ∈ (trivializationAt Euc3 (TangentSpace 𝓘(ℝ, Euc3)) y).baseSet := by
          simp [TangentBundle.trivializationAt_baseSet]
        have hbase : z ∈ (trivializationAt (Euc3 →L[ℝ] ℝ)
            (fun q => TangentSpace 𝓘(ℝ, Euc3) q →L[ℝ] ℝ) y).baseSet := by
          change z ∈ (trivializationAt Euc3 (TangentSpace 𝓘(ℝ, Euc3)) y).baseSet ∩
            (trivializationAt ℝ (fun _ => ℝ) y).baseSet
          exact ⟨hbq, mem_univ _⟩
        change (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace 𝓘(ℝ, Euc3)) (Euc3 →L[ℝ] ℝ)
          (fun q => TangentSpace 𝓘(ℝ, Euc3) q →L[ℝ] ℝ) y z y z (hEuc_form z)) u w =
          hEuc_form z u w
        simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
          hbase, hom_trivializationAt_apply]
        simp only [ite_true, ContinuousLinearMap.comp_apply,
          Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
        simp [ContinuousLinearMap.one_def]
        rfl
      symmetric := fun y u w => by
        let u' : Euc3 := u
        let w' : Euc3 := w
        change hEuc_form y u' w' = hEuc_form y w' u'
        rw [hhEuc_apply, hhEuc_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hgs : chartGram h e y j i = chartGram h e y i j :=
          (chartGram_isSymm h e y).apply i j
        have hite : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
          simp [eq_comm]
        dsimp [G_blend]
        rw [hgs, hite]
        ring
      nondegenerate := fun y u w heq => by
        let u' : Euc3 := u
        let w' : Euc3 := w
        change hEuc_form y u' = hEuc_form y w' at heq
        by_contra hne
        have hne' : u' - w' ≠ 0 := sub_ne_zero.mpr hne
        have hpos : 0 < hEuc_form y (u' - w') (u' - w') := hhEuc_pos y (u' - w') hne'
        have hz : hEuc_form y (u' - w') = 0 := by rw [map_sub, heq, sub_self]
        rw [hz, zero_apply] at hpos
        exact lt_irrefl 0 hpos }
  let V_Euc : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Euc3) Euc3 :=
    fun y => χ y • chartVecCoord e V y
  have hVEuc_cd : ContDiff ℝ 1 V_Euc := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω₀
    · have hvc : ContDiffAt ℝ 1 (chartVecCoord e V) y :=
        (chartVecCoord_contDiffOn he (hV_sm.of_le (by simp)) y (interior_subset hy.1)).contDiffAt
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hy.1) interior_subset)
      exact (hχ_cd.of_le (by simp)).contDiffAt.smul hvc
    · have hnt : y ∉ tsupport χ := fun hts => hy (hχ_sub hts)
      have hev0 : V_Euc =ᶠ[𝓝 y] fun _ => (0 : Euc3) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnt] with z hz
        change χ z • _ = 0
        rw [show χ z = 0 from hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hVEuc_sm : ContMDiff 𝓘(ℝ, Euc3) (𝓘(ℝ, Euc3)).tangent 1 (T% V_Euc) := fun y =>
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr hVEuc_cd.contDiffAt
  -- 2. Match `metricDivergence h V x₀ = metricDivergence h_Euc V_Euc y₀ = NullOptics.expansion cov_S V_Euc y₀`.
  let e_id : OpenPartialHomeomorph Euc3 Euc3 := chartAt Euc3 y₀
  have he_id_at : e_id ∈ IsManifold.maximalAtlas 𝓘(ℝ, Euc3) ∞ Euc3 :=
    IsManifold.chart_mem_maximalAtlas y₀
  have hy₀_eid : y₀ ∈ e_id.source := mem_chart_source Euc3 y₀
  have hid1 : (e_id.extend 𝓘(ℝ, Euc3) : Euc3 → Euc3) = id := by
    funext w; simp [e_id]
  have hid2 : ((e_id.extend 𝓘(ℝ, Euc3)).symm : Euc3 → Euc3) = id := by
    funext w; simp [e_id]
  have hgram_id (z : Euc3) : chartGram h_Euc e_id z = G_blend z := by
    ext i j
    dsimp only [chartGram]
    have hr_univ : range (𝓘(ℝ, Euc3)) = univ := by simp
    rw [hid2, hr_univ, mfderivWithin_univ, mfderiv_id]
    change hEuc_form z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = G_blend z i j
    rw [hhEuc_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro l _ hlj; simp [EuclideanSpace.single, hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [EuclideanSpace.single, hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hvec_id (z : Euc3) : chartVecCoord e_id V_Euc z = V_Euc z := by
    dsimp only [chartVecCoord]
    rw [hid1, hid2, mfderiv_id]
    rfl
  have hρ_ev : chartVolumeDensity h e =ᶠ[𝓝 y₀] chartVolumeDensity h_Euc e_id := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    have hχ1 : χ z = 1 := hz
    have hG_eq : chartGram h e z = chartGram h_Euc e_id z := by
      rw [hgram_id z]
      ext i j; simp [G_blend, hχ1]
    simp [chartVolumeDensity, hG_eq]
  have hV_ev : chartVecCoord e V =ᶠ[𝓝 y₀] chartVecCoord e_id V_Euc := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    have hχ1 : χ z = 1 := hz
    rw [hvec_id z]
    simp [V_Euc, hχ1]
  have hdiv_eq_Euc : metricDivergence h V x₀ = metricDivergence h_Euc V_Euc y₀ := by
    rw [metricDivergence_eq_chartDivergence admissibleModel_boundaryless h_Euc he_id_at
      hVEuc_sm hy₀_eid]
    change chartDivergence h e V x₀ = chartDivergence h_Euc e_id V_Euc y₀
    have he_id_y₀ : e_id.extend 𝓘(ℝ, Euc3) y₀ = y₀ := by simp [e_id]
    unfold chartDivergence
    change (chartVolumeDensity h e y₀)⁻¹ *
        ∑ i : Fin (2 + 1),
          fderivWithin ℝ (fun y => chartVolumeDensity h e y * chartVecCoord e V y i)
            (range I∂) y₀ (EuclideanSpace.single i 1) = _
    have hr_univ : range (𝓘(ℝ, Euc3)) = univ := by simp
    rw [he_id_y₀, hρ_ev.self_of_nhds, hr_univ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderivWithin_of_mem_nhds hrange_nhds, fderivWithin_univ]
    have hprod_ev :
        (fun y => chartVolumeDensity h e y * chartVecCoord e V y i) =ᶠ[𝓝 y₀]
        (fun y => chartVolumeDensity h_Euc e_id y * chartVecCoord e_id V_Euc y i) := by
      filter_upwards [hρ_ev, hV_ev] with z hz₁ hz₂
      rw [hz₁, hz₂]
    rw [hprod_ev.fderiv_eq]
  obtain ⟨cov_S, hc_S, ht_S⟩ := AtlasConnection.existsCompatibleTorsionFree h_Euc
  rw [hdiv_eq_Euc,
    metricDivergence_eq_covDivergence admissibleModel_boundaryless h_Euc cov_S hc_S ht_S
      hVEuc_sm (by simp [ModelWithCorners.isInteriorPoint_iff])]
  -- 3. Orthonormal frames `b` at `p₀` (`b 0 = N x₀`) and `b_S` at `y₀`, with normal extensions.
  obtain ⟨b, hb0, hf⟩ := ObserverFrame.observer_basis_signed g hdim (hF.unit_timelike_normal x₀)
  have hb_orth (k : Fin 3) : g.form p₀ (N x₀) (b k.succ) = 0 := by
    rw [← hb0, hf 0 k.succ]; simp [(Fin.succ_ne_zero k).symm]
  let u_S : Fin 3 → TangentSpace I∂ x₀ := fun k =>
    ((slice_orth_normal_eq_range_mfderiv hdim g hF.spacelike hF.unit_timelike_normal
      hF.normal_orth x₀ (b k.succ)).mp (hb_orth k)).choose
  have hu_S_push (k : Fin 3) : mfderiv I∂ I₀ ι x₀ (u_S k) = b k.succ :=
    ((slice_orth_normal_eq_range_mfderiv hdim g hF.spacelike hF.unit_timelike_normal
      hF.normal_orth x₀ (b k.succ)).mp (hb_orth k)).choose_spec
  let e_S : Fin 3 → Euc3 := fun k => chartCoordEquiv he hx₀_e (u_S k)
  have he_S_symm (k : Fin 3) :
      mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ (e_S k) = u_S k := by
    have h1 : (chartCoordEquiv he hx₀_e).symm (e_S k) = u_S k :=
      (chartCoordEquiv he hx₀_e).symm_apply_apply (u_S k)
    have h2 : (chartCoordEquiv he hx₀_e).symm (e_S k) =
        mfderiv[range I∂] (e.extend I∂).symm y₀ (e_S k) := rfl
    rw [← h1, h2, mfderivWithin_of_mem_nhds hrange_nhds]
  have hdΦ_eS (k : Fin 3) : mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀ (e_S k) = b k.succ := by
    have hch := mfderiv_comp_apply (I := 𝓘(ℝ, Euc3)) (I' := I∂) (I'' := I₀) y₀
      (hleft₀.symm ▸ (hF.smooth_immersion.contMDiffAt (x := x₀)).mdifferentiableAt (by simp))
      ((hsymm_sm y₀ hy₀_int_t).mdifferentiableAt (by simp)) (e_S k)
    change mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀ (e_S k) =
      mfderiv I∂ I₀ ι ((e.extend I∂).symm y₀)
        (mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ (e_S k)) at hch
    have hstep : mfderiv I∂ I₀ ι ((e.extend I∂).symm y₀)
        (mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ (e_S k)) =
        mfderiv I∂ I₀ ι x₀ (u_S k) :=
      congrArg (fun p : Σ x : S, TangentSpace I∂ x => mfderiv I∂ I₀ ι p.1 p.2)
        (show (⟨(e.extend I∂).symm y₀, mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ (e_S k)⟩ :
            Σ x : S, TangentSpace I∂ x) = ⟨x₀, u_S k⟩ from
          Sigma.ext hleft₀ (heq_of_eq (he_S_symm k)))
    exact hch.trans (hstep.trans (hu_S_push k))
  -- Pairings of `h_Euc` near `y₀` equal ambient `g`-pairings of `dΦ`.
  have hhEuc_eq_Φ : ∀ᶠ y in 𝓝 y₀, ∀ u w : Euc3,
      h_Euc.form y u w =
        g.form (Φ y) (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y u) (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y w) := by
    filter_upwards [hΩ₀_open.mem_nhds hy₀_Ω, χ.eventuallyEq_one] with y hy hχ1 u w
    have hχy : χ y = 1 := hχ1
    have hy_t : y ∈ (e.extend I∂).target := interior_subset hy.1
    have hy_r : range I∂ ∈ 𝓝 y :=
      Filter.mem_of_superset
        (isOpen_interior.mem_nhds (e.interior_extend_target_subset_interior_range hy.1))
        interior_subset
    have hG_y : G_blend y = chartGram h e y := by
      ext i j; simp [G_blend, hχy]
    change hEuc_form y u w = _
    rw [hhEuc_apply, hG_y]
    have hu_sum : u = ∑ i : Fin (2 + 1), u i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hw_sum : w = ∑ j : Fin (2 + 1), w j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hdΦ_single (i : Fin (2 + 1)) :
        mfderiv 𝓘(ℝ, Euc3) I₀ Φ y (EuclideanSpace.single i 1) =
          mfderiv I∂ I₀ ι ((e.extend I∂).symm y)
            (mfderiv[range I∂] (e.extend I∂).symm y (EuclideanSpace.single i 1)) := by
      have hch := mfderiv_comp_apply (I := 𝓘(ℝ, Euc3)) (I' := I∂) (I'' := I₀) y
        ((hF.smooth_immersion.contMDiffAt (x := (e.extend I∂).symm y)).mdifferentiableAt (by simp))
        ((hsymm_sm y hy.1).mdifferentiableAt (by simp)) (EuclideanSpace.single i 1)
      have h1 : mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y (EuclideanSpace.single i 1) =
          mfderiv[range I∂] (e.extend I∂).symm y (EuclideanSpace.single i 1) :=
        congrArg (fun L => L (EuclideanSpace.single i 1))
          (mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, Euc3)) (I' := I∂)
            (f := (e.extend I∂).symm) hy_r).symm
      exact hch.trans (congrArg _ h1)
    conv_rhs =>
      rw [hu_sum, hw_sum]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hdΦ_single i, hdΦ_single j]
    dsimp only [chartGram, h, inducedSliceMetric, inducedSliceForm, Φ, Function.comp_apply]
    simp only [ContinuousLinearMap.bilinearComp_apply]
    ring
  have heS_orth (j k : Fin 3) :
      h_Euc.form y₀ (e_S j) (e_S k) = if j = k then 1 else 0 := by
    rw [hhEuc_eq_Φ.self_of_nhds (e_S j) (e_S k), hdΦ_eS j, hdΦ_eS k, hΦ_y₀, hf j.succ k.succ]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : j.succ ≠ k.succ := fun hs => hjk (Fin.succ_inj.mp hs)
      simp [hjk, hne]
  have heS_li : LinearIndependent ℝ e_S := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 j
    have hp := congrArg (fun z => h_Euc.form y₀ z (e_S j)) hc0
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero, zero_apply] at hp
    rw [Finset.sum_eq_single j] at hp
    · rw [heS_orth j j] at hp; simpa using hp
    · intro k _ hkj; rw [heS_orth k j]; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hcard_Euc3 : Fintype.card (Fin 3) = Module.finrank ℝ Euc3 := by
    rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm
  let b_S : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Euc3) y₀) :=
    basisOfLinearIndependentOfCardEqFinrank heS_li hcard_Euc3
  have hbS_apply (k : Fin 3) : (b_S k : Euc3) = e_S k :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank heS_li hcard_Euc3) k
  -- Normal extensions `Y_S k` on `Euc3` (`Y_S k y₀ = e_S k`, `cov_S (Y_S k) y₀ = 0`)
  -- and `X a` on `M` (`X a p₀ = b a`, `D (X a) p₀ = 0`).
  -- `e_id` is already in `maximalAtlas` with `y₀ ∈ e_id.source`.
  let Y_S : Fin 3 → PseudoRiemannianMetric.TangentField 𝓘(ℝ, Euc3) Euc3 := fun k =>
    (NormalFrame.exists_normal_extension cov_S e_id he_id_at hy₀_eid (e_S k)).choose
  have hYS_y₀ (k : Fin 3) : Y_S k y₀ = e_S k :=
    (NormalFrame.exists_normal_extension cov_S e_id he_id_at hy₀_eid (e_S k)).choose_spec.1
  have zYS (k : Fin 3) : cov_S (Y_S k) y₀ = 0 :=
    (NormalFrame.exists_normal_extension cov_S e_id he_id_at hy₀_eid (e_S k)).choose_spec.2.1
  have hYS_sm (k : Fin 3) :
      ContMDiffOn 𝓘(ℝ, Euc3) (𝓘(ℝ, Euc3)).tangent ∞ (T% (Y_S k)) e_id.source :=
    (NormalFrame.exists_normal_extension cov_S e_id he_id_at hy₀_eid (e_S k)).choose_spec.2.2
  have hYS_cd (k : Fin 3) : ContDiffAt ℝ ∞ (Y_S k) y₀ :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mp
      ((hYS_sm k y₀ hy₀_eid).contMDiffAt (e_id.open_source.mem_nhds hy₀_eid))
  have hYS_md (k : Fin 3) :
      MDifferentiableAt 𝓘(ℝ, Euc3) (𝓘(ℝ, Euc3)).tangent (T% (Y_S k)) y₀ :=
    ((hYS_sm k y₀ hy₀_eid).contMDiffAt (e_id.open_source.mem_nhds hy₀_eid)).mdifferentiableAt
      (by simp)
  let X : Fin 4 → Fld := fun a =>
    (NormalFrame.exists_normal_extension D c_M hcM_at hp₀_cM (b a)).choose
  have hXp (a : Fin 4) : X a p₀ = b a :=
    (NormalFrame.exists_normal_extension D c_M hcM_at hp₀_cM (b a)).choose_spec.1
  have zX (a : Fin 4) : D (X a) p₀ = 0 :=
    (NormalFrame.exists_normal_extension D c_M hcM_at hp₀_cM (b a)).choose_spec.2.1
  have hX_sm (a : Fin 4) : CMDiff[c_M.source] ∞ (T% (X a)) :=
    (NormalFrame.exists_normal_extension D c_M hcM_at hp₀_cM (b a)).choose_spec.2.2
  have hX_md (a : Fin 4) : MDiffAt (T% (X a)) p₀ :=
    ((hX_sm a p₀ hp₀_cM).contMDiffAt (c_M.open_source.mem_nhds hp₀_cM)).mdifferentiableAt (by simp)
  -- 4. Express `NullOptics.expansion cov_S V_Euc y₀` as `∑ k : Fin 3, fderiv (h_Euc.pairField V_Euc (Y_S k)) y₀ (e_S k)`.
  have hexp_eq :
      NullOptics.expansion cov_S V_Euc y₀ =
        ∑ k : Fin 3, fderiv ℝ (h_Euc.pairField V_Euc (Y_S k)) y₀ (e_S k) := by
    unfold NullOptics.expansion
    rw [LinearMap.trace_eq_matrix_trace ℝ b_S, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    have hrepr : b_S.repr (cov_S V_Euc y₀ (b_S k)) k =
        h_Euc.form y₀ (cov_S V_Euc y₀ (e_S k)) (e_S k) := by
      have hsum := (b_S.sum_repr (cov_S V_Euc y₀ (b_S k))).symm
      have hp := congrArg (fun z => h_Euc.form y₀ z (e_S k)) hsum
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
      rw [show (b_S k : TangentSpace 𝓘(ℝ, Euc3) y₀) = e_S k from hbS_apply k] at hp
      rw [hp, Finset.sum_eq_single k]
      · rw [show (b_S k : TangentSpace 𝓘(ℝ, Euc3) y₀) = e_S k from hbS_apply k,
          heS_orth k k]
        simp
      · intro j _ hjk
        rw [show (b_S j : TangentSpace 𝓘(ℝ, Euc3) y₀) = e_S j from hbS_apply j,
          heS_orth j k]
        simp [hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hrepr]
    have hleib := hc_S y₀ V_Euc (Y_S k) ((hVEuc_sm y₀).mdifferentiableAt one_ne_zero)
      (hYS_md k) (e_S k)
    rw [zYS k, hYS_y₀ k, zero_apply, map_zero, zero_apply, add_zero] at hleib
    have hmf_eq :
        (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (h_Euc.pairField V_Euc (Y_S k)) y₀ : Euc3 →L[ℝ] ℝ) =
        fderiv ℝ (h_Euc.pairField V_Euc (Y_S k)) y₀ := mfderiv_eq_fderiv
    exact hleib.symm.trans (congrArg (fun L : Euc3 →L[ℝ] ℝ => L (e_S k)) hmf_eq)
  rw [hexp_eq]
  -- 5. Near `y₀`, `h_Euc.pairField V_Euc (Y_S k) y = transgressionBilin g D K (Φ y) (W_M k y) (N_M y)`.
  let W_M : Fin 3 → (y : Euc3) → TangentSpace I₀ (Φ y) :=
    fun k y => mfderiv 𝓘(ℝ, Euc3) I₀ Φ y (Y_S k y)
  let N_M : (y : Euc3) → TangentSpace I₀ (Φ y) :=
    fun y => N ((e.extend I∂).symm y)
  have hWM_y₀ (k : Fin 3) : W_M k y₀ = b k.succ := by
    change mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀ (Y_S k y₀) = b k.succ
    rw [hYS_y₀ k, hdΦ_eS k]
  have hNM_y₀ : N_M y₀ = b 0 := by
    change N ((e.extend I∂).symm y₀) = b 0
    rw [hleft₀, hb0]
  have hpair_ev (k : Fin 3) :
      h_Euc.pairField V_Euc (Y_S k) =ᶠ[𝓝 y₀]
        fun y => transgressionBilin g D K (Φ y) (W_M k y) (N_M y) := by
    filter_upwards [hΩ₀_open.mem_nhds hy₀_Ω, χ.eventuallyEq_one, hhEuc_eq_Φ] with y hy hχ1 hhΦ
    have hχy : χ y = 1 := hχ1
    have hy_t : y ∈ (e.extend I∂).target := interior_subset hy.1
    have hxs : (e.extend I∂).symm y ∈ e.source :=
      (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hy_t
    have hrt : e.extend I∂ ((e.extend I∂).symm y) = y := (e.extend I∂).right_inv hy_t
    have hy_r : range I∂ ∈ 𝓝 y :=
      Filter.mem_of_superset
        (isOpen_interior.mem_nhds (e.interior_extend_target_subset_interior_range hy.1))
        interior_subset
    let x := (e.extend I∂).symm y
    let w_x : TangentSpace I∂ x := (chartCoordEquiv he hxs).symm (Y_S k y)
    have hwx_eq : mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y (Y_S k y) = w_x := by
      have h1 : w_x = mfderiv[range I∂] (e.extend I∂).symm (e.extend I∂ x) (Y_S k y) := rfl
      rw [h1, hrt, mfderivWithin_of_mem_nhds hy_r]
    have hVE_symm : mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y (V_Euc y) = V x := by
      have he1 : e ∈ IsManifold.maximalAtlas I∂ 1 S :=
        IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he
      have hVx : V_Euc y = mfderiv I∂ 𝓘(ℝ, Euc3) (e.extend I∂) x (V x) := by
        dsimp only [V_Euc, chartVecCoord, x]
        rw [hχy, one_smul]
      rw [hVx, ← mfderivWithin_of_mem_nhds hy_r]
      have hcomp := congrArg (fun L => L (V x))
        (mfderivWithin_extend_symm_comp_mfderiv_extend' he1 hxs)
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      rwa [hrt] at hcomp
    have hdΦ_V : mfderiv 𝓘(ℝ, Euc3) I₀ Φ y (V_Euc y) = mfderiv I∂ I₀ ι x (V x) := by
      have hch := mfderiv_comp_apply (I := 𝓘(ℝ, Euc3)) (I' := I∂) (I'' := I₀) y
        ((hF.smooth_immersion.contMDiffAt (x := x)).mdifferentiableAt (by simp))
        ((hsymm_sm y hy.1).mdifferentiableAt (by simp)) (V_Euc y)
      exact hch.trans (congrArg (mfderiv I∂ I₀ ι x) hVE_symm)
    have hdΦ_Y : W_M k y = mfderiv I∂ I₀ ι x w_x := by
      have hch := mfderiv_comp_apply (I := 𝓘(ℝ, Euc3)) (I' := I∂) (I'' := I₀) y
        ((hF.smooth_immersion.contMDiffAt (x := x)).mdifferentiableAt (by simp))
        ((hsymm_sm y hy.1).mdifferentiableAt (by simp)) (Y_S k y)
      exact hch.trans (congrArg (mfderiv I∂ I₀ ι x) hwx_eq)
    change h_Euc.form y (V_Euc y) (Y_S k y) = _
    rw [hhΦ (V_Euc y) (Y_S k y),
      show mfderiv 𝓘(ℝ, Euc3) I₀ Φ y (Y_S k y) = W_M k y from rfl,
      hdΦ_V, hdΦ_Y]
    exact transgressionField_pair g D K hF.smooth_immersion hF.spacelike N x w_x
  -- 6. Expand `W_M k y` and `N_M y` in the point-normal ambient frame `X a (Φ y)` (`a : Fin 4`).
  let G_X : M → Matrix (Fin 4) (Fin 4) ℝ := fun q a c => g.form q (X a q) (X c q)
  obtain ⟨hB_ev, hGinv_jet⟩ :=
    NormalFrame.moving_frame_metric g.toPseudoRiemannianMetric D hc b X hXp hX_md zX
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, Euc3) I₀ Φ y₀ :=
    (hΦ_sm y₀ hy₀_int_t).mdifferentiableAt (by simp)
  have hGinv_y₀ : (G_X p₀)⁻¹ = Matrix.diagonal BelRobinson.weight := by
    have hGX0 : G_X p₀ = Matrix.diagonal BelRobinson.weight := by
      ext a c
      dsimp only [G_X, Matrix.diagonal]
      rw [hXp a, hXp c, hf a c]
      by_cases hac : a = c
      · subst hac; fin_cases a <;> rfl
      · simp [hac]
    rw [hGX0]
    refine Matrix.inv_eq_right_inv ?_
    ext a c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hac : a = c
    · subst hac
      rw [Finset.sum_eq_single a]
      · fin_cases a <;> norm_num [BelRobinson.weight]
      · intro r _ hra; simp [hra]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · refine (Finset.sum_eq_zero fun r _ => ?_).trans (by simp [hac])
      by_cases har : a = r
      · subst har; simp [hac]
      · simp [har]
  have hGinv_fd (a c : Fin 4) :
      HasFDerivAt (fun y => (G_X (Φ y))⁻¹ a c) (0 : Euc3 →L[ℝ] ℝ) y₀ := by
    have hjet_Φ : HasMFDerivAt I₀ 𝓘(ℝ, ℝ) (fun q => (G_X q)⁻¹ a c) (Φ y₀) 0 := by
      rw [hΦ_y₀]; exact hGinv_jet a c
    have hmf : HasMFDerivAt 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (fun y => (G_X (Φ y))⁻¹ a c) y₀ 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
        hjet_Φ.comp y₀ hΦ_md.hasMFDerivAt
    exact hasMFDerivAt_iff_hasFDerivAt.mp hmf
  let α : Fin 3 → Fin 4 → Euc3 → ℝ := fun k a y =>
    ∑ c : Fin 4, (G_X (Φ y))⁻¹ a c * g.form (Φ y) (W_M k y) (X c (Φ y))
  let β : Fin 4 → Euc3 → ℝ := fun c y =>
    ∑ r : Fin 4, (G_X (Φ y))⁻¹ c r * g.form (Φ y) (N_M y) (X r (Φ y))
  have hα_y₀ (k : Fin 3) (a : Fin 4) : α k a y₀ = if a = k.succ then 1 else 0 := by
    dsimp only [α]
    rw [hΦ_y₀, hGinv_y₀, hWM_y₀ k]
    simp_rw [hXp]
    rw [Finset.sum_eq_single a]
    · rw [Matrix.diagonal_apply_eq, hf k.succ a]
      by_cases hak : a = k.succ
      · subst hak; fin_cases k <;> norm_num [BelRobinson.weight]
      · simp [hak, Ne.symm hak]
    · intro c _ hca; simp [Matrix.diagonal, Ne.symm hca]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hβ_y₀ (c : Fin 4) : β c y₀ = if c = 0 then 1 else 0 := by
    dsimp only [β]
    rw [hΦ_y₀, hGinv_y₀, hNM_y₀]
    simp_rw [hXp]
    rw [Finset.sum_eq_single c]
    · rw [Matrix.diagonal_apply_eq, hf 0 c]
      by_cases hc0 : c = 0
      · subst hc0; norm_num [BelRobinson.weight]
      · simp [hc0, Ne.symm hc0]
    · intro r _ hrc; simp [Matrix.diagonal, Ne.symm hrc]
    · intro hc'; exact (hc' (Finset.mem_univ c)).elim
  have hBilin_decomp (k : Fin 3) :
      (fun y => transgressionBilin g D K (Φ y) (W_M k y) (N_M y)) =ᶠ[𝓝 y₀]
        fun y => ∑ a : Fin 4, ∑ c : Fin 4,
          α k a y * β c y * transgressionBilin g D K (Φ y) (X a (Φ y)) (X c (Φ y)) := by
    have hB_pre : Φ ⁻¹' {q | ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace I₀ q), ∀ i, B i = X i q} ∈
        𝓝 y₀ :=
      (hΦ_sm y₀ hy₀_int_t).continuousAt.preimage_mem_nhds (hΦ_y₀.symm ▸ hB_ev)
    filter_upwards [hB_pre] with y ⟨B, hB⟩
    have hG_B : ChartMetricGram.gram g.toPseudoRiemannianMetric (Φ y) B = G_X (Φ y) := by
      ext a c; simp [ChartMetricGram.gram, G_X, hB]
    have hW_sum : W_M k y = ∑ a : Fin 4, α k a y • X a (Φ y) := by
      conv_lhs => rw [← B.sum_equivFun (W_M k y)]
      rw [← ChartMetricGram.raise_components g.toPseudoRiemannianMetric (Φ y) B (W_M k y), hG_B]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hB a]
      congr 1
      simp only [Matrix.mulVec, dotProduct, α, hB]
    have hN_sum : N_M y = ∑ c : Fin 4, β c y • X c (Φ y) := by
      conv_lhs => rw [← B.sum_equivFun (N_M y)]
      rw [← ChartMetricGram.raise_components g.toPseudoRiemannianMetric (Φ y) B (N_M y), hG_B]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hB c]
      congr 1
      simp only [Matrix.mulVec, dotProduct, β, hB]
    dsimp only [transgressionBilin]
    conv_lhs => rw [hW_sum, hN_sum]
    have hT_lin (γ : Fin 4 → ℝ) :
        maxwellStress g (Φ y) (homotheticBivector g.toPseudoRiemannianMetric D K (Φ y)) (K (Φ y))
          (∑ c : Fin 4, γ c • X c (Φ y)) =
        ∑ c : Fin 4, γ c *
          maxwellStress g (Φ y) (homotheticBivector g.toPseudoRiemannianMetric D K (Φ y))
            (K (Φ y)) (X c (Φ y)) := by
      dsimp only [maxwellStress]
      simp_rw [traceContraction_product_in_basis g.toPseudoRiemannianMetric (Φ y) B]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun c _ => by ring
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => by ring
    rw [hT_lin (fun c => β c y), hT_lin (fun a => α k a y)]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  -- 7. Compute derivatives of `α`, `β`, and `B_{Φ y}(X a, X c)` at `y₀` via `covAlong` in chart `c_M`.
  let φ_M : Euc3 → E := c_M ∘ Φ
  have hφM_cd : ContDiffAt ℝ ∞ φ_M y₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hcM_at (hΦ_y₀.symm ▸ hp₀_cM)).comp y₀
        (hΦ_sm y₀ hy₀_int_t))
  have hφM_diff : DifferentiableAt ℝ φ_M y₀ := hφM_cd.differentiableAt (by simp)
  have hφM_y₀_t : φ_M y₀ ∈ c_M.target := by
    change c_M (Φ y₀) ∈ c_M.target; rw [hΦ_y₀]; exact c_M.map_source hp₀_cM
  have hsymm_φM : c_M.symm (φ_M y₀) = p₀ := by
    change c_M.symm (c_M (Φ y₀)) = p₀; rw [hΦ_y₀]; exact c_M.left_inv hp₀_cM
  let g_c := AtlasChart.metricInChart g.toPseudoRiemannianMetric c_M
  let Z_X : Fin 4 → Euc3 → E := fun a y => AtlasConnection.coordinateVelocity c_M (X a) (Φ y)
  have hZX_cd (a : Fin 4) : ContDiffAt ℝ ∞ (Z_X a) y₀ := by
    have hv_sm : ContMDiffAt I₀ 𝓘(ℝ, E) ∞ (AtlasConnection.coordinateVelocity c_M (X a)) p₀ :=
      AtlasConnection.coordinateVelocity_smooth c_M hcM_at hp₀_cM (X a)
        ((hX_sm a p₀ hp₀_cM).contMDiffAt (c_M.open_source.mem_nhds hp₀_cM))
    exact contMDiffAt_iff_contDiffAt.mp ((hΦ_y₀.symm ▸ hv_sm).comp y₀ (hΦ_sm y₀ hy₀_int_t))
  have hcov_ZX (a : Fin 4) (u : Euc3) : covAlong D c_M φ_M y₀ (Z_X a) u = 0 :=
    covAlong_eq_zero_of_covDeriv_zero D c_M hcM_at hΦ_md (hΦ_y₀.symm ▸ hp₀_cM)
      (hΦ_y₀.symm ▸ hX_md a) (hΦ_y₀.symm ▸ zX a) u
  let dφ_YS : Fin 3 → Euc3 → E := fun k y => fderiv ℝ φ_M y (Y_S k y)
  have hdφ_YS_cd (k : Fin 3) : ContDiffAt ℝ ∞ (dφ_YS k) y₀ :=
    (hφM_cd.fderiv_right (m := ∞) (by simp)).clm_apply (hYS_cd k)
  let n_M : Euc3 → E := fun y => mvfderiv I₀ c_M (Φ y) (N_M y)
  have hnM_cd : ContDiffAt ℝ ∞ n_M y₀ := by
    let st : S → TangentBundle I₀ M := fun x => TotalSpace.mk' E (ι x) (N x)
    have hst_y₀ : st ((e.extend I∂).symm y₀) = st x₀ := congrArg st hleft₀
    have hN_at : ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ st ((e.extend I∂).symm y₀) :=
      hF.smooth_normal.contMDiffAt
    have htm : ContMDiffAt (𝓘(ℝ, E)).tangent (𝓘(ℝ, E)).tangent ∞ (tangentMap I₀ I₀ c_M)
        (st ((e.extend I∂).symm y₀)) := by
      rw [hst_y₀]
      exact (contMDiffAt_of_mem_maximalAtlas hcM_at hp₀_cM).contMDiffAt_tangentMap (by simp)
    have hsnd : ContMDiffAt (𝓘(ℝ, E)).tangent 𝓘(ℝ, E) ∞
        (fun p : TangentBundle I₀ E => (p.snd : E))
        (tangentMap I₀ I₀ c_M (st ((e.extend I∂).symm y₀))) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E I₀).contMDiffAt
    have hcomp : ContMDiffAt 𝓘(ℝ, Euc3) 𝓘(ℝ, E) ∞ n_M y₀ :=
      hsnd.comp y₀ (htm.comp y₀ (hN_at.comp y₀ (hsymm_sm y₀ hy₀_int_t)))
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  -- Relate `g.form (Φ y)` to `g_c (φ_M y)` on `Ω₀`.
  have hgc_pair : ∀ y ∈ Ω₀, ∀ (A_M B_M : TangentSpace I₀ (Φ y)),
      g.form (Φ y) A_M B_M =
        g_c (φ_M y) (mvfderiv I₀ c_M (Φ y) A_M) (mvfderiv I₀ c_M (Φ y) B_M) := by
    intro y hy A_M B_M
    have hyc : Φ y ∈ c_M.source := hy.2.2.2
    obtain ⟨C, hC⟩ := AtlasConnection.mvfderiv_chart_isInvertible c_M hcM_at hyc
    have hsymm_y : c_M.symm (φ_M y) = Φ y := c_M.left_inv hyc
    dsimp only [g_c, AtlasChart.metricInChart]
    rw [hsymm_y]
    change g.form (Φ y) A_M B_M =
      g.form (Φ y) ((mfderiv I₀ I₀ c_M (Φ y)).inverse (mvfderiv I₀ c_M (Φ y) A_M))
        ((mfderiv I₀ I₀ c_M (Φ y)).inverse (mvfderiv I₀ c_M (Φ y) B_M))
    have hC' : (C : TangentSpace I₀ (Φ y) →L[ℝ] E) = mfderiv I₀ I₀ c_M (Φ y) := hC
    have hI : (mfderiv I₀ I₀ c_M (Φ y)).inverse = (C.symm : E →L[ℝ] TangentSpace I₀ (Φ y)) := by
      rw [← hC', ContinuousLinearMap.inverse_equiv]
    rw [hI]
    have hCA : (C.symm : E →L[ℝ] TangentSpace I₀ (Φ y)) (mvfderiv I₀ c_M (Φ y) A_M) = A_M := by
      rw [DFunLike.congr_fun hC.symm A_M]; exact C.symm_apply_apply A_M
    have hCB : (C.symm : E →L[ℝ] TangentSpace I₀ (Φ y)) (mvfderiv I₀ c_M (Φ y) B_M) = B_M := by
      rw [DFunLike.congr_fun hC.symm B_M]; exact C.symm_apply_apply B_M
    exact congrArg₂ (fun u w => g.form (Φ y) u w) hCA.symm hCB.symm
  have hpush_WM : ∀ y ∈ Ω₀, ∀ k : Fin 3, mvfderiv I₀ c_M (Φ y) (W_M k y) = dφ_YS k y := by
    intro y hy k
    have hc_md : MDifferentiableAt I₀ I₀ c_M (Φ y) :=
      (contMDiffAt_of_mem_maximalAtlas hcM_at hy.2.2.2).mdifferentiableAt (by simp)
    have hφ_fd : HasFDerivAt φ_M
        ((mvfderiv I₀ c_M (Φ y)).comp (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y)) y :=
      hasMFDerivAt_iff_hasFDerivAt.mp
        (hc_md.hasMFDerivAt.comp y ((hΦ_sm y hy.1).mdifferentiableAt (by simp)).hasMFDerivAt)
    dsimp only [dφ_YS, W_M]
    rw [hφ_fd.fderiv]; rfl
  -- First-jet derivative helper for `α k a` and `β c`.
  have hα_deriv (k : Fin 3) (a : Fin 4) :
      DifferentiableAt ℝ (α k a) y₀ ∧
        fderiv ℝ (α k a) y₀ (e_S k) =
          BelRobinson.weight a *
            g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS k) (e_S k)) (Z_X a y₀) := by
    have hP_ev (c : Fin 4) :
        (fun y => g.form (Φ y) (W_M k y) (X c (Φ y))) =ᶠ[𝓝 y₀]
          fun y => g_c (φ_M y) (dφ_YS k y) (Z_X c y) := by
      filter_upwards [hΩ₀_open.mem_nhds hy₀_Ω] with y hy
      rw [hgc_pair y hy, hpush_WM y hy k]; rfl
    have hP_cd (c : Fin 4) : ContDiffAt ℝ ∞ (fun y => g_c (φ_M y) (dφ_YS k y) (Z_X c y)) y₀ := by
      have hgc_sm : ContDiffAt ℝ ∞ g_c (φ_M y₀) :=
        (AtlasChart.metricInChart_smooth g.toPseudoRiemannianMetric c_M hcM_at).contDiffAt
          (c_M.open_target.mem_nhds hφM_y₀_t)
      exact ((hgc_sm.comp y₀ hφM_cd).clm_apply (hdφ_YS_cd k)).clm_apply (hZX_cd c)
    have hP_fd (c : Fin 4) :
        HasFDerivAt (fun y => g.form (Φ y) (W_M k y) (X c (Φ y)))
          (fderiv ℝ (fun y => g_c (φ_M y) (dφ_YS k y) (Z_X c y)) y₀) y₀ :=
      (((hP_cd c).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq (hP_ev c)
    have hsum_fd := HasFDerivAt.sum (u := Finset.univ)
      (A := fun c : Fin 4 => fun y => (G_X (Φ y))⁻¹ a c * g.form (Φ y) (W_M k y) (X c (Φ y)))
      fun c _ => (hGinv_fd a c).mul (hP_fd c)
    change HasFDerivAt (α k a) _ y₀ at hsum_fd
    refine ⟨hsum_fd.differentiableAt, ?_⟩
    rw [hsum_fd.fderiv]
    simp only [smul_zero, add_zero, hΦ_y₀, hGinv_y₀]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.diagonal_apply_eq, smul_apply, smul_eq_mul]
      congr 1
      rw [metricInChart_along_fderiv g.toPseudoRiemannianMetric D hc c_M hcM_at hφM_y₀_t
        hφM_diff ((hdφ_YS_cd k).differentiableAt (by simp))
        ((hZX_cd a).differentiableAt (by simp)) (e_S k),
        hcov_ZX a (e_S k), map_zero, add_zero]
    · intro c _ hca; simp [Matrix.diagonal, Ne.symm hca]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hβ_deriv (k : Fin 3) (c : Fin 4) :
      DifferentiableAt ℝ (β c) y₀ ∧
        fderiv ℝ (β c) y₀ (e_S k) =
          BelRobinson.weight c *
            g_c (φ_M y₀) (covAlong D c_M φ_M y₀ n_M (e_S k)) (Z_X c y₀) := by
    have hP_ev (r : Fin 4) :
        (fun y => g.form (Φ y) (N_M y) (X r (Φ y))) =ᶠ[𝓝 y₀]
          fun y => g_c (φ_M y) (n_M y) (Z_X r y) := by
      filter_upwards [hΩ₀_open.mem_nhds hy₀_Ω] with y hy
      rw [hgc_pair y hy]; rfl
    have hP_cd (r : Fin 4) : ContDiffAt ℝ ∞ (fun y => g_c (φ_M y) (n_M y) (Z_X r y)) y₀ := by
      have hgc_sm : ContDiffAt ℝ ∞ g_c (φ_M y₀) :=
        (AtlasChart.metricInChart_smooth g.toPseudoRiemannianMetric c_M hcM_at).contDiffAt
          (c_M.open_target.mem_nhds hφM_y₀_t)
      exact ((hgc_sm.comp y₀ hφM_cd).clm_apply hnM_cd).clm_apply (hZX_cd r)
    have hP_fd (r : Fin 4) :
        HasFDerivAt (fun y => g.form (Φ y) (N_M y) (X r (Φ y)))
          (fderiv ℝ (fun y => g_c (φ_M y) (n_M y) (Z_X r y)) y₀) y₀ :=
      (((hP_cd r).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq (hP_ev r)
    have hsum_fd := HasFDerivAt.sum (u := Finset.univ)
      (A := fun r : Fin 4 => fun y => (G_X (Φ y))⁻¹ c r * g.form (Φ y) (N_M y) (X r (Φ y)))
      fun r _ => (hGinv_fd c r).mul (hP_fd r)
    change HasFDerivAt (β c) _ y₀ at hsum_fd
    refine ⟨hsum_fd.differentiableAt, ?_⟩
    rw [hsum_fd.fderiv]
    simp only [smul_zero, add_zero, hΦ_y₀, hGinv_y₀]
    rw [Finset.sum_eq_single c]
    · simp only [Matrix.diagonal_apply_eq, smul_apply, smul_eq_mul]
      congr 1
      rw [metricInChart_along_fderiv g.toPseudoRiemannianMetric D hc c_M hcM_at hφM_y₀_t
        hφM_diff (hnM_cd.differentiableAt (by simp))
        ((hZX_cd c).differentiableAt (by simp)) (e_S k),
        hcov_ZX c (e_S k), map_zero, add_zero]
    · intro r _ hrc; simp [Matrix.diagonal, Ne.symm hrc]
    · intro hc'; exact (hc' (Finset.mem_univ c)).elim
  -- 8. Gauss vanishing `fderiv (α k j.succ) y₀ (e_S k) = 0` and Weingarten symmetry of `fderiv (β c)`.
  have hZX_y₀_succ (j : Fin 3) : Z_X j.succ y₀ = dφ_YS j y₀ := by
    change mvfderiv I₀ c_M (Φ y₀) (X j.succ (Φ y₀)) = dφ_YS j y₀
    rw [← hpush_WM y₀ hy₀_Ω j, hΦ_y₀, hXp j.succ, hWM_y₀ j]
  have hZX_y₀_0 : Z_X 0 y₀ = n_M y₀ := by
    change mvfderiv I₀ c_M (Φ y₀) (X 0 (Φ y₀)) = mvfderiv I₀ c_M (Φ y₀) (N_M y₀)
    rw [hΦ_y₀, hXp 0, hNM_y₀]
  have hYS_br (a c : Fin 3) :
      fderiv ℝ (Y_S c) y₀ (Y_S a y₀) - fderiv ℝ (Y_S a) y₀ (Y_S c y₀) = 0 := by
    have htor := (cov_S.torsion_eq_zero_iff.mp ht_S (hYS_md a) (hYS_md c)).symm
    simp only [zYS c, zYS a, zero_apply, sub_self] at htor
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin] at htor
    change fderivWithin ℝ (Y_S c) univ y₀ (Y_S a y₀) -
      fderivWithin ℝ (Y_S a) univ y₀ (Y_S c y₀) = 0 at htor
    rwa [fderivWithin_univ, fderivWithin_univ] at htor
  have hC_comm (a b1 c : Fin 3) :
      g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS a) (e_S c)) (dφ_YS b1 y₀) =
        g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS c) (e_S a)) (dφ_YS b1 y₀) := by
    have hcomm := covAlong_pushforward_comm_of_bracket_zero D ht c_M hcM_at hφM_cd
      (hsymm_φM.symm ▸ hp₀_cM) (hYS_cd c) (hYS_cd a) (hYS_br c a)
    rw [hYS_y₀ c, hYS_y₀ a] at hcomm
    rw [hcomm]
  have hC_anti (a b1 c : Fin 3) :
      g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS a) (e_S c)) (dφ_YS b1 y₀) +
        g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS b1) (e_S c)) (dφ_YS a y₀) = 0 := by
    have hp0 := NormalFrame.pairField_zero_firstJet h_Euc cov_S hc_S (Y_S a) (Y_S b1)
      (hYS_md a) (hYS_md b1) (zYS a) (zYS b1)
    have hfd0 : fderiv ℝ (h_Euc.pairField (Y_S a) (Y_S b1)) y₀ (e_S c) = 0 := by
      have hp0' : HasFDerivAt (h_Euc.pairField (Y_S a) (Y_S b1)) (0 : Euc3 →L[ℝ] ℝ) y₀ :=
        hasMFDerivAt_iff_hasFDerivAt.mp hp0
      rw [hp0'.fderiv]; rfl
    have hev_p : h_Euc.pairField (Y_S a) (Y_S b1) =ᶠ[𝓝 y₀]
        fun y => g_c (φ_M y) (dφ_YS a y) (dφ_YS b1 y) := by
      filter_upwards [hΩ₀_open.mem_nhds hy₀_Ω, hhEuc_eq_Φ] with y hy hhΦ
      change h_Euc.form y (Y_S a y) (Y_S b1 y) = _
      rw [hhΦ (Y_S a y) (Y_S b1 y), hgc_pair y hy, hpush_WM y hy a, hpush_WM y hy b1]
    rw [hev_p.fderiv_eq,
      metricInChart_along_fderiv g.toPseudoRiemannianMetric D hc c_M hcM_at hφM_y₀_t
        hφM_diff ((hdφ_YS_cd a).differentiableAt (by simp))
        ((hdφ_YS_cd b1).differentiableAt (by simp)) (e_S c)] at hfd0
    change g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS a) (e_S c)) (dφ_YS b1 y₀) +
      g_c (φ_M y₀) (dφ_YS a y₀) (covAlong D c_M φ_M y₀ (dφ_YS b1) (e_S c)) = 0 at hfd0
    have hsym : g_c (φ_M y₀) (dφ_YS a y₀) (covAlong D c_M φ_M y₀ (dφ_YS b1) (e_S c)) =
        g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS b1) (e_S c)) (dφ_YS a y₀) :=
      g.symmetric (c_M.symm (φ_M y₀)) _ _
    rwa [hsym] at hfd0
  have hα_succ_zero (k j : Fin 3) : fderiv ℝ (α k j.succ) y₀ (e_S k) = 0 := by
    rw [(hα_deriv k j.succ).2, hZX_y₀_succ j]
    have h1 := hC_anti k j k
    have h2 := hC_comm j k k
    have h3 := add_self_eq_zero.mp (hC_anti k k j)
    have h23 : g_c (φ_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS j) (e_S k)) (dφ_YS k y₀) = 0 :=
      h2.trans h3
    rw [h23, add_zero] at h1
    rw [h1, mul_zero]
  have hβ_0_zero (k : Fin 3) : fderiv ℝ (β 0) y₀ (e_S k) = 0 := by
    rw [(hβ_deriv k 0).2, hZX_y₀_0]
    have hev_n : (fun y => g_c (φ_M y) (n_M y) (n_M y)) =ᶠ[𝓝 y₀] fun _ => (-1 : ℝ) := by
      filter_upwards [hΩ₀_open.mem_nhds hy₀_Ω] with y hy
      rw [← hgc_pair y hy]
      exact hF.unit_timelike_normal ((e.extend I∂).symm y)
    have hfd_n : fderiv ℝ (fun y => g_c (φ_M y) (n_M y) (n_M y)) y₀ (e_S k) = 0 := by
      rw [hev_n.fderiv_eq, fderiv_const_apply]; rfl
    rw [metricInChart_along_fderiv g.toPseudoRiemannianMetric D hc c_M hcM_at hφM_y₀_t
      hφM_diff (hnM_cd.differentiableAt (by simp))
      (hnM_cd.differentiableAt (by simp)) (e_S k)] at hfd_n
    change g_c (φ_M y₀) (covAlong D c_M φ_M y₀ n_M (e_S k)) (n_M y₀) +
      g_c (φ_M y₀) (n_M y₀) (covAlong D c_M φ_M y₀ n_M (e_S k)) = 0 at hfd_n
    have hsym_n : g_c (φ_M y₀) (n_M y₀) (covAlong D c_M φ_M y₀ n_M (e_S k)) =
        g_c (φ_M y₀) (covAlong D c_M φ_M y₀ n_M (e_S k)) (n_M y₀) :=
      g.symmetric (c_M.symm (φ_M y₀)) _ _
    rw [hsym_n] at hfd_n
    rw [add_self_eq_zero.mp hfd_n, mul_zero]
  have hβ_symm (k j : Fin 3) :
      fderiv ℝ (β j.succ) y₀ (e_S k) = fderiv ℝ (β k.succ) y₀ (e_S j) := by
    have hw1 : BelRobinson.weight j.succ = 1 := by fin_cases j <;> rfl
    have hw2 : BelRobinson.weight k.succ = 1 := by fin_cases k <;> rfl
    rw [(hβ_deriv k j.succ).2, (hβ_deriv j k.succ).2, hw1, hw2, one_mul, one_mul,
      hZX_y₀_succ j, hZX_y₀_succ k]
    have horth_n (a b1 : Fin 3) :
        g_c (φ_M y₀) (covAlong D c_M φ_M y₀ n_M (e_S a)) (dφ_YS b1 y₀) =
          -g_c (φ_M y₀) (n_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS b1) (e_S a)) := by
      have hev_o : (fun y => g_c (φ_M y) (n_M y) (dφ_YS b1 y)) =ᶠ[𝓝 y₀] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ₀_open.mem_nhds hy₀_Ω] with y hy
        rw [← hpush_WM y hy b1, ← hgc_pair y hy]
        have hch := mfderiv_comp_apply (I := 𝓘(ℝ, Euc3)) (I' := I∂) (I'' := I₀) y
          ((hF.smooth_immersion.contMDiffAt (x := (e.extend I∂).symm y)).mdifferentiableAt (by simp))
          ((hsymm_sm y hy.1).mdifferentiableAt (by simp)) (Y_S b1 y)
        change g.form (Φ y) (N ((e.extend I∂).symm y)) (mfderiv 𝓘(ℝ, Euc3) I₀ Φ y (Y_S b1 y)) = 0
        rw [hch]
        exact hF.normal_orth ((e.extend I∂).symm y) _
      have hfd_o : fderiv ℝ (fun y => g_c (φ_M y) (n_M y) (dφ_YS b1 y)) y₀ (e_S a) = 0 := by
        rw [hev_o.fderiv_eq, fderiv_const_apply]; rfl
      rw [metricInChart_along_fderiv g.toPseudoRiemannianMetric D hc c_M hcM_at hφM_y₀_t
        hφM_diff (hnM_cd.differentiableAt (by simp))
        ((hdφ_YS_cd b1).differentiableAt (by simp)) (e_S a)] at hfd_o
      change g_c (φ_M y₀) (covAlong D c_M φ_M y₀ n_M (e_S a)) (dφ_YS b1 y₀) +
        g_c (φ_M y₀) (n_M y₀) (covAlong D c_M φ_M y₀ (dφ_YS b1) (e_S a)) = 0 at hfd_o
      exact eq_neg_of_add_eq_zero_left hfd_o
    rw [horth_n k j, horth_n j k]
    have hcomm := covAlong_pushforward_comm_of_bracket_zero D ht c_M hcM_at hφM_cd
      (hsymm_φM.symm ▸ hp₀_cM) (hYS_cd k) (hYS_cd j) (hYS_br k j)
    rw [hYS_y₀ k, hYS_y₀ j] at hcomm
    rw [hcomm]
  -- 9. Differentiate `∑ a, ∑ c, α k a y * β c y * B_{Φ y}(X a, X c)` and cancel normal & Weingarten terms!
  let B_XC : Fin 4 → Fin 4 → M → ℝ := fun a c q =>
    transgressionBilin g D K q (X a q) (X c q)
  have hBXC_md (a c : Fin 4) : MDiffAt (B_XC a c) p₀ := by
    let ι_id : M → M := id
    have hX_at (r : Fin 4) : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% (X r)) p₀ :=
      (hX_sm r p₀ hp₀_cM).contMDiffAt (c_M.open_source.mem_nhds hp₀_cM)
    have hK_at : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% K) p₀ :=
      (hF.smooth_field p₀ hp₀U).contMDiffAt (hF.open_smooth_nbhd.mem_nhds hp₀U)
    obtain ⟨bt₀, hbt₀, _⟩ := AtlasChart.tangentBasis_of_chart (Module.finBasis ℝ E) c_M hcM_at hp₀_cM
    let bE := Module.finBasis ℝ E
    let X_fr : Fin (Module.finrank ℝ E) → Fld := fun r => AtlasChart.field c_M (bE r)
    have hXfr_at (r : Fin (Module.finrank ℝ E)) : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% (X_fr r)) p₀ :=
      AtlasChart.field_smooth c_M hcM_at (bE r) hp₀_cM
    have hpair_at : ∀ {P Q : Fld},
        ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% P) p₀ → ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% Q) p₀ →
        ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (fun q => g.form q (P q) (Q q)) p₀ := fun hP hQ => by
      have hp := (g.smooth_form p₀).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hP hQ
      simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
        (Bundle.contMDiffAt_totalSpace.mp hp).2
    let G_fr : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun q r s => g.form q (X_fr r q) (X_fr s q)
    have hGfr_eq : G_fr p₀ = ChartMetricGram.gram g.toPseudoRiemannianMetric p₀ bt₀ := by
      ext r s; simp [G_fr, ChartMetricGram.gram, X_fr, hbt₀, bE]
    have hGfr_det : (G_fr p₀).det ≠ 0 := by
      rw [hGfr_eq]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (ChartMetricGram.gram_unit g.toPseudoRiemannianMetric p₀ bt₀)).ne_zero
    have hGfr_inv (r s : Fin (Module.finrank ℝ E)) :
        ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (fun q => (G_fr q)⁻¹ r s) p₀ :=
      contMDiffAt_matrix_inv_entry G_fr (fun r' s' => hpair_at (hXfr_at r') (hXfr_at s'))
        hGfr_det r s
    have hω_at : ∀ {P Q : Fld},
        ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% P) p₀ → ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% Q) p₀ →
        ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞
          (fun q => homotheticBivector g.toPseudoRiemannianMetric D K q (P q) (Q q)) p₀ :=
      fun hP hQ =>
        homotheticBivector_field_contMDiffAt g.toPseudoRiemannianMetric D hs
          hF.open_smooth_nbhd hp₀U K hF.smooth_field _ _ hP hQ
    have hT_at : ∀ {P : Fld}, ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% P) p₀ →
        ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞
          (fun q => maxwellStress g q
            (homotheticBivector g.toPseudoRiemannianMetric D K q) (K q) (P q)) p₀ := by
      intro P hP
      let expr : M → ℝ := fun q =>
        (∑ r, ∑ s, (G_fr q)⁻¹ s r *
          homotheticBivector g.toPseudoRiemannianMetric D K q (K q) (X_fr r q) *
          homotheticBivector g.toPseudoRiemannianMetric D K q (P q) (X_fr s q)) -
        (1 / 4 : ℝ) * g.form q (K q) (P q) *
          (∑ r, ∑ s, ∑ r', ∑ s', (G_fr q)⁻¹ r' r * (G_fr q)⁻¹ s' s *
            homotheticBivector g.toPseudoRiemannianMetric D K q (X_fr r q) (X_fr s q) *
            homotheticBivector g.toPseudoRiemannianMetric D K q (X_fr r' q) (X_fr s' q))
      have hexpr : ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ expr p₀ := by
        refine (ContMDiffAt.sum fun r _ => ContMDiffAt.sum fun s _ =>
          contMDiffAt_real_mul
            (contMDiffAt_real_mul (hGfr_inv s r) (hω_at hK_at (hXfr_at r)))
            (hω_at hP (hXfr_at s))).sub ?_
        have hq : ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (fun q => (1 / 4 : ℝ) * g.form q (K q) (P q)) p₀ := by
          simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
            ((contMDiffAt_const (c := (1 / 4 : ℝ)) :
              ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 / 4 : ℝ)) p₀).smul (hpair_at hK_at hP))
        exact contMDiffAt_real_mul hq (ContMDiffAt.sum fun r _ => ContMDiffAt.sum fun s _ =>
          ContMDiffAt.sum fun r' _ => ContMDiffAt.sum fun s' _ =>
            contMDiffAt_real_mul
              (contMDiffAt_real_mul
                (contMDiffAt_real_mul (hGfr_inv r' r) (hGfr_inv s' s))
                (hω_at (hXfr_at r) (hXfr_at s)))
              (hω_at (hXfr_at r') (hXfr_at s')))
      have hev : (fun q => maxwellStress g q
          (homotheticBivector g.toPseudoRiemannianMetric D K q) (K q) (P q)) =ᶠ[𝓝 p₀] expr := by
        filter_upwards [c_M.open_source.mem_nhds hp₀_cM] with q hq
        obtain ⟨bt, hbt, _⟩ := AtlasChart.tangentBasis_of_chart bE c_M hcM_at hq
        have hG_bt : ChartMetricGram.gram g.toPseudoRiemannianMetric q bt = G_fr q := by
          ext r s; simp [ChartMetricGram.gram, G_fr, X_fr, hbt]
        dsimp only [maxwellStress, expr]
        rw [traceContraction_product_in_basis g.toPseudoRiemannianMetric q bt,
          bivectorNormSq_in_moving_basis g q bt, hG_bt]
        simp only [hbt, X_fr]
      exact hexpr.congr_of_eventuallyEq hev
    exact ((contMDiffAt_real_mul (hpair_at hK_at (hX_at a)) (hT_at (hX_at c))).sub
      (contMDiffAt_real_mul (hT_at (hX_at a)) (hpair_at hK_at (hX_at c)))).mdifferentiableAt
      (by simp)
  have hBXC_Φ_diff (a c : Fin 4) : DifferentiableAt ℝ (B_XC a c ∘ Φ) y₀ :=
    mdifferentiableAt_iff_differentiableAt.mp ((hΦ_y₀.symm ▸ hBXC_md a c).comp y₀ hΦ_md)
  have hBXC_Φ_rate (k : Fin 3) (a c : Fin 4) :
      fderiv ℝ (B_XC a c ∘ Φ) y₀ (e_S k) = mvfderiv I₀ (B_XC a c) p₀ (b k.succ) := by
    have hB_Φy₀ : MDifferentiableAt I₀ 𝓘(ℝ, ℝ) (B_XC a c) (Φ y₀) := by
      rw [hΦ_y₀]; exact hBXC_md a c
    have hch := mfderiv_comp_apply (I := 𝓘(ℝ, Euc3)) (I' := I₀) (I'' := 𝓘(ℝ, ℝ)) y₀
      hB_Φy₀ hΦ_md (e_S k)
    have hmf_eq : (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (B_XC a c ∘ Φ) y₀ : Euc3 →L[ℝ] ℝ) =
        fderiv ℝ (B_XC a c ∘ Φ) y₀ := mfderiv_eq_fderiv
    refine (congrArg (fun L : Euc3 →L[ℝ] ℝ => L (e_S k)) hmf_eq.symm).trans (hch.trans ?_)
    exact congrArg (fun p : Σ q : M, TangentSpace I₀ q => mfderiv I₀ 𝓘(ℝ, ℝ) (B_XC a c) p.1 p.2)
      (show (⟨Φ y₀, mfderiv 𝓘(ℝ, Euc3) I₀ Φ y₀ (e_S k)⟩ : Σ q : M, TangentSpace I₀ q) =
          ⟨p₀, b k.succ⟩ from Sigma.ext hΦ_y₀ (heq_of_eq (hdΦ_eS k)))
  have hBXC_p₀ (a c : Fin 4) : B_XC a c p₀ = transgressionBilin g D K p₀ (b a) (b c) := by
    simp only [B_XC, hXp]
  have hterm_k (k : Fin 3) :
      fderiv ℝ (h_Euc.pairField V_Euc (Y_S k)) y₀ (e_S k) =
        mvfderiv I₀ (B_XC k.succ 0) p₀ (b k.succ) +
        ∑ j : Fin 3, fderiv ℝ (β j.succ) y₀ (e_S k) *
          transgressionBilin g D K p₀ (b k.succ) (b j.succ) := by
    rw [(hpair_ev k).fderiv_eq, (hBilin_decomp k).fderiv_eq]
    have hfd_sum := HasFDerivAt.sum (u := Finset.univ)
      (A := fun a : Fin 4 => fun y => ∑ c : Fin 4, α k a y * β c y * (B_XC a c ∘ Φ) y)
      fun a _ => HasFDerivAt.sum (u := Finset.univ)
        (A := fun c : Fin 4 => fun y => α k a y * β c y * (B_XC a c ∘ Φ) y)
        fun c _ => (((hα_deriv k a).1.hasFDerivAt.mul (hβ_deriv k c).1.hasFDerivAt).mul
          (hBXC_Φ_diff a c).hasFDerivAt)
    change HasFDerivAt (fun y => ∑ a : Fin 4, ∑ c : Fin 4, α k a y * β c y * B_XC a c (Φ y)) _ y₀
      at hfd_sum
    rw [hfd_sum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, Pi.mul_apply,
      Function.comp_apply, smul_eq_mul]
    simp_rw [hBXC_Φ_rate k, hΦ_y₀, hBXC_p₀, hα_y₀ k, hβ_y₀]
    -- Collapse `a : Fin 4` and `c : Fin 4` via `Fin.sum_univ_succ (n := 3)`.
    have h0ne (j : Fin 3) : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [Fin.sum_univ_succ (n := 3), Fin.succ_ne_zero, h0ne, Fin.succ_inj, ↓reduceIte,
      transgressionBilin_self g D K p₀ (b 0), hα_succ_zero k, hβ_0_zero k]
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro r _ hrk
      simp [hrk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hterm_k]
  rw [Finset.sum_add_distrib]
  have hweingarten_cancel :
      (∑ k : Fin 3, ∑ j : Fin 3, fderiv ℝ (β j.succ) y₀ (e_S k) *
        transgressionBilin g D K p₀ (b k.succ) (b j.succ)) = 0 := by
    have hsw :
        (∑ k : Fin 3, ∑ j : Fin 3, fderiv ℝ (β j.succ) y₀ (e_S k) *
          transgressionBilin g D K p₀ (b k.succ) (b j.succ)) =
        -(∑ k : Fin 3, ∑ j : Fin 3, fderiv ℝ (β j.succ) y₀ (e_S k) *
          transgressionBilin g D K p₀ (b k.succ) (b j.succ)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hβ_symm j k, transgressionBilin_skew g D K p₀ (b j.succ) (b k.succ)]
      ring
    linarith
  rw [hweingarten_cancel, add_zero]
  have hrate4 := transgression_spatial_rate_eq_four_maxwellStress g D hc ht hs
    hF.open_interior_region hvac hF.homothetic_on_interior hp₀W b hf
    c_M.open_source hp₀_cM X hX_sm hXp zX
  rwa [hb0] at hrate4

end InteriorDivergence

section GlobalSliceRigidity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I₀" => 𝓘(ℝ, E)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (2 + 1)
local notation "H∂" => EuclideanHalfSpace (2 + 1)
local notation "Fld" => PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M
local notation "Conn" => CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)

/-- Global divergence integration forces `maxwellStress g (ι x) (ω_{ι x}) (N x) (K (ι x)) = 0` at
every point `x : S` (interior and boundary). -/
theorem maxwellStress_eq_zero_on_slice
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M}
    (hvac : ∀ p ∈ W, ricciTensor D hs ht p = 0)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) S] [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N) :
    ∀ x : S, maxwellStress g (ι x)
      (homotheticBivector g.toPseudoRiemannianMetric D K (ι x)) (N x) (K (ι x)) = 0 := by
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  let h := inducedSliceMetric g hF.smooth_immersion hF.spacelike
  let V := transgressionField g D K hF.smooth_immersion hF.spacelike N
  have hV_sm : ContMDiff I∂ (I∂).tangent ∞ (T% V) := transgressionField_smooth g D hs hF
  have hV_c1 : ContMDiff I∂ (I∂).tangent 1 (T% V) := hV_sm.of_le (by simp)
  have hint_zero : ∫ x, metricDivergence h V x ∂(metricVolumeMeasure h) = 0 :=
    global_divergence_eq_zero_of_boundary_tangent h hV_c1
      (transgressionField_boundary_tangent hdim g D hc ht hs hF)
  let f_neg : S → ℝ := fun x => -metricDivergence h V x
  have hf_cont : Continuous f_neg :=
    (metricDivergence_continuous admissibleModel_halfSpace h hV_c1).neg
  have hd : Dense (I∂.interior S) := (admissibleModel_halfSpace (N := S)).dense_interior
  have hf_nonneg_int : ∀ x ∈ I∂.interior S, 0 ≤ f_neg x := by
    intro x hx_int
    dsimp only [f_neg]
    rw [transgressionField_interior_divergence hdim g D hc ht hs hvac hF hx_int]
    have hnp := maxwellStress_observer_nonpos g hdim
      (homotheticBivector g.toPseudoRiemannianMetric D K (ι x))
      (homotheticBivector_skew g.toPseudoRiemannianMetric D K (ι x))
      (hF.unit_timelike_normal x) (hF.past_directed_on_fillin x) (hF.causal_on_fillin x)
    linarith
  have hf_nonneg : ∀ x : S, 0 ≤ f_neg x := by
    have hclosed : IsClosed {x : S | 0 ≤ f_neg x} := isClosed_le continuous_const hf_cont
    have hsub : univ ⊆ {x : S | 0 ≤ f_neg x} := by
      rw [← hd.closure_eq]
      exact hclosed.closure_subset_iff.mpr hf_nonneg_int
    exact fun x => hsub (mem_univ x)
  have hf_int_zero : ∫ x, f_neg x ∂(metricVolumeMeasure h) = 0 := by
    dsimp only [f_neg]
    rw [integral_neg, hint_zero, neg_zero]
  have _ : IsFiniteMeasure (metricVolumeMeasure h) := isFiniteMeasure_metricVolumeMeasure h
  -- First show `f_neg q = 0` for every interior point `q ∈ I∂.interior S`.
  have hf_zero_int : ∀ q ∈ I∂.interior S, f_neg q = 0 := by
    intro q hq_int
    by_contra hne
    have hq_pos : 0 < f_neg q := lt_of_le_of_ne (hf_nonneg q) (Ne.symm hne)
    let eq := chartAt H∂ q
    have heq_at : eq ∈ IsManifold.maximalAtlas I∂ ∞ S := IsManifold.chart_mem_maximalAtlas q
    have hqe : q ∈ eq.source := mem_chart_source H∂ q
    let W_pos : Set S := eq.source ∩ {x : S | 0 < f_neg x} ∩ I∂.interior S
    have hW_open : IsOpen W_pos :=
      (eq.open_source.inter (isOpen_lt continuous_const hf_cont)).inter
        (I∂.isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0))
    have hqW : q ∈ W_pos := ⟨⟨hqe, hq_pos⟩, hq_int⟩
    obtain ⟨φ, -, hφ_sub⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I∂) q).mem_iff.mp (hW_open.mem_nhds hqW)
    have hφ_cont : Continuous φ := φ.contMDiff.continuous
    have hint_f : Integrable f_neg (metricVolumeMeasure h) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f_neg)
    have hint_φf : Integrable (fun x => φ x * f_neg x) (metricVolumeMeasure h) :=
      (hφ_cont.mul hf_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle_zero : ∫ x, φ x * f_neg x ∂(metricVolumeMeasure h) ≤ 0 := by
      rw [← hf_int_zero]
      exact integral_mono hint_φf hint_f fun x =>
        mul_le_of_le_one_left (hf_nonneg x) φ.le_one
    have hsupp_eq : tsupport (fun x => φ x * f_neg x) ⊆ eq.source :=
      (tsupport_mul_subset_left (f := φ) (g := f_neg)).trans
        (hφ_sub.trans (inter_subset_left.trans inter_subset_left))
    have hchart_int : ∫ x, φ x * f_neg x ∂(metricVolumeMeasure h) =
        ∫ y in (eq.extend I∂).target,
          chartVolumeDensity h eq y *
            (φ ((eq.extend I∂).symm y) * f_neg ((eq.extend I∂).symm y)) ∂volume :=
      metricVolumeMeasure_integral_eq_chartIntegral
        admissibleModel_halfSpace h heq_at (hφ_cont.mul hf_cont) hsupp_eq
    have hpos_int : 0 < ∫ y in (eq.extend I∂).target,
        chartVolumeDensity h eq y *
          (φ ((eq.extend I∂).symm y) * f_neg ((eq.extend I∂).symm y)) ∂volume := by
      have hint_on : IntegrableOn
          (fun y => chartVolumeDensity h eq y *
            (φ ((eq.extend I∂).symm y) * f_neg ((eq.extend I∂).symm y)))
          (eq.extend I∂).target volume := by
        let K_S : Set S := tsupport φ
        have hK_comp : IsCompact ((eq.extend I∂) '' K_S) :=
          φ.hasCompactSupport.image_of_continuousOn
            ((eq.contMDiffOn_extend (I := I∂) heq_at).continuousOn.mono
              (hφ_sub.trans (inter_subset_left.trans inter_subset_left)))
        have hK_sub : (eq.extend I∂) '' K_S ⊆ (eq.extend I∂).target := by
          rintro _ ⟨x, hx, rfl⟩
          exact (eq.extend I∂).map_source
            ((eq.extend_source (I := I∂)).symm ▸ (hφ_sub hx).1.1)
        have hcd : ContinuousOn
            (fun y => chartVolumeDensity h eq y *
              (φ ((eq.extend I∂).symm y) * f_neg ((eq.extend I∂).symm y)))
            ((eq.extend I∂) '' K_S) :=
          ((chartVolumeDensity_contDiffOn h heq_at).continuousOn.mono hK_sub).mul
            ((hφ_cont.comp_continuousOn (eq.continuousOn_extend_symm.mono hK_sub)).mul
              (hf_cont.comp_continuousOn (eq.continuousOn_extend_symm.mono hK_sub)))
        refine (hcd.integrableOn_compact hK_comp).of_forall_sdiff_eq_zero
          (measurableSet_extend_target eq) fun y ⟨hyt, hnot⟩ => ?_
        have hφ0 : φ ((eq.extend I∂).symm y) = 0 := by
          by_contra hne'
          exact hnot ⟨(eq.extend I∂).symm y, subset_tsupport _ hne',
            (eq.extend I∂).right_inv hyt⟩
        rw [hφ0, zero_mul, mul_zero]
      have hnn_on : ∀ y ∈ (eq.extend I∂).target,
          0 ≤ chartVolumeDensity h eq y *
            (φ ((eq.extend I∂).symm y) * f_neg ((eq.extend I∂).symm y)) := fun y _ =>
        mul_nonneg (chartVolumeDensity_nonneg h eq y)
          (mul_nonneg φ.nonneg (hf_nonneg _))
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem (measurableSet_extend_target eq)).mono hnn_on) hint_on]
      have hq_int_t : eq.extend I∂ q ∈ interior (eq.extend I∂).target :=
        ModelWithCorners.isInteriorPoint_iff.mp hq_int
      have hq_t_nh : (eq.extend I∂).target ∈ 𝓝 (eq.extend I∂ q) :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds hq_int_t) interior_subset
      have hcont_q : ContinuousAt (eq.extend I∂).symm (eq.extend I∂ q) :=
        eq.continuousOn_extend_symm.continuousAt hq_t_nh
      have hleft_q : (eq.extend I∂).symm (eq.extend I∂ q) = q :=
        (eq.extend I∂).left_inv ((eq.extend_source (I := I∂)).symm ▸ hqe)
      have hnh_q : (eq.extend I∂).target ∩
          (eq.extend I∂).symm ⁻¹' (W_pos ∩ {x : S | 0 < φ x}) ∈ 𝓝 (eq.extend I∂ q) :=
        Filter.inter_mem hq_t_nh
          (hcont_q.preimage_mem_nhds (by
            rw [hleft_q]
            exact Filter.inter_mem (hW_open.mem_nhds hqW)
              (φ.eventuallyEq_one.mono fun x hx => by
                rw [show φ x = 1 from hx]; norm_num)))
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnh_q
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume (eq.extend I∂ q) hε_pos) ?_
      refine measure_mono fun y hy => ?_
      obtain ⟨hyt, hxW, hφp⟩ := hε_sub hy
      exact ⟨(mul_pos (chartVolumeDensity_pos h heq_at hyt) (mul_pos hφp hxW.1.2)).ne', hyt⟩
    linarith
  have hstress_zero_int : ∀ x ∈ I∂.interior S,
      maxwellStress g (ι x)
        (homotheticBivector g.toPseudoRiemannianMetric D K (ι x)) (N x) (K (ι x)) = 0 := by
    intro x hx_int
    have h0 := hf_zero_int x hx_int
    dsimp only [f_neg] at h0
    rw [transgressionField_interior_divergence hdim g D hc ht hs hvac hF hx_int] at h0
    linarith
  -- Extend `maxwellStress = 0` from `I∂.interior S` to all of `S` by continuity of `transgressionBilin`.
  intro x₀
  have hB_cont : Continuous (fun x : S =>
      transgressionBilin g D K (ι x) (K (ι x)) (N x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hpU : ι x ∈ U := hF.range_subset ⟨x, rfl⟩
    have hK_along : ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun z => TotalSpace.mk' E (ι z) (K (ι z))) x :=
      ((hF.smooth_field (ι x) hpU).contMDiffAt
        (hF.open_smooth_nbhd.mem_nhds hpU)).comp x hF.smooth_immersion.contMDiffAt
    exact (transgressionBilin_along_contMDiffAt g D hs hF.open_smooth_nbhd hF.smooth_field
      hF.smooth_immersion hF.range_subset hK_along
      (hF.smooth_normal.contMDiffAt (x := x))).continuousAt
  -- Wait: `transgressionBilin g D K (ι x) (N x) (N x) = 0`, whereas with `(N x, K (ι x))`?
  -- Even better: `g(K, N) > 0` on `S` and `T[ω](K, K)` can be avoided by testing `(N x)` directly!
  -- Let's evaluate `transgressionBilin g D K (ι x) (N x) (K (ι x))`? No, check `transgressionBilin u v`:
  -- `B(u, v) = g(K, u) T[ω](K, v) - T[ω](K, u) g(K, v)`, which for `u = N, v = N` vanishes!
  -- Instead, test continuity of `x ↦ maxwellStress g (ι x) (ω_{ι x}) (N x) (K (ι x))` directly:
  have hTsym_all : ∀ x : S,
      maxwellStress g (ι x) (homotheticBivector g.toPseudoRiemannianMetric D K (ι x))
        (N x) (K (ι x)) =
      maxwellStress g (ι x) (homotheticBivector g.toPseudoRiemannianMetric D K (ι x))
        (K (ι x)) (N x) := by
    intro x
    obtain ⟨b, _, hf⟩ := ObserverFrame.observer_basis_signed g hdim (hF.unit_timelike_normal x)
    dsimp only [maxwellStress]
    rw [single_contraction_in_signed_basis g b hf _ (N x) (K (ι x)),
      single_contraction_in_signed_basis g b hf _ (K (ι x)) (N x),
      g.symmetric (ι x) (N x) (K (ι x))]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => by ring) rfl
  -- Note `transgressionBilin g D K (ι x) (N x) (N x)` doesn't isolate `T[ω](K, N)`,
  -- so prove `ContinuousAt` of `x ↦ T[ω_{ι x}](K (ι x), N x)` at `x₀` in chart `chartAt E (ι x₀)`:
  let p₀ := ι x₀
  have hp₀U : p₀ ∈ U := hF.range_subset ⟨x₀, rfl⟩
  let c := chartAt E p₀
  have hc_at : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀c : p₀ ∈ c.source := mem_chart_source E p₀
  let bE := Module.finBasis ℝ E
  let ιE := Fin (Module.finrank ℝ E)
  let X_M : ιE → Fld := fun r => AtlasChart.field c (bE r)
  have hXM_along (r : ιE) :
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (X_M r (ι x))) x₀ :=
    (AtlasChart.field_smooth c hc_at (bE r) hp₀c).comp x₀ hF.smooth_immersion.contMDiffAt
  have hK_along :
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (K (ι x))) x₀ :=
    ((hF.smooth_field p₀ hp₀U).contMDiffAt
      (hF.open_smooth_nbhd.mem_nhds hp₀U)).comp x₀ hF.smooth_immersion.contMDiffAt
  have hN_along :
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (N x)) x₀ :=
    hF.smooth_normal.contMDiffAt (x := x₀)
  have hpair_along : ∀ {A_M B_M : (x : S) → TangentSpace I₀ (ι x)},
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (A_M x)) x₀ →
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (B_M x)) x₀ →
      ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => g.form (ι x) (A_M x) (B_M x)) x₀ := fun hA hB => by
    have hgf := (g.smooth_form p₀).comp x₀ hF.smooth_immersion.contMDiffAt
    have hp := hgf.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hA hB
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      (Bundle.contMDiffAt_totalSpace.mp hp).2
  have hω_along : ∀ {A_M B_M : (x : S) → TangentSpace I₀ (ι x)},
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (A_M x)) x₀ →
      ContMDiffAt I∂ (𝓘(ℝ, E)).tangent ∞ (fun x => TotalSpace.mk' E (ι x) (B_M x)) x₀ →
      ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
        (fun x => homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (A_M x) (B_M x)) x₀ :=
    fun {A_M B_M} hA hB => by
      have hDK_at := (covAction_contMDiffAt D hs hF.open_smooth_nbhd hp₀U K hF.smooth_field).comp
        x₀ hF.smooth_immersion.contMDiffAt
      have h1 := hpair_along (hDK_at.clm_bundle_apply hA) hB
      have h2 := hpair_along (hDK_at.clm_bundle_apply hB) hA
      have hsub : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞
          (fun x => (1 / 2 : ℝ) *
            (g.form (ι x) (D K (ι x) (A_M x)) (B_M x) -
              g.form (ι x) (D K (ι x) (B_M x)) (A_M x))) x₀ := by
        simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
          ((contMDiffAt_const (c := (1 / 2 : ℝ)) :
            ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun _ : S => (1 / 2 : ℝ)) x₀).smul (h1.sub h2))
      exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
        (homotheticBivector_apply g.toPseudoRiemannianMetric D K (ι x) (A_M x) (B_M x)).symm)
  let G_M : S → Matrix ιE ιE ℝ := fun x r s => g.form (ι x) (X_M r (ι x)) (X_M s (ι x))
  obtain ⟨bt₀, hbt₀, _⟩ := AtlasChart.tangentBasis_of_chart bE c hc_at hp₀c
  have hGM_eq : G_M x₀ = ChartMetricGram.gram g.toPseudoRiemannianMetric p₀ bt₀ := by
    ext r s; simp [G_M, ChartMetricGram.gram, X_M, hbt₀, p₀]
  have hGM_det : (G_M x₀).det ≠ 0 := by
    rw [hGM_eq]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit g.toPseudoRiemannianMetric p₀ bt₀)).ne_zero
  have hGMinv_sm (r s : ιE) : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => (G_M x)⁻¹ r s) x₀ :=
    contMDiffAt_matrix_inv_entry G_M (fun r' s' => hpair_along (hXM_along r') (hXM_along s'))
      hGM_det r s
  let expr : S → ℝ := fun x =>
    (∑ r : ιE, ∑ s : ιE, (G_M x)⁻¹ s r *
      homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (K (ι x)) (X_M r (ι x)) *
      homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (N x) (X_M s (ι x))) -
    (1 / 4 : ℝ) * g.form (ι x) (K (ι x)) (N x) *
      (∑ r : ιE, ∑ s : ιE, ∑ r' : ιE, ∑ s' : ιE,
        (G_M x)⁻¹ r' r * (G_M x)⁻¹ s' s *
        homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (X_M r (ι x)) (X_M s (ι x)) *
        homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (X_M r' (ι x)) (X_M s' (ι x)))
  have hexpr_sm : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ expr x₀ := by
    refine (ContMDiffAt.sum fun r _ => ContMDiffAt.sum fun s _ =>
      contMDiffAt_real_mul
        (contMDiffAt_real_mul (hGMinv_sm s r) (hω_along hK_along (hXM_along r)))
        (hω_along hN_along (hXM_along s))).sub ?_
    have hq : ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun x => (1 / 4 : ℝ) * g.form (ι x) (K (ι x)) (N x)) x₀ := by
      simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
        ((contMDiffAt_const (c := (1 / 4 : ℝ)) :
          ContMDiffAt I∂ 𝓘(ℝ, ℝ) ∞ (fun _ : S => (1 / 4 : ℝ)) x₀).smul
          (hpair_along hK_along hN_along))
    exact contMDiffAt_real_mul hq (ContMDiffAt.sum fun r _ => ContMDiffAt.sum fun s _ =>
      ContMDiffAt.sum fun r' _ => ContMDiffAt.sum fun s' _ =>
        contMDiffAt_real_mul
          (contMDiffAt_real_mul
            (contMDiffAt_real_mul (hGMinv_sm r' r) (hGMinv_sm s' s))
            (hω_along (hXM_along r) (hXM_along s)))
          (hω_along (hXM_along r') (hXM_along s')))
  have hev : (fun x => maxwellStress g (ι x)
      (homotheticBivector g.toPseudoRiemannianMetric D K (ι x)) (N x) (K (ι x))) =ᶠ[𝓝 x₀] expr := by
    filter_upwards [hF.smooth_immersion.continuous.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hp₀c)] with x hx
    rw [hTsym_all x]
    obtain ⟨bt, hbt, _⟩ := AtlasChart.tangentBasis_of_chart bE c hc_at hx
    have hG_bt : ChartMetricGram.gram g.toPseudoRiemannianMetric (ι x) bt = G_M x := by
      ext r s; simp [ChartMetricGram.gram, G_M, X_M, hbt]
    dsimp only [maxwellStress, expr]
    rw [traceContraction_product_in_basis g.toPseudoRiemannianMetric (ι x) bt,
      bivectorNormSq_in_moving_basis g (ι x) bt, hG_bt]
    simp only [hbt, X_M]
    rfl
  have hcont_at : ContinuousAt
      (fun x => maxwellStress g (ι x)
        (homotheticBivector g.toPseudoRiemannianMetric D K (ι x)) (N x) (K (ι x))) x₀ :=
    (hexpr_sm.congr_of_eventuallyEq hev).continuousAt
  by_contra hne0
  have hopen_ne : {x : S | maxwellStress g (ι x)
      (homotheticBivector g.toPseudoRiemannianMetric D K (ι x)) (N x) (K (ι x)) ≠ 0} ∈ 𝓝 x₀ :=
    hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds hne0)
  obtain ⟨U_nh, hU_sub, hU_open, hx₀_U⟩ := mem_nhds_iff.mp hopen_ne
  obtain ⟨x_int, hx_U, hx_int⟩ := hd.inter_open_nonempty U_nh hU_open ⟨x₀, hx₀_U⟩
  exact hU_sub hx_U (hstress_zero_int x_int hx_int)

/-- **Part 1 of `Claim.untwistedFillInRigidity`**: `K` is strictly timelike throughout
`(𝓡∂ 3).interior S`. -/
theorem homotheticField_strictly_timelike_on_interior
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M}
    (hvac : ∀ p ∈ W, ricciTensor D hs ht p = 0)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) S] [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N) :
    ∀ x ∈ I∂.interior S, g.form (ι x) (K (ι x)) (K (ι x)) < 0 := by
  have hstress0 := maxwellStress_eq_zero_on_slice hdim g D hc ht hs hvac hF
  intro x₀ hx₀_int
  have hle0 : g.form (ι x₀) (K (ι x₀)) (K (ι x₀)) ≤ 0 := hF.causal_on_fillin x₀
  rcases lt_or_eq_of_le hle0 with hlt | heq0
  · exact hlt
  · exfalso
    have hωK0 : homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀) (K (ι x₀)) = 0 :=
      bivector_apply_eq_zero_of_maxwellStress_eq_zero g hdim
        (homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀))
        (homotheticBivector_skew g.toPseudoRiemannianMetric D K (ι x₀))
        (hF.unit_timelike_normal x₀) (hF.past_directed_on_fillin x₀)
        (hF.causal_on_fillin x₀) (hstress0 x₀)
    let e := chartAt H∂ x₀
    have he : e ∈ IsManifold.maximalAtlas I∂ ∞ S := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀_e : x₀ ∈ e.source := mem_chart_source H∂ x₀
    let y₀ : Euc3 := e.extend I∂ x₀
    have hy₀_int_t : y₀ ∈ interior (e.extend I∂).target :=
      ModelWithCorners.isInteriorPoint_iff.mp hx₀_int
    have hy₀_int_r : y₀ ∈ interior (range I∂) :=
      e.interior_extend_target_subset_interior_range hy₀_int_t
    have hrange_nhds : range I∂ ∈ 𝓝 y₀ :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hy₀_int_r) interior_subset
    have hleft₀ : (e.extend I∂).symm y₀ = x₀ :=
      (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hx₀_e)
    let f_KK : M → ℝ := g.toPseudoRiemannianMetric.pairField K K
    let ψ : Euc3 → ℝ := f_KK ∘ ι ∘ (e.extend I∂).symm
    have hψ_y₀ : ψ y₀ = 0 := by
      dsimp only [ψ, f_KK, PseudoRiemannianMetric.pairField, Function.comp_apply]
      rw [hleft₀, heq0]
    have hloc_max : IsLocalMax ψ y₀ := by
      filter_upwards [isOpen_interior.mem_nhds hy₀_int_t] with y _
      rw [hψ_y₀]
      exact hF.causal_on_fillin ((e.extend I∂).symm y)
    have hfd0 : fderiv ℝ ψ y₀ = 0 := hloc_max.fderiv_eq_zero
    have hp₀U : ι x₀ ∈ U := hF.range_subset ⟨x₀, rfl⟩
    have hK_md : MDiffAt (T% K) (ι x₀) :=
      ((hF.smooth_field (ι x₀) hp₀U).contMDiffAt
        (hF.open_smooth_nbhd.mem_nhds hp₀U)).mdifferentiableAt (by simp)
    have hfKK_md : MDiffAt f_KK (ι x₀) :=
      g.toPseudoRiemannianMetric.pairField_mdifferentiableAt K K (ι x₀) hK_md hK_md
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ :=
      ((contMDiffWithinAt_extend_symm_range he (interior_subset hy₀_int_t)).contMDiffAt
        hrange_nhds).mdifferentiableAt (by simp)
    have hι_md : MDifferentiableAt I∂ I₀ ι x₀ :=
      (hF.smooth_immersion.contMDiffAt (x := x₀)).mdifferentiableAt (by simp)
    have horth_K : ∀ v : TangentSpace I∂ x₀,
        g.form (ι x₀) (mfderiv I∂ I₀ ι x₀ v) (K (ι x₀)) = 0 := by
      intro v
      let u : Euc3 := chartCoordEquiv he hx₀_e v
      have hu_symm : mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ u = v := by
        have h1 : (chartCoordEquiv he hx₀_e).symm u = v :=
          (chartCoordEquiv he hx₀_e).symm_apply_apply v
        have h2 : (chartCoordEquiv he hx₀_e).symm u =
            mfderiv[range I∂] (e.extend I∂).symm y₀ u := rfl
        rw [← h1, h2, mfderivWithin_of_mem_nhds hrange_nhds]
      have hcomp_md : MDifferentiableAt I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) ((e.extend I∂).symm y₀) := by
        rw [hleft₀]; exact hfKK_md.comp x₀ hι_md
      have hψ_fd : HasFDerivAt ψ
          ((mvfderiv I∂ (f_KK ∘ ι) ((e.extend I∂).symm y₀)).comp
            (mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀)) y₀ :=
        hasMFDerivAt_iff_hasFDerivAt.mp (hcomp_md.hasMFDerivAt.comp y₀ hsymm_md.hasMFDerivAt)
      have hch1 : (0 : ℝ) = mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) ((e.extend I∂).symm y₀)
          (mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ u) := by
        have hf1 := congrArg (fun L : Euc3 →L[ℝ] ℝ => L u) (HasFDerivAt.fderiv hψ_fd)
        rw [hfd0, zero_apply] at hf1
        exact hf1
      have hstep : mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) ((e.extend I∂).symm y₀)
          (mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ u) =
          mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) x₀ v :=
        congrArg (fun p : Σ x : S, TangentSpace I∂ x => mfderiv I∂ 𝓘(ℝ, ℝ) (f_KK ∘ ι) p.1 p.2)
          (show (⟨(e.extend I∂).symm y₀, mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ u⟩ :
              Σ x : S, TangentSpace I∂ x) = ⟨x₀, v⟩ from
            Sigma.ext hleft₀ (heq_of_eq hu_symm))
      rw [hstep] at hch1
      have hch2 := mfderiv_comp_apply (I := I∂) (I' := I₀) (I'' := 𝓘(ℝ, ℝ)) x₀ hfKK_md hι_md v
      have hrate0 : mfderiv I₀ 𝓘(ℝ, ℝ) f_KK (ι x₀) (mfderiv I∂ I₀ ι x₀ v) = 0 :=
        hch2.symm.trans hch1.symm
      have hleib := hc (ι x₀) K K hK_md hK_md (mfderiv I∂ I₀ ι x₀ v)
      rw [hrate0] at hleib
      have hDK0 : g.form (ι x₀) (D K (ι x₀) (mfderiv I∂ I₀ ι x₀ v)) (K (ι x₀)) = 0 := by
        change 0 = g.form (ι x₀) (D K (ι x₀) (mfderiv I∂ I₀ ι x₀ v)) (K (ι x₀)) +
          g.form (ι x₀) (D K (ι x₀) (mfderiv I∂ I₀ ι x₀ v)) (K (ι x₀)) at hleib
        linarith
      have hdec := covDeriv_homothetic_decomp_on_slice g D hc ht hs hF x₀
        (mfderiv I∂ I₀ ι x₀ v) (K (ι x₀))
      have hω_vK : homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀)
          (mfderiv I∂ I₀ ι x₀ v) (K (ι x₀)) = 0 := by
        rw [homotheticBivector_skew, hωK0, zero_apply, neg_zero]
      rw [hDK0, hω_vK, add_zero] at hdec
      exact hdec.symm
    let w : TangentSpace I₀ (ι x₀) :=
      K (ι x₀) + g.form (ι x₀) (K (ι x₀)) (N x₀) • N x₀
    have hNw : g.form (ι x₀) (N x₀) w = 0 := by
      dsimp only [w]
      rw [map_add, map_smul, smul_eq_mul, hF.unit_timelike_normal x₀,
        g.symmetric (ι x₀) (N x₀) (K (ι x₀))]
      ring
    obtain ⟨v, hv⟩ := (slice_orth_normal_eq_range_mfderiv hdim g hF.spacelike
      hF.unit_timelike_normal hF.normal_orth x₀ w).mp hNw
    have hwK0 : g.form (ι x₀) w (K (ι x₀)) = 0 := by
      rw [← hv]; exact horth_K v
    dsimp only [w] at hwK0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, heq0, zero_add,
      g.symmetric (ι x₀) (N x₀) (K (ι x₀))] at hwK0
    have hKN_pos := hF.past_directed_on_fillin x₀
    nlinarith

/-- **Part 2a of `Claim.untwistedFillInRigidity`**: `ω = 0` along all of `ι(S)`. -/
theorem homotheticBivector_eq_zero_on_slice
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M}
    (hvac : ∀ p ∈ W, ricciTensor D hs ht p = 0)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) S] [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N) :
    ∀ x : S, homotheticBivector g.toPseudoRiemannianMetric D K (ι x) = 0 := by
  have hstress0 := maxwellStress_eq_zero_on_slice hdim g D hc ht hs hvac hF
  have htime := homotheticField_strictly_timelike_on_interior hdim g D hc ht hs hvac hF
  have hint_zero : ∀ x ∈ I∂.interior S,
      homotheticBivector g.toPseudoRiemannianMetric D K (ι x) = 0 := fun x hx_int =>
    bivector_eq_zero_of_maxwellStress_eq_zero_of_timelike g hdim
      (homotheticBivector g.toPseudoRiemannianMetric D K (ι x))
      (homotheticBivector_skew g.toPseudoRiemannianMetric D K (ι x))
      (hF.unit_timelike_normal x) (hF.past_directed_on_fillin x)
      (htime x hx_int) (hstress0 x)
  intro x₀
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  change homotheticBivector g.toPseudoRiemannianMetric D K (ι x₀) u v = 0
  let p₀ := ι x₀
  let c := chartAt E p₀
  have hc_at : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀c : p₀ ∈ c.source := mem_chart_source E p₀
  let A : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ u)
  let B : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ v)
  have hAp : A p₀ = u :=
    (AtlasChart.deriv_invertible c hc_at hp₀c).injective (AtlasChart.push_field c hc_at _ hp₀c)
  have hBp : B p₀ = v :=
    (AtlasChart.deriv_invertible c hc_at hp₀c).injective (AtlasChart.push_field c hc_at _ hp₀c)
  let Ω_M : Set M := U ∩ c.source
  have hΩ_M : IsOpen Ω_M := hF.open_smooth_nbhd.inter c.open_source
  let Ω_S : Set S := ι ⁻¹' Ω_M
  have hΩ_S : IsOpen Ω_S := hΩ_M.preimage hF.smooth_immersion.continuous
  have hx₀_Ω : x₀ ∈ Ω_S := ⟨hF.range_subset ⟨x₀, rfl⟩, hp₀c⟩
  let f : S → ℝ := fun x =>
    homotheticBivector g.toPseudoRiemannianMetric D K (ι x) (A (ι x)) (B (ι x))
  have hf_cont : ContinuousOn f Ω_S := by
    intro x hx
    have hA_at := AtlasChart.field_smooth c hc_at (mvfderiv I₀ c p₀ u) hx.2
    have hB_at := AtlasChart.field_smooth c hc_at (mvfderiv I₀ c p₀ v) hx.2
    have hω_at := homotheticBivector_field_contMDiffAt g.toPseudoRiemannianMetric D hs
      hF.open_smooth_nbhd hx.1 K hF.smooth_field A B hA_at hB_at
    exact (hω_at.continuousAt.comp hF.smooth_immersion.continuous.continuousAt).continuousWithinAt
  have heq_int : Set.EqOn f (fun _ => (0 : ℝ)) (Ω_S ∩ I∂.interior S) := by
    intro x ⟨_, hx_int⟩
    dsimp only [f]
    rw [hint_zero x hx_int]
    rfl
  have hd : Dense (I∂.interior S) := (admissibleModel_halfSpace (N := S)).dense_interior
  have heq_all : f x₀ = 0 :=
    Set.EqOn.of_subset_closure heq_int hf_cont continuousOn_const inter_subset_left
      (hd.open_subset_closure_inter hΩ_S) hx₀_Ω
  simpa only [f, p₀, hAp, hBp] using heq_all

/-- **Part 2b of `Claim.untwistedFillInRigidity`**: `D K = id` along all of `ι(S)`. -/
theorem covDeriv_homotheticField_eq_id_on_slice
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M}
    (hvac : ∀ p ∈ W, ricciTensor D hs ht p = 0)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) S] [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N) :
    ∀ x : S, D K (ι x) = ContinuousLinearMap.id ℝ (TangentSpace I₀ (ι x)) := by
  have hω0 := homotheticBivector_eq_zero_on_slice hdim g D hc ht hs hvac hF
  exact fun x => covDeriv_eq_id_of_decomp_and_bivector_zero g.toPseudoRiemannianMetric D K (ι x)
    (covDeriv_homothetic_decomp_on_slice g D hc ht hs hF x) (hω0 x)

/-- **Part 3 of `Claim.untwistedFillInRigidity`**: `curvatureTensor D hs ht = 0` along all of
`ι(S)`. -/
theorem curvatureTensor_eq_zero_on_slice
    (hdim : Module.finrank ℝ E = 4)
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {U W : Set M}
    (hvac : ∀ p ∈ W, ricciTensor D hs ht p = 0)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) S] [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    {ι : S → M} {N : (x : S) → TangentSpace I₀ (ι x)}
    (hF : IsCausalUntwistedHomotheticFillIn g K U W ι N) :
    ∀ x : S, curvatureTensor D hs ht (ι x) = 0 := by
  have hω0 := homotheticBivector_eq_zero_on_slice hdim g D hc ht hs hvac hF
  have htime := homotheticField_strictly_timelike_on_interior hdim g D hc ht hs hvac hF
  have hint_flat : ∀ x ∈ I∂.interior S, curvatureTensor D hs ht (ι x) = 0 := by
    intro x₀ hx₀_int
    let p₀ := ι x₀
    have hp₀W : p₀ ∈ W := hF.interior_image_subset ⟨x₀, hx₀_int, rfl⟩
    let e := chartAt H∂ x₀
    have he : e ∈ IsManifold.maximalAtlas I∂ ∞ S := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀_e : x₀ ∈ e.source := mem_chart_source H∂ x₀
    let y₀ : Euc3 := e.extend I∂ x₀
    have hy₀_int_t : y₀ ∈ interior (e.extend I∂).target :=
      ModelWithCorners.isInteriorPoint_iff.mp hx₀_int
    have hy₀_int_r : y₀ ∈ interior (range I∂) :=
      e.interior_extend_target_subset_interior_range hy₀_int_t
    have hrange_nhds : range I∂ ∈ 𝓝 y₀ :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hy₀_int_r) interior_subset
    have hleft₀ : (e.extend I∂).symm y₀ = x₀ :=
      (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hx₀_e)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ :=
      ((contMDiffWithinAt_extend_symm_range he (interior_subset hy₀_int_t)).contMDiffAt
        hrange_nhds).mdifferentiableAt (by simp)
    have hι_md : MDifferentiableAt I∂ I₀ ι x₀ :=
      (hF.smooth_immersion.contMDiffAt (x := x₀)).mdifferentiableAt (by simp)
    let c_M := chartAt E p₀
    have hcM_at : c_M ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
    have hp₀_cM : p₀ ∈ c_M.source := mem_chart_source E p₀
    -- First show `g(R(u, w)(dι v), K) = 0` via `homotheticBivector_kostant_on_normal`.
    have hslice_ann (u w : TangentSpace I₀ p₀) (v : TangentSpace I∂ x₀) :
        g.form p₀ (curvatureTensor D hs ht p₀ u w (mfderiv I∂ I₀ ι x₀ v)) (K p₀) = 0 := by
      obtain ⟨X, hXp, zX, hX_sm⟩ := NormalFrame.exists_normal_extension D c_M hcM_at hp₀_cM u
      obtain ⟨Y, hYp, zY, hY_sm⟩ := NormalFrame.exists_normal_extension D c_M hcM_at hp₀_cM w
      let f_ω : M → ℝ := fun q =>
        homotheticBivector g.toPseudoRiemannianMetric D K q (X q) (Y q)
      have hp₀U : p₀ ∈ U := hF.range_subset ⟨x₀, rfl⟩
      have hfω_md : MDiffAt f_ω p₀ :=
        (homotheticBivector_field_contMDiffAt g.toPseudoRiemannianMetric D hs
          hF.open_smooth_nbhd hp₀U K hF.smooth_field X Y
          ((hX_sm p₀ hp₀_cM).contMDiffAt (c_M.open_source.mem_nhds hp₀_cM))
          ((hY_sm p₀ hp₀_cM).contMDiffAt (c_M.open_source.mem_nhds hp₀_cM))).mdifferentiableAt
          (by simp)
      let uy : Euc3 := chartCoordEquiv he hx₀_e v
      have huy_symm : mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ uy = v := by
        have h1 : (chartCoordEquiv he hx₀_e).symm uy = v :=
          (chartCoordEquiv he hx₀_e).symm_apply_apply v
        have h2 : (chartCoordEquiv he hx₀_e).symm uy =
            mfderiv[range I∂] (e.extend I∂).symm y₀ uy := rfl
        rw [← h1, h2, mfderivWithin_of_mem_nhds hrange_nhds]
      have hzero_along : (f_ω ∘ ι ∘ (e.extend I∂).symm) = fun _ : Euc3 => (0 : ℝ) := by
        funext y
        dsimp only [Function.comp_apply, f_ω]
        rw [hω0 ((e.extend I∂).symm y)]
        rfl
      have hch1 := mfderiv_comp_apply (I := 𝓘(ℝ, Euc3)) (I' := I∂) (I'' := 𝓘(ℝ, ℝ)) y₀
        (hleft₀.symm ▸ (hfω_md.comp x₀ hι_md)) hsymm_md uy
      have h0_lhs : mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) ((f_ω ∘ ι) ∘ (e.extend I∂).symm) y₀ uy = 0 := by
        change mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (f_ω ∘ ι ∘ (e.extend I∂).symm) y₀ uy = 0
        rw [hzero_along, mfderiv_const]; rfl
      rw [h0_lhs] at hch1
      have hstep : mfderiv I∂ 𝓘(ℝ, ℝ) (f_ω ∘ ι) ((e.extend I∂).symm y₀)
          (mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ uy) =
          mfderiv I∂ 𝓘(ℝ, ℝ) (f_ω ∘ ι) x₀ v :=
        congrArg (fun p : Σ x : S, TangentSpace I∂ x => mfderiv I∂ 𝓘(ℝ, ℝ) (f_ω ∘ ι) p.1 p.2)
          (show (⟨(e.extend I∂).symm y₀, mfderiv 𝓘(ℝ, Euc3) I∂ (e.extend I∂).symm y₀ uy⟩ :
              Σ x : S, TangentSpace I∂ x) = ⟨x₀, v⟩ from
            Sigma.ext hleft₀ (heq_of_eq huy_symm))
      rw [hstep] at hch1
      have hch2 := mfderiv_comp_apply (I := I∂) (I' := I₀) (I'' := 𝓘(ℝ, ℝ)) x₀ hfω_md hι_md v
      have hrate0 : mvfderiv I₀ f_ω p₀ (mfderiv I∂ I₀ ι x₀ v) = 0 :=
        hch2.symm.trans hch1.symm
      have hkost := homotheticBivector_kostant_on_normal g.toPseudoRiemannianMetric D hc ht hs
        hF.open_interior_region hF.homothetic_on_interior hp₀W c_M.open_source hp₀_cM
        X Y hX_sm hY_sm zX zY (mfderiv I∂ I₀ ι x₀ v)
      rw [hXp, hYp, hrate0] at hkost
      exact hkost.symm
    -- Upgrade from `dι(T_{x₀} S)` to all `z ∈ T_{p₀} M` via `T_{p₀} M = dι(T_{x₀} S) ⊕ ℝ K_{p₀}`.
    have hall_ann (u w z : TangentSpace I₀ p₀) :
        (loweredRiemann g.toPseudoRiemannianMetric D hs ht p₀).eval u w z (K p₀) = 0 := by
      have hNK_ne : g.form p₀ (N x₀) (K p₀) ≠ 0 := by
        rw [g.symmetric p₀ (N x₀) (K p₀)]
        exact (hF.past_directed_on_fillin x₀).ne'
      let c₀ : ℝ := g.form p₀ (N x₀) z / g.form p₀ (N x₀) (K p₀)
      let z_tan : TangentSpace I₀ p₀ := z - c₀ • K p₀
      have hNz : g.form p₀ (N x₀) z_tan = 0 := by
        dsimp only [z_tan, c₀]
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hNK_ne, sub_self]
      obtain ⟨v, hv⟩ := (slice_orth_normal_eq_range_mfderiv hdim g hF.spacelike
        hF.unit_timelike_normal hF.normal_orth x₀ z_tan).mp hNz
      have hz_decomp : z = mfderiv I∂ I₀ ι x₀ v + c₀ • K p₀ := by
        rw [hv]; simp [z_tan]
      change g.form p₀ (curvatureTensor D hs ht p₀ u w z) (K p₀) = 0
      rw [hz_decomp, map_add, map_smul, map_add, map_smul, add_apply, smul_apply,
        hslice_ann u w v, zero_add, smul_eq_mul]
      have hKK_skew := curvatureTensor_metric_skew g.toPseudoRiemannianMetric D hc hs ht p₀
        u w (K p₀) (K p₀)
      have hKK0 : g.form p₀ (curvatureTensor D hs ht p₀ u w (K p₀)) (K p₀) = 0 := by linarith
      rw [hKK0, mul_zero]
    have hW := weyl_eq_zero_of_timelike_observer_annihilated g hdim
      (loweredRiemann g.toPseudoRiemannianMetric D hs ht p₀)
      (loweredRiemann_isWeylAt g D hs ht hc p₀ (hvac p₀ hp₀W))
      (htime x₀ hx₀_int) hall_ann
    exact (loweredRiemann_eq_zero_iff g.toPseudoRiemannianMetric D hs ht p₀).mp hW
  -- Extend `curvatureTensor D hs ht (ι x) = 0` from `I∂.interior S` to all of `S` by continuity.
  intro x₀
  ext u v w
  apply g.toPseudoRiemannianMetric.eq_of_form_eq
  intro z
  simp only [zero_apply, map_zero]
  let p₀ := ι x₀
  let c := chartAt E p₀
  have hc_at : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀c : p₀ ∈ c.source := mem_chart_source E p₀
  let A : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ u)
  let B : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ v)
  let C : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ w)
  let Z : Fld := AtlasChart.field c (mvfderiv I₀ c p₀ z)
  have hAp : A p₀ = u :=
    (AtlasChart.deriv_invertible c hc_at hp₀c).injective (AtlasChart.push_field c hc_at _ hp₀c)
  have hBp : B p₀ = v :=
    (AtlasChart.deriv_invertible c hc_at hp₀c).injective (AtlasChart.push_field c hc_at _ hp₀c)
  have hCp : C p₀ = w :=
    (AtlasChart.deriv_invertible c hc_at hp₀c).injective (AtlasChart.push_field c hc_at _ hp₀c)
  have hZp : Z p₀ = z :=
    (AtlasChart.deriv_invertible c hc_at hp₀c).injective (AtlasChart.push_field c hc_at _ hp₀c)
  have hA_on : CMDiff[c.source] ∞ (T% A) := fun q hq =>
    (AtlasChart.field_smooth c hc_at _ hq).contMDiffWithinAt
  have hB_on : CMDiff[c.source] ∞ (T% B) := fun q hq =>
    (AtlasChart.field_smooth c hc_at _ hq).contMDiffWithinAt
  have hC_on : CMDiff[c.source] ∞ (T% C) := fun q hq =>
    (AtlasChart.field_smooth c hc_at _ hq).contMDiffWithinAt
  let Ω_S : Set S := ι ⁻¹' c.source
  have hΩ_S : IsOpen Ω_S := c.open_source.preimage hF.smooth_immersion.continuous
  have hx₀_Ω : x₀ ∈ Ω_S := hp₀c
  let f : S → ℝ := fun x =>
    g.form (ι x) (curvatureTensor D hs ht (ι x) (A (ι x)) (B (ι x)) (C (ι x))) (Z (ι x))
  have hf_cont : ContinuousOn f Ω_S := by
    intro x hx
    have hR_at : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% (riemannOnFields D hs ht A B C)) (ι x) :=
      ((riemannOnFields_contMDiffOn D hs ht c.open_source A B C hA_on hB_on hC_on)
        (ι x) hx).contMDiffAt (c.open_source.mem_nhds hx)
    have hZ_at := AtlasChart.field_smooth c hc_at (mvfderiv I₀ c p₀ z) hx
    have hp := (g.smooth_form (ι x)).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
      hR_at hZ_at
    have hpair_at : ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞
        (fun q => g.form q (curvatureTensor D hs ht q (A q) (B q) (C q)) (Z q)) (ι x) := by
      simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply,
        riemannOnFields] using (Bundle.contMDiffAt_totalSpace.mp hp).2
    exact (hpair_at.continuousAt.comp
      hF.smooth_immersion.continuous.continuousAt).continuousWithinAt
  have heq_int : Set.EqOn f (fun _ => (0 : ℝ)) (Ω_S ∩ I∂.interior S) := by
    intro x ⟨_, hx_int⟩
    dsimp only [f]
    rw [hint_flat x hx_int]
    simp
  have hd : Dense (I∂.interior S) := (admissibleModel_halfSpace (N := S)).dense_interior
  have heq_all : f x₀ = 0 :=
    Set.EqOn.of_subset_closure heq_int hf_cont continuousOn_const inter_subset_left
      (hd.open_subset_closure_inter hΩ_S) hx₀_Ω
  simpa only [f, p₀, hAp, hBp, hCp, hZp] using heq_all

end GlobalSliceRigidity

end TruthMines.Results.UntwistedSelfSimilarFillIn
end
