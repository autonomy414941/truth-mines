module

public import TruthMines.Results.VacuumSimilarityRigidity.CoordinateEstimate
public import TruthMines.Results.VacuumSimilarityRigidity.Statement
public import TruthMines.Results.VacuumSimilarityRigidity.ZoomEnergy
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Testing the full curvature and passing to strong L² limits -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-! ## Curvature, derivatives and products of the actual Christoffel symbols -/

section

open AtlasChart
variable {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
variable {e : OpenPartialHomeomorph M V} (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)

include he in
private theorem smooth_coordinates {y : V} (hy : y ∈ e.target) (Y : Fld)
    (dy : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) e.source) :
    ContDiffAt ℝ ∞ (fun x => mvfderiv I₄ e (e.symm x) (Y (e.symm x))) y := by
  have hp := e.map_target hy
  have h := AtlasConnection.coordinateVelocity_smooth e he hp Y
    ((dy _ hp).contMDiffAt (e.open_source.mem_nhds hp))
  exact (h.comp y (contMDiffAt_symm_of_mem_maximalAtlas he hy)).contDiffAt

include he in
private theorem field_regular (i : Fin 4) :
    ContMDiffOn I₄ (I₄).tangent ∞ (T% (chartFrame e i)) e.source :=
  fun _ hp => (chartFrame_smooth he i hp).contMDiffWithinAt

include he in
theorem component_regular (a b i j : Fin 4) {y : V} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (component hs ht e a b i j) y := by
  let F := chartFrame e
  have hR := riemannOnFields_contMDiffOn D hs ht e.open_source (F i) (F j) (F b)
    (field_regular he i) (field_regular he j) (field_regular he b)
  have h := smooth_coordinates he hy _ hR
  exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y h

def symbolVec (D : Conn) (e : OpenPartialHomeomorph M V) (i b : Fin 4) (y : V) :=
  connectionSymbol axes e D (e.symm y) (axes b) (axes i)

include he hs in
theorem symbol_regular (i b : Fin 4) {y : V} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (symbolVec D e i b) y := by
  let Y := along D (chartFrame e i) (chartFrame e b)
  have dY : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) e.source :=
    ((hs _ e.open_source).contMDiff (σ := chartFrame e b)
      (field_regular he b)).clm_bundle_apply (field_regular he i)
  apply (smooth_coordinates he hy Y dY).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hy] with x _
  exact connectionSymbol_basis axes e D (e.symm x) i b

include he hs in
theorem coefficients_regular (a i b : Fin 4) {y : V} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (coefficients D e a i b) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y (symbol_regular hs he i b hy)

include he hs in
private theorem derivative_projection (a b i j : Fin 4) {y : V} (hy : y ∈ e.target) :
    (fderiv ℝ (symbolVec D e j b) y (axes i)) a =
      fderiv ℝ (coefficients D e a j b) y (axes i) := by
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj a
  change _ = fderiv ℝ (P ∘ symbolVec D e j b) y (axes i)
  rw [fderiv_comp y P.differentiableAt ((symbol_regular hs he j b hy).differentiableAt (by simp)),
    P.fderiv]
  rfl

private theorem product_projection (a b i j : Fin 4) (y : V) :
    connectionSymbol axes e D (e.symm y) (symbolVec D e j b y) (axes i) a =
    ∑ m, coefficients D e m j b y * coefficients D e a i m y := by
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj a
  let L := P.comp ((connectionSymbol axes e D (e.symm y)).flip (axes i))
  let v := symbolVec D e j b y
  change L v = _
  conv => lhs; rw [← axes.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- The classical coordinate expression to be integrated against tests. -/
def classicalCurvature (A : Symbols) (a b i j : Fin 4) (y : V) : ℝ :=
  fderiv ℝ (A a j b) y (axes i) - fderiv ℝ (A a i b) y (axes j) +
    ∑ m, (A m j b y * A a i m y - A m i b y * A a j m y)

include he in
theorem component_formula (a b i j : Fin 4) {y : V} (hy : y ∈ e.target) :
    component hs ht e a b i j y = classicalCurvature (coefficients D e) a b i j y := by
  have h := curvatureTensor_chart axes e he D hs ht (e.map_target hy)
    (axes i) (axes j) (axes b)
  rw [e.right_inv hy] at h
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj a
  have h' := congrArg P h
  rw [map_sub, map_add, map_sub] at h'
  change component hs ht e a b i j y =
    (fderiv ℝ (symbolVec D e j b) y (axes i)) a -
    (fderiv ℝ (symbolVec D e i b) y (axes j)) a +
    connectionSymbol axes e D (e.symm y) (symbolVec D e j b y) (axes i) a -
    connectionSymbol axes e D (e.symm y) (symbolVec D e i b y) (axes j) a at h'
  rw [h', derivative_projection hs he a b i j hy, derivative_projection hs he a b j i hy,
    product_projection, product_projection, classicalCurvature, Finset.sum_sub_distrib]
  abel

end

/-! ## Critical L² limits, including both factors of the quadratic term -/

section

open scoped RealInnerProductSpace
local notation "μ" => (volume.restrict patch)

theorem patch_memLp {f : V → ℝ} (h : ContinuousOn f patch) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq (h.aestronglyMeasurable measurable_patch)).mpr
    ((h.pow 2).integrableOn_compact compact_patch)

theorem memLp_test {f ψ : V → ℝ} (h : MemLp f 2 μ) (d : ContinuousOn ψ patch) :
    MemLp (fun x => f x * ψ x) 2 μ := by
  obtain ⟨C,hC⟩ := compact_patch.exists_bound_of_continuousOn d
  refine h.of_le_mul (c := C) (h.aestronglyMeasurable.mul (d.aestronglyMeasurable measurable_patch)) ?_
  filter_upwards [ae_restrict_mem measurable_patch] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private theorem pair_integral {f g : V → ℝ} (a : MemLp f 2 μ) (b : MemLp g 2 μ) :
    ⟪a.toLp f, b.toLp g⟫ = ∫ x in patch, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [a.coeFn_toLp, b.coeFn_toLp] with x ax bx
  rw [Real.inner_apply, ax, bx]

private theorem sq_integral {f g : V → ℝ} (a : MemLp f 2 μ) (b : MemLp g 2 μ) :
    ‖a.toLp f - b.toLp g‖ ^ 2 = ∫ x in patch, (f x - g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← a.toLp_sub b, pair_integral]
  simp only [Pi.sub_apply, sq]

private theorem lp_convergence {f : ℕ → V → ℝ} {u : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (h : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0)) :
    Tendsto (fun n => (a n).toLp (f n)) atTop (𝓝 (b.toLp u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun n => ‖(a n).toLp (f n) - b.toLp u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [sq_integral]
    exact h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem pair_limit {f g : ℕ → V → ℝ} {u v : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (hf : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0))
    (c : ∀ n, MemLp (g n) 2 μ) (d : MemLp v 2 μ)
    (hg : Tendsto (fun n => ∫ x in patch, (g n x - v x)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in patch, f n x * g n x) atTop (𝓝 (∫ x in patch, u x * v x)) := by
  have hh := (lp_convergence a b hf).inner (𝕜 := ℝ) (lp_convergence c d hg)
  simp only [pair_integral] at hh
  exact hh

theorem fixed_limit {f : ℕ → V → ℝ} {u ψ : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (hf : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0))
    (hψ : ContinuousOn ψ patch) :
    Tendsto (fun n => ∫ x in patch, f n x * ψ x) atTop (𝓝 (∫ x in patch, u x * ψ x)) :=
  pair_limit (g := fun _ => ψ) a b hf (fun _ => patch_memLp hψ) (patch_memLp hψ)
    (by simp)

theorem weighted_sq_limit {g : ℕ → V → ℝ} {v ψ : V → ℝ}
    (a : ∀ n, MemLp (g n) 2 μ) (b : MemLp v 2 μ)
    (h : Tendsto (fun n => ∫ x in patch, (g n x - v x)^2) atTop (𝓝 0))
    (hψ : ContinuousOn ψ patch) :
    Tendsto (fun n => ∫ x in patch, (g n x * ψ x - v x * ψ x)^2) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := compact_patch.exists_bound_of_continuousOn hψ
  have bound (n : ℕ) : (∫ x in patch, (g n x * ψ x - v x * ψ x)^2) ≤
      C ^ 2 * ∫ x in patch, (g n x - v x)^2 := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((a n).sub b).integrable_sq.const_mul _)
    filter_upwards [ae_restrict_mem measurable_patch] with x hx
    have le : |ψ x| ≤ C := hC x hx
    rw [← sub_mul, mul_pow, mul_comm, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp le).1 (abs_le.mp le).2) (sq_nonneg _)
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) bound
    (by simpa only [mul_zero] using h.const_mul (C ^ 2))

theorem quadratic_limit {f g : ℕ → V → ℝ} {u v ψ : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (hf : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0))
    (c : ∀ n, MemLp (g n) 2 μ) (d : MemLp v 2 μ)
    (hg : Tendsto (fun n => ∫ x in patch, (g n x - v x)^2) atTop (𝓝 0))
    (hψ : ContinuousOn ψ patch) :
    Tendsto (fun n => ∫ x in patch, f n x * g n x * ψ x)
      atTop (𝓝 (∫ x in patch, u x * v x * ψ x)) := by
  simp_rw [mul_assoc]
  exact pair_limit a b hf (fun n => memLp_test (c n) hψ) (memLp_test d hψ)
    (weighted_sq_limit c d hg hψ)

end

/-! ## Local integration by parts and the exact weak curvature formula -/

section

open TruthMines.Core.Analysis
local notation "μ" => (volume.restrict patch)
local notation "test" => IsC1TestOn (Metric.ball (0 : V) 1)

/-- No smoothness is demanded outside the chart. -/
def PatchC1 (g : V → ℝ) : Prop := ∀ x ∈ patch, ContDiffAt ℝ 1 g x

variable {f ψ : V → ℝ}

theorem PatchC1.cont (hf : PatchC1 f) : ContinuousOn f patch :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

theorem PatchC1.diff (hf : PatchC1 f) (v : V) :
    ContinuousOn (fun x => fderiv ℝ f x v) patch := by
  intro x hx
  exact (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

private theorem test_product (hf : PatchC1 f) (hψ : test ψ) : test (f * ψ) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hψ.2.1.mul_left,
    tsupport_mul_subset_right.trans hψ.2.2⟩
  intro x
  by_cases h : x ∈ patch
  · exact (hf x h).mul hψ.1.contDiffAt
  have hx : x ∉ tsupport ψ := mt (fun e => Metric.ball_subset_closedBall (hψ.2.2 e)) h
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [locally_zero hx] with y hy
  rw [Pi.mul_apply, hy, mul_zero]

/-- Test against a derivative without extending the connection globally. -/
theorem patch_ibp (hf : PatchC1 f) (hψ : test ψ) (v : V) :
    (∫ x in patch, fderiv ℝ f x v * ψ x) = -(∫ x in patch, f x * fderiv ℝ ψ x v) := by
  have h := test_product hf hψ
  have zero : (∫ x in patch, fderiv ℝ (f*ψ) x v) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h.integral_fderiv_eq_zero]
    intro x hx
    have he : x ∉ tsupport (f*ψ) := mt (fun e => Metric.ball_subset_closedBall (h.2.2 e)) hx
    rw [fderiv_of_notMem_tsupport ℝ he, zero_apply]
  have hi : Integrable (fun x => f x * fderiv ℝ ψ x v) μ :=
    (hf.cont.mul (hψ.continuous_fderiv_apply v).continuousOn).integrableOn_compact compact_patch
  have hj : Integrable (fun x => fderiv ℝ f x v * ψ x) μ :=
    ((hf.diff v).mul hψ.1.continuous.continuousOn).integrableOn_compact compact_patch
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← integral_add hj hi, ← zero]
  refine setIntegral_congr_fun measurable_patch fun x hx => ?_
  rw [fderiv_mul ((hf x hx).differentiableAt one_ne_zero) (hψ.1.differentiable one_ne_zero x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [mul_comm _ (ψ x), add_comm]

theorem weak_curvature_integral (A : Symbols) (hA : ∀ a i b, PatchC1 (A a i b))
    (a b i j : Fin 4) (hψ : test ψ) :
    weakCurvature A a b i j ψ = ∫ x in patch, classicalCurvature A a b i j x * ψ x := by
  let u (i j : Fin 4) (x : V) := fderiv ℝ (A a j b) x (axes i) * ψ x
  let v (i j m : Fin 4) (x : V) := A m j b x * A a i m x * ψ x
  have hu (k l : Fin 4) : Integrable (u k l) μ :=
    (((hA a l b).diff (axes k)).mul hψ.1.continuous.continuousOn).integrableOn_compact compact_patch
  have hv (k l m : Fin 4) : Integrable (v k l m) μ :=
    (((hA m l b).cont.mul (hA a k m).cont).mul
      hψ.1.continuous.continuousOn).integrableOn_compact compact_patch
  let w (m : Fin 4) := v i j m - v j i m
  have hw (m : Fin 4) : Integrable (w m) μ := (hv i j m).sub (hv j i m)
  have he : (fun x => classicalCurvature A a b i j x * ψ x) =
      fun x => (u i j x - u j i x) + ∑ m, w m x := by
    funext x
    simp only [classicalCurvature, add_mul, Finset.sum_mul, sub_mul, w, u, v, Pi.sub_apply]
  rw [he, integral_add (f := fun x => u i j x - u j i x) ((hu i j).sub (hu j i))
    (integrable_finsetSum Finset.univ (fun m _ => hw m)), integral_sub (hu i j) (hu j i),
    integral_finsetSum _ (fun m _ => hw m)]
  unfold weakCurvature
  congr 1
  · unfold u
    rw [patch_ibp (hA a j b) hψ, patch_ibp (hA a i b) hψ]
    abel
  · refine Finset.sum_congr rfl fun m _ => ?_
    exact (integral_sub (hv i j m) (hv j i m)).symm

end

end TruthMines.Results.VacuumSimilarityRigidity
