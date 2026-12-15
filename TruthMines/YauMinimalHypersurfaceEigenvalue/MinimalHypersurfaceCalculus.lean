import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coordinate-Exact `C²` Embedded Minimal Hypersurfaces in `S^{m+1}` and Submanifold Divergence Calculus

Develops the pure-kernel geometric foundation for closed connected embedded `C²` minimal
hypersurfaces `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0} ⊂ ℝ^{m+2}` (`EmbeddedMinimalSphereHypersurface m`):

1. **Euclidean vectors/matrices and continuous-function surface functionals**:
   - Standard Euclidean norm/dot product (`vecNormSq`, `vecDot`), Frobenius norm/trace (`matFrobSq`,
     `matTrace`), finite-sum Cauchy-Schwarz (`finset_cauchy_schwarz_sq`), and positive linear
     surface-integral functionals `SurfaceIntegralFunctional Sigma` on compact spaces `Sigma`.
2. **Coordinate-exact `C²` embedded minimal hypersurfaces and compact carrier spaces**:
   - Proves from `hasDerivAt_val` and `grad_continuous` via one-dimensional mean-value segments
     that `Phi.val` is continuous (`TwiceDiffAmbientFunction.continuous_val`), and deduces that
     every `S : EmbeddedMinimalSphereHypersurface m` has a compact carrier space
     `S.carrier = {x : Fin (m + 2) → ℝ // vecNormSq x = 1 ∧ S.Phi.val x = 0}`, together with
     Takahashi's coordinate eigenfunction identity `Δ_Σ x_a + m x_a = 0`.
3. **Ambient `HasContPartialsOn` calculus, Weingarten Jacobian, and Green's divergence identity**:
   - Establishes `HasContPartialsOn` closure, the coordinate-step multivariate Mean Value Theorem
     `exists_coord_mvt_box`, `C¹` regularity on `regularOpenSet S.Phi`, the Weingarten normal
     Jacobian `weingarten_normal_jacobian_of_unit`, `projectorDeriv_tangential_contraction`, and
     the pointwise Green tangential divergence identity `pointwise_green_divergence_identity`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-- Standard Euclidean norm squared of a vector `v : Fin n → ℝ`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Standard Euclidean inner product of `u v : Fin n → ℝ`. -/
def vecDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Frobenius norm squared `∑ i, ∑ j, (S i j)²` of a `d × d` real matrix. -/
def matFrobSq {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (S i j) ^ 2

/-- Trace `∑ i, S i i` of a `d × d` real matrix. -/
def matTrace {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, S i i

lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma matFrobSq_nonneg {d : ℕ} (S : Fin d → Fin d → ℝ) : 0 ≤ matFrobSq S :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Lagrange Cauchy-Schwarz inequality on any `Finset`:
`(∑ i ∈ s, a i * b i)² ≤ (∑ i ∈ s, (a i)²) * (∑ i ∈ s, (b i)²)`. -/
theorem finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid :
      (∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2) =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) -
          (∑ i ∈ s, a i * b i) ^ 2) := by
    have hexp :
        ∀ i j : ι,
          (a i * b j - a j * b i) ^ 2 =
            (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 -
              2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA :
        (∑ i ∈ s, ∑ j ∈ s, (a i) ^ 2 * (b j) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    have hB' :
        (∑ i ∈ s, ∑ j ∈ s, (a j) ^ 2 * (b i) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    have hC :
        (∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j))) =
          2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, ← Finset.sum_mul]
    rw [hA, hB', hC]
    ring
  linarith

lemma vecDot_sq_le_normSq_mul {n : ℕ} (u v : Fin n → ℝ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
  finset_cauchy_schwarz_sq Finset.univ u v

/-- Positive linear surface-integral functional on the space `{f : Sigma → ℝ // Continuous f}` of
continuous real-valued functions on a compact topological space `Sigma`. -/
structure SurfaceIntegralFunctional (Sigma : Type*)
    [TopologicalSpace Sigma] [CompactSpace Sigma] where
  int : {f : Sigma → ℝ // Continuous f} → ℝ
  map_add_sub : ∀ f g : {f : Sigma → ℝ // Continuous f},
    int ⟨fun p => f.1 p + g.1 p, f.2.add g.2⟩ = int f + int g
  map_const_mul_sub : ∀ (c : ℝ) (f : {f : Sigma → ℝ // Continuous f}),
    int ⟨fun p => c * f.1 p, continuous_const.mul f.2⟩ = c * int f
  nonneg_of_pointwise_sub : ∀ f : {f : Sigma → ℝ // Continuous f},
    (∀ p : Sigma, 0 ≤ f.1 p) → 0 ≤ int f

namespace SurfaceIntegralFunctional

def eval {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f) : ℝ :=
  I.int ⟨f, hf⟩

theorem eval_congr {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {f g : Sigma → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ p : Sigma, f p = g p) :
    I.eval f hf = I.eval g hg := by
  have hfg : f = g := funext h
  subst hfg
  rfl

theorem map_add {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f g : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    {hab : Continuous (fun p => f p + g p)} :
    I.eval (fun p => f p + g p) hab = I.eval f hf + I.eval g hg :=
  I.map_add_sub ⟨f, hf⟩ ⟨g, hg⟩

theorem map_const_mul {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (c : ℝ) (f : Sigma → ℝ) (hf : Continuous f)
    {hcf : Continuous (fun p => c * f p)} :
    I.eval (fun p => c * f p) hcf = c * I.eval f hf :=
  I.map_const_mul_sub c ⟨f, hf⟩

theorem nonneg_of_pointwise {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f)
    (h : ∀ p : Sigma, 0 ≤ f p) :
    0 ≤ I.eval f hf :=
  I.nonneg_of_pointwise_sub ⟨f, hf⟩ h

theorem map_zero {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) :
    I.eval (fun _ => (0 : ℝ)) continuous_const = 0 := by
  have h := I.map_const_mul 0 (fun _ => (0 : ℝ)) continuous_const
    (hcf := continuous_const.mul continuous_const)
  have hc : I.eval (fun _ => (0 : ℝ) * 0) (continuous_const.mul continuous_const) =
      I.eval (fun _ => (0 : ℝ)) continuous_const :=
    I.eval_congr _ _ (fun _ => by ring)
  linarith

theorem map_neg {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f)
    {hnf : Continuous (fun p => -f p)} :
    I.eval (fun p => -f p) hnf = -I.eval f hf := by
  have h := I.map_const_mul (-1 : ℝ) f hf (hcf := continuous_const.mul hf)
  have hc : I.eval (fun p => (-1 : ℝ) * f p) (continuous_const.mul hf) =
      I.eval (fun p => -f p) hnf :=
    I.eval_congr _ _ (fun _ => by ring)
  linarith

theorem map_sub {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f g : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    {hs : Continuous (fun p => f p - g p)} :
    I.eval (fun p => f p - g p) hs = I.eval f hf - I.eval g hg := by
  have hc : I.eval (fun p => f p - g p) hs =
      I.eval (fun p => f p + (-g p)) (hf.add hg.neg) :=
    I.eval_congr _ _ (fun _ => by ring)
  rw [hc, I.map_add f (fun p => -g p) hf hg.neg, I.map_neg g hg]
  ring

theorem mono {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {f g : Sigma → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ p : Sigma, f p ≤ g p) :
    I.eval f hf ≤ I.eval g hg := by
  have hnn : 0 ≤ I.eval (fun p => g p - f p) (hg.sub hf) :=
    I.nonneg_of_pointwise (fun p => g p - f p) (hg.sub hf)
      (fun p => sub_nonneg.mpr (hfg p))
  rw [I.map_sub g f hg hf] at hnn
  linarith

end SurfaceIntegralFunctional

/-! ## Section 1: Coordinate-Exact `C²` Embedded Minimal Hypersurfaces & Compact Carrier Spaces -/

/-- Twice continuously differentiable ambient real-valued function on `ℝ^d = Fin d → ℝ` specified
by its value, continuous Euclidean gradient, and continuous symmetric Euclidean Hessian via first-
and second-order directional `HasDerivAt` along all affine lines. -/
structure TwiceDiffAmbientFunction (d : ℕ) where
  val : (Fin d → ℝ) → ℝ
  grad : (Fin d → ℝ) → Fin d → ℝ
  hess : (Fin d → ℝ) → Fin d → Fin d → ℝ
  grad_continuous : Continuous grad
  hess_continuous : Continuous hess
  hess_symm : ∀ (x : Fin d → ℝ) (i j : Fin d), hess x i j = hess x j i
  hasDerivAt_val : ∀ (x v : Fin d → ℝ),
    HasDerivAt (fun t : ℝ => val (fun i => x i + t * v i))
      (∑ i : Fin d, grad x i * v i) 0
  hasDerivAt_grad : ∀ (x v : Fin d → ℝ) (i : Fin d),
    HasDerivAt (fun t : ℝ => grad (fun j => x j + t * v j) i)
      (∑ j : Fin d, hess x i j * v j) 0

/-- Directional derivative of `Phi.val` along `s ↦ x + s • v` at any parameter `t : ℝ`. -/
lemma TwiceDiffAmbientFunction.hasDerivAt_line {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Phi.val (fun i => x i + s * v i))
      (∑ i : Fin d, Phi.grad (fun j => x j + t * v j) i * v i) t := by
  let F : ℝ → ℝ := fun u => Phi.val (fun i => (x i + t * v i) + u * v i)
  let G : ℝ → ℝ := fun s => s - t
  have h0 : HasDerivAt F (∑ i : Fin d, Phi.grad (fun i => x i + t * v i) i * v i) (G t) := by
    dsimp [F, G]
    rw [sub_self]
    exact Phi.hasDerivAt_val (fun i => x i + t * v i) v
  have hsub : HasDerivAt G 1 t := (hasDerivAt_id' t).sub_const t
  have hcomp := HasDerivAt.comp t h0 hsub
  have hfun : (F ∘ G) = fun s : ℝ => Phi.val (fun i => x i + s * v i) := by
    funext s; dsimp [F, G, Function.comp]; congr 1; funext i; ring
  rw [hfun, mul_one] at hcomp
  exact hcomp

/-- Mean-value increment identity for `TwiceDiffAmbientFunction`: for every `x y : Fin d → ℝ`,
there exists `c ∈ (0, 1)` such that `Phi.val y - Phi.val x = ∑ i, Phi.grad (x + c (y - x)) i * (y i - x i)`. -/
lemma TwiceDiffAmbientFunction.exists_val_sub_eq_grad_sum {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x y : Fin d → ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Phi.val y - Phi.val x =
        ∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i) := by
  let g : ℝ → ℝ := fun s => Phi.val (fun i => x i + s * (y i - x i))
  let g' : ℝ → ℝ := fun s =>
    ∑ i : Fin d, Phi.grad (fun j => x j + s * (y j - x j)) i * (y i - x i)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s :=
    fun s => Phi.hasDerivAt_line x (fun i => y i - x i) s
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun s _ => (hg_deriv s).continuousAt.continuousWithinAt
  have hg_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s _ => hg_deriv s
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_diff
  refine ⟨c, hc, ?_⟩
  have hg0 : g 0 = Phi.val x := by
    dsimp [g]; congr 1; funext i; ring
  have hg1 : g 1 = Phi.val y := by
    dsimp [g]; congr 1; funext i; ring
  rw [hg0, hg1, sub_zero, div_one] at hslope
  exact hslope.symm

/-- Every `TwiceDiffAmbientFunction` has continuous `val` on `Fin d → ℝ` (proved from
`hasDerivAt_val` and `grad_continuous` via one-dimensional mean-value segments and compactness of
unit cubes). -/
theorem TwiceDiffAmbientFunction.continuous_val {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) : Continuous Phi.val := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro eps heps
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun i => Set.Icc (x i - 1) (x i + 1))
  have hK_comp : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let Gnorm : (Fin d → ℝ) → ℝ := fun z => ∑ i : Fin d, |Phi.grad z i|
  have hG_cont : Continuous Gnorm :=
    continuous_finsetSum Finset.univ (fun i _ => ((continuous_apply i).comp Phi.grad_continuous).abs)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_cont.continuousOn
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨min (1 : ℝ) (eps / B), lt_min zero_lt_one (div_pos heps hB_pos), ?_⟩
  intro y hy
  have hy_coord : ∀ i : Fin d, |y i - x i| < min (1 : ℝ) (eps / B) := by
    intro i
    exact lt_of_le_of_lt (dist_le_pi_dist y x i) hy
  obtain ⟨c, hc, hdiff⟩ := Phi.exists_val_sub_eq_grad_sum x y
  have hzc_mem : (fun j => x j + c * (y j - x j)) ∈ K := by
    intro j _
    have hj : |y j - x j| < 1 := lt_of_lt_of_le (hy_coord j) (min_le_left _ _)
    rw [abs_lt] at hj
    have hc0 : 0 < c := hc.1
    have hc1 : c < 1 := hc.2
    constructor <;> nlinarith
  have hG_le : Gnorm (fun j => x j + c * (y j - x j)) ≤ M := by
    have h := hM (fun j => x j + c * (y j - x j)) hzc_mem
    rw [Real.norm_eq_abs] at h
    exact le_trans (le_abs_self _) h
  have hG_le_B : Gnorm (fun j => x j + c * (y j - x j)) < B := by
    have hMB : M ≤ max M 0 := le_max_left _ _
    dsimp [B]
    linarith
  rw [Real.dist_eq, hdiff]
  have hsum_abs :
      |∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)| ≤
        (min (1 : ℝ) (eps / B)) * Gnorm (fun j => x j + c * (y j - x j)) := by
    calc
      |∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)|
        ≤ ∑ i : Fin d, |Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |Phi.grad (fun j => x j + c * (y j - x j)) i| * |y i - x i| := by
          refine Finset.sum_congr rfl (fun i _ => abs_mul _ _)
      _ ≤ ∑ i : Fin d,
            |Phi.grad (fun j => x j + c * (y j - x j)) i| * min (1 : ℝ) (eps / B) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact mul_le_mul_of_nonneg_left (le_of_lt (hy_coord i)) (abs_nonneg _)
      _ = (min (1 : ℝ) (eps / B)) * Gnorm (fun j => x j + c * (y j - x j)) := by
          dsimp [Gnorm]
          rw [← Finset.sum_mul, mul_comm]
  have hdelta_le : min (1 : ℝ) (eps / B) ≤ eps / B := min_le_right _ _
  have hG_nn : 0 ≤ Gnorm (fun j => x j + c * (y j - x j)) :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc
    |∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)|
      ≤ (min (1 : ℝ) (eps / B)) * Gnorm (fun j => x j + c * (y j - x j)) := hsum_abs
    _ ≤ (eps / B) * Gnorm (fun j => x j + c * (y j - x j)) :=
        mul_le_mul_of_nonneg_right hdelta_le hG_nn
    _ < (eps / B) * B := mul_lt_mul_of_pos_left hG_le_B (div_pos heps hB_pos)
    _ = eps := div_mul_cancel₀ eps (ne_of_gt hB_pos)

/-- Tangential spherical gradient `(∇^{S} Φ)(x) = ∇Φ(x) - ⟨∇Φ(x), x⟩ x` on `S^{d-1} ⊂ ℝ^d`. -/
def sphereGradientVec {d : ℕ} (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  Phi.grad x i - (∑ j : Fin d, Phi.grad x j * x j) * x i

/-- Unit normal vector `n(x) = ∇^{S} Φ(x) / ‖∇^{S} Φ(x)‖` to `{Φ = 0} ⊂ S^{d-1}` in `T_x S^{d-1}`. -/
noncomputable def sphereUnitNormalVec {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  sphereGradientVec Phi x i / Real.sqrt (vecNormSq (sphereGradientVec Phi x))

/-- Orthogonal projector `(P_x)_{ij} = δ_{ij} - x_i x_j - n_i(x) n_j(x)` from `ℝ^d` onto `T_x Σ`. -/
noncomputable def tangentialProjectorEntry {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  (if i = j then (1 : ℝ) else 0) -
    x i * x j -
    sphereUnitNormalVec Phi x i * sphereUnitNormalVec Phi x j

/-- Ambient matrix representation `A_{ij}(x)` of the second fundamental form of `{Φ = 0} ⊂ S^{m+1}`
(extended by zero on `span{x, n(x)}`):
`A_{ij}(x) = (-(P_x (D²Φ(x)) P_x)_{ij} + ⟨∇Φ(x), x⟩ (P_x)_{ij}) / ‖∇^{S} Φ(x)‖`. -/
noncomputable def shapeOperatorEntry {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ)
    (i j : Fin (m + 2)) : ℝ :=
  (-(∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
      tangentialProjectorEntry Phi x i k * Phi.hess x k l *
        tangentialProjectorEntry Phi x l j) +
    (∑ k : Fin (m + 2), Phi.grad x k * x k) * tangentialProjectorEntry Phi x i j) /
  Real.sqrt (vecNormSq (sphereGradientVec Phi x))

/-- Squared norm `|A(x)|² = ∑_{i,j} A_{ij}(x)²` of the second fundamental form on `Σ^m ⊂ S^{m+1}`. -/
noncomputable def shapeOperatorFrobSq {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (shapeOperatorEntry Phi x i j) ^ 2

/-- Scaled mean curvature `‖∇^{S} Φ(x)‖ * H_Σ(x)` of `{Φ = 0} ⊂ S^{m+1}`:
`-(tr D²Φ(x) - D²Φ(x)(x, x) - D²Φ(x)(n(x), n(x))) + m ⟨∇Φ(x), x⟩`. -/
noncomputable def scaledMeanCurvatureExpr {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  -((∑ i : Fin (m + 2), Phi.hess x i i) -
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), x i * Phi.hess x i j * x j) -
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        sphereUnitNormalVec Phi x i * Phi.hess x i j * sphereUnitNormalVec Phi x j)) +
    (m : ℝ) * (∑ i : Fin (m + 2), Phi.grad x i * x i)

/-- Intrinsic Laplace-Beltrami operator `(Δ_Σ (f|_Σ))(x)` of an ambient `C²` function `f` restricted
to a minimal hypersurface `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0}` (`H_Σ(x) = 0`):
`(tr D²f(x) - D²f(x)(x, x) - D²f(x)(n(x), n(x))) - m ⟨∇f(x), x⟩`. -/
noncomputable def minimalSurfaceLaplaceBeltrami {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  ((∑ i : Fin (m + 2), f.hess x i i) -
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), x i * f.hess x i j * x j) -
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      sphereUnitNormalVec Phi x i * f.hess x i j * sphereUnitNormalVec Phi x j)) -
  (m : ℝ) * (∑ i : Fin (m + 2), f.grad x i * x i)

/-- Closed connected embedded `C²` minimal hypersurface `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0} ⊂ S^{m+1}`
(compact as a closed subset of the unit sphere `S^{m+1} ⊂ ℝ^{m+2}`, see
`EmbeddedMinimalSphereHypersurface.isCompact_carrierSet`). -/
structure EmbeddedMinimalSphereHypersurface (m : ℕ) where
  Phi : TwiceDiffAmbientFunction (m + 2)
  hDim : 2 ≤ m
  hConnected : IsConnected {x : Fin (m + 2) → ℝ | vecNormSq x = 1 ∧ Phi.val x = 0}
  hRegular : ∀ x : Fin (m + 2) → ℝ,
    vecNormSq x = 1 → Phi.val x = 0 → 0 < vecNormSq (sphereGradientVec Phi x)
  hMinimal : ∀ x : Fin (m + 2) → ℝ,
    vecNormSq x = 1 → Phi.val x = 0 → scaledMeanCurvatureExpr Phi x = 0

/-- Underlying ambient subset `Σ^m = {x ∈ ℝ^{m+2} | ‖x‖² = 1 ∧ Φ(x) = 0}` of `S`. -/
def EmbeddedMinimalSphereHypersurface.carrierSet {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) : Set (Fin (m + 2) → ℝ) :=
  {x : Fin (m + 2) → ℝ | vecNormSq x = 1 ∧ S.Phi.val x = 0}

/-- Underlying topological carrier type `↥S.carrierSet` of `S`. -/
def EmbeddedMinimalSphereHypersurface.carrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) : Type :=
  ↥S.carrierSet

instance {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    TopologicalSpace S.carrier :=
  inferInstanceAs (TopologicalSpace ↥S.carrierSet)

/-- Every `EmbeddedMinimalSphereHypersurface` has a compact carrier set in `ℝ^{m+2}`. -/
theorem EmbeddedMinimalSphereHypersurface.isCompact_carrierSet {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    IsCompact S.carrierSet := by
  let cube : Set (Fin (m + 2) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnorm_cont : Continuous (fun x : Fin (m + 2) → ℝ => vecNormSq x) :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2)
  have hclosed : IsClosed S.carrierSet :=
    (isClosed_eq hnorm_cont continuous_const).inter
      (isClosed_eq S.Phi.continuous_val continuous_const)
  refine hcube.of_isClosed_subset hclosed ?_
  intro x hx i _
  have hxi_sq : (x i) ^ 2 ≤ 1 := by
    have hle : (x i) ^ 2 ≤ vecNormSq x := by
      unfold vecNormSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    linarith [hx.1]
  have habs : |x i| ≤ 1 := by
    have h1 : |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hxi_sq
    nlinarith [abs_nonneg (x i)]
  exact abs_le.mp habs

instance EmbeddedMinimalSphereHypersurface.instCompactSpaceCarrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    CompactSpace S.carrier :=
  isCompact_iff_compactSpace.mp S.isCompact_carrierSet

instance EmbeddedMinimalSphereHypersurface.instNonemptyCarrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    Nonempty S.carrier :=
  S.hConnected.nonempty.to_subtype

/-- Coordinate linear function `x ↦ x_a` on `ℝ^d` as a `TwiceDiffAmbientFunction d`. -/
def ambientCoordFunction {d : ℕ} (a : Fin d) : TwiceDiffAmbientFunction d where
  val := fun x => x a
  grad := fun _ i => if i = a then 1 else 0
  hess := fun _ _ _ => 0
  grad_continuous := continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ _ _ => rfl
  hasDerivAt_val := fun x v => by
    have hlin : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 := by
      have hm := (hasDerivAt_id' (0 : ℝ)).mul_const (v a)
      exact ((hasDerivAt_const (0 : ℝ) (x a)).add hm).congr_deriv (by ring)
    have hsum : (∑ i : Fin d, (if i = a then (1 : ℝ) else 0) * v i) = v a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * v i = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        simp [Finset.ne_of_mem_erase hi]
      rw [hoff, add_zero]; simp
    rw [hsum]
    exact hlin
  hasDerivAt_grad := fun _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) _

/-- **Takahashi Coordinate Eigenvalue Verification**:
For any defining function `Phi` and coordinate `a : Fin (m + 2)`, the ambient coordinate function
`f_a(x) = x_a` satisfies `Δ_Σ f_a(x) + m f_a(x) = 0` identically, confirming the exact sign and
normalization `λ = m` of `minimalSurfaceLaplaceBeltrami`. -/
theorem takahashi_coordinate_eigenvalue_identity {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (a : Fin (m + 2)) (x : Fin (m + 2) → ℝ) :
    minimalSurfaceLaplaceBeltrami Phi (ambientCoordFunction a) x +
      (m : ℝ) * (ambientCoordFunction a).val x = 0 := by
  unfold minimalSurfaceLaplaceBeltrami ambientCoordFunction
  dsimp only
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, zero_sub]
  have hsum : (∑ i : Fin (m + 2), (if i = a then (1 : ℝ) else 0) * x i) = x a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * x i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [Finset.ne_of_mem_erase hi]
    rw [hoff, add_zero]; simp
  rw [hsum]
  ring

/-! ### Universal Projector & Shape-Operator Identities on `EmbeddedMinimalSphereHypersurface` -/

lemma sphereGradient_dot_self_of_unit {d : ℕ} (Phi : TwiceDiffAmbientFunction d)
    {x : Fin d → ℝ} (hx1 : vecNormSq x = 1) :
    vecDot (sphereGradientVec Phi x) x = 0 := by
  unfold vecDot sphereGradientVec
  have hpt :
      ∀ i : Fin d,
        (Phi.grad x i - (∑ j : Fin d, Phi.grad x j * x j) * x i) * x i =
          Phi.grad x i * x i - (∑ j : Fin d, Phi.grad x j * x j) * (x i) ^ 2 := by
    intro i; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i : Fin d, Phi.grad x i * x i) -
      (∑ j : Fin d, Phi.grad x j * x j) * vecNormSq x = 0
  rw [hx1]
  ring

lemma sphereUnitNormal_normSq_and_orth {d : ℕ} (Phi : TwiceDiffAmbientFunction d)
    {x : Fin d → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    vecNormSq (sphereUnitNormalVec Phi x) = 1 ∧
    vecDot (sphereUnitNormalVec Phi x) x = 0 := by
  constructor
  · unfold vecNormSq sphereUnitNormalVec
    have hpt :
        ∀ i : Fin d,
          (sphereGradientVec Phi x i / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) ^ 2 =
            (1 / (Real.sqrt (vecNormSq (sphereGradientVec Phi x))) ^ 2) *
              (sphereGradientVec Phi x i) ^ 2 := by
      intro i; ring
    simp_rw [hpt, ← Finset.mul_sum]
    change (1 / (Real.sqrt (vecNormSq (sphereGradientVec Phi x))) ^ 2) *
        vecNormSq (sphereGradientVec Phi x) = 1
    rw [Real.sq_sqrt (le_of_lt hreg), one_div_mul_cancel (ne_of_gt hreg)]
  · unfold vecDot sphereUnitNormalVec
    have hpt :
        ∀ i : Fin d,
          (sphereGradientVec Phi x i / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) * x i =
            (1 / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) *
              (sphereGradientVec Phi x i * x i) := by
      intro i; ring
    simp_rw [hpt, ← Finset.mul_sum]
    change (1 / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) *
        vecDot (sphereGradientVec Phi x) x = 0
    rw [sphereGradient_dot_self_of_unit Phi hx1, mul_zero]

lemma tangentialProjector_basic_props {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    (∀ i j : Fin (m + 2),
      tangentialProjectorEntry Phi x i j = tangentialProjectorEntry Phi x j i) ∧
    (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * x j = 0) ∧
    (∀ i : Fin (m + 2),
      ∑ j : Fin (m + 2),
        tangentialProjectorEntry Phi x i j * sphereUnitNormalVec Phi x j = 0) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
          tangentialProjectorEntry Phi x i j) ∧
    (∑ i : Fin (m + 2), tangentialProjectorEntry Phi x i i) = (m : ℝ) := by
  obtain ⟨hnu1, hnux⟩ := sphereUnitNormal_normSq_and_orth Phi hx1 hreg
  set nu := sphereUnitNormalVec Phi x
  have hdelta_row :
      ∀ (v : Fin (m + 2) → ℝ) (i : Fin (m + 2)),
        (∑ j : Fin (m + 2), (if i = j then (1 : ℝ) else 0) * v j) = v i := by
    intro v i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * v j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hij]
    rw [hoff, add_zero]; simp
  have hsymm :
      ∀ i j : Fin (m + 2),
        tangentialProjectorEntry Phi x i j = tangentialProjectorEntry Phi x j i := by
    intro i j
    unfold tangentialProjectorEntry
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  have hPx :
      ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * x j = 0 := by
    intro i
    have hpt :
        ∀ j : Fin (m + 2),
          tangentialProjectorEntry Phi x i j * x j =
            (if i = j then (1 : ℝ) else 0) * x j - x i * (x j) ^ 2 - nu i * (nu j * x j) := by
      intro j; unfold tangentialProjectorEntry; dsimp [nu]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row x i, ← Finset.mul_sum]
    change x i - x i * vecNormSq x - nu i * vecDot nu x = 0
    rw [hx1, hnux]; ring
  have hPnu :
      ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * nu j = 0 := by
    intro i
    have hpt :
        ∀ j : Fin (m + 2),
          tangentialProjectorEntry Phi x i j * nu j =
            (if i = j then (1 : ℝ) else 0) * nu j - x i * (nu j * x j) - nu i * (nu j) ^ 2 := by
      intro j; unfold tangentialProjectorEntry; dsimp [nu]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row nu i, ← Finset.mul_sum]
    change nu i - x i * vecDot nu x - nu i * vecNormSq nu = 0
    rw [hnu1, hnux]; ring
  have hidem :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2),
          tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
            tangentialProjectorEntry Phi x i j := by
    intro i j
    have hpt :
        ∀ k : Fin (m + 2),
          tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
            (if j = k then (1 : ℝ) else 0) * tangentialProjectorEntry Phi x i k -
              x j * (tangentialProjectorEntry Phi x i k * x k) -
              nu j * (tangentialProjectorEntry Phi x i k * nu k) := by
      intro k
      rw [hsymm k j]
      conv_lhs =>
        arg 2
        unfold tangentialProjectorEntry
      dsimp [nu]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row (tangentialProjectorEntry Phi x i) j,
      ← Finset.mul_sum, hPx i, hPnu i]
    ring
  have htr : (∑ i : Fin (m + 2), tangentialProjectorEntry Phi x i i) = (m : ℝ) := by
    have hpt :
        ∀ i : Fin (m + 2),
          tangentialProjectorEntry Phi x i i = 1 - (x i) ^ 2 - (nu i) ^ 2 := by
      intro i; unfold tangentialProjectorEntry; dsimp [nu]; simp; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change ((m + 2 : ℕ) : ℝ) * 1 - vecNormSq x - vecNormSq nu = (m : ℝ)
    rw [hx1, hnu1]; push_cast; ring
  exact ⟨hsymm, hPx, hPnu, hidem, htr⟩

lemma shapeOperator_basic_props {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0) :
    (∀ i j : Fin (m + 2),
      shapeOperatorEntry S.Phi x i j = shapeOperatorEntry S.Phi x j i) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        tangentialProjectorEntry S.Phi x i k * shapeOperatorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        shapeOperatorEntry S.Phi x i k * tangentialProjectorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j) ∧
    (∑ i : Fin (m + 2), shapeOperatorEntry S.Phi x i i) = 0 := by
  have hreg := S.hRegular x hx1 hx0
  have hmin := S.hMinimal x hx1 hx0
  obtain ⟨hPsym, _, _, hPidem, hPtr⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
  set P := tangentialProjectorEntry S.Phi x
  set nu := sphereUnitNormalVec S.Phi x
  set wn := Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))
  have hAsym :
      ∀ i j : Fin (m + 2),
        shapeOperatorEntry S.Phi x i j = shapeOperatorEntry S.Phi x j i := by
    intro i j
    unfold shapeOperatorEntry
    have hquad :
        (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P i k * S.Phi.hess x k l * P l j) =
          ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P j k * S.Phi.hess x k l * P l i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [hPsym i l, hPsym k j, S.Phi.hess_symm x l k]
      ring
    change (-(∑ k, ∑ l, P i k * S.Phi.hess x k l * P l j) +
        (∑ k, S.Phi.grad x k * x k) * P i j) / wn =
      (-(∑ k, ∑ l, P j k * S.Phi.hess x k l * P l i) +
        (∑ k, S.Phi.grad x k * x k) * P j i) / wn
    rw [hquad, hPsym i j]
  have hPA :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2), P i k * shapeOperatorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j := by
    intro i j
    change (∑ k : Fin (m + 2), P i k *
        ((-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) +
          (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P k j) / wn)) =
      (-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P i r * S.Phi.hess x r l * P l j) +
        (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P i j) / wn
    have hpt :
        ∀ k : Fin (m + 2),
          P i k *
            ((-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) +
              (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P k j) / wn) =
          (-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P i k * P k r) * (S.Phi.hess x r l * P l j)) +
            (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * (P i k * P k j)) / wn := by
      intro k
      have h1 :
          P i k * (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) =
            ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P i k * P k r) * (S.Phi.hess x r l * P l j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => by ring)
      rw [mul_div_assoc', mul_add, mul_neg, h1]
      ring
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hPidem i j]
    have hdouble :
        (∑ k : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          (P i k * P k r) * (S.Phi.hess x r l * P l j)) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P i r * S.Phi.hess x r l * P l j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.sum_mul, hPidem i r]; ring
    simp_rw [Finset.mul_sum]
    rw [hdouble]
  have hAP :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2), shapeOperatorEntry S.Phi x i k * P k j =
          shapeOperatorEntry S.Phi x i j := by
    intro i j
    have hpt :
        ∀ k : Fin (m + 2),
          shapeOperatorEntry S.Phi x i k * P k j = P j k * shapeOperatorEntry S.Phi x k i := by
      intro k; rw [hAsym i k, hPsym k j]; ring
    simp_rw [hpt]
    rw [hPA j i, hAsym j i]
  have hAtr : (∑ i : Fin (m + 2), shapeOperatorEntry S.Phi x i i) = 0 := by
    have htrP_hess :
        (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
          P i k * S.Phi.hess x k l * P l i) =
          (∑ k : Fin (m + 2), S.Phi.hess x k k) -
            (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), x k * S.Phi.hess x k l * x l) -
            (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), nu k * S.Phi.hess x k l * nu l) := by
      have hswap :
          (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
            P i k * S.Phi.hess x k l * P l i) =
          ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P l k * S.Phi.hess x k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hp :
            ∀ i : Fin (m + 2),
              P i k * S.Phi.hess x k l * P l i = (P l i * P i k) * S.Phi.hess x k l := by
          intro i; ring
        simp_rw [hp, ← Finset.sum_mul, hPidem l k]
      rw [hswap]
      have hexp :
          ∀ k l : Fin (m + 2),
            P l k * S.Phi.hess x k l =
              (if l = k then S.Phi.hess x k l else 0) -
                x k * S.Phi.hess x k l * x l -
                nu k * S.Phi.hess x k l * nu l := by
        intro k l
        dsimp [P]
        unfold tangentialProjectorEntry
        dsimp [nu]
        by_cases hlk : l = k
        · subst hlk; simp; ring
        · simp [hlk]; ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      have hdiag :
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), if l = k then S.Phi.hess x k l else 0) =
            ∑ k : Fin (m + 2), S.Phi.hess x k k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp
      rw [hdiag]
    unfold shapeOperatorEntry
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    change (-(∑ i, ∑ k, ∑ l, P i k * S.Phi.hess x k l * P l i) +
        (∑ k, S.Phi.grad x k * x k) * (∑ i, P i i)) / wn = 0
    rw [htrP_hess, hPtr]
    have hnum :
        -((∑ k : Fin (m + 2), S.Phi.hess x k k) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), x k * S.Phi.hess x k l * x l) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), nu k * S.Phi.hess x k l * nu l)) +
          (∑ k : Fin (m + 2), S.Phi.grad x k * x k) * (m : ℝ) =
        scaledMeanCurvatureExpr S.Phi x := by
      unfold scaledMeanCurvatureExpr; dsimp [nu]; ring
    rw [hnum, hmin, zero_div]
  exact ⟨hAsym, hPA, hAP, hAtr⟩

/-- Standard basis vector `e_i` in `ℝ^n`. -/
def stdBasisVec {n : ℕ} (i : Fin n) (a : Fin n) : ℝ :=
  if a = i then 1 else 0

lemma sum_stdBasisVec_mul {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ a : Fin n, f a * stdBasisVec i a) = f i := by
  unfold stdBasisVec
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hoff : ∑ a ∈ Finset.univ.erase i, f a * (if a = i then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
  rw [hoff, add_zero]; simp

/-- Predicate asserting that `F : (Fin n → ℝ) → ℝ` has continuous directional derivatives `gF`
on an open set `U ⊆ ℝ^n`. -/
structure HasContPartialsOn {n : ℕ} (U : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → ℝ) (gF : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  grad_contOn : ∀ i : Fin n, ContinuousOn (fun y => gF y i) U
  hasDerivAt_line : ∀ y ∈ U, ∀ u : Fin n → ℝ,
    HasDerivAt (fun t : ℝ => F (fun k => y k + t * u k)) (∑ k : Fin n, gF y k * u k) 0

namespace HasContPartialsOn

lemma const {n : ℕ} (U : Set (Fin n → ℝ)) (c : ℝ) :
    HasContPartialsOn U (fun _ => c) (fun _ _ => 0) where
  grad_contOn := fun _ => continuousOn_const
  hasDerivAt_line := fun _ _ _ => by
    simpa using hasDerivAt_const (0 : ℝ) c

lemma coord {n : ℕ} (U : Set (Fin n → ℝ)) (i : Fin n) :
    HasContPartialsOn U (fun y => y i) (fun _ k => if k = i then 1 else 0) where
  grad_contOn := fun _ => continuousOn_const
  hasDerivAt_line := fun y _ u => by
    have hsum : (∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * u k) = u i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ k ∈ Finset.univ.erase i, (if k = i then (1 : ℝ) else 0) * u k = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [Finset.ne_of_mem_erase hk])
      rw [hoff, add_zero]; simp
    rw [hsum]
    exact ((hasDerivAt_const (0 : ℝ) (y i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (u i))).congr_deriv (by ring)

lemma add {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y + G y) (fun y k => gF y k + gG y k) where
  grad_contOn := fun i => (hF.grad_contOn i).add (hG.grad_contOn i)
  hasDerivAt_line := fun y hy u => by
    refine ((hF.hasDerivAt_line y hy u).add (hG.hasDerivAt_line y hy u)).congr_deriv ?_
    simp_rw [add_mul, Finset.sum_add_distrib]

lemma sub {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y - G y) (fun y k => gF y k - gG y k) where
  grad_contOn := fun i => (hF.grad_contOn i).sub (hG.grad_contOn i)
  hasDerivAt_line := fun y hy u => by
    refine ((hF.hasDerivAt_line y hy u).sub (hG.hasDerivAt_line y hy u)).congr_deriv ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma neg {n : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {gF : (Fin n → ℝ) → Fin n → ℝ} (hF : HasContPartialsOn U F gF) :
    HasContPartialsOn U (fun y => -F y) (fun y k => -gF y k) where
  grad_contOn := fun i => (hF.grad_contOn i).neg
  hasDerivAt_line := fun y hy u => by
    refine (hF.hasDerivAt_line y hy u).neg.congr_deriv ?_
    simp_rw [neg_mul, Finset.sum_neg_distrib]

lemma mul {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hGc : ContinuousOn G U)
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y * G y)
      (fun y k => gF y k * G y + F y * gG y k) where
  grad_contOn := fun i => ((hF.grad_contOn i).mul hGc).add (hFc.mul (hG.grad_contOn i))
  hasDerivAt_line := fun y hy u => by
    have h0F : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have h0G : G (fun k => y k + (0 : ℝ) * u k) = G y := by congr 1; funext k; simp
    refine ((hF.hasDerivAt_line y hy u).mul (hG.hasDerivAt_line y hy u)).congr_deriv ?_
    rw [h0F, h0G]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin n, gF y k * u k) * G y = ∑ k : Fin n, gF y k * G y * u k := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    have h2 : F y * (∑ k : Fin n, gG y k * u k) = ∑ k : Fin n, F y * gG y k * u k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2]

lemma finsetSum {n : ℕ} {ι : Type*} {U : Set (Fin n → ℝ)} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → ℝ} {gF : ι → (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ a ∈ s, HasContPartialsOn U (F a) (gF a)) :
    HasContPartialsOn U (fun y => ∑ a ∈ s, F a y) (fun y k => ∑ a ∈ s, gF a y k) where
  grad_contOn := fun k => continuousOn_finsetSum s (fun a ha => (hF a ha).grad_contOn k)
  hasDerivAt_line := fun y hy u => by
    have hd := HasDerivAt.sum (u := s) (fun a ha => (hF a ha).hasDerivAt_line y hy u)
    have hfn : (∑ a ∈ s, fun t : ℝ => F a (fun k => y k + t * u k)) =
        (fun t : ℝ => ∑ a ∈ s, F a (fun k => y k + t * u k)) := by
      funext t; simp
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm

lemma sqrt {n : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hpos : ∀ y ∈ U, 0 < F y)
    (hF : HasContPartialsOn U F gF) :
    HasContPartialsOn U (fun y => Real.sqrt (F y))
      (fun y k => gF y k / (2 * Real.sqrt (F y))) where
  grad_contOn := fun i =>
    (hF.grad_contOn i).div (continuousOn_const.mul hFc.sqrt)
      (fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (hpos y hy))))
  hasDerivAt_line := fun y hy u => by
    have h0F : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have hne : F (fun k => y k + (0 : ℝ) * u k) ≠ 0 := by
      rw [h0F]; exact ne_of_gt (hpos y hy)
    refine ((hF.hasDerivAt_line y hy u).sqrt hne).congr_deriv ?_
    rw [h0F]
    simp_rw [div_eq_mul_inv]
    have hpt : ∀ k : Fin n, gF y k * (2 * Real.sqrt (F y))⁻¹ * u k =
        (gF y k * u k) * (2 * Real.sqrt (F y))⁻¹ := fun _ => by ring
    simp_rw [hpt, ← Finset.sum_mul]

lemma div {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hGc : ContinuousOn G U) (hne : ∀ y ∈ U, G y ≠ 0)
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y / G y)
      (fun y k => (gF y k * G y - F y * gG y k) / (G y) ^ 2) where
  grad_contOn := fun i =>
    (((hF.grad_contOn i).mul hGc).sub (hFc.mul (hG.grad_contOn i))).div
      (hGc.pow 2) (fun y hy => pow_ne_zero 2 (hne y hy))
  hasDerivAt_line := fun y hy u => by
    have h0F : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have h0G : G (fun k => y k + (0 : ℝ) * u k) = G y := by congr 1; funext k; simp
    have hne0 : G (fun k => y k + (0 : ℝ) * u k) ≠ 0 := by rw [h0G]; exact hne y hy
    refine ((hF.hasDerivAt_line y hy u).div (hG.hasDerivAt_line y hy u) hne0).congr_deriv ?_
    rw [h0F, h0G]
    simp_rw [div_eq_mul_inv, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin n, gF y k * u k) * G y * ((G y) ^ 2)⁻¹ =
        ∑ k : Fin n, gF y k * G y * ((G y) ^ 2)⁻¹ * u k := by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    have h2 : F y * (∑ k : Fin n, gG y k * u k) * ((G y) ^ 2)⁻¹ =
        ∑ k : Fin n, F y * gG y k * ((G y) ^ 2)⁻¹ * u k := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2]

/-- Specializing `hasDerivAt_line` to a shifted parameter `t₀` along a single coordinate `i`. -/
lemma hasDerivAt_coord_shift {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) {y : Fin n → ℝ} (i : Fin n) (s : ℝ)
    (hy : (fun k => y k + s * stdBasisVec i k) ∈ U) :
    HasDerivAt (fun t : ℝ => F (fun k => y k + t * stdBasisVec i k))
      (gF (fun k => y k + s * stdBasisVec i k) i) s := by
  let y' : Fin n → ℝ := fun k => y k + s * stdBasisVec i k
  have h0 := hF.hasDerivAt_line y' hy (stdBasisVec i)
  rw [sum_stdBasisVec_mul] at h0
  have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s :=
    ((hasDerivAt_id' s).sub_const s).congr_deriv (by ring)
  have h0' :
      HasDerivAt (fun t : ℝ => F (fun k => y' k + t * stdBasisVec i k)) (gF y' i) (s - s) := by
    simpa [sub_self] using h0
  have hcomp :=
    (HasDerivAt.comp (h := fun t : ℝ => t - s) s h0' hshift).congr_deriv (mul_one (gF y' i))
  have hfn :
      ((fun t : ℝ => F (fun k => y' k + t * stdBasisVec i k)) ∘ fun t : ℝ => t - s) =
        (fun t : ℝ => F (fun k => y k + t * stdBasisVec i k)) := by
    funext t
    dsimp [y']
    congr 1
    funext k
    ring
  rwa [hfn] at hcomp

end HasContPartialsOn

lemma twiceDiff_val_hasContPartialsOn {n : ℕ} (Phi : TwiceDiffAmbientFunction n)
    (U : Set (Fin n → ℝ)) :
    HasContPartialsOn U Phi.val Phi.grad where
  grad_contOn := fun i => ((continuous_apply i).comp Phi.grad_continuous).continuousOn
  hasDerivAt_line := fun y _ u => Phi.hasDerivAt_val y u

lemma twiceDiff_grad_hasContPartialsOn {n : ℕ} (Phi : TwiceDiffAmbientFunction n)
    (U : Set (Fin n → ℝ)) (a : Fin n) :
    HasContPartialsOn U (fun y => Phi.grad y a) (fun y b => Phi.hess y a b) where
  grad_contOn := fun b =>
    ((continuous_apply b).comp ((continuous_apply a).comp Phi.hess_continuous)).continuousOn
  hasDerivAt_line := fun y _ u => Phi.hasDerivAt_grad y u a


/-- **Coordinate-Step Multivariate Mean Value Theorem on an `ℓ^∞`-Box**:
If `HasContPartialsOn U F gF` and the closed `ℓ^∞`-box `{z | ∀ k, |z k - x k| ≤ r}` (`r ≥ 0`)
lies in `U`, then for any `y` in that box there exist intermediate points `ξ : Fin n → Fin n → ℝ`
in the smaller box `{z | ∀ j, |z j - x j| ≤ |y j - x j|}` (hence in `U`) such that
`F y - F x = ∑ k : Fin n, gF (ξ k) k * (y k - x k)`. -/
theorem exists_coord_mvt_box {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF)
    {x y : Fin n → ℝ} {r : ℝ}
    (hball : ∀ z : Fin n → ℝ, (∀ k : Fin n, |z k - x k| ≤ r) → z ∈ U)
    (hy : ∀ k : Fin n, |y k - x k| ≤ r) :
    ∃ ξ : Fin n → Fin n → ℝ,
      (∀ k j : Fin n, |ξ k j - x j| ≤ |y j - x j|) ∧
      (∀ k : Fin n, ξ k ∈ U) ∧
      F y - F x = ∑ k : Fin n, gF (ξ k) k * (y k - x k) := by
  let z : ℕ → Fin n → ℝ := fun m j => if j.1 < m then y j else x j
  have hz0 : z 0 = x := by funext j; simp [z]
  have hzn : z n = y := by funext j; simp [z, j.2]
  have hz_step :
      ∀ k : Fin n,
        z (k.1 + 1) = fun j => z k.1 j + (y k - x k) * stdBasisVec k j := by
    intro k
    funext j
    dsimp [z]
    unfold stdBasisVec
    by_cases hjk : j = k
    · subst hjk
      have h1 : j.1 < j.1 + 1 := Nat.lt_succ_self j.1
      simp [h1]
    · have hval_ne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      by_cases hlt : j.1 < k.1
      · have hlt2 : j.1 < k.1 + 1 := by omega
        simp [hlt, hlt2, hjk]
      · have hnot2 : ¬ j.1 < k.1 + 1 := by omega
        simp [hlt, hnot2, hjk]
  -- 1D MVT along each coordinate k:
  have hcoord :
      ∀ k : Fin n,
        ∃ ξk : Fin n → ℝ,
          (∀ j : Fin n, |ξk j - x j| ≤ |y j - x j|) ∧
          ξk ∈ U ∧
          F (z (k.1 + 1)) - F (z k.1) = gF ξk k * (y k - x k) := by
    intro k
    set d := y k - x k
    have hseg_box :
        ∀ s : ℝ, |s| ≤ |d| →
          ∀ j : Fin n, |(z k.1 j + s * stdBasisVec k j) - x j| ≤ |y j - x j| := by
      intro s hs j
      dsimp [z]
      unfold stdBasisVec
      by_cases hjk : j = k
      · subst hjk
        simp; simpa [d] using hs
      · by_cases hlt : j.1 < k.1
        · simp [hlt, hjk]
        · simp [hlt, hjk]
    rcases lt_trichotomy d 0 with hd_neg | hd0 | hd_pos
    · -- Case d < 0: MVT on [d, 0]
      let φ : ℝ → ℝ := fun s => F (fun j => z k.1 j + s * stdBasisVec k j)
      let φ' : ℝ → ℝ := fun s => gF (fun j => z k.1 j + s * stdBasisVec k j) k
      have hφ_d : ∀ s ∈ Set.Icc d 0, HasDerivAt φ (φ' s) s := by
        intro s hs
        have hs_abs : |s| ≤ |d| := by
          rw [abs_of_nonpos hs.2, abs_of_neg hd_neg]; linarith [hs.1]
        have hmU : (fun j => z k.1 j + s * stdBasisVec k j) ∈ U :=
          hball _ (fun j => le_trans (hseg_box s hs_abs j) (hy j))
        exact hF.hasDerivAt_coord_shift k s hmU
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hd_neg
        (fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => hφ_d s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      let ξk : Fin n → ℝ := fun j => z k.1 j + c * stdBasisVec k j
      have hc_abs : |c| ≤ |d| := by
        rw [abs_of_neg hc.2, abs_of_neg hd_neg]; linarith [hc.1]
      refine ⟨ξk, hseg_box c hc_abs,
        hball _ (fun j => le_trans (hseg_box c hc_abs j) (hy j)), ?_⟩
      have h0eq : φ 0 = F (z k.1) := by dsimp [φ]; congr 1; funext j; simp
      have hdeq : φ d = F (z (k.1 + 1)) := by rw [hz_step k]
      have hmul := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hd_neg))).mp hslope.symm
      rw [h0eq, hdeq] at hmul
      dsimp [φ', ξk] at hmul ⊢
      linarith
    · -- Case d = 0: take ξk = z k.1
      let ξk : Fin n → ℝ := fun j => z k.1 j + 0 * stdBasisVec k j
      refine ⟨ξk, hseg_box 0 (by simp),
        hball _ (fun j => le_trans (hseg_box 0 (by simp) j) (hy j)), ?_⟩
      rw [hz_step k]
      have heq : (fun j => z k.1 j + (y k - x k) * stdBasisVec k j) = z k.1 := by
        funext j; change z k.1 j + d * stdBasisVec k j = z k.1 j; rw [hd0]; simp
      rw [heq]
      change F (z k.1) - F (z k.1) = gF ξk k * d
      rw [hd0]; ring
    · -- Case d > 0: MVT on [0, d]
      let φ : ℝ → ℝ := fun s => F (fun j => z k.1 j + s * stdBasisVec k j)
      let φ' : ℝ → ℝ := fun s => gF (fun j => z k.1 j + s * stdBasisVec k j) k
      have hφ_d : ∀ s ∈ Set.Icc 0 d, HasDerivAt φ (φ' s) s := by
        intro s hs
        have hs_abs : |s| ≤ |d| := by
          rw [abs_of_nonneg hs.1, abs_of_pos hd_pos]; exact hs.2
        have hmU : (fun j => z k.1 j + s * stdBasisVec k j) ∈ U :=
          hball _ (fun j => le_trans (hseg_box s hs_abs j) (hy j))
        exact hF.hasDerivAt_coord_shift k s hmU
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hd_pos
        (fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => hφ_d s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      let ξk : Fin n → ℝ := fun j => z k.1 j + c * stdBasisVec k j
      have hc_abs : |c| ≤ |d| := by
        rw [abs_of_pos hc.1, abs_of_pos hd_pos]; exact le_of_lt hc.2
      refine ⟨ξk, hseg_box c hc_abs,
        hball _ (fun j => le_trans (hseg_box c hc_abs j) (hy j)), ?_⟩
      have h0eq : φ 0 = F (z k.1) := by dsimp [φ]; congr 1; funext j; simp
      have hdeq : φ d = F (z (k.1 + 1)) := by rw [hz_step k]
      have hmul := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hd_pos))).mp hslope.symm
      rw [h0eq, hdeq] at hmul
      dsimp [φ', ξk] at hmul ⊢
      linarith
  choose ξ hξ_box hξ_U hξ_eq using hcoord
  refine ⟨ξ, hξ_box, hξ_U, ?_⟩
  have htel :
      ∀ m : ℕ, (hmn : m ≤ n) →
        (∑ k : Fin m, (F (z (k.1 + 1)) - F (z k.1))) = F (z m) - F (z 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ p ih =>
        intro hp
        rw [Fin.sum_univ_castSucc]
        have hp' := ih (by omega)
        have hcongr :
            (∑ i : Fin p, (F (z ((Fin.castSucc i).1 + 1)) - F (z (Fin.castSucc i).1))) =
              ∑ i : Fin p, (F (z (i.1 + 1)) - F (z i.1)) := rfl
        rw [hcongr, hp']
        dsimp
        ring
  have htotal := htel n le_rfl
  rw [hz0, hzn] at htotal
  rw [← htotal]
  exact Finset.sum_congr rfl (fun k _ => hξ_eq k)

/-! ### Explicit Ambient Differential Operators and Smoothness Certificates on `regularOpenSet` -/

/-- Open set `{y | 0 < ‖∇^S Φ(y)‖²}` on which the unit spherical normal `ν(y)` and tangential
projector `P_y` of `Φ` are smooth. -/
def regularOpenSet {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2)) :
    Set (Fin (m + 2) → ℝ) :=
  {y | 0 < vecNormSq (sphereGradientVec Phi y)}

lemma isOpen_regularOpenSet {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2)) :
    IsOpen (regularOpenSet Phi) := by
  have hsG_cont : Continuous (fun y => sphereGradientVec Phi y) := by
    refine continuous_pi (fun a => ?_)
    unfold sphereGradientVec
    exact ((continuous_apply a).comp Phi.grad_continuous).sub
      ((continuous_finsetSum Finset.univ (fun k _ =>
        ((continuous_apply k).comp Phi.grad_continuous).mul (continuous_apply k))).mul
        (continuous_apply a))
  have hnorm_cont : Continuous (fun y => vecNormSq (sphereGradientVec Phi y)) := by
    unfold vecNormSq
    exact continuous_finsetSum Finset.univ (fun a _ => ((continuous_apply a).comp hsG_cont).pow 2)
  exact isOpen_lt continuous_const hnorm_cont

/-- Exists a positive `ℓ^∞`-radius around every `x ∈ regularOpenSet Phi` contained in
`regularOpenSet Phi`. -/
lemma exists_box_in_regularOpenSet {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx : x ∈ regularOpenSet Phi) :
    ∃ r > (0 : ℝ), ∀ y : Fin (m + 2) → ℝ,
      (∀ k : Fin (m + 2), |y k - x k| ≤ r) → y ∈ regularOpenSet Phi := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_regularOpenSet Phi) x hx
  refine ⟨ε / 2, by positivity, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro k
  rw [Real.dist_eq]
  linarith [hy k]

/-- Ambient tangential gradient `g(x) = P_x ∇f(x)` in `ℝ^{m+2}`. -/
noncomputable def tangentialGradVec {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (x : Fin (m + 2) → ℝ) (a : Fin (m + 2)) : ℝ :=
  ∑ b : Fin (m + 2), tangentialProjectorEntry Phi x a b * f.grad x b

/-- Ambient matrix representation of the covariant Riemannian Hessian `Hess_Σ(f)(x)` on
`Σ^m ⊂ S^{m+1}`:
`H_Σ(f) = P_x (D²f(x)) P_x + ⟨ν(x), ∇f(x)⟩ A_x - ⟨x, ∇f(x)⟩ P_x`. -/
noncomputable def minimalSurfaceHessianEntry {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (x : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  (∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
    tangentialProjectorEntry Phi x a r * f.hess x r l * tangentialProjectorEntry Phi x l b) +
  (∑ r : Fin (m + 2), sphereUnitNormalVec Phi x r * f.grad x r) * shapeOperatorEntry Phi x a b -
  (∑ r : Fin (m + 2), x r * f.grad x r) * tangentialProjectorEntry Phi x a b

/-- Ambient tangential Jacobian `(D^Σ V(x))_{a b} = ∑ c, (∂_c V_a(x)) * (P_x)_{c b}`. -/
noncomputable def tangentialJacobianEntry {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (x : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  ∑ c : Fin (m + 2), DV x a c * tangentialProjectorEntry Phi x c b

/-- Ambient tangential divergence `div_Σ V(x) = ∑ a, ∑ b, (P_x)_{a b} * ∂_b V_a(x)`. -/
noncomputable def tangentialDivExpr {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), tangentialProjectorEntry Phi x a b * DV x a b

/-- Closed-form ambient partial derivative `∂_b (sphereGradientVec Phi y a)`. -/
def ambientSphereGradDeriv {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  Phi.hess y a b -
    ((∑ r : Fin (m + 2), (Phi.hess y r b * y r + Phi.grad y r * (if b = r then 1 else 0))) * y a +
      (∑ r : Fin (m + 2), Phi.grad y r * y r) * (if b = a then 1 else 0))

/-- Closed-form ambient partial derivative `∂_b (sphereUnitNormalVec Phi y a)` on
`regularOpenSet Phi`. -/
noncomputable def ambientUnitNormalDeriv {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  let wn := Real.sqrt (vecNormSq (sphereGradientVec Phi y))
  let dwn := (∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) /
    (2 * wn)
  (ambientSphereGradDeriv Phi y a b * wn - sphereGradientVec Phi y a * dwn) / wn ^ 2

/-- Closed-form ambient partial derivative `∂_b (tangentialProjectorEntry Phi y a c)`. -/
noncomputable def ambientProjectorDeriv {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a c b : Fin (m + 2)) : ℝ :=
  0 - ((if b = a then 1 else 0) * y c + y a * (if b = c then 1 else 0)) -
    (ambientUnitNormalDeriv Phi y a b * sphereUnitNormalVec Phi y c +
      sphereUnitNormalVec Phi y a * ambientUnitNormalDeriv Phi y c b)

/-- Closed-form ambient partial derivative `J_{a b}(y) = ∂_b (tangentialGradVec Phi f y a)`. -/
noncomputable def ambientGradJacobian {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  ∑ c : Fin (m + 2),
    (ambientProjectorDeriv Phi y a c b * f.grad y c +
      tangentialProjectorEntry Phi y a c * f.hess y c b)

lemma ambient_basic_hasContPartialsOn {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2)) :
    (∀ a : Fin (m + 2),
      ContinuousOn (fun y => sphereGradientVec Phi y a) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => sphereGradientVec Phi y a) (fun y b => ambientSphereGradDeriv Phi y a b)) ∧
    (ContinuousOn (fun y => Real.sqrt (vecNormSq (sphereGradientVec Phi y))) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => Real.sqrt (vecNormSq (sphereGradientVec Phi y)))
        (fun y b =>
          (∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) /
            (2 * Real.sqrt (vecNormSq (sphereGradientVec Phi y))))) ∧
    (∀ a : Fin (m + 2),
      ContinuousOn (fun y => sphereUnitNormalVec Phi y a) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => sphereUnitNormalVec Phi y a) (fun y b => ambientUnitNormalDeriv Phi y a b)) ∧
    (∀ a c : Fin (m + 2),
      ContinuousOn (fun y => tangentialProjectorEntry Phi y a c) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => tangentialProjectorEntry Phi y a c)
        (fun y b => ambientProjectorDeriv Phi y a c b)) := by
  let U := regularOpenSet Phi
  have hgrad_c : ∀ r : Fin (m + 2), ContinuousOn (fun y => Phi.grad y r) U :=
    fun r => ((continuous_apply r).comp Phi.grad_continuous).continuousOn
  have hcoord_c : ∀ r : Fin (m + 2), ContinuousOn (fun y => y r) U :=
    fun r => (continuous_apply r).continuousOn
  have hdot_c : ContinuousOn (fun y => ∑ r : Fin (m + 2), Phi.grad y r * y r) U :=
    continuousOn_finsetSum Finset.univ (fun r _ => (hgrad_c r).mul (hcoord_c r))
  have hdot_p :
      HasContPartialsOn U (fun y => ∑ r : Fin (m + 2), Phi.grad y r * y r)
        (fun y b => ∑ r : Fin (m + 2),
          (Phi.hess y r b * y r + Phi.grad y r * (if b = r then 1 else 0))) :=
    HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
      (twiceDiff_grad_hasContPartialsOn Phi U r).mul (hgrad_c r) (hcoord_c r)
        (HasContPartialsOn.coord U r))
  have hsG :
      ∀ a : Fin (m + 2),
        ContinuousOn (fun y => sphereGradientVec Phi y a) U ∧
        HasContPartialsOn U (fun y => sphereGradientVec Phi y a)
          (fun y b => ambientSphereGradDeriv Phi y a b) := by
    intro a
    refine ⟨?_, ?_⟩
    · unfold sphereGradientVec
      exact (hgrad_c a).sub (hdot_c.mul (hcoord_c a))
    · unfold sphereGradientVec ambientSphereGradDeriv
      exact (twiceDiff_grad_hasContPartialsOn Phi U a).sub
        (hdot_p.mul hdot_c (hcoord_c a) (HasContPartialsOn.coord U a))
  have hnorm_c : ContinuousOn (fun y => vecNormSq (sphereGradientVec Phi y)) U := by
    unfold vecNormSq
    exact continuousOn_finsetSum Finset.univ (fun r _ => (hsG r).1.pow 2)
  have hnorm_p :
      HasContPartialsOn U (fun y => vecNormSq (sphereGradientVec Phi y))
        (fun y b => ∑ r : Fin (m + 2),
          2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) := by
    have h1 :
        HasContPartialsOn U (fun y => ∑ r : Fin (m + 2),
            sphereGradientVec Phi y r * sphereGradientVec Phi y r)
          (fun y b => ∑ r : Fin (m + 2),
            (ambientSphereGradDeriv Phi y r b * sphereGradientVec Phi y r +
              sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b)) :=
      HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
        ((hsG r).2).mul (hsG r).1 (hsG r).1 (hsG r).2)
    have hfn :
        (fun y => ∑ r : Fin (m + 2), sphereGradientVec Phi y r * sphereGradientVec Phi y r) =
          (fun y => vecNormSq (sphereGradientVec Phi y)) := by
      funext y; unfold vecNormSq; refine Finset.sum_congr rfl (fun r _ => (sq _).symm)
    have hgf :
        (fun y b => ∑ r : Fin (m + 2),
          (ambientSphereGradDeriv Phi y r b * sphereGradientVec Phi y r +
            sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b)) =
        (fun y b => ∑ r : Fin (m + 2),
          2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) := by
      funext y b; refine Finset.sum_congr rfl (fun r _ => by ring)
    rwa [hfn, hgf] at h1
  have hwn_c : ContinuousOn (fun y => Real.sqrt (vecNormSq (sphereGradientVec Phi y))) U :=
    hnorm_c.sqrt
  have hwn_p := HasContPartialsOn.sqrt hnorm_c (fun y hy => hy) hnorm_p
  have hwn_ne : ∀ y ∈ U, Real.sqrt (vecNormSq (sphereGradientVec Phi y)) ≠ 0 :=
    fun y hy => ne_of_gt (Real.sqrt_pos.mpr hy)
  have hnu :
      ∀ a : Fin (m + 2),
        ContinuousOn (fun y => sphereUnitNormalVec Phi y a) U ∧
        HasContPartialsOn U (fun y => sphereUnitNormalVec Phi y a)
          (fun y b => ambientUnitNormalDeriv Phi y a b) := by
    intro a
    refine ⟨?_, ?_⟩
    · unfold sphereUnitNormalVec
      exact (hsG a).1.div hwn_c hwn_ne
    · unfold sphereUnitNormalVec ambientUnitNormalDeriv
      exact ((hsG a).2).div (hsG a).1 hwn_c hwn_ne hwn_p
  have hP :
      ∀ a c : Fin (m + 2),
        ContinuousOn (fun y => tangentialProjectorEntry Phi y a c) U ∧
        HasContPartialsOn U (fun y => tangentialProjectorEntry Phi y a c)
          (fun y b => ambientProjectorDeriv Phi y a c b) := by
    intro a c
    refine ⟨?_, ?_⟩
    · unfold tangentialProjectorEntry
      exact (continuousOn_const.sub ((hcoord_c a).mul (hcoord_c c))).sub
        ((hnu a).1.mul (hnu c).1)
    · unfold tangentialProjectorEntry ambientProjectorDeriv
      exact ((HasContPartialsOn.const U (if a = c then 1 else 0)).sub
        ((HasContPartialsOn.coord U a).mul (hcoord_c a) (hcoord_c c)
          (HasContPartialsOn.coord U c))).sub
        (((hnu a).2).mul (hnu a).1 (hnu c).1 (hnu c).2)
  exact ⟨hsG, ⟨hwn_c, hwn_p⟩, hnu, hP⟩

lemma tangentialGradVec_hasContPartialsOn {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (a : Fin (m + 2)) :
    ContinuousOn (fun y => tangentialGradVec Phi f y a) (regularOpenSet Phi) ∧
    HasContPartialsOn (regularOpenSet Phi)
      (fun y => tangentialGradVec Phi f y a)
      (fun y b => ambientGradJacobian Phi f y a b) := by
  let U := regularOpenSet Phi
  have hB := ambient_basic_hasContPartialsOn Phi
  have hfg : ∀ c : Fin (m + 2), ContinuousOn (fun y => f.grad y c) U :=
    fun c => ((continuous_apply c).comp f.grad_continuous).continuousOn
  refine ⟨?_, ?_⟩
  · unfold tangentialGradVec
    exact continuousOn_finsetSum Finset.univ (fun c _ => ((hB.2.2.2 a c).1).mul (hfg c))
  · unfold tangentialGradVec ambientGradJacobian
    exact HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
      ((hB.2.2.2 a c).2).mul (hB.2.2.2 a c).1 (hfg c)
        (twiceDiff_grad_hasContPartialsOn f U c))


/-- Restriction of `HasContPartialsOn` to a subset `V ⊆ U`. -/
lemma HasContPartialsOn.mono {n : ℕ} {U V : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (hsub : V ⊆ U) :
    HasContPartialsOn V F gF where
  grad_contOn := fun i => (hF.grad_contOn i).mono hsub
  hasDerivAt_line := fun y hy u => hF.hasDerivAt_line y (hsub hy) u

/-- Local congruence of `HasContPartialsOn` on an open set `U`. -/
lemma HasContPartialsOn.congr_open {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F F' : (Fin n → ℝ) → ℝ} {gF gF' : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF)
    (heqF : ∀ y ∈ U, F' y = F y)
    (heqG : ∀ y ∈ U, ∀ k : Fin n, gF' y k = gF y k) :
    HasContPartialsOn U F' gF' where
  grad_contOn := fun k => (hF.grad_contOn k).congr (fun y hy => heqG y hy k)
  hasDerivAt_line := fun y hy u => by
    have hline_cont : Continuous (fun t : ℝ => fun k : Fin n => y k + t * u k) :=
      continuous_pi (fun k => continuous_const.add (continuous_id.mul continuous_const))
    have hmem : ∀ᶠ t : ℝ in nhds (0 : ℝ), (fun k : Fin n => y k + t * u k) ∈ U := by
      have h0 : (fun k : Fin n => y k + (0 : ℝ) * u k) ∈ U := by
        convert hy using 1; funext k; simp
      exact hline_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
    have hev : (fun t : ℝ => F' (fun k => y k + t * u k)) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => F (fun k => y k + t * u k)) :=
      hmem.mono (fun t ht => heqF _ ht)
    refine ((hF.hasDerivAt_line y hy u).congr_of_eventuallyEq hev).congr_deriv ?_
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [heqG y hy k]

/-- Open-cover gluing of `HasContPartialsOn`: if `U ⊆ U₁ ∪ U₂` with `U₁, U₂` open and `F` has
continuous partial derivatives `gF` on both `U₁` and `U₂`, then `HasContPartialsOn U F gF`. -/
lemma HasContPartialsOn.of_open_cover {n : ℕ} {U U₁ U₂ : Set (Fin n → ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U ⊆ U₁ ∪ U₂)
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF₁ : HasContPartialsOn U₁ F gF) (hF₂ : HasContPartialsOn U₂ F gF) :
    HasContPartialsOn U F gF where
  grad_contOn := fun k y hy => by
    rcases hcov hy with hy₁ | hy₂
    · exact ((hF₁.grad_contOn k).continuousAt (hU₁.mem_nhds hy₁)).continuousWithinAt
    · exact ((hF₂.grad_contOn k).continuousAt (hU₂.mem_nhds hy₂)).continuousWithinAt
  hasDerivAt_line := fun y hy u => by
    rcases hcov hy with hy₁ | hy₂
    · exact hF₁.hasDerivAt_line y hy₁ u
    · exact hF₂.hasDerivAt_line y hy₂ u

/-- Chain rule for composing a globally `C¹` function `h : ℝ → ℝ` with `HasContPartialsOn U F gF`. -/
lemma HasContPartialsOn.comp_real {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hF : HasContPartialsOn U F gF)
    {h h' : ℝ → ℝ} (hh' : Continuous h') (hh : ∀ s : ℝ, HasDerivAt h (h' s) s) :
    HasContPartialsOn U (fun y => h (F y)) (fun y k => h' (F y) * gF y k) where
  grad_contOn := fun k => (hh'.comp_continuousOn hFc).mul (hF.grad_contOn k)
  hasDerivAt_line := fun y hy u => by
    have h0 : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have hd := HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hh (F y)) (hF.hasDerivAt_line y hy u)
    refine hd.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => by ring)


/-- Universal trace-Jacobian identity `div_Σ V(x) = ∑ a, (D^Σ V(x))_{a a}` whenever `P_x` is
symmetric (`P_x a b = P_x b a`). -/
lemma tangentialDivExpr_eq_trace_jacobian {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    tangentialDivExpr Phi DV x = ∑ a : Fin (m + 2), tangentialJacobianEntry Phi DV x a a := by
  have hPsym := (tangentialProjector_basic_props Phi hx1 hreg).1
  unfold tangentialDivExpr tangentialJacobianEntry
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [hPsym a b]; ring

/-- **Pointwise Weingarten Normal-Jacobian Identity `(D^Σ ν)_{a b} = -A_{a b}`**:
At every point `x` of `S : EmbeddedMinimalSphereHypersurface m` (`vecNormSq x = 1`,
`S.Phi.val x = 0`), the tangential Jacobian of `sphereUnitNormalVec S.Phi` equals minus the shape
operator `-shapeOperatorEntry S.Phi x`. -/
theorem weingarten_normal_jacobian_of_unit {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (a b : Fin (m + 2)) :
    tangentialJacobianEntry Phi (ambientUnitNormalDeriv Phi) x a b =
      -shapeOperatorEntry Phi x a b := by
  let P := tangentialProjectorEntry Phi x
  let nu := sphereUnitNormalVec Phi x
  let wn := Real.sqrt (vecNormSq (sphereGradientVec Phi x))
  have hwn_pos : 0 < wn := Real.sqrt_pos.mpr hreg
  have hwn_ne : wn ≠ 0 := ne_of_gt hwn_pos
  obtain ⟨hPsym, hPx, hPnu, _, _⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props Phi hx1 hreg
  have hw_eq : ∀ r : Fin (m + 2), sphereGradientVec Phi x r = wn * nu r := by
    intro r; dsimp [nu, wn]; unfold sphereUnitNormalVec
    rw [mul_div_cancel₀ _ hwn_ne]
  have hPx_col : (∑ c : Fin (m + 2), x c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2), x c * P c b = P b c * x c := fun c => by rw [hPsym b c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), hPx b]
  have hPnu_col : (∑ c : Fin (m + 2), nu c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2), nu c * P c b = P b c * nu c := fun c => by rw [hPsym b c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), hPnu b]
  have hgrad_P : (∑ c : Fin (m + 2), Phi.grad x c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2),
        Phi.grad x c * P c b =
          wn * (nu c * P c b) + (∑ r : Fin (m + 2), Phi.grad x r * x r) * (x c * P c b) := by
      intro c
      have hsG : Phi.grad x c =
          sphereGradientVec Phi x c + (∑ r : Fin (m + 2), Phi.grad x r * x r) * x c := by
        unfold sphereGradientVec; ring
      rw [hsG, hw_eq c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hPnu_col, hPx_col]; ring
  have hdw_P :
      ∀ r : Fin (m + 2),
        (∑ c : Fin (m + 2), ambientSphereGradDeriv Phi x r c * P c b) =
          (∑ c : Fin (m + 2), Phi.hess x r c * P c b) -
            x r * (∑ k : Fin (m + 2), ∑ c : Fin (m + 2), x k * Phi.hess x k c * P c b) -
            (∑ k : Fin (m + 2), Phi.grad x k * x k) * P r b := by
    intro r
    unfold ambientSphereGradDeriv
    have hddot :
        ∀ c : Fin (m + 2),
          (∑ k : Fin (m + 2), (Phi.hess x k c * x k + Phi.grad x k * (if c = k then 1 else 0))) =
            (∑ k : Fin (m + 2), x k * Phi.hess x k c) + Phi.grad x c := by
      intro c
      rw [Finset.sum_add_distrib]
      have h1 : (∑ k : Fin (m + 2), Phi.hess x k c * x k) =
          ∑ k : Fin (m + 2), x k * Phi.hess x k c :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h2 : (∑ k : Fin (m + 2), Phi.grad x k * (if c = k then (1 : ℝ) else 0)) =
          Phi.grad x c := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
        have hoff : ∑ k ∈ Finset.univ.erase c,
            Phi.grad x k * (if c = k then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)])
        rw [hoff, add_zero]; simp
      rw [h1, h2]
    have hpt :
        ∀ c : Fin (m + 2),
          (Phi.hess x r c -
            (((∑ k : Fin (m + 2), (Phi.hess x k c * x k + Phi.grad x k * (if c = k then 1 else 0))) * x r) +
              (∑ k : Fin (m + 2), Phi.grad x k * x k) * (if c = r then 1 else 0))) * P c b =
          Phi.hess x r c * P c b -
            x r * ((∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b) + Phi.grad x c * P c b) -
            (∑ k : Fin (m + 2), Phi.grad x k * x k) * (if c = r then P r b else 0) := by
      intro c
      rw [hddot c]
      by_cases hcr : c = r
      · subst hcr; simp
        have hs1 : (∑ k : Fin (m + 2), x k * Phi.hess x k c) * x c * P c b =
            x c * ∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        linarith
      · simp [hcr]
        have hs1 : (∑ k : Fin (m + 2), x k * Phi.hess x k c) * x r * P c b =
            x r * ∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        linarith
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib, hgrad_P, add_zero, Finset.sum_comm]
    have hdelta : (∑ c : Fin (m + 2), if c = r then P r b else 0) = P r b := by simp
    rw [← Finset.mul_sum, hdelta]
  have hx_nu : (∑ r : Fin (m + 2), nu r * x r) = 0 := by
    dsimp [nu]; unfold sphereUnitNormalVec sphereGradientVec
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hnum :
        (∑ r : Fin (m + 2),
          (Phi.grad x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * x r) * x r) = 0 := by
      have hp : ∀ r : Fin (m + 2),
          (Phi.grad x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * x r) * x r =
            Phi.grad x r * x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * (x r) ^ 2 :=
        fun _ => by ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ r, Phi.grad x r * x r) - (∑ k, Phi.grad x k * x k) * vecNormSq x = 0
      rw [hx1]; ring
    rw [hnum, zero_div]
  have hdwn_P :
      (∑ c : Fin (m + 2),
        ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
          (2 * wn)) * P c b) =
      ∑ r : Fin (m + 2), ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b := by
    have h1 :
        ∀ c : Fin (m + 2),
          ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
            (2 * wn)) * P c b =
          ∑ r : Fin (m + 2), nu r * (ambientSphereGradDeriv Phi x r c * P c b) := by
      intro c
      simp_rw [hw_eq]
      have hnum :
          (∑ r : Fin (m + 2), 2 * (wn * nu r) * ambientSphereGradDeriv Phi x r c) =
            (2 * wn) * ∑ r : Fin (m + 2), nu r * ambientSphereGradDeriv Phi x r c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hwn_ne), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
    have h2 :
        ∀ r : Fin (m + 2),
          (∑ c : Fin (m + 2), nu r * (ambientSphereGradDeriv Phi x r c * P c b)) =
            (∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) -
              (nu r * x r) * (∑ k : Fin (m + 2), ∑ c : Fin (m + 2), x k * Phi.hess x k c * P c b) -
              (∑ k : Fin (m + 2), Phi.grad x k * x k) * (nu r * P r b) := by
      intro r
      rw [← Finset.mul_sum, hdw_P r]
      have hm : nu r * (∑ c : Fin (m + 2), Phi.hess x r c * P c b) =
          ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    rw [Finset.sum_congr rfl (fun r _ => h2 r), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hx_nu, zero_mul, sub_zero, ← Finset.mul_sum, hPnu_col, mul_zero, sub_zero]
  unfold tangentialJacobianEntry ambientUnitNormalDeriv
  change (∑ c : Fin (m + 2),
    ((ambientSphereGradDeriv Phi x a c * wn -
      sphereGradientVec Phi x a *
        ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
          (2 * wn))) / wn ^ 2) * P c b) = -shapeOperatorEntry Phi x a b
  have hpull :
      (∑ c : Fin (m + 2),
        ((ambientSphereGradDeriv Phi x a c * wn -
          sphereGradientVec Phi x a *
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn))) / wn ^ 2) * P c b) =
      (wn * (∑ c : Fin (m + 2), ambientSphereGradDeriv Phi x a c * P c b) -
        (wn * nu a) *
          (∑ c : Fin (m + 2),
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn)) * P c b)) / wn ^ 2 := by
    rw [hw_eq a]
    have hp : ∀ c : Fin (m + 2),
        ((ambientSphereGradDeriv Phi x a c * wn -
          (wn * nu a) *
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn))) / wn ^ 2) * P c b =
        (wn * (ambientSphereGradDeriv Phi x a c * P c b) -
          (wn * nu a) *
            (((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn)) * P c b)) * (wn ^ 2)⁻¹ :=
      fun _ => by rw [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hpull, hdw_P a, hdwn_P]
  unfold shapeOperatorEntry
  change (wn * ((∑ c, Phi.hess x a c * P c b) -
        x a * (∑ r, ∑ c, x r * Phi.hess x r c * P c b) -
        (∑ k, Phi.grad x k * x k) * P a b) -
      (wn * nu a) * (∑ r, ∑ c, nu r * Phi.hess x r c * P c b)) / wn ^ 2 =
    -((-(∑ r, ∑ c, P a r * Phi.hess x r c * P c b) +
      (∑ k, Phi.grad x k * x k) * P a b) / wn)
  have hP_expand :
      (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), P a r * Phi.hess x r c * P c b) =
        (∑ c : Fin (m + 2), Phi.hess x a c * P c b) -
          x a * (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), x r * Phi.hess x r c * P c b) -
          nu a * (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) := by
    have hrow :
        ∀ r : Fin (m + 2),
          (∑ c : Fin (m + 2), P a r * Phi.hess x r c * P c b) =
            (if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) -
              x a * (∑ c : Fin (m + 2), x r * Phi.hess x r c * P c b) -
              nu a * (∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) := by
      intro r
      have hPr : P a r = (if a = r then 1 else 0) - x a * x r - nu a * nu r := rfl
      rw [hPr]
      by_cases har : a = r
      · subst har; simp [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      · simp [har, Finset.mul_sum]; rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun r _ => hrow r), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hdelta :
        (∑ r : Fin (m + 2), if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) =
          ∑ c : Fin (m + 2), Phi.hess x a c * P c b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ r ∈ Finset.univ.erase a,
          (if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) = 0 :=
        Finset.sum_eq_zero (fun r hr => by simp [Ne.symm (Finset.ne_of_mem_erase hr)])
      rw [hoff, add_zero]; simp
    rw [hdelta]
  rw [hP_expand]
  field_simp [hwn_ne]; ring


theorem pointwise_weingarten_normal_jacobian {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    (a b : Fin (m + 2)) :
    tangentialJacobianEntry S.Phi (ambientUnitNormalDeriv S.Phi) x a b =
      -shapeOperatorEntry S.Phi x a b :=
  weingarten_normal_jacobian_of_unit S.Phi hx1 (S.hRegular x hx1 hx0) a b
/-- Tangential derivative of `ambientProjectorDeriv` at any unit-sphere point `x` in `regularOpenSet Phi`. -/
lemma projectorDeriv_tangential_contraction {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (a c b : Fin (m + 2)) :
    (∑ d : Fin (m + 2), ambientProjectorDeriv Phi x a c d * tangentialProjectorEntry Phi x d b) =
      -(tangentialProjectorEntry Phi x a b * x c + x a * tangentialProjectorEntry Phi x c b) +
        (shapeOperatorEntry Phi x a b * sphereUnitNormalVec Phi x c +
          sphereUnitNormalVec Phi x a * shapeOperatorEntry Phi x c b) := by
  let P := tangentialProjectorEntry Phi x
  let A := shapeOperatorEntry Phi x
  let nu := sphereUnitNormalVec Phi x
  unfold ambientProjectorDeriv
  have hp :
      ∀ d : Fin (m + 2),
        (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
          (ambientUnitNormalDeriv Phi x a d * nu c +
            nu a * ambientUnitNormalDeriv Phi x c d)) * P d b =
        -(if d = a then x c * P a b else 0) -
          (if d = c then x a * P c b else 0) -
          nu c * (ambientUnitNormalDeriv Phi x a d * P d b) -
          nu a * (ambientUnitNormalDeriv Phi x c d * P d b) := by
    intro d
    by_cases hda : d = a <;> by_cases hdc : d = c
    · subst hda; subst hdc; simp; ring
    · subst hda; simp [hdc]; ring
    · subst hdc; simp [hda]; ring
    · simp [hda, hdc]; ring
  change (∑ d, (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
      (ambientUnitNormalDeriv Phi x a d * nu c +
        nu a * ambientUnitNormalDeriv Phi x c d)) * P d b) = _
  rw [Finset.sum_congr rfl (fun d _ => hp d), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hd1 : (∑ d : Fin (m + 2), if d = a then x c * P a b else 0) = x c * P a b := by simp
  have hd2 : (∑ d : Fin (m + 2), if d = c then x a * P c b else 0) = x a * P c b := by simp
  have hw1 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv Phi x a d * P d b) = -A a b :=
    weingarten_normal_jacobian_of_unit Phi hx1 hreg a b
  have hw2 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv Phi x c d * P d b) = -A c b :=
    weingarten_normal_jacobian_of_unit Phi hx1 hreg c b
  rw [Finset.sum_neg_distrib, hd1, hd2, hw1, hw2]; ring

/-- Pointwise divergence identity `div_Σ(∇_Σ f)(x) = Δ_Σ f(x)` at every `x ∈ S.carrier`. -/
lemma tangentialDiv_ambientGradJacobian_eq_laplaceBeltrami {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) (f : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0) :
    tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x =
      minimalSurfaceLaplaceBeltrami S.Phi f x := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  let P := tangentialProjectorEntry S.Phi x
  let A := shapeOperatorEntry S.Phi x
  let nu := sphereUnitNormalVec S.Phi x
  let g := tangentialGradVec S.Phi f x
  let H := minimalSurfaceHessianEntry S.Phi f x
  let Dg := tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x
  obtain ⟨hPsym, hPx, hPnu, hPidem, hPtr⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props S.Phi hx1 hreg
  obtain ⟨hAsym, _, hAP, hAtr⟩ :
      (∀ i j : Fin (m + 2), A i j = A j i) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * A k j = A i j) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), A i k * P k j = A i j) ∧
      (∑ i : Fin (m + 2), A i i) = 0 :=
    shapeOperator_basic_props S hx1 hx0
  have hAnu : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), A a c * nu a) = 0 := by
    intro c
    have hp : ∀ a : Fin (m + 2), A a c * nu a = ∑ k : Fin (m + 2), A c k * (P k a * nu a) := by
      intro a
      rw [hAsym a c, ← hAP c a, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    simp_rw [hp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.mul_sum, hPnu k, mul_zero])
  have hgx : (∑ a : Fin (m + 2), x a * g a) = 0 := by
    dsimp [g]; unfold tangentialGradVec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp : ∀ c : Fin (m + 2),
        (∑ a : Fin (m + 2), x a * (P a c * f.grad x c)) =
          (∑ a : Fin (m + 2), P c a * x a) * f.grad x c := by
      intro c; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => by rw [hPsym c a]; ring)
    rw [Finset.sum_congr rfl (fun c _ => hp c)]
    refine Finset.sum_eq_zero (fun c _ => by rw [hPx c, zero_mul])
  have hDg :
      ∀ a b : Fin (m + 2),
        Dg a b = H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b := by
    intro a b
    have hdP_P :
        ∀ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) =
            -(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b) := fun c =>
      projectorDeriv_tangential_contraction S.Phi hx1 hreg a c b
    have hA_gf :
        (∑ c : Fin (m + 2), A c b * f.grad x c) = ∑ k : Fin (m + 2), A b k * g k := by
      dsimp [g]; unfold tangentialGradVec
      have hrhs :
          (∑ k : Fin (m + 2), A b k * ∑ c : Fin (m + 2), P k c * f.grad x c) =
            ∑ c : Fin (m + 2), (∑ k : Fin (m + 2), A b k * P k c) * f.grad x c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hrhs]
      refine Finset.sum_congr rfl (fun c _ => by rw [hAP b c, hAsym b c])
    have hP_gf : (∑ c : Fin (m + 2), P c b * f.grad x c) = g b := by
      dsimp [g]; unfold tangentialGradVec
      refine Finset.sum_congr rfl (fun c _ => by rw [hPsym c b])
    dsimp [Dg]; unfold tangentialJacobianEntry ambientGradJacobian
    change (∑ d, (∑ c, (ambientProjectorDeriv S.Phi x a c d * f.grad x c +
        P a c * f.hess x c d)) * P d b) = _
    have hswap :
        (∑ d : Fin (m + 2),
          (∑ c : Fin (m + 2), (ambientProjectorDeriv S.Phi x a c d * f.grad x c +
            P a c * f.hess x c d)) * P d b) =
        (∑ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) * f.grad x c) +
          (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P a c * f.hess x c d * P d b) := by
      simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun _ _ => by ring))
      · rw [Finset.sum_comm]
    rw [hswap]
    have hfirst :
        (∑ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) * f.grad x c) =
        -(∑ c : Fin (m + 2), x c * f.grad x c) * P a b - x a * g b +
          (∑ c : Fin (m + 2), nu c * f.grad x c) * A a b +
          nu a * (∑ k : Fin (m + 2), A b k * g k) := by
      simp_rw [hdP_P]
      have hp : ∀ c : Fin (m + 2),
          (-(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b)) * f.grad x c =
            -P a b * (x c * f.grad x c) - x a * (P c b * f.grad x c) +
              A a b * (nu c * f.grad x c) + nu a * (A c b * f.grad x c) :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hP_gf, hA_gf]
      ring
    rw [hfirst]
    dsimp [H]; unfold minimalSurfaceHessianEntry
    change (-(∑ c, x c * f.grad x c) * P a b - x a * g b +
        (∑ c, nu c * f.grad x c) * A a b + nu a * (∑ k, A b k * g k)) +
      (∑ c, ∑ d, P a c * f.hess x c d * P d b) =
      ((∑ r, ∑ l, P a r * f.hess x r l * P l b) +
        (∑ r, nu r * f.grad x r) * A a b - (∑ r, x r * f.grad x r) * P a b) +
      nu a * (∑ c, A b c * g c) - x a * g b
    ring
  have htrH : matTrace H = minimalSurfaceLaplaceBeltrami S.Phi f x := by
    unfold matTrace
    have htrP_hess :
        (∑ a : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          P a r * f.hess x r l * P l a) =
        (∑ r : Fin (m + 2), f.hess x r r) -
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), x r * f.hess x r l * x l) -
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), nu r * f.hess x r l * nu l) := by
      have h1 :
          (∑ a : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
            P a r * f.hess x r l * P l a) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P l r * f.hess x r l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hp : ∀ a : Fin (m + 2), P a r * f.hess x r l * P l a = (P l a * P a r) * f.hess x r l :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun a _ => hp a), ← Finset.sum_mul, hPidem l r]
      rw [h1]
      have h2 :
          ∀ r l : Fin (m + 2),
            P l r * f.hess x r l =
              (if l = r then f.hess x r l else 0) -
                x r * f.hess x r l * x l - nu r * f.hess x r l * nu l := by
        intro r l
        have hPlr : P l r = (if l = r then 1 else 0) - x l * x r - nu l * nu r := rfl
        rw [hPlr]
        by_cases hlr : l = r
        · subst hlr; simp; ring
        · simp [hlr]; ring
      simp_rw [h2, Finset.sum_sub_distrib]
      have hdiag :
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), if l = r then f.hess x r l else 0) =
            ∑ r : Fin (m + 2), f.hess x r r :=
        Finset.sum_congr rfl (fun r _ => by simp)
      rw [hdiag]
    dsimp [H]; unfold minimalSurfaceHessianEntry
    change (∑ a, ((∑ r, ∑ l, P a r * f.hess x r l * P l a) +
        (∑ r, nu r * f.grad x r) * A a a - (∑ r, x r * f.grad x r) * P a a)) = _
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htrP_hess, hAtr, hPtr]
    unfold minimalSurfaceLaplaceBeltrami
    dsimp [nu]
    have hgx_f : (∑ r : Fin (m + 2), x r * f.grad x r) = ∑ r : Fin (m + 2), f.grad x r * x r :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hgx_f]; ring
  rw [tangentialDivExpr_eq_trace_jacobian S.Phi _ hx1 hreg]
  change (∑ a : Fin (m + 2), Dg a a) = _
  simp_rw [hDg]
  have hAnu_g : (∑ a : Fin (m + 2), nu a * (∑ c : Fin (m + 2), A a c * g c)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), nu a * (A a c * g c)) =
        (∑ a : Fin (m + 2), A a c * nu a) * g c := by
      intro c; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun c _ => hp c)]
    refine Finset.sum_eq_zero (fun c _ => by rw [hAnu c, zero_mul])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hAnu_g, hgx]
  change matTrace H + 0 - 0 = _
  rw [htrH]; ring

/-- **Pointwise Green First-Order Tangential Divergence Identity**:
For `W_{f, h}(y) = f(y) ∇_Σ h(y)`, `W_{f, h}` is tangent to `S.carrier`, has continuous partials on
`regularOpenSet S.Phi`, and satisfies
`div_Σ(f ∇_Σ h)(x) = ⟨∇_Σ f(x), ∇_Σ h(x)⟩ + f(x) Δ_Σ h(x)` at every `x ∈ S.carrier`. -/
theorem pointwise_green_divergence_identity {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f h : TwiceDiffAmbientFunction (m + 2)) :
    ∃ DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ,
      (∀ a : Fin (m + 2),
        HasContPartialsOn (regularOpenSet S.Phi)
          (fun y => f.val y * tangentialGradVec S.Phi h y a)
          (fun y b => DW y a b)) ∧
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        (∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.val x * tangentialGradVec S.Phi h x b)) =
          f.val x * tangentialGradVec S.Phi h x a) ∧
        tangentialDivExpr S.Phi DW x =
          (∑ a : Fin (m + 2),
            tangentialGradVec S.Phi f x a * tangentialGradVec S.Phi h x a) +
          f.val x * minimalSurfaceLaplaceBeltrami S.Phi h x) := by
  let U := regularOpenSet S.Phi
  let DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y a b => f.grad y b * tangentialGradVec S.Phi h y a +
      f.val y * ambientGradJacobian S.Phi h y a b
  refine ⟨DW, ?_, ?_⟩
  · intro a
    exact (twiceDiff_val_hasContPartialsOn f U).mul
      f.continuous_val.continuousOn
      (tangentialGradVec_hasContPartialsOn S.Phi h a).1
      (tangentialGradVec_hasContPartialsOn S.Phi h a).2
  · intro x hx1 hx0
    have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
    obtain ⟨_, _, _, hPidem, _⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
    have hdiv_h := tangentialDiv_ambientGradJacobian_eq_laplaceBeltrami S h hx1 hx0
    refine ⟨?_, ?_⟩
    · intro a
      unfold tangentialGradVec
      have h1 :
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.val x * ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi x b c * h.grad x c)) =
          f.val x * ∑ c : Fin (m + 2),
            (∑ b : Fin (m + 2),
              tangentialProjectorEntry S.Phi x a b * tangentialProjectorEntry S.Phi x b c) *
              h.grad x c := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => by rw [hPidem a c])
    · unfold tangentialDivExpr
      dsimp [DW]
      have hp :
          ∀ a b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.grad x b * tangentialGradVec S.Phi h x a +
                f.val x * ambientGradJacobian S.Phi h x a b) =
            (tangentialProjectorEntry S.Phi x a b * f.grad x b) * tangentialGradVec S.Phi h x a +
              f.val x * (tangentialProjectorEntry S.Phi x a b * ambientGradJacobian S.Phi h x a b) :=
        fun _ _ => by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change (∑ a, tangentialGradVec S.Phi f x a * tangentialGradVec S.Phi h x a) +
          f.val x * tangentialDivExpr S.Phi (ambientGradJacobian S.Phi h) x = _
      rw [hdiv_h]

end TruthMines.YauMinimalHypersurfaceEigenvalue
