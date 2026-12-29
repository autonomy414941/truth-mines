module
public import TruthMines.Results.MyersPerryRigidity.ReferenceNormal
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Differentiate the duality of W and dr. At a radial tangency the
variation of the metric on the transported vector is twice the scaled Hessian. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
namespace Ref

open TruthMines.Core.Geometry.Lorentzian Filter Topology

def radialSecond (a b : ℝ) (x : E) (i j : I) : ℝ :=
  D i (D j r) x - ∑ k, Coordinate.christoffel D (reference a b) x k i j * D k r x

def LieW (a b : ℝ) (x : E) (i j : I) : ℝ :=
  ∑ k, (D k (fun y => reference a b y i j) x * W a b x k +
    reference a b x j k * D i (fun y => W a b y k) x +
    reference a b x i k * D j (fun y => W a b y k) x)

variable {x X : E} (a b : ℝ)

theorem diff {f : E → ℝ} (hx : 0 < r x) (hf : ContDiffOn ℝ ∞ f {y | 0 < r y}) :
    DifferentiableAt ℝ f x := (hf.contDiffAt (open_domain.mem_nhds hx)).differentiableAt (by simp)

private theorem differentiated_row (hx : 0 < r x) (i j : I) :
    (∑ k, (D i (fun y => reference a b y j k) x * W a b x k +
        reference a b x j k * D i (fun y => W a b y k) x)) =
      D i (scale a b) x * D j r x + scale a b x * D i (D j r) x := by
  have hr : ContDiffOn ℝ ∞ (D j r) {y | 0 < r y} :=
    (smooth_r.fderiv_of_isOpen open_domain (by simp)).clm_apply contDiffOn_const
  have he : (fun y => ∑ k, reference a b y j k * W a b y k) =ᶠ[𝓝 x]
      fun y => scale a b y * D j r y := by
    filter_upwards [open_domain.mem_nhds hx] with y hy
    exact row_W a b hy j
  have h := Coordinate.partialAlong_congr_nhds e he i
  rw [Coordinate.partialAlong_sum e Finset.univ (f := fun k y => reference a b y j k * W a b y k) (fun k _ => (diff hx (smooth a b j k)).mul (diff hx (smooth_W a b k))),
    Coordinate.partialAlong_mul e (diff hx (smooth_scale a b)) (diff hx hr)] at h
  simp only [Coordinate.partialAlong_mul e (diff hx (smooth a b j _)) (diff hx (smooth_W a b _))] at h
  exact h

private theorem contracted (hx : 0 < r x) (i j : I) :
    2 * scale a b x * (∑ k, Coordinate.christoffel D (reference a b) x k i j * D k r x) =
      ∑ k, (D i (fun y => reference a b y j k) x + D j (fun y => reference a b y i k) x -
        D k (fun y => reference a b y i j) x) * W a b x k := by
  rw [Finset.mul_sum]
  have he (k : I) :
      2 * scale a b x * (Coordinate.christoffel D (reference a b) x k i j * D k r x) =
        ∑ l, 2 * W a b x l * (reference a b x l k *
          Coordinate.christoffel D (reference a b) x k i j) := by
    rw [show 2 * scale a b x * (Coordinate.christoffel D (reference a b) x k i j * D k r x) =
      2 * (scale a b x * D k r x) * Coordinate.christoffel D (reference a b) x k i j by ring,
      ← row_W a b hx, Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show reference a b x k l = reference a b x l k from
      congrFun (congrFun (symmetric a b x) l) k]
    ring
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum,Coordinate.lower_christoffel D (det_neg a b hx).ne]
  ring

theorem lie_hess (hx : 0 < r x) (i j : I) :
    LieW a b x i j = 2*scale a b x*radialSecond a b x i j +
      D i (scale a b) x * D j r x + D j (scale a b) x * D i r x := by
  have hs : D j (D i r) x = D i (D j r) x := Coordinate.partial_comm e open_domain smooth_r hx j i
  have he := differentiated_row a b hx i j
  have hf := differentiated_row a b hx j i
  have hg := contracted a b hx i j
  rw [hs] at hf
  unfold LieW radialSecond
  simp only [add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at he hf hg ⊢
  linarith only [he,hf,hg]

theorem tangent_lie (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    (∑ i, ∑ j, X i * X j * LieW a b x i j) =
      2*scale a b x * ∑ i, ∑ j, X i * X j * radialSecond a b x i j := by
  have hzero : (∑ i, X i * D i r x) = 0 := by
    simp only [D_r hx]
    exact (dotProduct_comm X (n x)).trans ht
  have factor (A B : I → ℝ) :
      (∑ i, ∑ j, X i * X j * (A i * B j)) =
        (∑ i, X i * A i) * ∑ j, X j * B j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have factor' (A B : I → ℝ) :
      (∑ i, ∑ j, X i * X j * (B j * A i)) =
        (∑ i, X i * A i) * ∑ j, X j * B j := by
    rw [← factor A B]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [lie_hess a b hx,mul_add,Finset.sum_add_distrib]
  rw [factor' (fun i => D i r x) (fun i => D i (scale a b) x),
      factor (fun i => D i (scale a b) x) (fun i => D i r x),hzero,zero_mul,mul_zero,add_zero,add_zero]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def line (x X : E) (t : ℝ) : E := x + t • X

@[simp] theorem line_zero (y Y : E) : line y Y 0 = y := by simp [line]

def Z (x X : E) : E := fun i => fderiv ℝ (fun y => W a b y i) x X

theorem directional (x X : E) (f : E → ℝ) :
    fderiv ℝ f x X = ∑ i, X i * D i f x := by
  have he : ∑ i, X i • e i = X := by
    ext j
    simp [e,Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [← he]
  simp only [D,Coordinate.partialAlong,map_sum,map_smul,smul_eq_mul]

theorem along_line (x X : E) {f : E → ℝ} (hd : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (line x X t)) (fderiv ℝ f x X) 0 := by
  have hl : HasDerivAt (line x X) X 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const X).const_add x
    rw [one_smul] at h
    exact h
  have hd' : HasFDerivAt f (fderiv ℝ f x) (line x X 0) := by simp [hd.hasFDerivAt]
  exact hd'.comp_hasDerivAt _ hl

theorem line_component (x X : E) (i : I) :
    HasDerivAt (fun t => line x X t i) (X i) 0 := by
  simpa [line] using ((hasDerivAt_id' (0:ℝ)).mul_const (X i)).const_add (x i)

/-- Contract the coordinate Lie derivative against two copies of X. -/
theorem contract_lie (x X : E) :
    (∑ i, ∑ j, X i * X j * LieW a b x i j) =
      ∑ i, ∑ j, ((fderiv ℝ (fun y => reference a b y i j) x (W a b x) * X i +
        reference a b x i j * Z a b x X i) * X j + reference a b x i j * X i * Z a b x X j) := by
  simp only [LieW,Z,directional,mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,
    Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm,Finset.sum_comm (f := fun i j =>
      ∑ k, reference a b x i j * (X k * D k (fun y => W a b y i) x) * X j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show reference a b x j k = reference a b x k j from
      congrFun (congrFun (symmetric a b x) k) j]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem variation (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    HasDerivAt (fun t =>
      form (reference a b (line x (W a b x) t)) (line X (Z a b x X) t) (line X (Z a b x X) t))
      (2*scale a b x * ∑ i, ∑ j, X i * X j * radialSecond a b x i j) 0 := by
  rw [← tangent_lie a b hx ht,contract_lie]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hd := along_line x (W a b x) (diff hx (smooth a b i j))
  have hv := (hd.mul (line_component X (Z a b x X) i)).mul (line_component X (Z a b x X) j)
  simp only [line_zero, Pi.mul_apply] at hv
  exact hv

end Ref

end TruthMines.Results.MyersPerryRigidity
