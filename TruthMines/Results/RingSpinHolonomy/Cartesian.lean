module

public import TruthMines.Results.RingSpinHolonomy.Statement.Cartesian
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Curvature from the regular Cartesian quadratic part of a metric. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

variable (Q : Coefficients)

theorem axisMetric_zero : axisMetric Q 0 = 1 := by
  ext i j
  simp [axisMetric, Matrix.one_apply]

def firstPartial (i j k : Ix) : V →L[ℝ] ℝ :=
  Q i j (axis k) + (Q i j).flip (axis k)

theorem metric_partial (i j k : Ix) (x : V) :
    partialAlong axis k (fun y => axisMetric Q y i j) x = firstPartial Q i j k x := by
  have h := (((Q i j).hasFDerivAt (x := x)).clm_apply
    (hasFDerivAt_id (𝕜 := ℝ) x)).const_add (if i = j then (1 : ℝ) else 0)
  unfold partialAlong
  change fderiv ℝ (fun y => (if i = j then 1 else 0) + Q i j y (id y)) x _ = _
  rw [h.fderiv]
  simp [firstPartial, add_comm]

lemma inv_diff (i j : Ix) : DifferentiableAt ℝ (fun y => (axisMetric Q y)⁻¹ i j) 0 := by
  have hg : ∀ k l, ContDiff ℝ ∞ (fun x => axisMetric Q x k l) := by
    intro k l
    simp only [axisMetric, Matrix.of_apply]
    fun_prop
  let U : Set V := {x | (axisMetric Q x).det ≠ 0}
  have hd : Continuous (fun x => (axisMetric Q x).det) :=
    (contDiffOn_univ.mp (smooth_det (g := axisMetric Q)
      (fun a b => (hg a b).contDiffOn))).continuous
  have hu : IsOpen U := isOpen_ne_fun hd continuous_const
  have h₀ : (0 : V) ∈ U := by simp [U, axisMetric_zero]
  exact ((smooth_inv (g := axisMetric Q) (U := U) (fun a b => (hg a b).contDiffOn)
    (fun _ h => h) i j).contDiffAt (hu.mem_nhds h₀)).differentiableAt (by simp)

def bracket (k i j : Ix) : V →L[ℝ] ℝ :=
  firstPartial Q j k i + firstPartial Q i k j - firstPartial Q i j k

lemma christoffel_origin (a i j : Ix) :
    christoffel (partialAlong axis) (axisMetric Q) 0 a i j = 0 := by
  simp [christoffel, metric_partial]

lemma christoffel_diff (a i j k : Ix) :
    partialAlong axis k (fun y => christoffel (partialAlong axis) (axisMetric Q) y a i j) 0 =
      (1/2 : ℝ) * bracket Q a i j (axis k) := by
  have h (l : Ix) := (inv_diff Q a l).hasFDerivAt.fun_mul (bracket Q l i j).hasFDerivAt
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => h l)).const_mul (1/2 : ℝ)
  simp only [axisMetric_zero, inv_one, Matrix.one_apply, map_zero, zero_smul, add_zero,
    ite_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hd
  unfold christoffel
  simp only [metric_partial]
  exact congrArg (fun L : V →L[ℝ] ℝ => L (axis k)) hd.fderiv

theorem axisR_eq (a b i j : Ix) :
    axisR Q a b i j =
      (bracket Q a j b (axis i) - bracket Q a i b (axis j))/2 := by
  simp [axisR, riemann, christoffel_origin, christoffel_diff]
  ring

end TruthMines.Results.RingSpinHolonomy
