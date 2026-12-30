module

public import TruthMines.Results.CramerWold.Fan

/-!
# Detecting the separation by a single nonlinear Lipschitz probe
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

namespace Sharp

variable {d : ℕ} {s t q : ℝ} {i j : Fin d}

lemma coord_lip (i : Fin d) : LipschitzWith 1 (fun x : Space d => ⟪x,axis i⟫) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,← inner_sub_left,dist_eq_norm_sub]
  simpa using abs_real_inner_le_norm (x-y) (axis i)

def quadrant (i j : Fin d) : Probe d where
  f x := max 0 (min ⟪x,axis i⟫ ⟪x,axis j⟫)
  zero := by simp
  lip x y := by
    have h := (LipschitzWith.const (0:ℝ)).max ((coord_lip i).min (coord_lip j))
    simpa [Real.dist_eq] using h.dist_le_mul x y

lemma ray_quadrant (hs : 1 < s) (ht : 0 < t) (u : Space d) :
    (∫ x, (quadrant i j).f x ∂ray s t u) = t*(s/(s-1))*(quadrant i j).f u := by
  rw [ray,integral_map (by fun_prop) (by fun_prop),← mean hs,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [support hs] with x hx
  have he := mul_nonneg ht.le (zero_le_one.trans hx)
  simp only [quadrant,real_inner_smul_left,mul_max_of_nonneg _ _ he,
    mul_min_of_nonneg _ _ he,mul_zero]

lemma axes (hij : i ≠ j) : ⟪axis i,axis j⟫ = 0 := by
  simp [axis,EuclideanSpace.inner_single_left,hij]

lemma fan_quadrant (hij : i ≠ j) (hs : 1 < s) (ht : 0 < t) :
    |gap (fan s t (axis i) (axis j)) (fan s t (-axis i) (-axis j)) (quadrant i j).f| =
      t*(s/(s-1))/4 := by
  rw [gap,fan_integral hs,fan_integral hs]
  simp only [ray_quadrant hs ht]
  simp only [quadrant,third,real_inner_smul_left,inner_add_left,
    inner_neg_left,real_inner_self_eq_norm_sq,axis_norm,axes hij,axes hij.symm]
  norm_num
  have hh : 0 < s-1 := by linarith
  have hh' : 0 < s := by linarith
  rw [abs_of_nonneg (by positivity)]
  ring

lemma fan_transport (hij : i ≠ j) (hq : 1 < q) (hs : q < s) (ht : 0 < t) :
    t*(s/(s-1))/4 ≤ transport (fan s t (axis i) (axis j)) (fan s t (-axis i) (-axis j)) := by
  have h := fan_controlled hq hs ht (axis_norm i).le (axis_norm j).le
  have k := fan_controlled hq hs ht (u := -axis i) (v := -axis j) (by simp) (by simp)
  have := h.prob
  have := k.prob
  rw [← fan_quadrant hij (hq.trans hs) ht]
  exact gap_le (h.tail.first hq) (k.tail.first hq) _

end Sharp

end TruthMines.CramerWold
