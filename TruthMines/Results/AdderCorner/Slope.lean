module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

/-!
# Curvature of a single query

The cost includes a binary information penalty and the expected Hamming
distance times log 4. Its derivative is convex on the left half, so one
near-zero value of the derivative will locate the maximum accurately.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Real

/-- Drop in entropy when we observe a noisy copy of the bit of bias x. -/
def loss (x : ℝ) :=
  x * ((2-x)*log (2-x) + x*log x) / 2 +
  (1-x) * ((1+x)*log (1+x) + (1-x)*log (1-x)) / 2

def cost (x : ℝ) :=
  loss x + 2 * log 2 * (1/2 - x*(1-x)) + 0.4 * binEntropy x

private def piece (x : ℝ) := -x/2 * negMulLog (2-x) + (0.4-x/2) * negMulLog x

def rate (x : ℝ) := (x-0.4)*log x + (1-x)*log (2-x)

def slope (x : ℝ) := rate x - rate (1-x) + 2 * log 2 * (2*x-1)

private theorem cost_eq : cost = fun x ↦
    piece x + piece (1-x) + 2 * log 2 * (1/2 - x*(1-x)) := by
  funext x
  simp only [piece,cost,loss,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_def,show 2-(1-x)=1+x by ring]
  ring

theorem cost_continuous : Continuous cost := by
  rw [cost_eq]
  unfold piece
  fun_prop

theorem cost_flip (x : ℝ) : cost (1-x) = cost x := by
  simp only [cost_eq,sub_sub_cancel]
  ring

private theorem piece_deriv {x : ℝ} (h : 0 < x) (h' : x < 1) :
    HasDerivAt piece (rate x - 0.4) x := by
  have a := hasDerivAt_id' x
  have b := a.neg.div_const 2
  have c := (hasDerivAt_negMulLog (show 2-x ≠ 0 by linarith)).comp x (a.const_sub 2)
  have d := ((a.div_const 2).const_sub 0.4).mul (hasDerivAt_negMulLog h.ne')
  convert (b.mul c).add d using 1
  · rfl
  simp only [Function.comp_apply,Pi.neg_apply,negMulLog_def,rate]
  ring

theorem cost_deriv {x : ℝ} (h : 0 < x) (h' : x < 1) : HasDerivAt cost (slope x) x := by
  rw [cost_eq]
  have a := hasDerivAt_id' x
  have b := (piece_deriv (x := 1-x) (by linarith) (by linarith)).comp x (a.const_sub 1)
  have c := ((a.mul (a.const_sub 1)).const_sub (1/2)).const_mul (2 * log 2)
  convert ((piece_deriv h h').add b).add c using 1
  · rfl
  unfold slope
  ring

private def second (v : ℝ) := log (v/(2+v)) + (2.6*v-0.8)/(v*(2+v)) + 4*log 2

private theorem rate_deriv {x : ℝ} (h : 0 < x) (h' : x < 1) :
    HasDerivAt rate (log x - log (2-x) + 1/(2-x) - 0.4/x) x := by
  have a := hasDerivAt_id' x
  have h2 : 0 < 2-x := by linarith
  convert ((a.sub_const 0.4).mul (a.log h.ne')).add
    ((a.const_sub 1).mul ((a.const_sub 2).log h2.ne')) using 1
  · rfl
  field_simp
  ring

private theorem slope_deriv {x : ℝ} (h : 0 < x) (h' : x < 1) :
    HasDerivAt slope (second (x*(1-x))) x := by
  have a := hasDerivAt_id' x
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 2-x := by linarith
  have h3 : 0 < 2-(1-x) := by linarith
  have b := (rate_deriv h1 (by linarith)).comp x (a.const_sub 1)
  convert ((rate_deriv h h').sub b).add
    (((a.const_mul 2).sub_const 1).const_mul (2*log 2)) using 1
  · rfl
  unfold second
  rw [show 2+x*(1-x) = (2-x)*(2-(1-x)) by ring,log_div (by positivity) (by positivity),
    log_mul h.ne' h1.ne',log_mul h2.ne' h3.ne']
  field_simp
  ring

private theorem second_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1/4) :
    second u ≤ second v := by
  have hp := hu.trans_le huv
  unfold second
  refine add_le_add_left (add_le_add (log_le_log (by positivity) ?_) ?_) _
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have h : u*(2+u) ≤ v*(2+v) := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith : 2.6*u-0.8 ≤ 2.6*v-0.8)
      (by positivity)).trans (mul_le_mul_of_nonpos_left h (by linarith))

theorem convex_slope : ConvexOn ℝ (Set.Ioc 0 (1/2)) slope := by
  have h (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) (1/2)) :=
    (slope_deriv hx.1 (by linarith [hx.2])).differentiableAt
  have hd : DifferentiableOn ℝ slope (Set.Ioc 0 (1/2)) :=
    fun x hx ↦ (h x hx).differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioc ..) hd.continuousOn (hd.mono interior_subset)
  rw [interior_Ioc]
  intro x hx y hy hxy
  rw [(slope_deriv hx.1 (by linarith [hx.2])).deriv,
    (slope_deriv hy.1 (by linarith [hy.2])).deriv]
  exact second_mono (mul_pos hx.1 (by linarith [hx.2]))
    (by nlinarith only [hxy,hy.2]) (by nlinarith only [sq_nonneg (y-1/2)])

theorem slope_half : slope (1/2) = 0 := by
  norm_num [slope]

end TruthMines.AdderCorner
