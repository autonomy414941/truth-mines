module

public import TruthMines.Results.WeakRelay.Outer

@[expose] public noncomputable section

namespace TruthMines.Results.WeakRelay
open Filter Topology
variable {s u : ℝ}

def eigenCap (s u : ℝ) :=
  Real.sqrt ((s+4*((1+s)*u^2+2*(s+2)*u))/(1+s))
def outerCoeff (s u : ℝ) :=
  (u + 2 * Real.sqrt ((1+s)*eigenCap s u)) / (2*(1+s))

theorem coarse {x y : ℝ} (hs : 0 < s) (hu : 0 < u) (hu1 : u ≤ 1) (hx : x^2 ≤ s)
    (hy : 0 < y) (he : gapPoly s u x y = 0) (hc : x^2 ≤ (1+s)*u^2*y) :
    y ≤ 4 ∧ x ≤ (s+2)*u := by
  have hm : 0 < 1+s := by linarith
  have h1 : (1+s-x^2)*u^2+2*x ≤ 2*(1+s) := by
    have hu2 : u^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (x-1),mul_le_mul_of_nonneg_left hu2 hm.le,
      show 0 ≤ x^2*u^2 from by positivity]
  have h2 : y^2 ≤ 2*y+1 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    unfold gapPoly at he
    nlinarith only [he,mul_le_mul_of_nonneg_right h1 hy.le,sq_nonneg x]
  have hy4 : y ≤ 4 := by nlinarith
  refine ⟨hy4,?_⟩
  have h3 := hc.trans (mul_le_mul_of_nonneg_left hy4 (show 0 ≤ (1+s)*u^2 from by positivity))
  have h4 : 0 < (s+2)*u := by positivity
  nlinarith only [h3,h4,show 0 ≤ s^2*u^2 from by positivity]

theorem sharpen {x y : ℝ} (hs : 0 < s) (hu : 0 < u) (hu1 : u ≤ 1) (hx : x^2 ≤ s)
    (hy : 0 < y) (he : gapPoly s u x y = 0) (hc : x^2 ≤ (1+s)*u^2*y) :
    x ≤ u * Real.sqrt ((1+s)*eigenCap s u) := by
  obtain ⟨hy4,hx'⟩ := coarse hs hu hu1 hx hy he hc
  have hm : 0 < 1+s := by linarith
  have h1 : (1+s-x^2)*u^2+2*x ≤ (1+s)*u^2+2*(s+2)*u := by
    nlinarith only [hx',show 0 ≤ x^2*u^2 from by positivity]
  have h2 := mul_le_mul h1 hy4 hy.le (by positivity)
  have hc' : y ≤ eigenCap s u := by
    unfold eigenCap
    apply (Real.le_sqrt hy.le (by positivity)).mpr
    apply (le_div_iff₀ hm).mpr
    unfold gapPoly at he
    nlinarith only [he,h2,sq_nonneg x]
  have hy' : 0 < eigenCap s u := hy.trans_le hc'
  have hl := hc.trans (mul_le_mul_of_nonneg_left hc' (by positivity))
  have hr := Real.sq_sqrt (show 0 ≤ (1+s)*eigenCap s u from by positivity)
  have hpos : 0 < u*Real.sqrt ((1+s)*eigenCap s u) := by positivity
  nlinarith only [hl,hpos,congrArg (fun z => u^2*z) hr]

theorem outer_bound {R : ℝ} (hs : 0 < s) (hu : 0 < u) (hu1 : u ≤ 1)
    (h : Outer s (u^4) R) : R - direct s ≤ u^3 * outerCoeff s u := by
  by_cases hr : direct s < R
  · obtain ⟨x,y,hx,hy,he,hc,hl⟩ := normalize hs hu h hr
    have hx' := sharpen hs hu hu1 hx hy he hc
    refine hl.trans ?_
    unfold outerCoeff
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hx' (sq_nonneg u)]
  exact le_trans (sub_nonpos.mpr (not_lt.mp hr)) (by unfold outerCoeff; positivity)

theorem outer_cont (s : ℝ) : Continuous (outerCoeff s) := by
  unfold outerCoeff eigenCap
  fun_prop (disch := intros; positivity)

end TruthMines.Results.WeakRelay
