module

public import TruthMines.Results.Quantization.Placement

/-!
# Two-score interpolation and its quadratic correction
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem combine {P Q : Prop} {a b d l u v A B C x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hz : z = a*x+b*y) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : Bound Q (a*log A+b*log B) (log C))
    (h1 : d ≤ l^2 + (u-v)^2 + (x-y)^2)
    (h2 : d = l^2 + (u-v)^2 + (x-y)^2 → P → Q) :
    Bound P (a * log (bell x * A) + b * log (bell y * B))
      (log (bell z * C) + (a*b/2 * l^2 - a*b/2*d + a*b/2 * (u-v)^2)) := by
  rw [log_mul (bell_pos _).ne' hA.ne', log_mul (bell_pos _).ne' hB.ne',
    log_mul (bell_pos _).ne' hC.ne', log_bell, log_bell, log_bell, hz, quad_mix hab]
  have hw : 0 < a*b/2 := by positivity
  have hc : (a+b)*log (√(2*π))⁻¹ = log (√(2*π))⁻¹ := by rw [hab, one_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 hw.le, h.le]
  intro hp
  rcases h1.eq_or_lt with he|hl
  · linarith [congrArg (fun r => a*b/2*r) he, h.lt (h2 he hp)]
  · linarith [mul_lt_mul_of_pos_left hl hw, h.le]

private theorem factor_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (r l : ℝ) (c : ι → E) (i j : ι)
    (x y : E) (u v : ℝ) :
    Bound (Skew c i j)
      (a * log (factor (score r c x) i j 0 (l+s) u) + b * log (factor (score r c y) i j t l v))
      (log (factor (score r c (a • x + b • y)) i j (b*t) (l+a*s) (a*u + b*v)) +
        (a*b/2 * ‖x-y‖^2 - a*b/2 * (4*s*t/width c i j) + a*b/2 * (u-v)^2)) := by
  let X := u + score r c x i + 0
  let Y := v + score r c y i + t
  let Z := a*u + b*v + score r c (a • x + b • y) i + b*t
  have hZ (k : ι) : Z - score r c (a • x + b • y) k =
      a*(X-score r c x k) + b*(Y-score r c y k) := by
    unfold X Y Z
    simp only [score_mix hab]
    ring
  have hf := log_wall_mix ha hb hab (rest i j) _ _ _ _ _ _ hZ
  let A := X - (score r c x j + (l+s))
  let B := Y - (score r c y j + l)
  have he : Z - (score r c (a • x + b • y) j + (l+a*s)) = a*A+b*B := by
    unfold A B
    linarith [hZ j, congrArg (fun z => z*l) hab]
  have hv : A-B = u-v+⟪c i-c j,x-y⟫-s-t := by
    rw [inner_sub_left, ← score_sub r c x y i, ← score_sub r c x y j]
    unfold A B X Y
    ring
  have hw := wire_bound (x-y) (c i-c j) hs ht hv
  unfold factor
  apply combine ha hb hab he (wall_pos ..) (wall_pos ..) (wall_pos ..) hf hw.1
  rintro h ⟨k, hk, hne⟩
  refine ⟨k, hk, fun h' => hne (hw.2 h (c i-c k) ?_)⟩
  rw [inner_sub_left, ← score_sub r c x y i, ← score_sub r c x y k]
  unfold X Y at h'
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The averaged tie density. -/
def face (r : ℝ) (c : ι → E) (i j : ι) (v w : ℝ) :=
  ∫ x, joint (score r c x) i j v w ∂stdGaussian E

theorem face_pos (r : ℝ) (c : ι → E) (i j : ι) (v w : ℝ) : 0 < face r c i j v w :=
  (joint_weight i j (continuous_score r c) (continuous_const (y := v))
    (continuous_const (y := w))).mean_pos

omit [BorelSpace E] in
theorem face_symm (r : ℝ) (c : ι → E) (i j : ι) (v w : ℝ) :
    face r c i j v w = face r c j i w v := by
  unfold face
  exact integral_congr_ae (ae_of_all _ fun _ => joint_symm ..)

theorem face_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (r l : ℝ) (c : ι → E) (i j : ι) :
    Bound (Skew c i j) (a * log (face r c i j 0 (l+s)) + b * log (face r c i j t l))
      (log (face r c i j (b*t) (l+a*s)) - a*b/2 * (4*s*t/width c i j)) := by
  let d := a*b/2 * (4*s*t/width c i j)
  have hd : 0 ≤ d := by have := width_pos c i j; unfold d; positivity
  have H (v w : ℝ) : UnitWeight (fun x => joint (score r c x) i j v w) :=
    joint_weight _ _ (continuous_score _ _) continuous_const continuous_const
  have K : UnitWeight (fun _ : E => exp (-d)) :=
    ⟨continuous_const, fun _ => exp_pos _, fun _ => exp_le_one_iff.mpr (neg_nonpos.mpr hd)⟩
  have hb' (x y : E) := normal_marginal ha.le hb.le hab (factor_weight _ i j 0 (l+s))
    (factor_weight _ i j t l) (factor_weight _ i j (b*t) (l+a*s))
    (factor_mix ha hb hab hs ht r l c i j x y)
  have hm := gaussian_marginal (P := Skew c i j) ha.le hb.le hab (H 0 (l+s)) (H t l)
    (K.mul (H (b*t) (l+a*s))) (fun x y => by
      rw [log_mul (exp_pos _).ne' ((H _ _).pos _).ne', log_exp]
      rw [show -d + log (joint (score r c (a • x + b • y)) i j (b*t) (l+a*s)) +
          a*b/2*‖x-y‖^2 = log (joint (score r c (a • x + b • y)) i j (b*t) (l+a*s)) +
          (a*b/2*‖x-y‖^2 - d) by ring]
      exact hb' x y)
  rw [integral_const_mul] at hm
  change Bound _ _ (log (exp (-d) * face r c i j (b*t) (l+a*s))) at hm
  rw [log_mul (exp_pos _).ne' (face_pos r c i j _ _).ne', log_exp] at hm
  rw [sub_eq_neg_add]
  exact hm

/-- Use the midpoint as an intermediate point to keep strictness after
taking the right derivative at the first endpoint. -/
theorem face_tangent {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (r : ℝ)
    (c : ι → E) (i j : ι) {D : ℝ}
    (hd : HasDerivAt (fun z => face r c i j (z*t) (s-z*s)) D 0) :
    Bound (Skew c i j) (log (face r c i j t 0) - log (face r c i j 0 s))
      (D / face r c i j 0 s - 2*s*t/width c i j) := by
  let f (z : ℝ) := log (face r c i j (z*t) (s-z*s))
  have hd' : HasDerivAt f (D / face r c i j 0 s) 0 :=
    (hd.log (face_pos r c i j _ _).ne').congr_deriv (by simp)
  have he := hd'.tendsto_slope_zero_right
  simp only [smul_eq_mul, zero_add] at he
  let w := 2*s*t/width c i j
  have H (z : ℝ) (hz : 0 < z) (hz' : z < 1/2) :
      2*(f (1/2)-f 0) + (1-2*z)*w/2 ≤ z⁻¹*(f z - f 0) := by
    have hm := (face_mix (a := 1-2*z) (b := 2*z) (by linarith) (by linarith) (by ring)
      (half_pos hs) (half_pos ht) r (s/2) c i j).le
    rw [add_halves, show 2*z*(t/2) = z*t by ring,
      show s/2+(1-2*z)*(s/2) = s-z*s by ring] at hm
    rw [le_inv_mul_iff₀ hz]
    unfold f w
    simp only [zero_mul, sub_zero, one_div, inv_mul_eq_div]
    rw [show s-s/2 = s/2 by ring]
    rw [show 4*(s/2)*(t/2)/width c i j = (2*s*t/width c i j)/2 by ring] at hm
    linarith only [hm]
  have hlim : Tendsto (fun z : ℝ => 2*(f (1/2)-f 0) + (1-2*z)*w/2)
      (𝓝[>] 0) (𝓝 (2*(f (1/2)-f 0) + w/2)) := by
    have hc : Continuous (fun z : ℝ => 2*(f (1/2)-f 0) + (1-2*z)*w/2) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hh := le_of_tendsto_of_tendsto hlim he (by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with z hz hz'
    exact H z hz hz')
  have hm := face_mix (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    hs ht r 0 c i j
  unfold f w at hh
  simp only [zero_mul, sub_zero, show s - 1/2*s = 1/2*s by ring] at hh
  simp only [zero_add, show 4*s*t/width c i j = 2*(2*s*t/width c i j) by ring] at hm
  exact ⟨by linarith [hm.le], fun hp => by linarith [hm.lt hp]⟩

end TruthMines.Results.Quantization
