module

public import TruthMines.Results.Quantization.Averages

/-!
# Curvature of the face matrix

At a stationary configuration, positivity of the vertical second variation
forces all the two-score tangent inequalities to be sharp.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private theorem flux_formula (y : ι → ℝ) (i j : ι) (s t : ℝ) :
    flux y i j 0 s t (-s) = (t-s) * flux y i j 0 s 0 1 +
      t * (s * joint y i j 0 s - (y i-y j) * joint y i j 0 s) := by
  unfold flux
  have hh := flux_diff y i j 0 s
  linear_combination t * hh

theorem transverse_deriv (r : ℝ) (c : ι → E) (i j : ι) (s t : ℝ) :
    HasDerivAt (fun z => face r c i j (z*t) (s-z*s))
      ((t-s) * deriv (face r c i j 0) s + t * (s * face r c i j 0 s - weighted r c i j s)) 0 := by
  have hv (z : ℝ) : HasDerivAt (fun z => z*t) t z := by
    simpa using (hasDerivAt_id' z).mul_const t
  have hw (z : ℝ) : HasDerivAt (fun z => s-z*s) (-s) z := by
    simpa using! ((hasDerivAt_id' z).mul_const s).const_sub s
  have hx : HasDerivAt (face r c i j 0) (∫ x, flux (score r c x) i j 0 s 0 1 ∂γ) s :=
    average_deriv r c i j (fun z => hasDerivAt_const z 0) hasDerivAt_id' s
  have hi : Integrable (fun x => flux (score r c x) i j 0 s 0 1) γ :=
    (integrable_const _).mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun _ => flux_bound ..)
  have hj : Integrable (fun x => joint (score r c x) i j 0 s) γ :=
    (joint_weight _ _ (continuous_score _ _) continuous_const continuous_const).integ
  refine (average_deriv r c i j hv hw 0).congr_deriv ?_
  simp only [zero_mul, sub_zero, flux_formula, hx.deriv]
  have hw' : Integrable (fun x => s * joint (score r c x) i j 0 s -
      (score r c x i - score r c x j) * joint (score r c x) i j 0 s) γ :=
    (hj.const_mul s).sub (weighted_int r c i j s)
  rw [integral_add (hi.const_mul (t-s)) (hw'.const_mul t), integral_const_mul, integral_const_mul]
  rw [integral_sub (hj.const_mul s) (weighted_int r c i j s), integral_const_mul]
  rfl

theorem axis_tangent (r : ℝ) (c : ι → E) {i j : ι} (h : i ≠ j) :
    Tangent (Skew c i j) (face r c i j 0) (face r c j i 0) (change r c i j) := by
  refine ⟨face_axis r c h, change_cont r c h, change_int r c h, ?_⟩
  intro s hs t ht
  rw [face_symm r c j i]
  have H := face_tangent hs ht r c i j (transverse_deriv r c i j s t)
  convert H using 1
  unfold change rate
  have hp := face_pos r c i j 0 s
  have hq := width_pos c i j
  field_simp
  ring

/-- Two necessary conditions. The first is stationarity under moving one
center toward another. The second consists of the two-by-two minors from
adding a new independent Gaussian coordinate. -/
structure Stable (r : ℝ) (c : ι → E) : Prop where
  center : ∀ i j, excess r c i j = r * prob r c i * ‖c i-c j‖^2 / 2
  nonneg : ∀ i, 0 ≤ diag r c i
  det : ∀ i j, i ≠ j → edge r c i j ^ 2 ≤ diag r c i * diag r c j

private theorem diagonal_forced {P : Prop} {a b d w : ℝ}
    (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : w^2 ≤ a*b)
    (hd : 0 ≤ d) (hd' : d < 1)
    (h : Bound P ((w - d*(w-a)) * (w - d*(w-b))) (w*w)) :
    ¬P ∧ (0 < d → a = w) := by
  have hsum : 0 ≤ a+b-2*w := by
    by_contra! hlt
    have H := mul_pos (show 0 < 2*w-(a+b) by linarith) (show 0 < 2*w+(a+b) by positivity)
    nlinarith [sq_nonneg (a-b)]
  have hh := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr he)
  have hk := mul_nonneg (mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hd'.le)) hw.le) hsum
  refine ⟨fun hp => by linarith [h.lt hp], fun hp => ?_⟩
  have hy : a+b-2*w = 0 := by
    by_contra hn
    have hpos := mul_pos (mul_pos (mul_pos hp (sub_pos.mpr hd')) hw) (hsum.lt_of_ne (Ne.symm hn))
    linarith [h.le]
  have hz : (a-w)^2 = 0 := by
    have hu : b = 2*w-a := by linarith
    rw [hu] at he
    nlinarith [sq_nonneg (a-w)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem Stable.rigid {r : ℝ} {c : ι → E} (h : Stable r c) {i j : ι} (hij : i ≠ j) :
    ¬Skew c i j ∧ (c i ≠ c j → diag r c i = edge r c i j) := by
  have hd : 0 ≤ rate c i j := by
    unfold rate
    exact sub_nonneg.mpr ((div_le_one (width_pos ..)).mpr (by unfold width; nlinarith))
  have hd' : rate c i j < 1 := sub_lt_self _ (div_pos (by norm_num) (width_pos ..))
  have hb (a b : ι) (hab : a ≠ b) :
      0 < face r c a b 0 0 - tail (change r c a b) 0 := by
    rw [change_mass r c hab (h.center a b)]
    change 0 < edge r c a b - _
    have hd0 : 0 ≤ rate c a b := by
      unfold rate
      exact sub_nonneg.mpr ((div_le_one (width_pos ..)).mpr (by unfold width; nlinarith))
    have hd1 : rate c a b < 1 := sub_lt_self _ (div_pos (by norm_num) (width_pos ..))
    nlinarith [mul_pos (sub_pos.mpr hd1) (edge_pos r c a b), mul_nonneg hd0 (h.nonneg a)]
  have k := axis_tangent r c hij.symm
  rw [show Skew c j i = Skew c i j from propext ⟨skew_symm, skew_symm⟩] at k
  have hh := two_axes (axis_tangent r c hij) k (hb i j hij) (hb j i hij.symm)
  rw [change_mass r c hij (h.center i j), change_mass r c hij.symm (h.center j i),
    ← edge, ← edge, edge_symm r c j i, show rate c j i = rate c i j by
      unfold rate; rw [width_symm]] at hh
  have H := diagonal_forced (edge_pos r c i j) (h.nonneg i) (h.nonneg j)
    (h.det i j hij) hd hd' hh
  refine ⟨H.1, fun hc => H.2 ?_⟩
  unfold rate
  apply sub_pos.mpr
  rw [div_lt_one (width_pos ..), width]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc)))

end TruthMines.Results.Quantization
