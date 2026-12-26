module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CausalMixing
public import Mathlib.Tactic.NormNum

/-!
# Quantitative estimates for a frustrated heat-bath sweep

These are deterministic inequalities and the rational propagation budget.
They do not certify a numerical integration or assume a Wilson mass gap.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CausalMixing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Compare the unit direction of a field to a reference unit vector. -/
theorem field_direction (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r h : ℝ} :
    h * r * ‖u - v‖ ^ 2 ≤ ‖r • u - h • v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
    real_inner_smul_right, norm_smul, norm_smul, hu, hv, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  nlinarith [sq_nonneg (r-h)]

/-- At the last six-staple update the mean direction has length m. For r = |H|/6
one loses at most 1-r+δ/6 replacing that mean by H/6, even for tiny |H|. -/
theorem final_mean_error {m r δ : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (_hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : 6 * r * (1 - m) ≤ δ) :
    |m - r| ≤ 1 - r + δ/6 := by
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  by_cases hsmall : r ≤ 1/2
  · linarith
  apply le_of_mul_le_mul_left _ (show 0 < 6*r by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 12*r-δ by linarith)]

/-- If a field is A+B with unit summands, its two equal projections on the
summands simplify the loss on the observed plaquette. -/
theorem two_staple_error {m r δ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : 2 * r * (1-m) ≤ δ) :
    2 * (1 - r*m) ≤ 2 * (1-r^2) + δ := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]

/-- The complete rounding budget for β ≥ 22. a bounds the first squared chord,
d the thermal loss, b the axial product RMS, l the five other updated links,
p and m the two target staple errors. -/
theorem sweep_budget :
    let a : ℝ := 3/88
    let d : ℝ := 3/44
    let b : ℝ := 338/1000
    let l : ℝ := 313/1000
    let p : ℝ := 428/1000
    let m : ℝ := 695/1000
    let w := 2*b^2 + b^4/2
    let loss := fun s : ℝ =>
      (2*l^2+(l+b)^2/2+d+2*(l+s)^2+(l+b+s)^2/2)/6
    (30*a + 25*a^2)/14 + 4*d/7 + 2048*(3/8)^22 < b^2 ∧
    w/8 + d < l^2 ∧ b^2 + d < p^2 ∧ b < m ∧ w/4 + d < (m-b)^2 ∧
    2/5 < 4/3 - loss p - loss m := by
  norm_num

/-- Count two classes of sources in the first shell. For a pair contrast exceeding
2/5 on an observable in [-1,1] the unit column budget is impossible. -/
theorem shell_obstruction {δ t u q : ℝ} (hd : 2/5 < δ) (ht : δ ≤ 2*(t+u))
    (hcol : 11*(t+u) ≤ 2*q) : 11/10 < q := by linarith

/-- Lower projection bound for the negative target. The five other staples have
total deficit x relative to the reversed target. -/
theorem negative_projection {x r m t d : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hr2 : r^2 ≤ 16+2*x)
    (ht : r*t = 4-x) (ht' : -1 ≤ t) (ht'' : t ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hd : 0 ≤ d) (h : r*(1-m) ≤ d) :
    1 - m*t ≤ x/2 + d/2 := by
  by_cases big : 4 ≤ x
  · nlinarith [mul_nonneg hm (show 0 ≤ t+1 by linarith)]
  have ht0 : 0 < t := pos_of_mul_pos_right (by linarith : 0 < r*t) hr
  by_cases med : 2 ≤ x
  · nlinarith
  have hr0 : 2 ≤ r := by nlinarith
  have hr1 : r ≤ 4+x := by nlinarith
  have ha : 1-x/2 ≤ t := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    nlinarith [mul_le_mul_of_nonneg_right hr1 (show 0 ≤ 1-x/2 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ht'')]

theorem positive_projection {x r m t d : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 6)
    (ht : r*t = 6-x) (ht' : -1 ≤ t) (ht'' : t ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hd : 0 ≤ d) (h : r*(1-m) ≤ d) :
    1 - m*t ≤ x/3 + d/2 := by
  by_cases big : 6 ≤ x
  · nlinarith [mul_nonneg hm (show 0 ≤ t+1 by linarith)]
  have ht0 : 0 < t := pos_of_mul_pos_right (by linarith : 0 < r*t) hr
  by_cases med : 3 ≤ x
  · nlinarith
  have hr0 : 3 ≤ r := by nlinarith
  have ha : 1-x/6 ≤ t := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ht'')]

/-- Rounding for the six disjoint pairs, using the sign on the axial staple and
averaging out the independent first sublayer of direction one. -/
theorem pair_budget :
    let a : ℝ := 3/128
    let d : ℝ := 3/64
    let C := fun h s : ℝ =>
      let v := 5+(h-s)^2
      (v*a + ((5+h-s)^2-v)*a^2/4)/(h*(h-5/16))+2*d/(h-5/16)+2048*(3/8)^20
    let W := fun u v : ℝ => u^2+v^2+u^2*v^2/2
    let c : ℝ := 220/1000
    let g : ℝ := 272/1000
    let l : ℝ := 125/1000
    let k : ℝ := 91/1000
    let p : ℝ := 309/1000
    let m : ℝ := 377/1000
    let cost := fun s : ℝ => 2*(l+s)^2+((k+c)^2+s^2)/2+5*d*(1+g^2/2)/4
    C 4 1 < c^2 ∧ C 6 1 < c^2 ∧ C 4 (-1) < g^2 ∧
    W g c/8 < l^2 ∧ W c c/12 < k^2 ∧ c^2+d < p^2 ∧
    c < m ∧ W c c/4 < (m-c)^2 ∧
    137/100 < 2-cost p/3-(cost m+5*d/2)/2-d := by
  norm_num

/-- Six disjoint pairs suffice against every unweighted endpoint charge matrix.
The initial configuration and the two new values can be chosen separately for
each pair, while the same plaquette function must serve for all six pairs. -/
theorem six_pairs {ι X Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty X]
    [_root_.MeasurableSpace Ω] {μ : _root_.MeasureTheory.Measure Ω}
    {K : Obs ι X → Obs ι X} {allowed : Obs ι X → Prop} {c : ι → ι → ℝ}
    {q : ℝ} (pair : ∀ i x t, Nonempty (Pairing μ K allowed c i x t))
    (col : ∀ j, ∑ i, c i j ≤ q)
    {F : Obs ι X} (hF : allowed F) {a : ι → ℝ}
    (ha : OscillationBound F a) (mass : ∑ i, a i = 8)
    (e : (Fin 6 × Bool) ↪ ι) (x : Fin 6 → ι → X) (v w : Fin 6 → X)
    (response : ∀ k, 137/100 ≤
      ‖K F (Function.update (Function.update (x k) (e (k,false)) (v k))
        (e (k,true)) (w k)) - K F (x k)‖) : 411/400 ≤ q := by
  let d := fun i => ∑ j, c i j * a j
  have hd : OscillationBound (K F) d := transport pair hF ha
  have hc : ∑ i, d i ≤ q * 8 := by
    unfold d
    rw [Finset.sum_comm, ← mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (col j) (ha.nonneg j)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map e)) (f := d) (fun i _ _ => hd.nonneg i)
  rw [Finset.sum_map, Fintype.sum_prod_type] at hsub
  have hh : ∑ _k : Fin 6, (137/100 : ℝ) ≤ q * 8 := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hsub.trans hc)
    rw [Fintype.sum_bool]
    let y := Function.update (x k) (e (k,false)) (v k)
    exact (response k).trans ((norm_sub_le_norm_sub_add_norm_sub _ (K F y) _).trans
      (add_le_add (hd _ y (w k)) (hd _ (x k) (v k))))
  norm_num at hh
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CausalMixing
