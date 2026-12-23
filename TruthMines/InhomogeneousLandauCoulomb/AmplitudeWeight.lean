import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An explicit convex weight

For `x < 1` let `G = x⁴/(1-x)`, `H = G'`, `K₂ = ∫₀ˣ H²`, `K₁ = ∫₀ˣ H(s)²/s ds` in closed form and
`c = 1604/1575`. We show
`0 ≤ (6 - c x) K₂ - 5 x K₁ + c G²` for `0 < x ≤ 63/64` (`weight_nonneg`).
The proof follows sign changes: a function which starts at `0` and whose derivative stays negative
once it is negative also stays negative once it is negative.
-/

open Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb.Weight

/-- The primitive `G = x⁴/(1-x)`. -/
def G (x : ℝ) : ℝ := x ^ 4 / (1 - x)

/-- `H = G'`. -/
def H (x : ℝ) : ℝ := x ^ 3 * (4 - 3 * x) / (1 - x) ^ 2

/-- `K₂ = ∫₀ˣ H²`. -/
def K2 (x : ℝ) : ℝ := 84 / 5 + 1 / (3 * (1 - x) ^ 3) - 12 / (1 - x) - 16 * Real.log (1 - x)
  - 30 * (1 - x) + 48 * (1 - x) ^ 2 - 100 / 3 * (1 - x) ^ 3 + 12 * (1 - x) ^ 4
  - 9 / 5 * (1 - x) ^ 5

/-- `K₁ = ∫₀ˣ H(s)²/s ds`. -/
def K1 (x : ℝ) : ℝ := 305 / 12 + 1 / (3 * (1 - x) ^ 3) + 1 / (2 * (1 - x) ^ 2) - 11 / (1 - x)
  - 5 * Real.log (1 - x) - 35 * (1 - x) + 61 / 2 * (1 - x) ^ 2 - 13 * (1 - x) ^ 3
  + 9 / 4 * (1 - x) ^ 4

/-- `H(x)²/x`. -/
def L (x : ℝ) : ℝ := x ^ 5 * (4 - 3 * x) ^ 2 / (1 - x) ^ 4

/-- The scale: amplitude `s` corresponds to `x = s / scale`. -/
def scale : ℝ := 1604 / 1575

variable {x : ℝ}

lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
  simpa using (hasDerivAt_id x).const_sub 1

lemma hasDerivAt_G (hx : x < 1) : HasDerivAt G (H x) x := by
  have h0 : 1 - x ≠ 0 := by linarith
  refine ((hasDerivAt_pow 4 x).div (hasDerivAt_one_sub x) h0).congr_deriv ?_
  simp only [H]; field_simp; ring

lemma hasDerivAt_H (hx : x < 1) :
    HasDerivAt H (x ^ 2 * (12 - 16 * x + 6 * x ^ 2) / (1 - x) ^ 3) x := by
  have h0 : 1 - x ≠ 0 := by linarith
  have h1 := ((hasDerivAt_pow 3 x).mul (((hasDerivAt_id x).const_mul 3).const_sub 4)).div
    ((hasDerivAt_one_sub x).pow 2) (pow_ne_zero 2 h0)
  refine h1.congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.mul_apply]; field_simp; ring

lemma hasDerivAt_K2 (hx : x < 1) : HasDerivAt K2 (H x ^ 2) x := by
  have h0 : 1 - x ≠ 0 := by linarith
  have d := hasDerivAt_one_sub x
  have n3 : 3 * (1 - x) ^ 3 ≠ 0 := by positivity
  have h1 := (((((((d.pow 3).const_mul 3).fun_inv n3).const_add (84 / 5)).sub
    ((d.fun_inv h0).const_mul 12)).sub ((d.log h0).const_mul 16)).sub (d.const_mul 30)).add
    ((d.pow 2).const_mul 48)
  have h2 := ((h1.sub ((d.pow 3).const_mul (100 / 3))).add ((d.pow 4).const_mul 12)).sub
    ((d.pow 5).const_mul (9 / 5))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · simp only [H, Pi.pow_apply]; field_simp; ring
  · simp [K2, div_eq_mul_inv]

lemma hasDerivAt_K1 (hx : x < 1) : HasDerivAt K1 (L x) x := by
  have h0 : 1 - x ≠ 0 := by linarith
  have d := hasDerivAt_one_sub x
  have n3 : 3 * (1 - x) ^ 3 ≠ 0 := by positivity
  have n2 : 2 * (1 - x) ^ 2 ≠ 0 := by positivity
  have h1 := ((((((d.pow 3).const_mul 3).fun_inv n3).const_add (305 / 12)).add
    (((d.pow 2).const_mul 2).fun_inv n2)).sub ((d.fun_inv h0).const_mul 11)).sub
    ((d.log h0).const_mul 5)
  have h2 := (((h1.sub (d.const_mul 35)).add ((d.pow 2).const_mul (61 / 2))).sub
    ((d.pow 3).const_mul 13)).add ((d.pow 4).const_mul (9 / 4))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · simp only [L, Pi.pow_apply]; field_simp; ring
  · simp [K1, div_eq_mul_inv]

@[simp] lemma K1_zero : K1 0 = 0 := by norm_num [K1]
@[simp] lemma K2_zero : K2 0 = 0 := by norm_num [K2]

/-- **Persistence of a negative sign.** -/
lemma neg_persists {g f φ : ℝ → ℝ} {X : ℝ} (hd : ∀ x, 0 < x → x ≤ X → HasDerivAt g (φ x * f x) x)
    (hφ : ∀ x, 0 < x → x ≤ X → 0 < φ x)
    (h0 : ∀ δ > 0, ∀ s > 0, ∃ s', 0 < s' ∧ s' < s ∧ -δ < g s')
    (hf : ∀ s r, 0 < s → s ≤ r → r ≤ X → f s < 0 → f r < 0) :
    ∀ s r, 0 < s → s ≤ r → r ≤ X → g s < 0 → g r < 0 := by
  intro s r hs hsr hr hgs
  obtain ⟨a, ha, has, hga⟩ := h0 (-g s) (by linarith) s hs
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g (fun x => φ x * f x) has
    (fun y hy => (hd y (ha.trans_le hy.1) (hy.2.trans (hsr.trans hr))).continuousAt.continuousWithinAt)
    (fun y hy => hd y (ha.trans hy.1) (hy.2.le.trans (hsr.trans hr)))
  have hξ0 : 0 < ξ := ha.trans hξ.1
  have hfξ : f ξ < 0 := by
    have h1 : φ ξ * f ξ < 0 := by
      rw [hξd]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact (pos_iff_neg_of_mul_neg h1).mp (hφ ξ hξ0 (hξ.2.le.trans (hsr.trans hr)))
  have hanti : AntitoneOn g (Icc s r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s r)
      (fun y hy => (hd y (hs.trans_le hy.1) (hy.2.trans hr)).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Icc] at hy
      exact (hd y (hs.trans hy.1) (hy.2.le.trans hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hy
      rw [(hd y (hs.trans hy.1) (hy.2.le.trans hr)).deriv]
      exact (mul_neg_of_pos_of_neg (hφ y (hs.trans hy.1) (hy.2.le.trans hr))
        (hf ξ y hξ0 (hξ.2.le.trans hy.1.le) (hy.2.le.trans hr) hfξ)).le
  exact (hanti ⟨le_rfl, hsr⟩ ⟨hsr, le_rfl⟩ hsr).trans_lt hgs

/-- The polynomial which decides the sign of the second derivative, in `r = x/(1-x)`. -/
def T (r : ℝ) : ℝ := 16 - 8 * r + 3 * r ^ 2 + 3 * r ^ 3
  - 116 / 1575 * r * (18 + 18 * r + 7 * r ^ 2 + r ^ 3)

lemma T_persists {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h : T s < 0) : T r < 0 := by
  have h10 : 10 < s := by
    by_contra hle
    push Not at hle
    have : 0 ≤ T s := by
      simp only [T]
      nlinarith [sq_nonneg (s - 1), mul_nonneg hs.le (sq_nonneg (s - 1)),
        mul_nonneg (mul_nonneg hs.le hs.le) (sub_nonneg.mpr hle),
        mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hle)]
    linarith
  have hr : 10 < r := by linarith
  -- `T (10 + a) = polynomial` and `T r / r³` is decreasing beyond `10`
  have h1 : T r * s ^ 3 ≤ T s * r ^ 3 := by
    obtain ⟨a, rfl⟩ : ∃ a, s = 10 + a := ⟨s - 10, by ring⟩
    obtain ⟨d, rfl⟩ : ∃ d, r = 10 + a + d := ⟨r - (10 + a), by ring⟩
    have ha : 0 ≤ a := by linarith
    have hd : 0 ≤ d := by linarith
    simp only [T]
    rw [← sub_nonneg]
    ring_nf
    positivity
  have h2 : 0 < s ^ 3 := by positivity
  have h3 : 0 < r ^ 3 := by positivity
  by_contra hge
  push Not at hge
  nlinarith [mul_nonneg hge h2.le, mul_neg_of_neg_of_pos h h3]

/-- `x²` times the derivative of `E/x`, up to a constant factor. -/
def F (x : ℝ) : ℝ := -6 * K2 x + x * H x ^ 2 * (1 - scale * x) + 2 * scale * x * (G x * H x)
  - scale * G x ^ 2

/-- `E/x` for `E = (6 - c x) K₂ - 5 x K₁ + c G²`. -/
def W (x : ℝ) : ℝ := (6 / x - scale) * K2 x - 5 * K1 x + scale * (x ^ 7 / (1 - x) ^ 2)

lemma T_eq (h0 : 1 - x ≠ 0) : T (x / (1 - x)) = (16 * (1 - x) ^ 4 - 8 * x * (1 - x) ^ 3
    + 3 * x ^ 2 * (1 - x) ^ 2 + 3 * x ^ 3 * (1 - x) - 116 / 1575 * x * (18 * (1 - x) ^ 3
    + 18 * x * (1 - x) ^ 2 + 7 * x ^ 2 * (1 - x) + x ^ 3)) / (1 - x) ^ 4 := by
  simp only [T, div_pow]
  field_simp

lemma hasDerivAt_F (hx0 : 0 < x) (hx : x < 1) :
    HasDerivAt F (x ^ 6 / (1 - x) * T (x / (1 - x))) x := by
  have h0 : 1 - x ≠ 0 := by linarith
  have dH := hasDerivAt_H hx
  have dG := hasDerivAt_G hx
  have h1 := ((((hasDerivAt_K2 hx).const_mul (-6)).add (((hasDerivAt_id x).mul (dH.pow 2)).mul
    (((hasDerivAt_id x).const_mul scale).const_sub 1))).add
    (((hasDerivAt_id x).const_mul (2 * scale)).mul (dG.mul dH))).sub ((dG.pow 2).const_mul scale)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · rw [T_eq h0]
    simp only [H, G, scale, id, Pi.pow_apply, Pi.mul_apply, show 2 - 1 = 1 from rfl, pow_one]
    push_cast
    field_simp
    ring
  · simp [F]

lemma hasDerivAt_W (hx0 : 0 < x) (hx : x < 1) : HasDerivAt W ((x ^ 2)⁻¹ * F x) x := by
  have h0 : 1 - x ≠ 0 := by linarith
  have h1 := (((((hasDerivAt_inv hx0.ne').const_mul 6).sub_const scale).mul (hasDerivAt_K2 hx)).sub
    ((hasDerivAt_K1 hx).const_mul 5)).add (((hasDerivAt_pow 7 x).div
      ((hasDerivAt_one_sub x).pow 2) (pow_ne_zero 2 h0)).const_mul scale)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · simp only [H, G, F, L, Pi.pow_apply]; field_simp; ring
  · simp [W, div_eq_mul_inv]

lemma F_persists {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 63 / 64) (h : F s < 0) :
    F r < 0 := by
  refine neg_persists (X := 63 / 64) (f := fun x => T (x / (1 - x)))
    (fun x h0 h1 => hasDerivAt_F h0 (by linarith)) (fun x h0 h1 => ?_) (fun δ hδ s hs => ?_)
    (fun s r hs hsr hr h => ?_) s r hs hsr hr h
  · have : 0 < 1 - x := by linarith
    positivity
  · have hc : ContinuousAt F 0 := by
      have a1 := (hasDerivAt_K2 (x := 0) (by norm_num)).continuousAt
      have a2 := (hasDerivAt_H (x := 0) (by norm_num)).continuousAt
      have a3 := (hasDerivAt_G (x := 0) (by norm_num)).continuousAt
      unfold F
      fun_prop
    have h0 : F 0 = 0 := by simp [F, G, H]
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), -δ < F y := hc.eventually (lt_mem_nhds (by rw [h0]; linarith))
    have h2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ y < s ∧ -δ < F y := by
      filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds,
        (gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds] with y a b c using ⟨a, c, b⟩
    exact h2.exists
  · have hs1 : 0 < 1 - s := by linarith
    have hr1 : 0 < 1 - r := by linarith
    refine T_persists (by positivity) ?_ h
    rw [div_le_div_iff₀ hs1 hr1]; nlinarith

lemma H_sq_nonneg_K2 (hx0 : 0 ≤ x) (hx : x < 1) : 0 ≤ K2 x := by
  have h : MonotoneOn K2 (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy => (hasDerivAt_K2 (hy.2.trans_lt hx)).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Icc] at hy
    · exact (hasDerivAt_K2 (hy.2.trans hx)).differentiableAt.differentiableWithinAt
    · rw [(hasDerivAt_K2 (hy.2.trans hx)).deriv]; positivity
  simpa using h ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0

lemma W_persists {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 63 / 64) (h : W s < 0) :
    W r < 0 := by
  refine neg_persists (X := 63 / 64) (f := F) (fun x h0 h1 => hasDerivAt_W h0 (by linarith))
    (fun x h0 h1 => by positivity) (fun δ hδ s hs => ?_)
    (fun s r hs hsr hr h => F_persists hs hsr hr h) s r hs hsr hr h
  have hc : ContinuousAt K1 0 := (hasDerivAt_K1 (x := 0) (by norm_num)).continuousAt
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), K1 y < δ / 5 :=
    hc.eventually (gt_mem_nhds (by rw [K1_zero]; linarith))
  have h2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ y < s ∧ -δ < W y := by
    filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with y a b c d
    have a' : 0 < y := a
    refine ⟨a, c, ?_⟩
    have e1 : 0 ≤ (6 / y - scale) * K2 y := by
      refine mul_nonneg ?_ (H_sq_nonneg_K2 a'.le (by linarith))
      have : 6 ≤ 6 / y := by rw [le_div_iff₀ a']; linarith
      simp only [scale]; linarith
    have e2 : 0 ≤ scale * (y ^ 7 / (1 - y) ^ 2) := by simp only [scale]; positivity
    simp only [W]; linarith
  exact h2.exists

/-- **The weight inequality.** -/
theorem weight_nonneg (hx0 : 0 < x) (hx : x ≤ 63 / 64) :
    0 ≤ (6 - scale * x) * K2 x - 5 * x * K1 x + scale * G x ^ 2 := by
  have hend : 0 ≤ W (63 / 64) := by
    have hl : Real.log (1 - 63 / 64) = -(6 * Real.log 2) := by
      rw [show (1 : ℝ) - 63 / 64 = (2 ^ 6)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num
    have h2 := Real.log_two_gt_d9
    simp only [W, K1, K2, scale, hl]
    norm_num
    linarith
  have hW : 0 ≤ W x := by
    by_contra h
    push Not at h
    linarith [W_persists hx0 hx le_rfl h]
  have h0 : 1 - x ≠ 0 := by linarith
  have h1 : (6 - scale * x) * K2 x - 5 * x * K1 x + scale * G x ^ 2 = x * W x := by
    simp only [W, G]; field_simp
  rw [h1]; positivity

end TruthMines.LandauCoulomb.Weight
