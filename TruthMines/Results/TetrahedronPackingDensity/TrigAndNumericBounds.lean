module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Results.TetrahedronPackingDensity.Defs


/-!
# Trigonometric Identities, Monotonicity, and Rational Certificates

This module proves all trigonometric identities, monotonicity properties of the local bound
functions (`wedgeSurfaceLower`, `capSurfaceLower`, `capVolumeLower`, `secondDerivBound`,
`fiveRadiiMomentError`), self-contained polynomial Taylor bounds on `Real.arctan`, and exact
kernel-checked rational inequalities for all ten local states `(1, 2)` through `(0, 6)` as well as
the global vertex, overlap, and packing-density deficit bounds (`≤ 1 - 3 × 10⁻¹²`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronPackingDensity

open Set Real

/-! ## Local Bound Functions -/

/-- Surface fraction `(1 - r) / 2` of a cap at body distance `r ∈ [0, 1]` (clamped to `0` for `r ≥ 1`). -/
noncomputable def capSurfaceLower (r : ℝ) : ℝ :=
  if 1 ≤ r then 0 else (1 - r) / 2

/-- Volume fraction `(1 - r)² (2 + r) / 4` of a cap at body distance `r ∈ [0, 1]`
(clamped to `0` for `r ≥ 1`). -/
noncomputable def capVolumeLower (r : ℝ) : ℝ :=
  if 1 ≤ r then 0 else (1 - r) ^ 2 * (2 + r) / 4

/-- Upper bound `M(e)` on `-f''(p)` for `0 ≤ p ≤ L` and `L * e < 1`. -/
noncomputable def secondDerivBound (L e : ℝ) : ℝ :=
  3 * e ^ 2 / (2 * Real.pi) *
    (dihedralSigma + 2 * (1 / √(1 - (L * e) ^ 2) - 1) +
      (L * e) * (Real.pi / 2 + 2 * (L * e)))

/-- The five rational evaluation nodes `1, 21/20, 11/10, 23/20, 6/5`. -/
noncomputable def fiveRadiiNodes : Fin 5 → ℝ
  | 0 => 1
  | 1 => 21 / 20
  | 2 => 11 / 10
  | 3 => 23 / 20
  | 4 => 6 / 5

/-- Lagrange weights `β_j = ∏_{i ≠ j} p_i / (p_i - p_j)` for `fiveRadiiNodes`. -/
noncomputable def fiveRadiiWeights : Fin 5 → ℝ
  | 0 => 10626
  | 1 => -40480
  | 2 => 57960
  | 3 => -36960
  | 4 => 8855

/-- Sum of `β_j * p_j³` over positive weights `β_j > 0` (`j ∈ {0, 2, 4}`). -/
noncomputable def fiveRadiiPosLoss : ℝ := 515361 / 5

/-- Remainder bound `D(e)` for the five-radius moment cancellation (`6/5 * e < 1`). -/
noncomputable def fiveRadiiMomentError (e : ℝ) : ℝ :=
  e ^ 5 * (∏ j : Fin 5, fiveRadiiNodes j) / (64 * Real.pi) *
    (1 / (∏ j : Fin 5, (1 - e * fiveRadiiNodes j)) -
     1 / (∏ j : Fin 5, (1 + e * fiveRadiiNodes j)))

/-! ## Exact Moment Identities for `fiveRadiiNodes` and `fiveRadiiWeights` -/

lemma fiveRadiiWeights_moment_0 : (∑ j : Fin 5, fiveRadiiWeights j) = 1 := by
  simp [Fin.sum_univ_five, fiveRadiiWeights]
  norm_num

lemma fiveRadiiWeights_moment_1 :
    (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j) = 0 := by
  simp [Fin.sum_univ_five, fiveRadiiWeights, fiveRadiiNodes]
  norm_num

lemma fiveRadiiWeights_moment_2 :
    (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ 2) = 0 := by
  simp [Fin.sum_univ_five, fiveRadiiWeights, fiveRadiiNodes]
  norm_num

lemma fiveRadiiWeights_moment_3 :
    (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ 3) = 0 := by
  simp [Fin.sum_univ_five, fiveRadiiWeights, fiveRadiiNodes]
  norm_num

lemma fiveRadiiWeights_moment_4 :
    (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ 4) = 0 := by
  simp [Fin.sum_univ_five, fiveRadiiWeights, fiveRadiiNodes]
  norm_num

lemma fiveRadiiPosLoss_eq :
    fiveRadiiWeights 0 * fiveRadiiNodes 0 ^ 3 +
      fiveRadiiWeights 2 * fiveRadiiNodes 2 ^ 3 +
      fiveRadiiWeights 4 * fiveRadiiNodes 4 ^ 3 = fiveRadiiPosLoss := by
  simp [fiveRadiiWeights, fiveRadiiNodes, fiveRadiiPosLoss]
  norm_num

/-- Exact partial-fraction identity for the five-radius Lagrange weights:
for every `z : ℝ` with `∀ j, 1 - fiveRadiiNodes j * z ≠ 0`,
`∑ j, fiveRadiiWeights j / (1 - fiveRadiiNodes j * z) =
  1 + z ^ 5 * (∏ j, fiveRadiiNodes j) / (∏ j, (1 - fiveRadiiNodes j * z))`. -/
lemma fiveRadii_partial_fraction (z : ℝ)
    (hz : ∀ j : Fin 5, 1 - fiveRadiiNodes j * z ≠ 0) :
    (∑ j : Fin 5, fiveRadiiWeights j / (1 - fiveRadiiNodes j * z)) =
      1 + z ^ 5 * (∏ j : Fin 5, fiveRadiiNodes j) /
        (∏ j : Fin 5, (1 - fiveRadiiNodes j * z)) := by
  have hprod : (∏ j : Fin 5, (1 - fiveRadiiNodes j * z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hz j
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4
  refine mul_right_cancel₀ hprod ?_
  rw [Finset.sum_mul, add_mul, one_mul, div_mul_cancel₀ _ hprod]
  simp only [Fin.sum_univ_five, Fin.prod_univ_five, fiveRadiiWeights, fiveRadiiNodes] at h0 h1 h2 h3 h4 ⊢
  have e0 : 10626 / (1 - 1 * z) * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) =
      10626 * ((1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h0]; ring
  have e1 : -40480 / (1 - 21 / 20 * z) * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) =
      -40480 * ((1 - 1 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h1]; ring
  have e2 : 57960 / (1 - 11 / 10 * z) * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) =
      57960 * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h2]; ring
  have e3 : -36960 / (1 - 23 / 20 * z) * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) =
      -36960 * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 6 / 5 * z)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h3]; ring
  have e4 : 8855 / (1 - 6 / 5 * z) * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z) * (1 - 6 / 5 * z)) =
      8855 * ((1 - 1 * z) * (1 - 21 / 20 * z) * (1 - 11 / 10 * z) * (1 - 23 / 20 * z)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h4]; ring
  rw [e0, e1, e2, e3, e4]
  ring

/-! ## Elementary Derivative Nonnegativity Helper -/

private lemma nonneg_of_deriv_nonneg_zero {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h0 : f 0 = 0) (hf : ∀ t ∈ Icc 0 x, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc 0 x, 0 ≤ f' t) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t (interior_subset ht)).deriv]
      exact hd t (interior_subset ht)
  have := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  linarith

/-! ## Trigonometric Identities for `arccos`, `arctan`, and `wedgeSurfaceLower` -/

/-- For every real `u`, `arccos (u / √(1 + u²)) = π / 2 - arctan u`. -/
lemma arccos_div_sqrt_one_add_sq (u : ℝ) :
    Real.arccos (u / √(1 + u ^ 2)) = Real.pi / 2 - Real.arctan u := by
  have hlt1 := Real.neg_pi_div_two_lt_arctan u
  have hlt2 := Real.arctan_lt_pi_div_two u
  have hcos : Real.cos (Real.pi / 2 - Real.arctan u) = u / √(1 + u ^ 2) := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
  rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]

/-- Half-angle identity for `arctan`: `arctan u = 2 * arctan (u / (1 + √(1 + u²)))`. -/
lemma arctan_eq_two_mul_arctan_half (u : ℝ) :
    Real.arctan u = 2 * Real.arctan (u / (1 + √(1 + u ^ 2))) := by
  set v := u / (1 + √(1 + u ^ 2))
  have hs_pos : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < 1 + √(1 + u ^ 2) := by linarith
  have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hv_lt_one : |v| < 1 := by
    rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
    have h1 : |u| = √(u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
    have h2 : √(u ^ 2) ≤ √(1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hv_atan_abs : |Real.arctan v| < Real.pi / 4 := by
    have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
    rw [abs_lt] at hv_lt_one ⊢
    constructor
    · calc -(Real.pi / 4) = Real.arctan (-1) := by rw [Real.arctan_neg, h1]
        _ < Real.arctan v := Real.arctan_strictMono hv_lt_one.1
    · calc Real.arctan v < Real.arctan 1 := Real.arctan_strictMono hv_lt_one.2
        _ = Real.pi / 4 := h1
  have h2atan : -(Real.pi / 2) < 2 * Real.arctan v ∧ 2 * Real.arctan v < Real.pi / 2 := by
    rw [abs_lt] at hv_atan_abs
    constructor <;> linarith
  have htan : Real.tan (2 * Real.arctan v) = u := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul,
      Real.sin_arctan, Real.cos_arctan]
    have hv1 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hvne : √(1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcos2_ne : 2 * (1 / √(1 + v ^ 2)) ^ 2 - 1 ≠ 0 := by
      have hv_sq : v ^ 2 < 1 := by nlinarith [abs_lt.mp hv_lt_one]
      intro hzero
      have hmul : (2 * (1 / √(1 + v ^ 2)) ^ 2 - 1) * (1 + v ^ 2) = 0 := by
        rw [hzero, zero_mul]
      have hcalc : (2 * (1 / √(1 + v ^ 2)) ^ 2 - 1) * (1 + v ^ 2) = 1 - v ^ 2 := by
        field_simp [hvne]
        nlinarith [hv1]
      linarith
    have hstep :
        2 * (v / √(1 + v ^ 2)) * (1 / √(1 + v ^ 2)) / (2 * (1 / √(1 + v ^ 2)) ^ 2 - 1) =
        2 * v / (1 - v ^ 2) := by
      have hv_sq : v ^ 2 < 1 := by nlinarith [abs_lt.mp hv_lt_one]
      have h1mv2_ne : 1 - v ^ 2 ≠ 0 := by linarith
      rw [div_eq_div_iff hcos2_ne h1mv2_ne]
      field_simp [hvne]
      rw [hv1]
      ring
    rw [hstep]
    have hv_sq : v ^ 2 < 1 := by nlinarith [abs_lt.mp hv_lt_one]
    have h1mv2 : 1 - v ^ 2 ≠ 0 := by linarith
    rw [div_eq_iff h1mv2]
    dsimp only [v]
    field_simp [hden_pos.ne']
    ring_nf
    rw [hsq]
    ring
  rw [← htan, Real.arctan_tan h2atan.1 h2atan.2]

/-- Exact `arctan` representation of the regular-tetrahedron dihedral angle:
`dihedralTheta = 2 * arctan (1 / √2)`. -/
lemma dihedralTheta_eq_two_arctan :
    dihedralTheta = 2 * Real.arctan (1 / √2) := by
  unfold dihedralTheta
  set φ := Real.arctan (1 / √2)
  have hφ_pos : 0 < φ := Real.arctan_pos.mpr (by positivity)
  have hφ_lt : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos : Real.cos (2 * φ) = 1 / 3 := by
    rw [Real.cos_two_mul, Real.cos_arctan]
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : √(1 + (1 / √2 : ℝ) ^ 2) ^ 2 = 3 / 2 := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      rw [h2]
      norm_num
    calc 2 * (1 / √(1 + (1 / √2) ^ 2)) ^ 2 - 1
        = 2 / (√(1 + (1 / √2) ^ 2) ^ 2) - 1 := by ring
      _ = 2 / (3 / 2) - 1 := by rw [hsq]
      _ = 1 / 3 := by norm_num
  rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]

lemma dihedralAlpha_eq_arctan_div_pi :
    dihedralAlpha = Real.arctan (1 / √2) / Real.pi := by
  unfold dihedralAlpha
  rw [dihedralTheta_eq_two_arctan]
  ring

/-- Pure `arctan` representation of `wedgeSurfaceLower r` for `r ∈ [0, 1)`. -/
lemma wedgeSurfaceLower_eq_arctan {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    wedgeSurfaceLower r =
      (Real.arctan √((1 - r ^ 2) / 2) -
        r / √3 * (Real.pi / 2 - Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2))))) / Real.pi := by
  unfold wedgeSurfaceLower
  rcases hr0.eq_or_lt with rfl | hrpos
  · simp [dihedralAlpha_eq_arctan_div_pi]
  · have hn0 : ¬ r ≤ 0 := not_le.mpr hrpos
    have hn1 : ¬ 1 ≤ r := not_le.mpr hr1
    simp only [hn0, hn1, ↓reduceIte]
    congr 3
    set u := √(2 * r ^ 2 / (3 * (1 - r ^ 2)))
    have h1mr : 0 < 1 - r ^ 2 := by nlinarith
    have hu_sq : u ^ 2 = 2 * r ^ 2 / (3 * (1 - r ^ 2)) :=
      Real.sq_sqrt (div_nonneg (by positivity) (by positivity))
    have harg : √2 * r / √(3 - r ^ 2) = u / √(1 + u ^ 2) := by
      have h3mr : 0 < 3 - r ^ 2 := by nlinarith
      have h_lhs_pos : 0 ≤ √2 * r / √(3 - r ^ 2) := by positivity
      have h_rhs_pos : 0 ≤ u / √(1 + u ^ 2) := by
        have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
        positivity
      rw [← Real.sqrt_sq h_lhs_pos, ← Real.sqrt_sq h_rhs_pos]
      congr 1
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt h3mr.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + u ^ 2), hu_sq]
      field_simp [h1mr.ne', h3mr.ne']
      ring
    rw [harg, arccos_div_sqrt_one_add_sq]

/-! ## Polynomial Bounds on `Real.arctan` -/

/-- Degree-11 lower Taylor polynomial for `arctan v` (`v ≥ 0`). -/
noncomputable def arctanPolyLo (v : ℝ) : ℝ :=
  v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9 - v ^ 11 / 11

/-- Degree-13 upper Taylor polynomial for `arctan v` (`v ≥ 0`). -/
noncomputable def arctanPolyHi (v : ℝ) : ℝ :=
  v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9 - v ^ 11 / 11 + v ^ 13 / 13

lemma arctanPolyLo_le_arctan {v : ℝ} (hv : 0 ≤ v) :
    arctanPolyLo v ≤ Real.arctan v := by
  have h := nonneg_of_deriv_nonneg_zero
    (f := fun t => Real.arctan t - arctanPolyLo t)
    (f' := fun t => t ^ 12 / (1 + t ^ 2))
    hv
    (by simp [arctanPolyLo])
    (fun t _ => by
      unfold arctanPolyLo
      have hd : HasDerivAt
          (fun t : ℝ => Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11))
          (1 / (1 + t ^ 2) - (1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5 - 7 * t ^ 6 / 7 + 9 * t ^ 8 / 9 - 11 * t ^ 10 / 11))
          t := by
        refine (Real.hasDerivAt_arctan t).sub ?_
        refine ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub
          ((hasDerivAt_pow 7 t).div_const 7)).add
          ((hasDerivAt_pow 9 t).div_const 9)).sub
          ((hasDerivAt_pow 11 t).div_const 11)).congr_deriv ?_
        norm_num
      refine hd.congr_deriv ?_
      have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hden]
      ring)
    (fun t _ => by positivity)
  linarith

lemma arctan_le_arctanPolyHi {v : ℝ} (hv : 0 ≤ v) :
    Real.arctan v ≤ arctanPolyHi v := by
  have h := nonneg_of_deriv_nonneg_zero
    (f := fun t => arctanPolyHi t - Real.arctan t)
    (f' := fun t => t ^ 14 / (1 + t ^ 2))
    hv
    (by simp [arctanPolyHi])
    (fun t _ => by
      unfold arctanPolyHi
      have hd : HasDerivAt
          (fun t : ℝ => (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 + t ^ 13 / 13) - Real.arctan t)
          ((1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5 - 7 * t ^ 6 / 7 + 9 * t ^ 8 / 9 - 11 * t ^ 10 / 11 + 13 * t ^ 12 / 13) - 1 / (1 + t ^ 2))
          t := by
        refine (?_ : HasDerivAt _ _ t).sub (Real.hasDerivAt_arctan t)
        refine (((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub
          ((hasDerivAt_pow 7 t).div_const 7)).add
          ((hasDerivAt_pow 9 t).div_const 9)).sub
          ((hasDerivAt_pow 11 t).div_const 11)).add
          ((hasDerivAt_pow 13 t).div_const 13)).congr_deriv ?_
        norm_num
      refine hd.congr_deriv ?_
      have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hden]
      ring)
    (fun t _ => by positivity)
  linarith

lemma monotoneOn_arctanPolyLo : MonotoneOn arctanPolyLo (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · unfold arctanPolyLo; fun_prop
  · intro t _
    unfold arctanPolyLo
    fun_prop
  · intro t ht
    have ht_mem : t ∈ Icc 0 1 := interior_subset ht
    have hd : HasDerivAt arctanPolyLo ((1 - t ^ 2) * (1 + t ^ 4 + t ^ 8)) t := by
      unfold arctanPolyLo
      refine ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub
        ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)).sub
        ((hasDerivAt_pow 11 t).div_const 11)).congr_deriv ?_
      norm_num
      ring
    rw [hd.deriv]
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
    have h2 : 0 ≤ 1 + t ^ 4 + t ^ 8 := by positivity
    exact mul_nonneg h1 h2

lemma monotone_arctanPolyHi : Monotone arctanPolyHi := by
  refine monotone_of_deriv_nonneg ?_ ?_
  · unfold arctanPolyHi; fun_prop
  · intro t
    have hd : HasDerivAt arctanPolyHi
        ((1 - t ^ 2 / 2) ^ 2 + 3 / 4 * t ^ 4 * (1 - 2 / 3 * t ^ 2) ^ 2 +
          2 / 3 * t ^ 8 * (1 - 3 / 4 * t ^ 2) ^ 2 + 5 / 8 * t ^ 12) t := by
      unfold arctanPolyHi
      refine (((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub
        ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)).sub
        ((hasDerivAt_pow 11 t).div_const 11)).add
        ((hasDerivAt_pow 13 t).div_const 13)).congr_deriv ?_
      norm_num
      ring
    rw [hd.deriv]
    positivity

/-- Half-angle rational lower witness for `arctan √q`. -/
lemma arctan_sqrt_ge_of_witness {q u s v : ℝ}
    (hu0 : 0 ≤ u) (hu : u ^ 2 ≤ q)
    (hs0 : 0 ≤ s) (hs : 1 + u ^ 2 ≤ s ^ 2)
    (hv0 : 0 ≤ v) (_hv1 : v ≤ 1) (hv : v * (1 + s) ≤ u) :
    2 * arctanPolyLo v ≤ Real.arctan √q := by
  have hq0 : 0 ≤ q := le_trans (sq_nonneg u) hu
  have h_u_le : u ≤ √q := by
    rw [← Real.sqrt_sq hu0]
    exact Real.sqrt_le_sqrt hu
  have h_s_ge : √(1 + u ^ 2) ≤ s := by
    rw [← Real.sqrt_sq hs0]
    exact Real.sqrt_le_sqrt hs
  have h_half_mono : u / (1 + √(1 + u ^ 2)) ≤ √q / (1 + √(1 + √q ^ 2)) := by
    by_cases hu_zero : u = 0
    · subst hu_zero
      simp only [zero_div]
      positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
      have hq_pos : 0 < √q := lt_of_lt_of_le hu_pos h_u_le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : u * √(1 + √q ^ 2) ≤ √q * √(1 + u ^ 2) := by
        nth_rw 1 [← Real.sqrt_sq hu0]
        rw [← Real.sqrt_mul (sq_nonneg u)]
        nth_rw 2 [← Real.sqrt_sq hq_pos.le]
        rw [← Real.sqrt_mul (sq_nonneg √q)]
        refine Real.sqrt_le_sqrt ?_
        nlinarith [Real.sq_sqrt hq0]
      linarith
  have hv_le_half : v ≤ √q / (1 + √(1 + √q ^ 2)) := by
    have hv_le_u : v ≤ u / (1 + s) := (le_div_iff₀ (by linarith)).mpr hv
    have h_us : u / (1 + s) ≤ u / (1 + √(1 + u ^ 2)) := by
      gcongr
    exact hv_le_u.trans (h_us.trans h_half_mono)
  rw [arctan_eq_two_mul_arctan_half √q]
  have h1 := arctanPolyLo_le_arctan hv0
  have h2 := Real.arctan_strictMono.monotone hv_le_half
  linarith

/-- Half-angle rational upper witness for `arctan √q`. -/
lemma arctan_sqrt_le_of_witness {q u s v : ℝ}
    (hq0 : 0 ≤ q) (hu0 : 0 ≤ u) (hu : q ≤ u ^ 2)
    (hs0 : 0 ≤ s) (hs : s ^ 2 ≤ 1 + u ^ 2)
    (hv : u ≤ v * (1 + s)) :
    Real.arctan √q ≤ 2 * arctanPolyHi v := by
  have h_q_le : √q ≤ u := by
    rw [← Real.sqrt_sq hu0]
    exact Real.sqrt_le_sqrt hu
  have h_s_le : s ≤ √(1 + u ^ 2) := by
    rw [← Real.sqrt_sq hs0]
    exact Real.sqrt_le_sqrt hs
  have h_half_le : √q / (1 + √(1 + √q ^ 2)) ≤ v := by
    by_cases hq_zero : √q = 0
    · rw [hq_zero, zero_div]
      have : 0 ≤ v * (1 + s) := le_trans hu0 hv
      nlinarith
    · have hq_pos : 0 < √q := lt_of_le_of_ne (Real.sqrt_nonneg q) (Ne.symm hq_zero)
      have hstep1 : √q / (1 + √(1 + √q ^ 2)) ≤ u / (1 + √(1 + u ^ 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : √q * √(1 + u ^ 2) ≤ u * √(1 + √q ^ 2) := by
          nth_rw 1 [← Real.sqrt_sq hq_pos.le]
          rw [← Real.sqrt_mul (sq_nonneg √q)]
          nth_rw 2 [← Real.sqrt_sq hu0]
          rw [← Real.sqrt_mul (sq_nonneg u)]
          refine Real.sqrt_le_sqrt ?_
          nlinarith [Real.sq_sqrt hq0]
        linarith
      have hstep2 : u / (1 + √(1 + u ^ 2)) ≤ u / (1 + s) :=
        div_le_div_of_nonneg_left hu0 (by linarith) (by linarith)
      have hstep3 : u / (1 + s) ≤ v := (div_le_iff₀ (by linarith)).mpr hv
      exact hstep1.trans (hstep2.trans hstep3)
  have hv0 : 0 ≤ v := le_trans (by positivity) h_half_le
  rw [arctan_eq_two_mul_arctan_half √q]
  have h1 := Real.arctan_strictMono.monotone h_half_le
  have h2 := arctan_le_arctanPolyHi hv0
  linarith

/-! ## Monotonicity of `wedgeSurfaceLower`, Cap Bounds, and Multi-Radius Error Bounds -/

lemma antitone_wedgeSurfaceLower : Antitone wedgeSurfaceLower := by
  let g₀ : ℝ → ℝ := fun r =>
    (Real.arctan √((1 - r ^ 2) / 2) -
      r / √3 * Real.arccos (√2 * r / √(3 - r ^ 2))) / Real.pi
  have hg₀_zero : g₀ 0 = dihedralAlpha := by
    simp [g₀, dihedralAlpha_eq_arctan_div_pi]
  have hg₀_one : g₀ 1 = 0 := by
    have h2 : √2 * (1 : ℝ) / √(3 - (1 : ℝ) ^ 2) = 1 := by
      have h31 : (3 : ℝ) - 1 ^ 2 = 2 := by norm_num
      rw [h31, mul_one, div_self (Real.sqrt_pos.mpr (by norm_num)).ne']
    dsimp only [g₀]
    rw [h2, Real.arccos_one]
    norm_num
  have hg₀_eq : ∀ r ∈ Icc (0 : ℝ) 1, wedgeSurfaceLower r = g₀ r := by
    intro r hr
    unfold wedgeSurfaceLower
    rcases hr.1.eq_or_lt with rfl | hr0
    · simp [hg₀_zero]
    · rcases hr.2.eq_or_lt with rfl | hr1
      · simp [hg₀_one]
      · have hn0 : ¬ r ≤ 0 := not_le.mpr hr0
        have hn1 : ¬ 1 ≤ r := not_le.mpr hr1
        simp only [hn0, hn1, ↓reduceIte]
        rfl
  have hg₀_cont : ContinuousOn g₀ (Icc 0 1) := by
    dsimp only [g₀]
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub ?_ ?_
    · refine Real.continuous_arctan.comp_continuousOn ?_
      refine Real.continuous_sqrt.comp_continuousOn ?_
      fun_prop
    · refine ContinuousOn.mul (by fun_prop) ?_
      refine Real.continuous_arccos.comp_continuousOn ?_
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine Real.continuous_sqrt.comp_continuousOn (by fun_prop)
      · intro r hr
        exact (Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])).ne'
  have hg₀_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g₀
        (-(Real.pi / 2 - Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2)))) / (√3 * Real.pi)) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have h1mr : 0 < 1 - r ^ 2 := by nlinarith
    let g : ℝ → ℝ := fun t =>
      (Real.arctan √((1 - t ^ 2) / 2) -
        t / √3 * (Real.pi / 2 - Real.arctan (√2 * t / √(3 * (1 - t ^ 2))))) / Real.pi
    have h_ev : g₀ =ᶠ[nhds r] g := by
      filter_upwards [Ioo_mem_nhds hr0 hr1] with t ht
      have h1 : g₀ t = wedgeSurfaceLower t := (hg₀_eq t ⟨ht.1.le, ht.2.le⟩).symm
      rw [h1, wedgeSurfaceLower_eq_arctan ht.1.le ht.2]
      dsimp only [g]
      have hsq : √(2 * t ^ 2 / (3 * (1 - t ^ 2))) = √2 * t / √(3 * (1 - t ^ 2)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq ht.1.le]
      rw [hsq]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev
    have hd_q1 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / 2) ((0 - 2 * r ^ 1) / 2) r := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - (2 : ℕ) * r ^ (2 - 1)) r :=
        (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
      simpa using hsub.div_const 2
    have hd1 := (hd_q1.sqrt (by positivity)).arctan
    have hd_num : HasDerivAt (fun t : ℝ => √2 * t) (√2 * 1) r := by
      simpa using (hasDerivAt_id' r).const_mul √2
    have hd_den_sq : HasDerivAt (fun t : ℝ => 3 * (1 - t ^ 2)) (3 * (0 - 2 * r ^ 1)) r := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - (2 : ℕ) * r ^ (2 - 1)) r :=
        (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
      simpa using hsub.const_mul 3
    have hd_inner := hd_num.div (hd_den_sq.sqrt (by positivity))
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd_tr : HasDerivAt (fun t : ℝ => t / √3) (1 / √3) r := by
      simpa using (hasDerivAt_id' r).div_const √3
    have hd_sub := (hasDerivAt_const r (Real.pi / 2)).sub hd_inner.arctan
    have hd2 := hd_tr.mul hd_sub
    have hd_all : HasDerivAt g _ r := (hd1.sub hd2).div_const Real.pi
    refine hd_all.congr_deriv ?_
    dsimp only [Pi.sub_apply, Pi.div_apply]
    have hsq_eq : √(2 * r ^ 2 / (3 * (1 - r ^ 2))) = √2 * r / √(3 * (1 - r ^ 2)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hr0.le]
    rw [hsq_eq]
    have hs1 : √((1 - r ^ 2) / 2) = √(1 - r ^ 2) / √2 := Real.sqrt_div h1mr.le 2
    have hs2 : √(3 * (1 - r ^ 2)) = √3 * √(1 - r ^ 2) := Real.sqrt_mul (by norm_num) _
    rw [hs1, hs2]
    set s2 := (√2 : ℝ)
    set s3 := (√3 : ℝ)
    set sm := √(1 - r ^ 2)
    set A := Real.arctan (s2 * r / (s3 * sm))
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsm_sq : sm ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1mr.le
    have h_pi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h_s2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h_s3_ne : s3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h_sm_ne : sm ≠ 0 := (Real.sqrt_pos.mpr h1mr).ne'
    have hd1_val :
        1 / (1 + (sm / s2) ^ 2) * ((0 - 2 * r ^ 1) / 2 / (2 * (sm / s2))) =
        -(s2 * r) / (sm * (3 - r ^ 2)) := by
      have h3mr_ne : 3 - r ^ 2 ≠ 0 := by linarith
      have hden1 : 1 + (sm / s2) ^ 2 ≠ 0 := by positivity
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (mul_ne_zero h_sm_ne h3mr_ne)]
      field_simp [h_s2_ne, h_sm_ne, h3mr_ne, hden1]
      ring_nf
      rw [hs2_sq, hsm_sq]
      ring
    have hd_in_val :
        1 / s3 * (Real.pi / 2 - A) +
          r / s3 * (0 - 1 / (1 + (s2 * r / (s3 * sm)) ^ 2) *
            ((s2 * 1 * (s3 * sm) - s2 * r * (3 * (0 - 2 * r ^ 1) / (2 * (s3 * sm)))) /
              (s3 * sm) ^ 2)) =
        (Real.pi / 2 - A) / s3 - (s2 * r) / (sm * (3 - r ^ 2)) := by
      have h3mr_ne : 3 - r ^ 2 ≠ 0 := by linarith
      have hden2 : 1 + (s2 * r / (s3 * sm)) ^ 2 ≠ 0 := by positivity
      have hcore :
          1 / (1 + (s2 * r / (s3 * sm)) ^ 2) *
            ((s2 * 1 * (s3 * sm) - s2 * r * (3 * (0 - 2 * r ^ 1) / (2 * (s3 * sm)))) /
              (s3 * sm) ^ 2) =
          (s2 * s3) / (sm * (3 - r ^ 2)) := by
        field_simp [h_s2_ne, h_s3_ne, h_sm_ne, h3mr_ne, hden2]
        have hs3_4 : s3 ^ 4 = 9 := by linear_combination (s3 ^ 2 + 3) * hs3_sq
        ring_nf
        rw [hs3_4, hs2_sq, hs3_sq, hsm_sq]
        ring
      rw [hcore]
      field_simp [h_s3_ne, h_sm_ne, h3mr_ne]
      ring
    rw [hd1_val, hd_in_val]
    field_simp [h_pi_ne, h_s3_ne]
    ring
  have hg₀_anti : AntitoneOn g₀ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg₀_cont ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (hg₀_deriv r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hg₀_deriv r hr).deriv]
      have hlt : Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2))) < Real.pi / 2 :=
        Real.arctan_lt_pi_div_two _
      have hnum : -(Real.pi / 2 - Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2)))) ≤ 0 := by
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  intro a b hab
  by_cases ha0 : a ≤ 0
  · have hwa : wedgeSurfaceLower a = g₀ 0 := by
      unfold wedgeSurfaceLower
      simp only [ha0, ↓reduceIte, hg₀_zero]
    rw [hwa]
    by_cases hb0 : b ≤ 0
    · unfold wedgeSurfaceLower
      simp only [hb0, ↓reduceIte, hg₀_zero, le_rfl]
    · by_cases hb1 : 1 ≤ b
      · have hwb : wedgeSurfaceLower b = g₀ 1 := by
          unfold wedgeSurfaceLower
          simp only [hb0, hb1, ↓reduceIte, hg₀_one]
        rw [hwb]
        exact hg₀_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
      · push Not at hb0 hb1
        rw [hg₀_eq b ⟨hb0.le, hb1.le⟩]
        exact hg₀_anti ⟨le_rfl, by norm_num⟩ ⟨hb0.le, hb1.le⟩ hb0.le
  · push Not at ha0
    by_cases ha1 : 1 ≤ a
    · have hwa : wedgeSurfaceLower a = 0 := by
        unfold wedgeSurfaceLower
        have hn0 : ¬ a ≤ 0 := not_le.mpr ha0
        simp only [hn0, ha1, ↓reduceIte]
      have hb1 : 1 ≤ b := le_trans ha1 hab
      have hwb : wedgeSurfaceLower b = 0 := by
        unfold wedgeSurfaceLower
        have hnb0 : ¬ b ≤ 0 := not_le.mpr (lt_of_lt_of_le ha0 hab)
        simp only [hnb0, hb1, ↓reduceIte]
      rw [hwa, hwb]
    · push Not at ha1
      rw [hg₀_eq a ⟨ha0.le, ha1.le⟩]
      by_cases hb1 : 1 ≤ b
      · have hwb : wedgeSurfaceLower b = g₀ 1 := by
          unfold wedgeSurfaceLower
          have hnb0 : ¬ b ≤ 0 := not_le.mpr (lt_of_lt_of_le ha0 hab)
          simp only [hnb0, hb1, ↓reduceIte, hg₀_one]
        rw [hwb]
        exact hg₀_anti ⟨ha0.le, ha1.le⟩ ⟨by norm_num, le_rfl⟩ ha1.le
      · push Not at hb1
        rw [hg₀_eq b ⟨(lt_of_lt_of_le ha0 hab).le, hb1.le⟩]
        exact hg₀_anti ⟨ha0.le, ha1.le⟩ ⟨(lt_of_lt_of_le ha0 hab).le, hb1.le⟩ hab

lemma wedgeSurfaceLower_nonneg (r : ℝ) : 0 ≤ wedgeSurfaceLower r := by
  by_cases hr : r ≤ 1
  · have h1 : wedgeSurfaceLower 1 = 0 := by simp [wedgeSurfaceLower]
    rw [← h1]
    exact antitone_wedgeSurfaceLower hr
  · push Not at hr
    unfold wedgeSurfaceLower
    have hn0 : ¬ r ≤ 0 := by linarith
    simp only [hn0, hr.le, ↓reduceIte, le_rfl]

lemma antitoneOn_capSurfaceLower : AntitoneOn capSurfaceLower (Ici 0) := by
  intro a _ b _ hab
  unfold capSurfaceLower
  split_ifs <;> linarith

lemma antitoneOn_capVolumeLower : AntitoneOn capVolumeLower (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  unfold capVolumeLower
  by_cases hb1 : 1 ≤ b
  · simp only [hb1, ↓reduceIte]
    by_cases ha1 : 1 ≤ a
    · simp only [ha1, ↓reduceIte, le_rfl]
    · simp only [ha1, ↓reduceIte]
      nlinarith [sq_nonneg (1 - a)]
  · have ha1 : ¬ 1 ≤ a := by linarith
    simp only [hb1, ha1, ↓reduceIte]
    push Not at hb1 ha1
    have h1' : a ^ 2 + a * b + b ^ 2 < 3 := by nlinarith
    have h2' : (1 - a) ^ 2 * (2 + a) - (1 - b) ^ 2 * (2 + b) =
        (b - a) * (3 - (a ^ 2 + a * b + b ^ 2)) := by ring
    nlinarith

lemma monotoneOn_secondDerivBound {L : ℝ} (hL : 0 < L) :
    MonotoneOn (secondDerivBound L) (Ico 0 (1 / L)) := by
  intro a ha b hb hab
  unfold secondDerivBound
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have hLb : L * b < 1 := (lt_div_iff₀' hL).mp hb.2
  have hLa : L * a ≤ L * b := mul_le_mul_of_nonneg_left hab hL.le
  have hLa0 : 0 ≤ L * a := mul_nonneg hL.le ha0
  have h1mLb : 0 < 1 - (L * b) ^ 2 := by nlinarith
  have h1mLa : 0 < 1 - (L * a) ^ 2 := by nlinarith
  have h_sqrt : √(1 - (L * b) ^ 2) ≤ √(1 - (L * a) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h_inv : 1 / √(1 - (L * a) ^ 2) ≤ 1 / √(1 - (L * b) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr h1mLb) h_sqrt
  have h_inv_ge1 : 1 ≤ 1 / √(1 - (L * a) ^ 2) := by
    rw [one_le_div (Real.sqrt_pos.mpr h1mLa)]
    calc √(1 - (L * a) ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  have h_sig : 0 ≤ dihedralSigma := by unfold dihedralSigma; positivity
  have h_pi : 0 < Real.pi := Real.pi_pos
  have h_inner_nonneg :
      0 ≤ dihedralSigma + 2 * (1 / √(1 - (L * a) ^ 2) - 1) +
        L * a * (Real.pi / 2 + 2 * (L * a)) := by
    have : 0 ≤ L * a * (Real.pi / 2 + 2 * (L * a)) := by positivity
    linarith
  have h_inner_le :
      dihedralSigma + 2 * (1 / √(1 - (L * a) ^ 2) - 1) + L * a * (Real.pi / 2 + 2 * (L * a)) ≤
      dihedralSigma + 2 * (1 / √(1 - (L * b) ^ 2) - 1) + L * b * (Real.pi / 2 + 2 * (L * b)) := by
    have hpoly : L * a * (Real.pi / 2 + 2 * (L * a)) ≤ L * b * (Real.pi / 2 + 2 * (L * b)) := by
      nlinarith
    linarith
  have h_outer : 3 * a ^ 2 / (2 * Real.pi) ≤ 3 * b ^ 2 / (2 * Real.pi) := by
    gcongr
  exact mul_le_mul h_outer h_inner_le h_inner_nonneg (by positivity)

lemma monotoneOn_fiveRadiiMomentError :
    MonotoneOn fiveRadiiMomentError (Ico 0 (5 / 6)) := by
  intro a ha b hb hab
  unfold fiveRadiiMomentError
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have hb_lt : b < 5 / 6 := hb.2
  have hp_pos : ∀ j : Fin 5, 0 < fiveRadiiNodes j := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  have hp_le : ∀ j : Fin 5, fiveRadiiNodes j ≤ 6 / 5 := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  have h1mb_pos : ∀ j : Fin 5, 0 < 1 - b * fiveRadiiNodes j := by
    intro j; nlinarith [hp_pos j, hp_le j]
  have h1ma_pos : ∀ j : Fin 5, 0 < 1 - a * fiveRadiiNodes j := by
    intro j; nlinarith [hp_pos j, hp_le j]
  have h_prod_le_aux : ∀ (f g : Fin 5 → ℝ),
      (∀ j, 0 ≤ f j) → (∀ j, f j ≤ g j) → (∏ j : Fin 5, f j) ≤ (∏ j : Fin 5, g j) := by
    intro f g hf hg
    simp only [Fin.prod_univ_five]
    have h01 : f 0 * f 1 ≤ g 0 * g 1 := mul_le_mul (hg 0) (hg 1) (hf 1) (le_trans (hf 0) (hg 0))
    have h012 : f 0 * f 1 * f 2 ≤ g 0 * g 1 * g 2 :=
      mul_le_mul h01 (hg 2) (hf 2) (le_trans (mul_nonneg (hf 0) (hf 1)) h01)
    have h0123 : f 0 * f 1 * f 2 * f 3 ≤ g 0 * g 1 * g 2 * g 3 :=
      mul_le_mul h012 (hg 3) (hf 3) (le_trans (mul_nonneg (mul_nonneg (hf 0) (hf 1)) (hf 2)) h012)
    exact mul_le_mul h0123 (hg 4) (hf 4)
      (le_trans (mul_nonneg (mul_nonneg (mul_nonneg (hf 0) (hf 1)) (hf 2)) (hf 3)) h0123)
  have h_prod_minus_le :
      (∏ j : Fin 5, (1 - b * fiveRadiiNodes j)) ≤
      (∏ j : Fin 5, (1 - a * fiveRadiiNodes j)) :=
    h_prod_le_aux _ _ (fun j => (h1mb_pos j).le) (fun j => by nlinarith [hp_pos j])
  have h_prod_minus_pos : 0 < ∏ j : Fin 5, (1 - b * fiveRadiiNodes j) :=
    Finset.prod_pos fun j _ => h1mb_pos j
  have h_prod_plus_le :
      (∏ j : Fin 5, (1 + a * fiveRadiiNodes j)) ≤
      (∏ j : Fin 5, (1 + b * fiveRadiiNodes j)) :=
    h_prod_le_aux _ _ (fun j => by nlinarith [hp_pos j]) (fun j => by nlinarith [hp_pos j])
  have h_prod_plus_pos : 0 < ∏ j : Fin 5, (1 + a * fiveRadiiNodes j) :=
    Finset.prod_pos fun j _ => by nlinarith [hp_pos j]
  have h_inv_minus :
      1 / (∏ j : Fin 5, (1 - a * fiveRadiiNodes j)) ≤
      1 / (∏ j : Fin 5, (1 - b * fiveRadiiNodes j)) :=
    div_le_div_of_nonneg_left (by norm_num) h_prod_minus_pos h_prod_minus_le
  have h_inv_plus :
      1 / (∏ j : Fin 5, (1 + b * fiveRadiiNodes j)) ≤
      1 / (∏ j : Fin 5, (1 + a * fiveRadiiNodes j)) :=
    div_le_div_of_nonneg_left (by norm_num) h_prod_plus_pos h_prod_plus_le
  have h_diff_nonneg :
      0 ≤ 1 / (∏ j : Fin 5, (1 - a * fiveRadiiNodes j)) -
          1 / (∏ j : Fin 5, (1 + a * fiveRadiiNodes j)) := by
    have h_le : (∏ j : Fin 5, (1 - a * fiveRadiiNodes j)) ≤
        (∏ j : Fin 5, (1 + a * fiveRadiiNodes j)) :=
      h_prod_le_aux _ _ (fun j => (h1ma_pos j).le) (fun j => by nlinarith [hp_pos j])
    have hpos : 0 < ∏ j : Fin 5, (1 - a * fiveRadiiNodes j) :=
      Finset.prod_pos fun j _ => h1ma_pos j
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hpos h_le
    linarith
  have h_pprod_pos : 0 ≤ ∏ j : Fin 5, fiveRadiiNodes j :=
    (Finset.prod_pos fun j _ => hp_pos j).le
  have h_pi : 0 < Real.pi := Real.pi_pos
  have h_pref_le :
      a ^ 5 * (∏ j : Fin 5, fiveRadiiNodes j) / (64 * Real.pi) ≤
      b ^ 5 * (∏ j : Fin 5, fiveRadiiNodes j) / (64 * Real.pi) := by
    gcongr
  exact mul_le_mul h_pref_le (by linarith) h_diff_nonneg (by positivity)

/-- Rational witness certificate for `aLo ≤ wedgeSurfaceLower r` (`0 < r < 1`). -/
lemma wedgeSurfaceLower_ge_of_witness {r u₁ s₁ v₁ u₂ s₂ v₂ s₃ aLo : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hu₁0 : 0 ≤ u₁) (hu₁ : u₁ ^ 2 ≤ (1 - r ^ 2) / 2)
    (hs₁0 : 0 ≤ s₁) (hs₁ : 1 + u₁ ^ 2 ≤ s₁ ^ 2)
    (hv₁0 : 0 ≤ v₁) (hv₁1 : v₁ ≤ 1) (hv₁ : v₁ * (1 + s₁) ≤ u₁)
    (hu₂0 : 0 ≤ u₂) (hu₂ : u₂ ^ 2 ≤ 2 * r ^ 2 / (3 * (1 - r ^ 2)))
    (hs₂0 : 0 ≤ s₂) (hs₂ : 1 + u₂ ^ 2 ≤ s₂ ^ 2)
    (hv₂0 : 0 ≤ v₂) (hv₂1 : v₂ ≤ 1) (hv₂ : v₂ * (1 + s₂) ≤ u₂)
    (hs₃0 : 0 < s₃) (hs₃ : s₃ ^ 2 ≤ 3)
    (haLo0 : 0 ≤ aLo)
    (hcalc : aLo * (3141593 / 1000000) ≤
      2 * arctanPolyLo v₁ - (r / s₃) * ((3141593 / 1000000) / 2 - 2 * arctanPolyLo v₂)) :
    aLo ≤ wedgeSurfaceLower r := by
  rw [wedgeSurfaceLower_eq_arctan hr0.le hr1]
  have hpi_lt : Real.pi < 3141593 / 1000000 := by
    have := Real.pi_lt_d6
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have ht1 : 2 * arctanPolyLo v₁ ≤ Real.arctan √((1 - r ^ 2) / 2) :=
    arctan_sqrt_ge_of_witness hu₁0 hu₁ hs₁0 hs₁ hv₁0 hv₁1 hv₁
  have ht2 : 2 * arctanPolyLo v₂ ≤ Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2))) :=
    arctan_sqrt_ge_of_witness hu₂0 hu₂ hs₂0 hs₂ hv₂0 hv₂1 hv₂
  have hs3_le : s₃ ≤ √3 := by
    rw [← Real.sqrt_sq hs₃0.le]
    exact Real.sqrt_le_sqrt hs₃
  have h_atan_lt : Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2))) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have h_sub_pos : 0 ≤ Real.pi / 2 - Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2))) := by linarith
  have h_rs3 : r / √3 ≤ r / s₃ := div_le_div_of_nonneg_left hr0.le hs₃0 hs3_le
  have h_prod : r / √3 * (Real.pi / 2 - Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2)))) ≤
      (r / s₃) * ((3141593 / 1000000) / 2 - 2 * arctanPolyLo v₂) := by
    refine mul_le_mul h_rs3 (by linarith) h_sub_pos (by positivity)
  rw [le_div_iff₀ hpi_pos]
  calc aLo * Real.pi ≤ aLo * (3141593 / 1000000) := by
        exact mul_le_mul_of_nonneg_left hpi_lt.le haLo0
    _ ≤ 2 * arctanPolyLo v₁ - (r / s₃) * ((3141593 / 1000000) / 2 - 2 * arctanPolyLo v₂) := hcalc
    _ ≤ Real.arctan √((1 - r ^ 2) / 2) -
          r / √3 * (Real.pi / 2 - Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2)))) := by
        linarith

/-! ## Clamping Identities at Radius `1` -/

lemma wedgeSurfaceLower_min_one (x : ℝ) : wedgeSurfaceLower (min x 1) = wedgeSurfaceLower x := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_left hx]
  · rw [min_eq_right hx]
    unfold wedgeSurfaceLower
    have h1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
    have hx0 : ¬ x ≤ 0 := by linarith
    simp only [h1, hx0, le_rfl, hx, ↓reduceIte]

lemma capSurfaceLower_min_one (x : ℝ) : capSurfaceLower (min x 1) = capSurfaceLower x := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_left hx]
  · rw [min_eq_right hx]; unfold capSurfaceLower; simp [hx]

lemma capVolumeLower_min_one (x : ℝ) : capVolumeLower (min x 1) = capVolumeLower x := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_left hx]
  · rw [min_eq_right hx]; unfold capVolumeLower; simp [hx]

/-! ## Rational Enclosures for Base Constants -/

lemma pi_gt_rat : (3141592 / 1000000 : ℝ) < Real.pi := by
  have := Real.pi_gt_d6; linarith

lemma pi_lt_rat : Real.pi < (3141593 / 1000000 : ℝ) := by
  have := Real.pi_lt_d6; linarith

lemma dihedralTheta_ge_rat : (615477 / 500000 : ℝ) ≤ dihedralTheta := by
  rw [dihedralTheta_eq_two_arctan]
  have h12 : (1 / √2 : ℝ) = √(1 / 2) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [h12]
  have h := arctan_sqrt_ge_of_witness (q := 1 / 2) (u := (353553 / 500000 : ℝ)) (s := (244949 / 200000 : ℝ)) (v := (79459 / 250000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : (615477 / 500000 : ℝ) ≤ 2 * (2 * arctanPolyLo (79459 / 250000 : ℝ)) := by
    unfold arctanPolyLo; norm_num
  linarith

lemma dihedralTheta_le_rat : dihedralTheta ≤ (1230963 / 1000000 : ℝ) := by
  rw [dihedralTheta_eq_two_arctan]
  have h12 : (1 / √2 : ℝ) = √(1 / 2) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [h12]
  have h := arctan_sqrt_le_of_witness (q := 1 / 2) (u := (707107 / 1000000 : ℝ)) (s := (153093 / 125000 : ℝ)) (v := (158919 / 500000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : 2 * (2 * arctanPolyHi (158919 / 500000 : ℝ)) ≤ (1230963 / 1000000 : ℝ) := by
    unfold arctanPolyHi; norm_num
  linarith

lemma dihedralAlpha_ge_rat : (24489 / 125000 : ℝ) ≤ dihedralAlpha := by
  unfold dihedralAlpha
  rw [le_div_iff₀ (by positivity)]
  have h1 := dihedralTheta_ge_rat; have h2 := pi_lt_rat; nlinarith

lemma dihedralAlpha_le_rat : dihedralAlpha ≤ (97957 / 500000 : ℝ) := by
  unfold dihedralAlpha
  rw [div_le_iff₀ (by positivity)]
  have h1 := dihedralTheta_le_rat; have h2 := pi_gt_rat; nlinarith

lemma dihedralSigma_le_rat : dihedralSigma ≤ (707107 / 750000 : ℝ) := by
  unfold dihedralSigma
  have hs : √8 ≤ (707107 / 250000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (707107 / 250000 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

lemma dihedralSigma_div_two_pi_ge_rat : (37513 / 250000 : ℝ) ≤ dihedralSigma / (2 * Real.pi) := by
  unfold dihedralSigma
  have hs : (2828427 / 1000000 : ℝ) ≤ √8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2828427 / 1000000 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have hpi := pi_lt_rat; nlinarith

lemma capVolumeLimit_le_rat : capVolumeLimit ≤ (163509 / 250000 : ℝ) := by
  unfold capVolumeLimit
  have h1 := dihedralAlpha_ge_rat; have h2 := dihedralSigma_div_two_pi_ge_rat; linarith

lemma vertexSolidFraction_ge_rat : (10967 / 250000 : ℝ) ≤ vertexSolidFraction := by
  unfold vertexSolidFraction
  rw [le_div_iff₀ (by positivity)]
  have h1 := dihedralTheta_ge_rat; have h2 := pi_lt_rat; nlinarith

/-! ## Helper Certificates for Distance and Curvature Bounds -/

lemma min_one_le_of_cube_mul_le {d r ρ ρLo T : ℝ}
    (_hd : 0 ≤ d) (hr0 : 0 < r) (hr1 : r < 1)
    (hρLo : 0 < ρLo) (hρ : ρLo ≤ ρ)
    (hdT : min d 1 ^ 3 * ρ ≤ T) (hTr : T ≤ r ^ 3 * ρLo) :
    d ≤ r := by
  have hm0 : 0 ≤ min d 1 := le_min _hd (by norm_num)
  have h1 : min d 1 ^ 3 * ρLo ≤ min d 1 ^ 3 * ρ := mul_le_mul_of_nonneg_left hρ (pow_nonneg hm0 3)
  have h3 : min d 1 ^ 3 ≤ r ^ 3 := le_of_mul_le_mul_right ((h1.trans hdT).trans hTr) hρLo
  have hmr : min d 1 ≤ r := by
    by_contra hlt; push Not at hlt
    have : r ^ 3 < min d 1 ^ 3 := by gcongr
    linarith
  have hlt1 : min d 1 < 1 := lt_of_le_of_lt hmr hr1
  have hd_lt1 : d < 1 := by
    by_contra hge; push Not at hge; rw [min_eq_right hge] at hlt1; linarith
  rwa [min_eq_left hd_lt1.le] at hmr

lemma min_one_le_of_cube_mul_le_clamped {d r ρ ρLo T : ℝ}
    (hd : 0 ≤ d) (_hr0 : 0 < r)
    (hρLo : 0 < ρLo) (hρ : ρLo ≤ ρ)
    (hdT : min d 1 ^ 3 * ρ ≤ T) (hTr : T ≤ r ^ 3 * ρLo) :
    min d 1 ≤ r := by
  have hm0 : 0 ≤ min d 1 := le_min hd (by norm_num)
  have h1 : min d 1 ^ 3 * ρLo ≤ min d 1 ^ 3 * ρ := mul_le_mul_of_nonneg_left hρ (pow_nonneg hm0 3)
  have h3 : min d 1 ^ 3 ≤ r ^ 3 := le_of_mul_le_mul_right ((h1.trans hdT).trans hTr) hρLo
  by_contra hlt; push Not at hlt
  have : r ^ 3 < min d 1 ^ 3 := by gcongr
  linarith

lemma secondDerivBound_le_of_witness {L e eHi s mHi : ℝ}
    (hL : 0 < L) (he0 : 0 ≤ e) (he : e ≤ eHi) (hLeHi : L * eHi < 1)
    (hs0 : 0 < s) (hs : s ^ 2 ≤ 1 - (L * eHi) ^ 2) (hmHi0 : 0 ≤ mHi)
    (hcalc : 3 * eHi ^ 2 * ((707107 / 750000 : ℝ) + 2 * (1 / s - 1) +
      (L * eHi) * ((3141593 / 1000000) / 2 + 2 * (L * eHi))) ≤ mHi * (2 * (3141592 / 1000000))) :
    secondDerivBound L e ≤ mHi := by
  have hmono : secondDerivBound L e ≤ secondDerivBound L eHi :=
    monotoneOn_secondDerivBound hL ⟨he0, (lt_div_iff₀' hL).mpr (by nlinarith)⟩
      ⟨le_trans he0 he, (lt_div_iff₀' hL).mpr hLeHi⟩ he
  refine hmono.trans ?_
  unfold secondDerivBound
  have hs_le : s ≤ √(1 - (L * eHi) ^ 2) := by
    rw [← Real.sqrt_sq hs0.le]; exact Real.sqrt_le_sqrt hs
  have h_inv : 1 / √(1 - (L * eHi) ^ 2) ≤ 1 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hs_le
  have hsig := dihedralSigma_le_rat
  have hpi_lo := pi_gt_rat
  have hpi_hi := pi_lt_rat
  have hLe0 : 0 ≤ L * eHi := by nlinarith
  have h_prod : (L * eHi) * (Real.pi / 2 + 2 * (L * eHi)) ≤ (L * eHi) * ((3141593 / 1000000) / 2 + 2 * (L * eHi)) := by
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h_mHi_pi : mHi * (2 * (3141592 / 1000000)) ≤ mHi * (2 * Real.pi) := by nlinarith
  have h_lhs : 3 * eHi ^ 2 * (dihedralSigma + 2 * (1 / √(1 - (L * eHi) ^ 2) - 1) + L * eHi * (Real.pi / 2 + 2 * (L * eHi))) ≤
      3 * eHi ^ 2 * ((707107 / 750000 : ℝ) + 2 * (1 / s - 1) + (L * eHi) * ((3141593 / 1000000) / 2 + 2 * (L * eHi))) := by
    nlinarith [sq_nonneg eHi]
  linarith

lemma fiveRadiiMomentError_le_of_witness {e eHi dHi : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ eHi) (heHi : eHi < 5 / 6) (hdHi0 : 0 ≤ dHi)
    (hcalc : eHi ^ 5 * (15939 / 10000) *
      (1 / ((1 - eHi) * (1 - 21 / 20 * eHi) * (1 - 11 / 10 * eHi) * (1 - 23 / 20 * eHi) * (1 - 6 / 5 * eHi)) -
       1 / ((1 + eHi) * (1 + 21 / 20 * eHi) * (1 + 11 / 10 * eHi) * (1 + 23 / 20 * eHi) * (1 + 6 / 5 * eHi))) ≤
      dHi * (64 * (3141592 / 1000000))) :
    fiveRadiiMomentError e ≤ dHi := by
  have hmono : fiveRadiiMomentError e ≤ fiveRadiiMomentError eHi :=
    monotoneOn_fiveRadiiMomentError ⟨he0, lt_of_le_of_lt he heHi⟩ ⟨le_trans he0 he, heHi⟩ he
  refine hmono.trans ?_
  unfold fiveRadiiMomentError
  have hpprod : (∏ j : Fin 5, fiveRadiiNodes j) = 15939 / 10000 := by
    simp [Fin.prod_univ_five, fiveRadiiNodes]; norm_num
  have hpm : (∏ j : Fin 5, (1 - eHi * fiveRadiiNodes j)) =
      (1 - eHi) * (1 - 21 / 20 * eHi) * (1 - 11 / 10 * eHi) * (1 - 23 / 20 * eHi) * (1 - 6 / 5 * eHi) := by
    simp [Fin.prod_univ_five, fiveRadiiNodes]; ring
  have hpp : (∏ j : Fin 5, (1 + eHi * fiveRadiiNodes j)) =
      (1 + eHi) * (1 + 21 / 20 * eHi) * (1 + 11 / 10 * eHi) * (1 + 23 / 20 * eHi) * (1 + 6 / 5 * eHi) := by
    simp [Fin.prod_univ_five, fiveRadiiNodes]; ring
  rw [hpprod, hpm, hpp, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hpi := pi_gt_rat
  have hd_pi : dHi * (64 * (3141592 / 1000000)) ≤ dHi * (64 * Real.pi) := by nlinarith
  exact hcalc.trans hd_pi

/-! ## Pre-certified `wedgeSurfaceLower` Values at Test Radii -/

lemma wedgeSurfaceLower_cert_147_100000 : (6109 / 31250 : ℝ) ≤ wedgeSurfaceLower (147 / 100000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (353553 / 500000 : ℝ)) (s₁ := (244949 / 200000 : ℝ)) (v₁ := (79459 / 250000 : ℝ))
    (u₂ := (3 / 2500 : ℝ)) (s₂ := (1000001 / 1000000 : ℝ)) (v₂ := (599 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_127_62500 : (97663 / 500000 : ℝ) ≤ wedgeSurfaceLower (127 / 62500 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (141421 / 200000 : ℝ)) (s₁ := (153093 / 125000 : ℝ)) (v₁ := (79459 / 250000 : ℝ))
    (u₂ := (1659 / 1000000 : ℝ)) (s₂ := (500001 / 500000 : ℝ)) (v₂ := (829 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_5517_1000000 : (97161 / 500000 : ℝ) ≤ wedgeSurfaceLower (5517 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (88387 / 125000 : ℝ)) (s₁ := (1224739 / 1000000 : ℝ)) (v₁ := (317833 / 1000000 : ℝ))
    (u₂ := (563 / 125000 : ℝ)) (s₂ := (1000011 / 1000000 : ℝ)) (v₂ := (2251 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_7629_1000000 : (96857 / 500000 : ℝ) ≤ wedgeSurfaceLower (7629 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (353543 / 500000 : ℝ)) (s₁ := (1224733 / 1000000 : ℝ)) (v₁ := (317829 / 1000000 : ℝ))
    (u₂ := (6229 / 1000000 : ℝ)) (s₂ := (50001 / 50000 : ℝ)) (v₂ := (1557 / 500000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_12213_1000000 : (96199 / 500000 : ℝ) ≤ wedgeSurfaceLower (12213 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (353527 / 500000 : ℝ)) (s₁ := (244943 / 200000 : ℝ)) (v₁ := (317817 / 1000000 : ℝ))
    (u₂ := (2493 / 250000 : ℝ)) (s₂ := (20001 / 20000 : ℝ)) (v₂ := (997 / 200000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_3577_200000 : (190773 / 1000000 : ℝ) ≤ wedgeSurfaceLower (3577 / 200000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (706993 / 1000000 : ℝ)) (s₁ := (30617 / 25000 : ℝ)) (v₁ := (63559 / 200000 : ℝ))
    (u₂ := (2921 / 200000 : ℝ)) (s₂ := (1000107 / 1000000 : ℝ)) (v₂ := (3651 / 500000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_6183_250000 : (188819 / 1000000 : ℝ) ≤ wedgeSurfaceLower (6183 / 250000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (70689 / 100000 : ℝ)) (s₁ := (61231 / 50000 : ℝ)) (v₁ := (317757 / 1000000 : ℝ))
    (u₂ := (20199 / 1000000 : ℝ)) (s₂ := (250051 / 250000 : ℝ)) (v₂ := (5049 / 500000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_14531_500000 : (93793 / 500000 : ℝ) ≤ wedgeSurfaceLower (14531 / 500000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (88351 / 125000 : ℝ)) (s₁ := (1224573 / 1000000 : ℝ)) (v₁ := (317727 / 1000000 : ℝ))
    (u₂ := (23739 / 1000000 : ℝ)) (s₂ := (500141 / 500000 : ℝ)) (v₂ := (11867 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_15649_500000 : (186951 / 1000000 : ℝ) ≤ wedgeSurfaceLower (15649 / 500000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (17669 / 25000 : ℝ)) (s₁ := (244909 / 200000 : ℝ)) (v₁ := (317709 / 1000000 : ℝ))
    (u₂ := (25567 / 1000000 : ℝ)) (s₂ := (1000327 / 1000000 : ℝ)) (v₂ := (12781 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_45857_1000000 : (11427 / 62500 : ℝ) ≤ wedgeSurfaceLower (45857 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (353181 / 500000 : ℝ)) (s₁ := (306079 / 250000 : ℝ)) (v₁ := (317563 / 1000000 : ℝ))
    (u₂ := (37481 / 1000000 : ℝ)) (s₂ := (1000703 / 1000000 : ℝ)) (v₂ := (18733 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_47109_500000 : (169381 / 1000000 : ℝ) ≤ wedgeSurfaceLower (47109 / 500000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (703961 / 1000000 : ℝ)) (s₁ := (305733 / 250000 : ℝ)) (v₁ := (316681 / 1000000 : ℝ))
    (u₂ := (9659 / 125000 : ℝ)) (s₂ := (501491 / 500000 : ℝ)) (v₂ := (19289 / 500000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_107539_1000000 : (165737 / 1000000 : ℝ) ≤ wedgeSurfaceLower (107539 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (351503 / 500000 : ℝ)) (s₁ := (611191 / 500000 : ℝ)) (v₁ := (316329 / 1000000 : ℝ))
    (u₂ := (88317 / 1000000 : ℝ)) (s₂ := (1003893 / 1000000 : ℝ)) (v₂ := (5509 / 125000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_2211_15625 : (15657 / 100000 : ℝ) ≤ wedgeSurfaceLower (2211 / 15625 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (699991 / 1000000 : ℝ)) (s₁ := (1220651 / 1000000 : ℝ)) (v₁ := (157609 / 500000 : ℝ))
    (u₂ := (116711 / 1000000 : ℝ)) (s₂ := (251697 / 250000 : ℝ)) (v₂ := (29079 / 500000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_148709_1000000 : (19331 / 125000 : ℝ) ≤ wedgeSurfaceLower (148709 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (174811 / 250000 : ℝ)) (s₁ := (1220223 / 1000000 : ℝ)) (v₁ := (314943 / 1000000 : ℝ))
    (u₂ := (24557 / 200000 : ℝ)) (s₂ := (100751 / 100000 : ℝ)) (v₂ := (30581 / 500000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_166311_1000000 : (29997 / 200000 : ℝ) ≤ wedgeSurfaceLower (166311 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (697259 / 1000000 : ℝ)) (s₁ := (609543 / 500000 : ℝ)) (v₁ := (314209 / 1000000 : ℝ))
    (u₂ := (13771 / 100000 : ℝ)) (s₂ := (504719 / 500000 : ℝ)) (v₂ := (68531 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_94093_500000 : (72129 / 500000 : ℝ) ≤ wedgeSurfaceLower (94093 / 500000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (694473 / 1000000 : ℝ)) (s₁ := (243499 / 200000 : ℝ)) (v₁ := (313179 / 1000000 : ℝ))
    (u₂ := (4889 / 31250 : ℝ)) (s₂ := (202433 / 200000 : ℝ)) (v₂ := (77751 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_195171_1000000 : (35611 / 250000 : ℝ) ≤ wedgeSurfaceLower (195171 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (173377 / 250000 : ℝ)) (s₁ := (243389 / 200000 : ℝ)) (v₁ := (312821 / 1000000 : ℝ))
    (u₂ := (162481 / 1000000 : ℝ)) (s₂ := (202623 / 200000 : ℝ)) (v₂ := (80711 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_209491_1000000 : (111 / 800 : ℝ) ≤ wedgeSurfaceLower (209491 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (86427 / 125000 : ℝ)) (s₁ := (607877 / 500000 : ℝ)) (v₁ := (62409 / 200000 : ℝ))
    (u₂ := (17493 / 100000 : ℝ)) (s₂ := (203037 / 200000 : ℝ)) (v₂ := (17361 / 200000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_38557_125000 : (22821 / 200000 : ℝ) ≤ wedgeSurfaceLower (38557 / 125000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (672627 / 1000000 : ℝ)) (s₁ := (1205167 / 1000000 : ℝ)) (v₁ := (305023 / 1000000 : ℝ))
    (u₂ := (264763 / 1000000 : ℝ)) (s₂ := (1034457 / 1000000 : ℝ)) (v₂ := (130139 / 1000000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

lemma wedgeSurfaceLower_cert_526221_1000000 : (65659 / 1000000 : ℝ) ≤ wedgeSurfaceLower (526221 / 1000000 : ℝ) := by
  refine wedgeSurfaceLower_ge_of_witness
    (u₁ := (300643 / 500000 : ℝ)) (s₁ := (1166853 / 1000000 : ℝ)) (v₁ := (69373 / 250000 : ℝ))
    (u₂ := (63159 / 125000 : ℝ)) (s₂ := (560201 / 500000 : ℝ)) (v₂ := (23829 / 100000 : ℝ)) (s₃ := (34641 / 20000 : ℝ))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold arctanPolyLo; norm_num)

/-! ## Local State Lower Bound Table `localBoundVal` -/

noncomputable def localBoundVal : ℕ → ℕ → ℝ
  | 0, 1 => 1 - dihedralAlpha
  | 1, 1 => 1 / 2 - dihedralAlpha
  | _ + 2, 1 => dihedralSigma / (2 * Real.pi)
  | 0, 2 => 1 / 2 - dihedralAlpha
  | 1, 2 => 11 / 2000
  | 2, 2 => 1 / 1000
  | 3, 2 => 1 / 1000
  | 0, 3 => 7 / 5000
  | 1, 3 => 23 / 5000000
  | 2, 3 => 23 / 5000000
  | 0, 4 => 9 / 10000000
  | 1, 4 => 27 / 200000000
  | 0, 5 => 7 / 400000000
  | 0, 6 => localVoidFraction
  | _, _ => 0

lemma localBoundVal_0_1_ge : (402043 / 500000 : ℝ) ≤ localBoundVal 0 1 := by
  simp only [localBoundVal]; linarith [dihedralAlpha_le_rat]
lemma localBoundVal_1_1_ge : (152043 / 500000 : ℝ) ≤ localBoundVal 1 1 := by
  simp only [localBoundVal]; linarith [dihedralAlpha_le_rat]
lemma localBoundVal_0_2_ge : (152043 / 500000 : ℝ) ≤ localBoundVal 0 2 := by
  simp only [localBoundVal]; linarith [dihedralAlpha_le_rat]
lemma localBoundVal_c2_1_ge (c : ℕ) : (37513 / 250000 : ℝ) ≤ localBoundVal (c + 2) 1 := by
  simp only [localBoundVal]; exact dihedralSigma_div_two_pi_ge_rat

/-! ## Numerical Transition Certificates for All Ten Local States -/

lemma cert_2_radii_1_2 (e : Fin 1 → ℝ)
    (he0 : ∀ k, 0 ≤ e k)
    (heT : ∀ k : Fin 1, min (e k) 1 ^ 3 * localBoundVal (2 - k.val) (k.val + 1) ≤ localBoundVal 1 2) :
    (∀ k, (6 / 5 : ℝ) * e k < 1) ∧
      2 * dihedralAlpha + (1 / 2 : ℝ) + ((6 / 5 : ℝ) / 2) * (∑ k : Fin 1, secondDerivBound (6 / 5 : ℝ) (e k)) <
        1 - ((6 / 5 : ℝ) / ((6 / 5 : ℝ) - 1)) * localBoundVal 1 2 := by
  have hT_eq : localBoundVal 1 2 = (11 / 2000 : ℝ) := by simp [localBoundVal]
  have he_0 : e 0 ≤ (332181 / 1000000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 0) (by norm_num) (by norm_num)
      (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 0) (heT 0) ?_
    rw [hT_eq]; norm_num
  have hm_0 : secondDerivBound (6 / 5 : ℝ) (e 0) ≤ (108927 / 1000000 : ℝ) :=
    secondDerivBound_le_of_witness (eHi := (332181 / 1000000 : ℝ)) (s := (917117 / 1000000 : ℝ))
      (by norm_num) (he0 0) he_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro k; fin_cases k
    · change (6 / 5 : ℝ) * e 0 < 1; linarith
  · rw [Fin.sum_univ_one, hT_eq]
    have ha := dihedralAlpha_le_rat
    linarith

lemma cert_2_radii_0_3 (e : Fin 2 → ℝ)
    (he0 : ∀ k, 0 ≤ e k)
    (heT : ∀ k : Fin 2, min (e k) 1 ^ 3 * localBoundVal (2 - k.val) (k.val + 1) ≤ localBoundVal 0 3) :
    (∀ k, (26 / 25 : ℝ) * e k < 1) ∧
      3 * dihedralAlpha + (0 : ℝ) + ((26 / 25 : ℝ) / 2) * (∑ k : Fin 2, secondDerivBound (26 / 25 : ℝ) (e k)) <
        1 - ((26 / 25 : ℝ) / ((26 / 25 : ℝ) - 1)) * localBoundVal 0 3 := by
  have hT_eq : localBoundVal 0 3 = (7 / 5000 : ℝ) := by simp [localBoundVal]
  have he_0 : e 0 ≤ (210521 / 1000000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 0) (by norm_num) (by norm_num)
      (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 0) (heT 0) ?_
    rw [hT_eq]; norm_num
  have hm_0 : secondDerivBound (26 / 25 : ℝ) (e 0) ≤ (3031 / 100000 : ℝ) :=
    secondDerivBound_le_of_witness (eHi := (210521 / 1000000 : ℝ)) (s := (975737 / 1000000 : ℝ))
      (by norm_num) (he0 0) he_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he_1 : e 1 ≤ (158439 / 250000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 1) (by norm_num) (by norm_num)
      (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) (heT 1) ?_
    rw [hT_eq]; norm_num
  have hm_1 : secondDerivBound (26 / 25 : ℝ) (e 1) ≤ (336213 / 500000 : ℝ) :=
    secondDerivBound_le_of_witness (eHi := (158439 / 250000 : ℝ)) (s := (752049 / 1000000 : ℝ))
      (by norm_num) (he0 1) he_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro k; fin_cases k
    · change (26 / 25 : ℝ) * e 0 < 1; linarith
    · change (26 / 25 : ℝ) * e 1 < 1; linarith
  · rw [Fin.sum_univ_two, hT_eq]
    have ha := dihedralAlpha_le_rat
    linarith

lemma cert_surface_2_2 (isCap : Fin 3 → Bool) (d : Fin 3 → ℝ)
    (hcard : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 2)
    (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i : Fin 3,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 2 2) :
    1 < dihedralAlpha + (∑ i : Fin 3, if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ∨
      capVolumeLimit < (∑ i : Fin 3, if isCap i then capVolumeLower (d i) else 0) := by
  have hT_eq : localBoundVal 2 2 = (1 / 1000 : ℝ) := by simp [localBoundVal]
  cases hb0 : isCap (0 : Fin 3) <;> cases hb1 : isCap (1 : Fin 3) <;> cases hb2 : isCap (2 : Fin 3)
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_0 : min (d (0 : Fin 3)) 1 ≤ (107539 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 3)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 3)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (165737 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_107539_1000000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_1 : min (d (1 : Fin 3)) 1 ≤ (148709 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 3)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 3)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (148709 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (148709 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_2 : min (d (2 : Fin 3)) 1 ≤ (566517 / 1000000 : ℝ) := by
      have hTi := hdT (2 : Fin 3)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 3)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (566517 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (566517 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_three]
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_0 : min (d (0 : Fin 3)) 1 ≤ (107539 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 3)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 3)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (107539 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (107539 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_1 : min (d (1 : Fin 3)) 1 ≤ (148709 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 3)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 3)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (19331 / 125000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_148709_1000000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_2 : min (d (2 : Fin 3)) 1 ≤ (566517 / 1000000 : ℝ) := by
      have hTi := hdT (2 : Fin 3)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 3)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (566517 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (566517 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_three]
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_0 : min (d (0 : Fin 3)) 1 ≤ (107539 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 3)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 3)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (107539 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (107539 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_1 : min (d (1 : Fin 3)) 1 ≤ (148709 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 3)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 3)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (148709 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (148709 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_2 : min (d (2 : Fin 3)) 1 ≤ (94093 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 3)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 3)) (by norm_num)
        (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 0) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (72129 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_94093_500000.trans (antitone_wedgeSurfaceLower hd_2)
    rw [Fin.sum_univ_three]
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num

lemma cert_surface_1_3 (isCap : Fin 3 → Bool) (d : Fin 3 → ℝ)
    (hcard : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 1)
    (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i : Fin 3,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 1 3) :
    1 < dihedralAlpha + (∑ i : Fin 3, if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ∨
      capVolumeLimit < (∑ i : Fin 3, if isCap i then capVolumeLower (d i) else 0) := by
  have hT_eq : localBoundVal 1 3 = (23 / 5000000 : ℝ) := by simp [localBoundVal]
  cases hb0 : isCap (0 : Fin 3) <;> cases hb1 : isCap (1 : Fin 3) <;> cases hb2 : isCap (2 : Fin 3)
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_0 : min (d (0 : Fin 3)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 3)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 3)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (190773 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_3577_200000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_1 : min (d (1 : Fin 3)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 3)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 3)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (188819 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_6183_250000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_2 : min (d (2 : Fin 3)) 1 ≤ (74333 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 3)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 3)) (by norm_num)
        (ρLo := (7 / 5000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (7 / 5000 : ℝ) ≤ localBoundVal 0 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (425667 / 1000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (74333 / 500000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (425667 / 1000000 : ℝ) ≤ capSurfaceLower (74333 / 500000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_three]
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_0 : min (d (0 : Fin 3)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 3)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 3)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (190773 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_3577_200000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_1 : min (d (1 : Fin 3)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 3)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 3)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (243817 / 500000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (6183 / 250000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (243817 / 500000 : ℝ) ≤ capSurfaceLower (6183 / 250000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_2 : min (d (2 : Fin 3)) 1 ≤ (47109 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 3)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 3)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (169381 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_47109_500000.trans (antitone_wedgeSurfaceLower hd_2)
    rw [Fin.sum_univ_three]
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (0 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_0 : min (d (0 : Fin 3)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 3)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 3)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (196423 / 400000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 3)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (3577 / 200000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 3)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (196423 / 400000 : ℝ) ≤ capSurfaceLower (3577 / 200000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_1 : min (d (1 : Fin 3)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 3)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 3)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (188819 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_6183_250000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.isValue, hb0, hb1, hb2]; decide
    have hd_2 : min (d (2 : Fin 3)) 1 ≤ (47109 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 3)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 3)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (169381 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 3)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_47109_500000.trans (antitone_wedgeSurfaceLower hd_2)
    rw [Fin.sum_univ_three]
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 3 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [hb0, hb1, hb2]; decide
    rw [hcard_val]; norm_num

lemma cert_5_radii_0_4 (e : Fin 3 → ℝ)
    (he0 : ∀ k, 0 ≤ e k)
    (heT : ∀ k : Fin 3, min (e k) 1 ^ 3 * localBoundVal (3 - k.val) (k.val + 1) ≤ localBoundVal 0 4) :
    (∀ k : Fin 3, ∀ j : Fin 5, e k * fiveRadiiNodes j < 1) ∧
      4 * dihedralAlpha + (∑ k : Fin 3, fiveRadiiMomentError (e k)) <
        1 - fiveRadiiPosLoss * localBoundVal 0 4 := by
  have hT_eq : localBoundVal 0 4 = (9 / 10000000 : ℝ) := by simp [localBoundVal]
  have he_0 : e 0 ≤ (1817 / 100000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 0) (by norm_num) (by norm_num)
      (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 1) (heT 0) ?_
    rw [hT_eq]; norm_num
  have hd_0 : fiveRadiiMomentError (e 0) ≤ (1 / 250000000000 : ℝ) :=
    fiveRadiiMomentError_le_of_witness (eHi := (1817 / 100000 : ℝ))
      (he0 0) he_0 (by norm_num) (by norm_num) (by norm_num)
  have he_1 : e 1 ≤ (96549 / 1000000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 1) (by norm_num) (by norm_num)
      (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 2 2) (heT 1) ?_
    rw [hT_eq]; norm_num
  have hd_1 : fiveRadiiMomentError (e 1) ≤ (76457 / 1000000000000 : ℝ) :=
    fiveRadiiMomentError_le_of_witness (eHi := (96549 / 1000000 : ℝ))
      (he0 1) he_1 (by norm_num) (by norm_num) (by norm_num)
  have he_2 : e 2 ≤ (116107 / 200000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 2) (by norm_num) (by norm_num)
      (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 1 3) (heT 2) ?_
    rw [hT_eq]; norm_num
  have hd_2 : fiveRadiiMomentError (e 2) ≤ (43770039611 / 500000000000 : ℝ) :=
    fiveRadiiMomentError_le_of_witness (eHi := (116107 / 200000 : ℝ))
      (he0 2) he_2 (by norm_num) (by norm_num) (by norm_num)
  have hp_le : ∀ j : Fin 5, fiveRadiiNodes j ≤ 6 / 5 := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  have hp_pos : ∀ j : Fin 5, 0 < fiveRadiiNodes j := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  refine ⟨?_, ?_⟩
  · intro k j; have h1 := hp_le j; have h2 := hp_pos j; fin_cases k
    · change e 0 * fiveRadiiNodes j < 1; have h0k := he0 0; nlinarith
    · change e 1 * fiveRadiiNodes j < 1; have h0k := he0 1; nlinarith
    · change e 2 * fiveRadiiNodes j < 1; have h0k := he0 2; nlinarith
  · rw [Fin.sum_univ_three, hT_eq]
    unfold fiveRadiiPosLoss
    have ha := dihedralAlpha_le_rat
    linarith

lemma cert_surface_3_2 (isCap : Fin 4 → Bool) (d : Fin 4 → ℝ)
    (hcard : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3)
    (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i : Fin 4,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 3 2) :
    1 < dihedralAlpha + (∑ i : Fin 4, if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ∨
      capVolumeLimit < (∑ i : Fin 4, if isCap i then capVolumeLower (d i) else 0) := by
  have hT_eq : localBoundVal 3 2 = (1 / 1000 : ℝ) := by simp [localBoundVal]
  cases hb0 : isCap (0 : Fin 4) <;> cases hb1 : isCap (1 : Fin 4) <;> cases hb2 : isCap (2 : Fin 4) <;> cases hb3 : isCap (3 : Fin 4)
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (107539 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (165737 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_107539_1000000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (148709 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (148709 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (148709 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (566517 / 1000000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (566517 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (566517 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (1000001 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 2 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (0 : ℝ) ≤ capSurfaceLower (d (3 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (1000001 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (3 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_3
      have hv : (0 : ℝ) ≤ capSurfaceLower (1000001 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (107539 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (107539 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (107539 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (148709 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (19331 / 125000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_148709_1000000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (566517 / 1000000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (566517 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (433483 / 2000000 : ℝ) ≤ capSurfaceLower (566517 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (1000001 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 2 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (0 : ℝ) ≤ capSurfaceLower (d (3 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (1000001 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (3 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_3
      have hv : (0 : ℝ) ≤ capSurfaceLower (1000001 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (107539 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (107539 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (107539 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (148709 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (148709 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (148709 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (94093 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 0) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (72129 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_94093_500000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (1000001 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 2 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (0 : ℝ) ≤ capSurfaceLower (d (3 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (1000001 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (3 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_3
      have hv : (0 : ℝ) ≤ capSurfaceLower (1000001 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (107539 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (107539 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (892461 / 2000000 : ℝ) ≤ capSurfaceLower (107539 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (148709 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (148709 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (851291 / 2000000 : ℝ) ≤ capSurfaceLower (148709 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (94093 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 0) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (405907 / 1000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (94093 / 500000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (405907 / 1000000 : ℝ) ≤ capSurfaceLower (94093 / 500000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (94093 / 500000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 1) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (72129 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_94093_500000.trans (antitone_wedgeSurfaceLower hd_3)
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num

lemma cert_surface_2_3 (isCap : Fin 4 → Bool) (d : Fin 4 → ℝ)
    (hcard : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2)
    (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i : Fin 4,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 2 3) :
    1 < dihedralAlpha + (∑ i : Fin 4, if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ∨
      capVolumeLimit < (∑ i : Fin 4, if isCap i then capVolumeLower (d i) else 0) := by
  have hT_eq : localBoundVal 2 3 = (23 / 5000000 : ℝ) := by simp [localBoundVal]
  cases hb0 : isCap (0 : Fin 4) <;> cases hb1 : isCap (1 : Fin 4) <;> cases hb2 : isCap (2 : Fin 4) <;> cases hb3 : isCap (3 : Fin 4)
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (190773 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_3577_200000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (188819 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_6183_250000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (74333 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (7 / 5000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (7 / 5000 : ℝ) ≤ localBoundVal 0 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (425667 / 1000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (74333 / 500000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (425667 / 1000000 : ℝ) ≤ capSurfaceLower (74333 / 500000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (1000001 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 1 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (0 : ℝ) ≤ capSurfaceLower (d (3 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (1000001 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (3 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_3
      have hv : (0 : ℝ) ≤ capSurfaceLower (1000001 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (190773 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_3577_200000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (243817 / 500000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (6183 / 250000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (243817 / 500000 : ℝ) ≤ capSurfaceLower (6183 / 250000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (47109 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (169381 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_47109_500000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (1000001 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 1 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (0 : ℝ) ≤ capSurfaceLower (d (3 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (1000001 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (3 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_3
      have hv : (0 : ℝ) ≤ capSurfaceLower (1000001 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (190773 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_3577_200000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (243817 / 500000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (6183 / 250000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (243817 / 500000 : ℝ) ≤ capSurfaceLower (6183 / 250000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (47109 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (452891 / 1000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (47109 / 500000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (452891 / 1000000 : ℝ) ≤ capSurfaceLower (47109 / 500000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (166311 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 2 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (29997 / 200000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_166311_1000000.trans (antitone_wedgeSurfaceLower hd_3)
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (196423 / 400000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (3577 / 200000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (196423 / 400000 : ℝ) ≤ capSurfaceLower (3577 / 200000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (188819 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_6183_250000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (47109 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (169381 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_47109_500000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (1000001 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 1 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (0 : ℝ) ≤ capSurfaceLower (d (3 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (1000001 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (3 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_3
      have hv : (0 : ℝ) ≤ capSurfaceLower (1000001 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (196423 / 400000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (3577 / 200000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (196423 / 400000 : ℝ) ≤ capSurfaceLower (3577 / 200000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (188819 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_6183_250000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (47109 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (452891 / 1000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (47109 / 500000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (452891 / 1000000 : ℝ) ≤ capSurfaceLower (47109 / 500000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (166311 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 2 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (29997 / 200000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_166311_1000000.trans (antitone_wedgeSurfaceLower hd_3)
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (3577 / 200000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (196423 / 400000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (3577 / 200000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (196423 / 400000 : ℝ) ≤ capSurfaceLower (3577 / 200000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (6183 / 250000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (243817 / 500000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (6183 / 250000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (243817 / 500000 : ℝ) ≤ capSurfaceLower (6183 / 250000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (15649 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 0) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (186951 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_15649_500000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (166311 / 1000000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 2 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (29997 / 200000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_166311_1000000.trans (antitone_wedgeSurfaceLower hd_3)
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num

lemma cert_surface_1_4 (isCap : Fin 4 → Bool) (d : Fin 4 → ℝ)
    (hcard : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 1)
    (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i : Fin 4,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 1 4) :
    1 < dihedralAlpha + (∑ i : Fin 4, if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ∨
      capVolumeLimit < (∑ i : Fin 4, if isCap i then capVolumeLower (d i) else 0) := by
  have hT_eq : localBoundVal 1 4 = (27 / 200000000 : ℝ) := by simp [localBoundVal]
  cases hb0 : isCap (0 : Fin 4) <;> cases hb1 : isCap (1 : Fin 4) <;> cases hb2 : isCap (2 : Fin 4) <;> cases hb3 : isCap (3 : Fin 4)
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (5517 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (97161 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_5517_1000000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (7629 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (96857 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_7629_1000000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (45857 / 1000000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (7 / 5000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (7 / 5000 : ℝ) ≤ localBoundVal 0 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (11427 / 62500 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_45857_1000000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (53133 / 100000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (9 / 10000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (9 / 10000000 : ℝ) ≤ localBoundVal 0 4) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (46867 / 200000 : ℝ) ≤ capSurfaceLower (d (3 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (53133 / 100000 : ℝ) ≤ capSurfaceLower (min (d (3 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_3
      have hv : (46867 / 200000 : ℝ) ≤ capSurfaceLower (53133 / 100000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (5517 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (97161 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_5517_1000000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (7629 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (96857 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_7629_1000000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (45857 / 1000000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (7 / 5000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (7 / 5000 : ℝ) ≤ localBoundVal 0 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (954143 / 2000000 : ℝ) ≤ capSurfaceLower (d (2 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (45857 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (2 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_2
      have hv : (954143 / 2000000 : ℝ) ≤ capSurfaceLower (45857 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (38557 / 125000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 1 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (22821 / 200000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_38557_125000.trans (antitone_wedgeSurfaceLower hd_3)
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (5517 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (97161 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_5517_1000000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (7629 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (992371 / 2000000 : ℝ) ≤ capSurfaceLower (d (1 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (7629 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (1 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_1
      have hv : (992371 / 2000000 : ℝ) ≤ capSurfaceLower (7629 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (14531 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (93793 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_14531_500000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (38557 / 125000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 1 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (22821 / 200000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_38557_125000.trans (antitone_wedgeSurfaceLower hd_3)
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_0 : min (d (0 : Fin 4)) 1 ≤ (5517 / 1000000 : ℝ) := by
      have hTi := hdT (0 : Fin 4)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 4)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (994483 / 2000000 : ℝ) ≤ capSurfaceLower (d (0 : Fin 4)) := by
      rw [← capSurfaceLower_min_one]
      have hm : capSurfaceLower (5517 / 1000000 : ℝ) ≤ capSurfaceLower (min (d (0 : Fin 4)) 1) :=
        antitoneOn_capSurfaceLower (le_min (hd0 _) (by norm_num)) (by norm_num) hd_0
      have hv : (994483 / 2000000 : ℝ) ≤ capSurfaceLower (5517 / 1000000 : ℝ) := by unfold capSurfaceLower; norm_num
      exact hv.trans hm
    have hcc_1 : (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_1 : min (d (1 : Fin 4)) 1 ≤ (7629 / 1000000 : ℝ) := by
      have hTi := hdT (1 : Fin 4)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 4)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_1_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (96857 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_7629_1000000.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_2 : min (d (2 : Fin 4)) 1 ≤ (14531 / 500000 : ℝ) := by
      have hTi := hdT (2 : Fin 4)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 4)) (by norm_num)
        (ρLo := (11 / 2000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (11 / 2000 : ℝ) ≤ localBoundVal 1 2) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (93793 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_14531_500000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Fin.isValue, hb0, hb1, hb2, hb3]; decide
    have hd_3 : min (d (3 : Fin 4)) 1 ≤ (38557 / 125000 : ℝ) := by
      have hTi := hdT (3 : Fin 4)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 4)) (by norm_num)
        (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 1 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (22821 / 200000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 4)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_38557_125000.trans (antitone_wedgeSurfaceLower hd_3)
    rw [Fin.sum_univ_four]
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 4 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3]; decide
    rw [hcard_val]; norm_num

lemma cert_5_radii_0_5 (e : Fin 4 → ℝ)
    (he0 : ∀ k, 0 ≤ e k)
    (heT : ∀ k : Fin 4, min (e k) 1 ^ 3 * localBoundVal (4 - k.val) (k.val + 1) ≤ localBoundVal 0 5) :
    (∀ k : Fin 4, ∀ j : Fin 5, e k * fiveRadiiNodes j < 1) ∧
      5 * dihedralAlpha + (∑ k : Fin 4, fiveRadiiMomentError (e k)) <
        1 - fiveRadiiPosLoss * localBoundVal 0 5 := by
  have hT_eq : localBoundVal 0 5 = (7 / 400000000 : ℝ) := by simp [localBoundVal]
  have he_0 : e 0 ≤ (2443 / 500000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 0) (by norm_num) (by norm_num)
      (ρLo := (37513 / 250000 : ℝ)) (by norm_num) (localBoundVal_c2_1_ge 2) (heT 0) ?_
    rw [hT_eq]; norm_num
  have hd_0 : fiveRadiiMomentError (e 0) ≤ (1 / 1000000000000 : ℝ) :=
    fiveRadiiMomentError_le_of_witness (eHi := (2443 / 500000 : ℝ))
      (he0 0) he_0 (by norm_num) (by norm_num) (by norm_num)
  have he_1 : e 1 ≤ (25963 / 1000000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 1) (by norm_num) (by norm_num)
      (ρLo := (1 / 1000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (1 / 1000 : ℝ) ≤ localBoundVal 3 2) (heT 1) ?_
    rw [hT_eq]; norm_num
  have hd_1 : fiveRadiiMomentError (e 1) ≤ (27 / 1000000000000 : ℝ) :=
    fiveRadiiMomentError_le_of_witness (eHi := (25963 / 1000000 : ℝ))
      (he0 1) he_1 (by norm_num) (by norm_num) (by norm_num)
  have he_2 : e 2 ≤ (156109 / 1000000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 2) (by norm_num) (by norm_num)
      (ρLo := (23 / 5000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (23 / 5000000 : ℝ) ≤ localBoundVal 2 3) (heT 2) ?_
    rw [hT_eq]; norm_num
  have hd_2 : fiveRadiiMomentError (e 2) ≤ (1553307 / 1000000000000 : ℝ) :=
    fiveRadiiMomentError_le_of_witness (eHi := (156109 / 1000000 : ℝ))
      (he0 2) he_2 (by norm_num) (by norm_num) (by norm_num)
  have he_3 : e 3 ≤ (506099 / 1000000 : ℝ) := by
    refine min_one_le_of_cube_mul_le (he0 3) (by norm_num) (by norm_num)
      (ρLo := (27 / 200000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (27 / 200000000 : ℝ) ≤ localBoundVal 1 4) (heT 3) ?_
    rw [hT_eq]; norm_num
  have hd_3 : fiveRadiiMomentError (e 3) ≤ (15601896579 / 1000000000000 : ℝ) :=
    fiveRadiiMomentError_le_of_witness (eHi := (506099 / 1000000 : ℝ))
      (he0 3) he_3 (by norm_num) (by norm_num) (by norm_num)
  have hp_le : ∀ j : Fin 5, fiveRadiiNodes j ≤ 6 / 5 := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  have hp_pos : ∀ j : Fin 5, 0 < fiveRadiiNodes j := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  refine ⟨?_, ?_⟩
  · intro k j; have h1 := hp_le j; have h2 := hp_pos j; fin_cases k
    · change e 0 * fiveRadiiNodes j < 1; have h0k := he0 0; nlinarith
    · change e 1 * fiveRadiiNodes j < 1; have h0k := he0 1; nlinarith
    · change e 2 * fiveRadiiNodes j < 1; have h0k := he0 2; nlinarith
    · change e 3 * fiveRadiiNodes j < 1; have h0k := he0 3; nlinarith
  · rw [Fin.sum_univ_four, hT_eq]
    unfold fiveRadiiPosLoss
    have ha := dihedralAlpha_le_rat
    linarith

lemma cert_surface_0_6 (isCap : Fin 5 → Bool) (d : Fin 5 → ℝ)
    (hcard : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 0)
    (hd0 : ∀ i, 0 ≤ d i)
    (hdT : ∀ i : Fin 5,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 0 6) :
    1 < dihedralAlpha + (∑ i : Fin 5, if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ∨
      capVolumeLimit < (∑ i : Fin 5, if isCap i then capVolumeLower (d i) else 0) := by
  have hT_eq : localBoundVal 0 6 = (51 / 20000000000 : ℝ) := by simp [localBoundVal, localVoidFraction]
  cases hb0 : isCap (0 : Fin 5) <;> cases hb1 : isCap (1 : Fin 5) <;> cases hb2 : isCap (2 : Fin 5) <;> cases hb3 : isCap (3 : Fin 5) <;> cases hb4 : isCap (4 : Fin 5)
  · left
    have hcc_0 : (Finset.univ.filter fun j : Fin 5 => j.val < (0 : Fin 5).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hwc_0 : 1 + (Finset.univ.filter fun j : Fin 5 => j.val < (0 : Fin 5).val ∧ isCap j = false).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hd_0 : min (d (0 : Fin 5)) 1 ≤ (147 / 100000 : ℝ) := by
      have hTi := hdT (0 : Fin 5)
      rw [hcc_0, hwc_0] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (0 : Fin 5)) (by norm_num)
        (ρLo := (402043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_1_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_0 : (6109 / 31250 : ℝ) ≤ wedgeSurfaceLower (d (0 : Fin 5)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_147_100000.trans (antitone_wedgeSurfaceLower hd_0)
    have hcc_1 : (Finset.univ.filter fun j : Fin 5 => j.val < (1 : Fin 5).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hwc_1 : 1 + (Finset.univ.filter fun j : Fin 5 => j.val < (1 : Fin 5).val ∧ isCap j = false).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hd_1 : min (d (1 : Fin 5)) 1 ≤ (127 / 62500 : ℝ) := by
      have hTi := hdT (1 : Fin 5)
      rw [hcc_1, hwc_1] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (1 : Fin 5)) (by norm_num)
        (ρLo := (152043 / 500000 : ℝ)) (by norm_num) localBoundVal_0_2_ge hTi ?_
      rw [hT_eq]; norm_num
    have hs_1 : (97663 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (1 : Fin 5)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_127_62500.trans (antitone_wedgeSurfaceLower hd_1)
    have hcc_2 : (Finset.univ.filter fun j : Fin 5 => j.val < (2 : Fin 5).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hwc_2 : 1 + (Finset.univ.filter fun j : Fin 5 => j.val < (2 : Fin 5).val ∧ isCap j = false).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hd_2 : min (d (2 : Fin 5)) 1 ≤ (12213 / 1000000 : ℝ) := by
      have hTi := hdT (2 : Fin 5)
      rw [hcc_2, hwc_2] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (2 : Fin 5)) (by norm_num)
        (ρLo := (7 / 5000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (7 / 5000 : ℝ) ≤ localBoundVal 0 3) hTi ?_
      rw [hT_eq]; norm_num
    have hs_2 : (96199 / 500000 : ℝ) ≤ wedgeSurfaceLower (d (2 : Fin 5)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_12213_1000000.trans (antitone_wedgeSurfaceLower hd_2)
    have hcc_3 : (Finset.univ.filter fun j : Fin 5 => j.val < (3 : Fin 5).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hwc_3 : 1 + (Finset.univ.filter fun j : Fin 5 => j.val < (3 : Fin 5).val ∧ isCap j = false).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hd_3 : min (d (3 : Fin 5)) 1 ≤ (2211 / 15625 : ℝ) := by
      have hTi := hdT (3 : Fin 5)
      rw [hcc_3, hwc_3] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (3 : Fin 5)) (by norm_num)
        (ρLo := (9 / 10000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (9 / 10000000 : ℝ) ≤ localBoundVal 0 4) hTi ?_
      rw [hT_eq]; norm_num
    have hs_3 : (15657 / 100000 : ℝ) ≤ wedgeSurfaceLower (d (3 : Fin 5)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_2211_15625.trans (antitone_wedgeSurfaceLower hd_3)
    have hcc_4 : (Finset.univ.filter fun j : Fin 5 => j.val < (4 : Fin 5).val ∧ isCap j = true).card = 0 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hwc_4 : 1 + (Finset.univ.filter fun j : Fin 5 => j.val < (4 : Fin 5).val ∧ isCap j = false).card = 5 := by
      rw [Finset.card_filter, Fin.sum_univ_five]; simp only [Fin.isValue, hb0, hb1, hb2, hb3, hb4]; decide
    have hd_4 : min (d (4 : Fin 5)) 1 ≤ (526221 / 1000000 : ℝ) := by
      have hTi := hdT (4 : Fin 5)
      rw [hcc_4, hwc_4] at hTi
      refine min_one_le_of_cube_mul_le_clamped (hd0 (4 : Fin 5)) (by norm_num)
        (ρLo := (7 / 400000000 : ℝ)) (by norm_num) (by simp [localBoundVal] : (7 / 400000000 : ℝ) ≤ localBoundVal 0 5) hTi ?_
      rw [hT_eq]; norm_num
    have hs_4 : (65659 / 1000000 : ℝ) ≤ wedgeSurfaceLower (d (4 : Fin 5)) := by
      rw [← wedgeSurfaceLower_min_one]
      exact wedgeSurfaceLower_cert_526221_1000000.trans (antitone_wedgeSurfaceLower hd_4)
    rw [Fin.sum_univ_five]
    simp only [hb0, hb1, hb2, hb3, hb4, Bool.false_eq_true, ↓reduceIte]
    have ha := dihedralAlpha_ge_rat
    linarith
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 4 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num
  · exfalso; revert hcard
    have hcard_val : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 5 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [hb0, hb1, hb2, hb3, hb4]; decide
    rw [hcard_val]; norm_num

/-! ## Global Parameter Definitions and Numerical Certificates -/

noncomputable def globalEdgeTrim : ℝ := 21 / 100
noncomputable def globalBallRadius : ℝ := 7 / 500
noncomputable def globalVertexExclusion : ℝ := 3 * globalBallRadius / √2
noncomputable def globalWedgeRadius : ℝ := √(2 / 3) * globalEdgeTrim
noncomputable def globalGoodLength : ℝ := 6 * (1 - 2 * globalEdgeTrim) - 48 * globalVertexExclusion

lemma globalVertexExclusion_le_rat : globalVertexExclusion ≤ (42000 / 1414213 : ℝ) := by
  unfold globalVertexExclusion globalBallRadius
  have hs2 : (1414213 / 1000000 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1414213 / 1000000 : ℝ))]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma globalWedgeRadius_ge_rat : (1071651 / 6250000 : ℝ) ≤ globalWedgeRadius := by
  unfold globalWedgeRadius globalEdgeTrim
  have hs23 : (51031 / 62500 : ℝ) ≤ √(2 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (51031 / 62500 : ℝ))]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

lemma cert_global_separations :
    0 < globalEdgeTrim ∧ globalEdgeTrim < 1 / 2 ∧
    2 * globalVertexExclusion < globalEdgeTrim ∧
    2 * globalVertexExclusion < 1 / √2 ∧
    2 * globalVertexExclusion < globalWedgeRadius ∧
    4 * globalBallRadius < globalWedgeRadius ∧
    3 * globalBallRadius < √(2 / 3) := by
  have hv := globalVertexExclusion_le_rat
  have hR := globalWedgeRadius_ge_rat
  have hs2_hi : √2 ≤ (707107 / 500000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (707107 / 500000 : ℝ))]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv2 : 1 / (707107 / 500000 : ℝ) ≤ (1 : ℝ) / √2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hs2_hi
  have hs23 : (51031 / 62500 : ℝ) ≤ √(2 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (51031 / 62500 : ℝ))]; exact Real.sqrt_le_sqrt (by norm_num)
  unfold globalEdgeTrim globalBallRadius at *
  refine ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma cert_global_vertex_count :
    1 < vertexSolidFraction + 7 * wedgeSurfaceLower (globalVertexExclusion / (globalWedgeRadius - globalVertexExclusion)) := by
  have hv := globalVertexExclusion_le_rat
  have hR := globalWedgeRadius_ge_rat
  have hrat : globalVertexExclusion / (globalWedgeRadius - globalVertexExclusion) ≤ (209491 / 1000000 : ℝ) := by
    have hden : 0 < globalWedgeRadius - globalVertexExclusion := by linarith
    rw [div_le_iff₀ hden]; linarith
  have hA : (111 / 800 : ℝ) ≤ wedgeSurfaceLower (globalVertexExclusion / (globalWedgeRadius - globalVertexExclusion)) :=
    wedgeSurfaceLower_cert_209491_1000000.trans (antitone_wedgeSurfaceLower hrat)
  have homega := vertexSolidFraction_ge_rat
  linarith

lemma cert_global_overlap_count :
    1 < dihedralAlpha + 6 * wedgeSurfaceLower (2 * globalBallRadius / (globalWedgeRadius - 2 * globalBallRadius)) := by
  have hR := globalWedgeRadius_ge_rat
  have hrat : 2 * globalBallRadius / (globalWedgeRadius - 2 * globalBallRadius) ≤ (195171 / 1000000 : ℝ) := by
    unfold globalBallRadius at *
    have hden : 0 < globalWedgeRadius - 2 * (7 / 500) := by linarith
    rw [div_le_iff₀ hden]; linarith
  have hA : (35611 / 250000 : ℝ) ≤ wedgeSurfaceLower (2 * globalBallRadius / (globalWedgeRadius - 2 * globalBallRadius)) :=
    wedgeSurfaceLower_cert_195171_1000000.trans (antitone_wedgeSurfaceLower hrat)
  have ha := dihedralAlpha_ge_rat
  linarith

lemma cert_global_good_length_ge : (72636531 / 35355325 : ℝ) ≤ globalGoodLength := by
  unfold globalGoodLength globalEdgeTrim
  have hv := globalVertexExclusion_le_rat
  linarith

lemma cert_global_density_deficit :
    let b := localVoidFraction * globalGoodLength * (4 * Real.pi / 3) * globalBallRadius ^ 3 /
      (12 * globalBallRadius * (1 / (6 * √2)))
    0 < b ∧ 1 / (1 + b) < packingDensityUpperBound ∧
      packingDensityUpperBound < 1 - 1 / 1000000000000 := by
  intro b
  have hg := cert_global_good_length_ge
  have hpi := pi_gt_rat
  have hs2 : (1414213 / 1000000 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1414213 / 1000000 : ℝ))]; exact Real.sqrt_le_sqrt (by norm_num)
  have htet : (1 : ℝ) / (6 * √2) ≤ 1 / (6 * (1414213 / 1000000 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hb_pos : 0 < b := by
    dsimp only [b]; unfold localVoidFraction globalBallRadius
    have hg_pos : 0 < globalGoodLength := by linarith
    positivity
  have hb_ge : (304 / 100000000000000 : ℝ) ≤ b := by
    dsimp only [b]; unfold localVoidFraction globalBallRadius
    rw [le_div_iff₀ (by positivity)]
    have hden_le : 12 * (7 / 500 : ℝ) * (1 / (6 * √2)) ≤ 12 * (7 / 500 : ℝ) * (1 / (6 * (1414213 / 1000000 : ℝ))) := by linarith
    have hnum_ge : (51 / 20000000000 : ℝ) * (72636531 / 35355325 : ℝ) * (4 * (3141592 / 1000000) / 3) * (7 / 500) ^ 3 ≤
        (51 / 20000000000 : ℝ) * globalGoodLength * (4 * Real.pi / 3) * (7 / 500) ^ 3 := by
      nlinarith
    linarith
  refine ⟨hb_pos, ?_, by unfold packingDensityUpperBound; norm_num⟩
  rw [div_lt_iff₀ (by linarith)]
  unfold packingDensityUpperBound
  linarith

end TruthMines.Results.TetrahedronPackingDensity
