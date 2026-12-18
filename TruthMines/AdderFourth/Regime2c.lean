module

public import TruthMines.AdderFourth.Param
public import TruthMines.AdderFourth.Affine
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gu's Conjecture 5.4 for `h = 4`, all `n ≥ 1`, and `a ∈ [3/2, 17/10]`

Proves `TruthMines.AdderFourth.Regime2c.uniform_maximizes_regime2c` using the 3-point
imaginary-multiplier kernel `Param.kernel3` on `b = a - 1 ∈ [1/2, 7/10]` (`q ∈ [17/7, 3]`,
`s = q - 2 ∈ [3/7, 1]`).

The second-derivative comparison `Param.bounded_of_second_deriv` is reduced by symmetry
to `x ≥ 0, y ≥ 0, w ≥ 0, u ∈ [-1, 1]` and certified across three bands in `t = y / x`:
1. **Band 1 (`0 ≤ t ≤ 1/5`)**: negative-curvature Taylor bound `(1 + δ)^s ≤ 1 + s δ - (25/162) s(1-s) δ²`
   and `(1 + t²)^(1 - s/2) ≤ 1 + (1 - s/2) t²`, yielding a degree-3 Bernstein / AM-GM certificate
   in `(u², w²)` using exact rational moments up to order 4.
2. **Band 2 (`1/5 ≤ t ≤ 3/4`)**: negative-curvature bound on `k ∈ {1, 2, 3}` and quadratic tangents
   at `r₀ = 1, r₄ = 4` on `k ∈ {0, 4}`, with stereographic parameterization
   `|u| = (1 - z²)/(1 + z²), w = 2z/(1 + z²)` (`z ∈ [0, 1]`), certified by 2D Bernstein positivity.
3. **Band 3 (`y > 0, x / y ≤ 4/3`)**: symmetric per-`k` quadratic tangents at
   `r_k = (4, 1, 1/4, 1, 4)`, certified by a quadratic discriminant + Bernstein bound in `(u², w²)`.
-/

@[expose] public section

namespace TruthMines.AdderFourth.Regime2c

/-- Exact rational 1D monomial-to-Bernstein transformation matrix entry `M_{j, m}(a, b)`
for degree `n` on `[a, b]`. -/
def bernMatQ (n : ℕ) (a b : ℚ) (j m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (min j m + 1),
    ((Nat.choose j i : ℚ) / (Nat.choose n i : ℚ)) * (Nat.choose m i : ℚ) *
      (b - a) ^ i * a ^ (m - i)

noncomputable section

open Finset Function Real Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder TruthMines.AdderFourth

/-! ### 1. Elementary pointwise power inequalities for `s ∈ (0, 1]` -/

/-- For `r > 0`, `s ∈ [0, 1]`, and any `t : ℝ`,
`|t|^s ≤ r^(s/2) * (1 - s/2) + r^(s/2 - 1) * (s/2) * t^2`. -/
theorem rpow_le_quad_tangent {r s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    |t| ^ s ≤ r ^ (s / 2) * (1 - s / 2) + r ^ (s / 2 - 1) * (s / 2) * t ^ 2 := by
  have htsq : |t| ^ s = (t ^ 2) ^ (s / 2) := by
    rw [← sq_abs, ← rpow_natCast |t| 2, ← rpow_mul (abs_nonneg t)]
    congr 1; push_cast; ring
  rw [htsq]
  have hp : 0 ≤ s / 2 := by linarith
  have hq : 0 ≤ 1 - s / 2 := by linarith
  have hpq : s / 2 + (1 - s / 2) = 1 := by ring
  have hy := Real.geom_mean_le_arith_mean2_weighted hp hq (div_nonneg (sq_nonneg t) hr.le)
    (by norm_num : (0 : ℝ) ≤ 1) hpq
  rw [one_rpow, mul_one, mul_one] at hy
  have hmul : r ^ (s / 2) * (t ^ 2 / r) ^ (s / 2) = (t ^ 2) ^ (s / 2) := by
    rw [div_rpow (sq_nonneg t) hr.le, mul_div_cancel₀ _ (rpow_pos_of_pos hr _).ne']
  have hscale : r ^ (s / 2) * (t ^ 2 / r) ^ (s / 2) ≤
      r ^ (s / 2) * (s / 2 * (t ^ 2 / r) + (1 - s / 2)) :=
    mul_le_mul_of_nonneg_left hy (rpow_pos_of_pos hr _).le
  rw [hmul] at hscale
  have hrsub : r ^ (s / 2 - 1) = r ^ (s / 2) / r := by
    rw [rpow_sub hr, rpow_one]
  rw [hrsub]
  calc (t ^ 2) ^ (s / 2) ≤ r ^ (s / 2) * (s / 2 * (t ^ 2 / r) + (1 - s / 2)) := hscale
    _ = r ^ (s / 2) * (1 - s / 2) + r ^ (s / 2) / r * (s / 2) * t ^ 2 := by ring

/-- For `s ∈ [0, 1]` and `t : ℝ`, `(1 + t^2)^(1 - s/2) ≤ 1 + (1 - s/2) * t^2`. -/
theorem one_add_sq_rpow_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    (1 + t ^ 2) ^ (1 - s / 2) ≤ 1 + (1 - s / 2) * t ^ 2 := by
  have hp : 0 ≤ 1 - s / 2 := by linarith
  have hq : 0 ≤ s / 2 := by linarith
  have hpq : (1 - s / 2) + s / 2 = 1 := by ring
  have hy := Real.geom_mean_le_arith_mean2_weighted hp hq (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)
    (by norm_num : (0 : ℝ) ≤ 1) hpq
  rw [one_rpow, mul_one, mul_one] at hy
  linarith

/-- For `s ∈ [0, 1]` and `δ ∈ [-1, 4/5]`,
`(1 + δ)^s ≤ 1 + s * δ - (25/162) * s * (1 - s) * δ^2`. -/
theorem one_add_rpow_le_neg_curv {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlo : -1 ≤ δ) (hhi : δ ≤ 4 / 5) :
    (1 + δ) ^ s ≤ 1 + s * δ - (25 / 162 : ℝ) * s * (1 - s) * δ ^ 2 := by
  set c : ℝ := (25 / 162 : ℝ) * s * (1 - s)
  -- Let f(x) = 1 + s*x - c*x^2 - (1+x)^s; show f(δ) ≥ 0 on [-1, 4/5].
  -- Case δ = -1 separately (boundary where (1+x)^s is not differentiable if s < 1).
  by_cases hneg1 : δ = -1
  · subst hneg1
    have h0 : (1 + (-1 : ℝ)) ^ s = if s = 0 then 1 else 0 := by
      simp only [add_neg_cancel]
      by_cases hs : s = 0
      · simp [hs]
      · simp [hs, Real.zero_rpow hs]
    rw [h0]
    by_cases hs : s = 0
    · simp [hs, c]
    · simp only [hs, ↓reduceIte, c]
      nlinarith
  have hpos : 0 < 1 + δ := by
    have : -1 < δ := lt_of_le_of_ne hlo (Ne.symm hneg1)
    linarith
  -- On (-1, 4/5], f is C² with f(0) = 0, f'(0) = 0, and f''(x) = s(1-s)(1+x)^(s-2) - 2c ≥ 0.
  let f : ℝ → ℝ := fun x ↦ 1 + s * x - c * x ^ 2 - (1 + x) ^ s
  let f' : ℝ → ℝ := fun x ↦ s - 2 * c * x - s * (1 + x) ^ (s - 1)
  have hf_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + s * x - c * x ^ 2) (s - 2 * c * x) x := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 + s * x) s x := by
        simpa using ((hasDerivAt_id x).const_mul s).const_add (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (2 * c * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul c using 1; ring
      exact ha.sub hb
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ s) (s * (1 + x) ^ (s - 1)) x := by
      have hid : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      convert hid.rpow_const (Or.inl h1x.ne') using 1; ring
    exact h1.sub h2
  have hf'_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt f' (-2 * c - s * (s - 1) * (1 + x) ^ (s - 2)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ s - 2 * c * x) (-2 * c) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * c)).const_sub s
    have h2 : HasDerivAt (fun x : ℝ ↦ s * (1 + x) ^ (s - 1))
        (s * ((s - 1) * (1 + x) ^ (s - 2))) x := by
      have hid : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      have hr := hid.rpow_const (p := s - 1) (Or.inl h1x.ne')
      convert hr.const_mul s using 1; ring_nf
    have hsub := h1.sub h2
    convert hsub using 1
    ring_nf
  have hf''_nn : ∀ x ∈ Set.Ioo (-1 : ℝ) (4 / 5),
      0 ≤ -2 * c - s * (s - 1) * (1 + x) ^ (s - 2) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h1x_le : 1 + x ≤ 9 / 5 := by linarith [hx.2]
    have hpow : (9 / 5 : ℝ) ^ (s - 2) ≤ (1 + x) ^ (s - 2) :=
      Real.rpow_le_rpow_of_nonpos h1x h1x_le (by linarith)
    have h95 : (25 / 81 : ℝ) ≤ (9 / 5 : ℝ) ^ (s - 2) := by
      have hsq : (25 / 81 : ℝ) = (9 / 5 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [hsq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hge : (25 / 81 : ℝ) ≤ (1 + x) ^ (s - 2) := h95.trans hpow
    have hss : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
    have : (25 / 81 : ℝ) * (s * (1 - s)) ≤ (1 + x) ^ (s - 2) * (s * (1 - s)) :=
      mul_le_mul_of_nonneg_right hge hss
    simp only [c]; linarith
  have hf'0 : f' 0 = 0 := by simp [f']
  have hf0 : f 0 = 0 := by simp [f]
  -- f' is monotone on (-1, 4/5], hence f' ≥ 0 on [0, 4/5] and f' ≤ 0 on (-1, 0].
  have hgoal : 0 ≤ f δ := by
    rcases le_total 0 δ with hδ0 | hδ0
    · -- δ ∈ [0, 4/5]
      have hf'_nn : ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ f' x := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0, hf'0]
        have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hcont : ContinuousOn f' (Set.Icc 0 x) := by
          intro y hy
          exact (hf'_deriv y ⟨by linarith [hy.1], by linarith [hy.2, hx.2, hhi]⟩).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ f' (Set.Ioo 0 x) := fun y hy ↦
          (hf'_deriv y ⟨by linarith [hy.1], by linarith [hy.2, hx.2, hhi]⟩).differentiableAt.differentiableWithinAt
        obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f' hxpos hcont hdiff
        have hξd := (hf'_deriv ξ ⟨by linarith [hξ.1], by linarith [hξ.2, hx.2, hhi]⟩).deriv
        have hξnn := hf''_nn ξ ⟨by linarith [hξ.1], by linarith [hξ.2, hx.2, hhi]⟩
        rw [hξd, hf'0, sub_zero, sub_zero] at hξeq
        have : 0 ≤ f' x / x := by linarith
        exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      by_cases hδeq : δ = 0
      · rw [hδeq, hf0]
      have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδeq)
      have hcont : ContinuousOn f (Set.Icc 0 δ) := fun y hy ↦
        (hf_deriv y ⟨by linarith [hy.1], by linarith [hy.2, hhi]⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 δ) := fun y hy ↦
        (hf_deriv y ⟨by linarith [hy.1], by linarith [hy.2, hhi]⟩).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f hδpos hcont hdiff
      have hξd := (hf_deriv ξ ⟨by linarith [hξ.1], by linarith [hξ.2, hhi]⟩).deriv
      have hξnn := hf'_nn ξ ⟨hξ.1.le, hξ.2.le⟩
      rw [hξd, hf0, sub_zero, sub_zero] at hξeq
      have : 0 ≤ f δ / δ := by linarith
      exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    · -- δ ∈ (-1, 0]
      have hf'_np : ∀ x ∈ Set.Icc δ (0 : ℝ), f' x ≤ 0 := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0, hf'0]
        have hxneg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have hcont : ContinuousOn f' (Set.Icc x 0) := fun y hy ↦
          (hf'_deriv y ⟨by linarith [hy.1, hx.1, hpos], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ f' (Set.Ioo x 0) := fun y hy ↦
          (hf'_deriv y ⟨by linarith [hy.1, hx.1, hpos], by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt
        obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f' hxneg hcont hdiff
        have hξd := (hf'_deriv ξ ⟨by linarith [hξ.1, hx.1, hpos], by linarith [hξ.2]⟩).deriv
        have hξnn := hf''_nn ξ ⟨by linarith [hξ.1, hx.1, hpos], by linarith [hξ.2]⟩
        rw [hξd, hf'0, zero_sub, zero_sub] at hξeq
        have : 0 ≤ (-f' x) / (-x) := by linarith
        have hmx : 0 < -x := by linarith
        have : 0 ≤ -f' x := by
          have := mul_nonneg this hmx.le
          rwa [div_mul_cancel₀ _ hmx.ne'] at this
        linarith
      by_cases hδeq : δ = 0
      · rw [hδeq, hf0]
      have hδneg : δ < 0 := lt_of_le_of_ne hδ0 hδeq
      have hcont : ContinuousOn f (Set.Icc δ 0) := fun y hy ↦
        (hf_deriv y ⟨by linarith [hy.1, hpos], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Set.Ioo δ 0) := fun y hy ↦
        (hf_deriv y ⟨by linarith [hy.1, hpos], by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f hδneg hcont hdiff
      have hξd := (hf_deriv ξ ⟨by linarith [hξ.1, hpos], by linarith [hξ.2]⟩).deriv
      have hξnp := hf'_np ξ ⟨hξ.1.le, hξ.2.le⟩
      rw [hξd, hf0, zero_sub, zero_sub] at hξeq
      have : (-f δ) / (-δ) ≤ 0 := by linarith
      have hmδ : 0 < -δ := by linarith
      have : -f δ ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg this hmδ.le
        rwa [div_mul_cancel₀ _ hmδ.ne'] at this
      linarith
  simp only [f] at hgoal
  linarith

/-! ### 2. Exact rational formulas for `g^(q-2)/G0`, `1/g`, and moments -/

section RealMoments

def sParam (v : Param) : ℝ := v.q - 2
def cNeg (v : Param) : ℝ := (25 / 162 : ℝ) * sParam v * (1 - sParam v)

/-- `g k ^ (q - 2) / G0 = (Z / 256) * ![1, 4/t1, 6/t2, 4/t1, 1] k`. -/
def gsG0 (v : Param) : Count 4 → ℝ :=
  ![v.Z / 256, v.Z / 256 * (4 / v.t1), v.Z / 256 * (6 / v.t2),
    v.Z / 256 * (4 / v.t1), v.Z / 256]

/-- `1 / g k = (Z / 16) * ![1, 1/t1, 1/t2, 1/t1, 1] k`. -/
def invG (v : Param) : Count 4 → ℝ :=
  ![v.Z / 16, v.Z / 16 / v.t1, v.Z / 16 / v.t2, v.Z / 16 / v.t1, v.Z / 16]

/-- Raw even vector `eRaw` such that `v.he k = √(v.p0 * v.p1) * eRaw v k`. -/
def eRaw (v : Param) : Count 4 → ℝ :=
  ![-6 * v.r2 + v.r2 ^ 2, -v.r2 ^ 2, 2 * v.r2 + v.r2 ^ 2, -v.r2 ^ 2, -6 * v.r2 + v.r2 ^ 2]

/-- Raw odd vector `oRaw` such that `v.ho k = √(v.p1 * v.r2) * oRaw v k`. -/
def oRaw (v : Param) : Count 4 → ℝ :=
  ![-4 * (1 - v.r2), -2 * (1 + v.r2), 0, 2 * (1 + v.r2), 4 * (1 - v.r2)]

theorem gsG0_eq (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 2) / v.G0 = gsG0 v k := by
  have hc : 0 < v.c := v.c_pos
  have hZ : 0 < v.Z := v.Z_pos
  have ht1 : 0 < v.t1 := v.t1_pos
  have ht2 : 0 < v.t2 := v.t2_pos
  have hcq : v.c ^ (v.q - 2) / (v.c ^ v.q * v.Z) = v.Z / 256 := by
    have h1 : v.c ^ v.q = v.c ^ (v.q - 2) * v.c ^ (2 : ℝ) := by
      rw [← rpow_add hc]; congr 1; ring
    have h2 : v.c ^ (2 : ℝ) = v.c ^ 2 := by norm_cast
    rw [h1, h2]
    have hcp : v.c ^ (v.q - 2) ≠ 0 := (rpow_pos_of_pos hc _).ne'
    unfold Param.c
    field_simp [hcp, hZ.ne']
    ring
  have ht1q : v.t1 ^ (v.q - 2) = 4 / v.t1 := by
    have hbq : v.b * (v.q - 2) = 1 - v.b := by linarith [v.b_mul_q]
    unfold Param.t1
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 4), hbq, rpow_sub (by norm_num), rpow_one]
  have ht2q : v.t2 ^ (v.q - 2) = 6 / v.t2 := by
    have hbq : v.b * (v.q - 2) = 1 - v.b := by linarith [v.b_mul_q]
    unfold Param.t2
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 6), hbq, rpow_sub (by norm_num), rpow_one]
  rw [v.G0_eq]
  fin_cases k <;> simp [Param.g, gsG0]
  · exact hcq
  · rw [mul_rpow hc.le ht1.le, ht1q, mul_div_right_comm, hcq]
  · rw [mul_rpow hc.le ht2.le, ht2q, mul_div_right_comm, hcq]
  · rw [mul_rpow hc.le ht1.le, ht1q, mul_div_right_comm, hcq]
  · exact hcq

theorem invG_eq (v : Param) (k : Count 4) : (v.g k)⁻¹ = invG v k := by
  have hZ : v.Z ≠ 0 := v.Z_pos.ne'
  have ht1 : v.t1 ≠ 0 := v.t1_pos.ne'
  have ht2 : v.t2 ≠ 0 := v.t2_pos.ne'
  fin_cases k <;> simp [Param.g, Param.c, invG] <;> field_simp [hZ, ht1, ht2]

theorem he_eq (v : Param) (k : Count 4) :
    v.he k = √(v.p0 * v.p1) * eRaw v k := by
  fin_cases k <;> simp [Param.he, eRaw]

theorem ho_eq (v : Param) (hm4 : 0 < v.m4) (k : Count 4) :
    v.ho k = √(v.p1 * v.r2) * oRaw v k := by
  have hp1 : 0 ≤ v.p1 := by unfold Param.p1; positivity [hm4]
  have hr2 : 0 ≤ v.r2 := by unfold Param.r2; exact div_nonneg hm4.le v.neg_m2_pos.le
  have hsq : √(v.p1 * v.r2) = √v.p1 * v.rad := by
    unfold Param.rad; exact Real.sqrt_mul hp1 v.r2
  rw [hsq]
  fin_cases k <;> simp [Param.ho, oRaw] <;> ring

/-- Weighted even/odd moment sums for any symmetric weight `w : Count 4 → ℝ`
(`w 4 = w 0`, `w 3 = w 1`). -/
def wE2 (v : Param) (w : Count 4 → ℝ) : ℝ :=
  ∑ k : Count 4, gsG0 v k * w k * v.he k ^ 2

def wO2 (v : Param) (w : Count 4 → ℝ) : ℝ :=
  ∑ k : Count 4, gsG0 v k * w k * v.ho k ^ 2

def wE4 (v : Param) (w : Count 4 → ℝ) : ℝ :=
  ∑ k : Count 4, gsG0 v k * w k * v.he k ^ 4 * invG v k ^ 2

def wO4 (v : Param) (w : Count 4 → ℝ) : ℝ :=
  ∑ k : Count 4, gsG0 v k * w k * v.ho k ^ 4 * invG v k ^ 2

def wM4e (v : Param) (w : Count 4 → ℝ) : ℝ :=
  ∑ k : Count 4, gsG0 v k * w k * v.he k ^ 2 * v.ho k ^ 2 * invG v k ^ 2

def wE3r (v : Param) (w : Count 4 → ℝ) : ℝ :=
  (v.p0 * v.p1) * ∑ k : Count 4, gsG0 v k * w k * eRaw v k ^ 3 * invG v k

def wM3r (v : Param) (w : Count 4 → ℝ) : ℝ :=
  (v.p1 * v.r2) * ∑ k : Count 4, gsG0 v k * w k * eRaw v k * oRaw v k ^ 2 * invG v k

private theorem sum_count4 (f : Count 4 → ℝ) :
    ∑ k : Count 4, f k = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

theorem sum_weighted_d2 (v : Param) (wt : Count 4 → ℝ)
    (h04 : wt 4 = wt 0) (h13 : wt 3 = wt 1) (u w : ℝ) :
    ∑ k : Count 4, gsG0 v k * wt k * (u * v.he k + w * v.ho k) ^ 2 =
      wE2 v wt * u ^ 2 + wO2 v wt * w ^ 2 := by
  simp only [sum_count4, wE2, wO2, gsG0, Param.he, Param.ho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h04, h13]
  ring

theorem sum_weighted_d3 (v : Param) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) (wt : Count 4 → ℝ)
    (h04 : wt 4 = wt 0) (h13 : wt 3 = wt 1) (u w : ℝ) :
    ∑ k : Count 4, gsG0 v k * wt k * (u * v.he k + w * v.ho k) ^ 3 * invG v k =
      u * √(v.p0 * v.p1) * (wE3r v wt * u ^ 2 + 3 * wM3r v wt * w ^ 2) := by
  have hp1 : 0 ≤ v.p1 := by unfold Param.p1; positivity [hm4]
  have hr2 : 0 ≤ v.r2 := by unfold Param.r2; exact div_nonneg hm4.le v.neg_m2_pos.le
  have hsqE : √(v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
  have hsqO : √(v.p1 * v.r2) ^ 2 = v.p1 * v.r2 := Real.sq_sqrt (mul_nonneg hp1 hr2)
  have hhe : ∀ k, v.he k = √(v.p0 * v.p1) * eRaw v k := he_eq v
  have hho : ∀ k, v.ho k = √(v.p1 * v.r2) * oRaw v k := ho_eq v hm4
  simp_rw [hhe, hho]
  simp only [sum_count4, wE3r, wM3r, gsG0, invG, eRaw, oRaw,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h04, h13]
  set sE := √(v.p0 * v.p1)
  set sO := √(v.p1 * v.r2)
  calc _ = sE * u * (sE ^ 2 * u ^ 2 *
        (v.Z / 256 * wt 0 * (-6 * v.r2 + v.r2 ^ 2) ^ 3 * (v.Z / 16) +
         v.Z / 256 * (4 / v.t1) * wt 1 * (-v.r2 ^ 2) ^ 3 * (v.Z / 16 / v.t1) +
         v.Z / 256 * (6 / v.t2) * wt 2 * (2 * v.r2 + v.r2 ^ 2) ^ 3 * (v.Z / 16 / v.t2) +
         v.Z / 256 * (4 / v.t1) * wt 1 * (-v.r2 ^ 2) ^ 3 * (v.Z / 16 / v.t1) +
         v.Z / 256 * wt 0 * (-6 * v.r2 + v.r2 ^ 2) ^ 3 * (v.Z / 16)) +
       3 * (sO ^ 2 * w ^ 2) *
        (v.Z / 256 * wt 0 * (-6 * v.r2 + v.r2 ^ 2) * (-4 * (1 - v.r2)) ^ 2 * (v.Z / 16) +
         v.Z / 256 * (4 / v.t1) * wt 1 * (-v.r2 ^ 2) * (-2 * (1 + v.r2)) ^ 2 * (v.Z / 16 / v.t1) +
         v.Z / 256 * (6 / v.t2) * wt 2 * (2 * v.r2 + v.r2 ^ 2) * 0 ^ 2 * (v.Z / 16 / v.t2) +
         v.Z / 256 * (4 / v.t1) * wt 1 * (-v.r2 ^ 2) * (2 * (1 + v.r2)) ^ 2 * (v.Z / 16 / v.t1) +
         v.Z / 256 * wt 0 * (-6 * v.r2 + v.r2 ^ 2) * (4 * (1 - v.r2)) ^ 2 * (v.Z / 16))) := by ring
    _ = _ := by rw [hsqE, hsqO]; ring

theorem sum_weighted_d4 (v : Param) (wt : Count 4 → ℝ)
    (h04 : wt 4 = wt 0) (h13 : wt 3 = wt 1) (u w : ℝ) :
    ∑ k : Count 4, gsG0 v k * wt k * (u * v.he k + w * v.ho k) ^ 4 * invG v k ^ 2 =
      wE4 v wt * u ^ 4 + 6 * wM4e v wt * u ^ 2 * w ^ 2 + wO4 v wt * w ^ 4 := by
  simp only [sum_count4, wE4, wM4e, wO4, gsG0, invG, Param.he, Param.ho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h04, h13]
  ring

/-! ### 3. Symmetry reduction and the three analytic bands -/

/-- Symmetry reduction of `Param.bounded_of_second_deriv` to `0 ≤ x`, `0 ≤ y`, `0 ≤ w`. -/
theorem bounded_of_second_deriv_nonneg (v : Param)
    (hb_lt : v.b < 1) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0)
    (h : ∀ u w x y : ℝ, u ^ 2 + w ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 →
      0 ≤ x → 0 ≤ y → 0 ≤ w →
      (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) ≤
        x ^ 2 + (v.q - 1) * y ^ 2) :
    v.kernel3.Bounded v.a v.C := by
  apply v.bounded_of_second_deriv hb_lt hm4 hp0
  intro u w x y huw hxy
  have hG0 : 0 < v.G0 := v.G0_pos
  -- Rewrite the LHS by factoring out `v.g k ^ (v.q - 2) / v.G0 = gsG0 v k`.
  have hrew : ∀ (u' w' x' y' : ℝ),
      (v.q - 1) * ∑ k : Count 4, (u' * v.he k + w' * v.ho k) ^ 2 *
          |x' * v.g k + y' * (u' * v.he k + w' * v.ho k)| ^ (v.q - 2) =
      v.G0 * ((v.q - 1) * ∑ k : Count 4, gsG0 v k * (u' * v.he k + w' * v.ho k) ^ 2 *
          |x' + y' * ((u' * v.he k + w' * v.ho k) * invG v k)| ^ (v.q - 2)) := by
    intro u' w' x' y'
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    have hgk : 0 < v.g k := v.g_pos k
    have hfac : x' * v.g k + y' * (u' * v.he k + w' * v.ho k) =
        v.g k * (x' + y' * ((u' * v.he k + w' * v.ho k) * invG v k)) := by
      rw [← invG_eq]; field_simp [hgk.ne']
    rw [hfac, abs_mul, abs_of_pos hgk, mul_rpow hgk.le (abs_nonneg _), ← gsG0_eq]
    field_simp [hG0.ne']
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ hG0.le
  -- Step 1: WLOG 0 ≤ x by negating (x, y).
  suffices h1 : ∀ u w x y : ℝ, u ^ 2 + w ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 → 0 ≤ x →
      (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) ≤
        x ^ 2 + (v.q - 1) * y ^ 2 by
    rcases le_total 0 x with hx | hx
    · exact h1 u w x y huw hxy hx
    · have hneg := h1 u w (-x) (-y) huw (by linarith) (by linarith)
      have hrhs : (-x) ^ 2 + (v.q - 1) * (-y) ^ 2 = x ^ 2 + (v.q - 1) * y ^ 2 := by ring
      rw [hrhs] at hneg
      have hlhs : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
            |-x + -y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) =
          ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
            |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) := by
        apply Finset.sum_congr rfl; intro k _
        have habs : |-x + -y * ((u * v.he k + w * v.ho k) * invG v k)| =
            |x + y * ((u * v.he k + w * v.ho k) * invG v k)| := by
          rw [← abs_neg]; congr 1; ring
        rw [habs]
      rwa [hlhs] at hneg
  intro u w x y huw hxy hx
  -- Step 2: WLOG 0 ≤ y by negating (y, u, w).
  suffices h2 : ∀ u w x y : ℝ, u ^ 2 + w ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 → 0 ≤ x → 0 ≤ y →
      (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) ≤
        x ^ 2 + (v.q - 1) * y ^ 2 by
    rcases le_total 0 y with hy | hy
    · exact h2 u w x y huw hxy hx hy
    · have hneg := h2 (-u) (-w) x (-y) (by linarith) (by linarith) hx (by linarith)
      have hrhs : x ^ 2 + (v.q - 1) * (-y) ^ 2 = x ^ 2 + (v.q - 1) * y ^ 2 := by ring
      rw [hrhs] at hneg
      have hlhs : ∑ k : Count 4, gsG0 v k * (-u * v.he k + -w * v.ho k) ^ 2 *
            |x + -y * ((-u * v.he k + -w * v.ho k) * invG v k)| ^ (v.q - 2) =
          ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
            |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) := by
        apply Finset.sum_congr rfl; intro k _
        have hd : (-u * v.he k + -w * v.ho k) ^ 2 = (u * v.he k + w * v.ho k) ^ 2 := by ring
        have ha : x + -y * ((-u * v.he k + -w * v.ho k) * invG v k) =
            x + y * ((u * v.he k + w * v.ho k) * invG v k) := by ring
        rw [hd, ha]
      rwa [hlhs] at hneg
  intro u w x y huw hxy hx hy
  -- Step 3: WLOG 0 ≤ w by reversing k ↔ 4 - k.
  rcases le_total 0 w with hw | hw
  · exact h u w x y huw hxy hx hy hw
  · have hneg := h u (-w) x y (by linarith) hxy hx hy (by linarith)
    have hlhs : ∑ k : Count 4, gsG0 v k * (u * v.he k + -w * v.ho k) ^ 2 *
          |x + y * ((u * v.he k + -w * v.ho k) * invG v k)| ^ (v.q - 2) =
        ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) := by
      simp only [sum_count4, gsG0, invG, Param.he, Param.ho,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h04 : (u * (√(v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2)) +
          -w * (√v.p1 * (-4 * v.rad * (1 - v.r2)))) =
          (u * (√(v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2)) +
          w * (√v.p1 * (4 * v.rad * (1 - v.r2)))) := by ring
      have h40 : (u * (√(v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2)) +
          -w * (√v.p1 * (4 * v.rad * (1 - v.r2)))) =
          (u * (√(v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2)) +
          w * (√v.p1 * (-4 * v.rad * (1 - v.r2)))) := by ring
      have h13 : (u * (√(v.p0 * v.p1) * (-v.r2 ^ 2)) +
          -w * (√v.p1 * (-2 * v.rad * (1 + v.r2)))) =
          (u * (√(v.p0 * v.p1) * (-v.r2 ^ 2)) +
          w * (√v.p1 * (2 * v.rad * (1 + v.r2)))) := by ring
      have h31 : (u * (√(v.p0 * v.p1) * (-v.r2 ^ 2)) +
          -w * (√v.p1 * (2 * v.rad * (1 + v.r2)))) =
          (u * (√(v.p0 * v.p1) * (-v.r2 ^ 2)) +
          w * (√v.p1 * (-2 * v.rad * (1 + v.r2)))) := by ring
      rw [h04, h40, h13, h31]; ring_nf
    rwa [hlhs] at hneg

/-! #### Band 1 (`0 < x`, `0 ≤ y ≤ x / 5`) -/

def wtOne : Count 4 → ℝ := fun _ ↦ 1

def band1A0u (v : Param) : ℝ := 1 - (v.q - 1) * wE2 v wtOne
def band1A0w (v : Param) : ℝ := 1 - (v.q - 1) * wO2 v wtOne
def band1A2uu (v : Param) : ℝ :=
  (v.q - 1) * (1 - (1 - sParam v / 2) * wE2 v wtOne + cNeg v * wE4 v wtOne)
def band1A2uw (v : Param) : ℝ :=
  (v.q - 1) * (2 - (1 - sParam v / 2) * (wE2 v wtOne + wO2 v wtOne) + 6 * cNeg v * wM4e v wtOne)
def band1A2ww (v : Param) : ℝ :=
  (v.q - 1) * (1 - (1 - sParam v / 2) * wO2 v wtOne + cNeg v * wO4 v wtOne)
def band1K (v : Param) : ℝ :=
  ((v.q - 1) * sParam v * (1 + (1 - sParam v / 2) / 25)) ^ 2 * (v.p0 * v.p1)

def band1C0 (v : Param) : ℝ := 4 * band1A0w v * band1A2ww v
def band1C1 (v : Param) : ℝ :=
  4 * (band1A0w v * band1A2uw v + band1A0u v * band1A2ww v) - band1K v * (3 * wM3r v wtOne) ^ 2
def band1C2 (v : Param) : ℝ :=
  4 * (band1A0w v * band1A2uu v + band1A0u v * band1A2uw v) -
    band1K v * (2 * wE3r v wtOne * (3 * wM3r v wtOne))
def band1C3 (v : Param) : ℝ :=
  4 * band1A0u v * band1A2uu v - band1K v * wE3r v wtOne ^ 2

theorem band1_sound (v : Param)
    (hs0 : 0 ≤ sParam v) (hs1 : sParam v ≤ 1) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0)
    (hR : ∀ k : Count 4, (v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2 ≤ 16)
    (ha0u : 0 < band1A0u v) (ha0w : 0 < band1A0w v)
    (hc0 : 0 ≤ band1C0 v) (hc2 : 0 ≤ band1C2 v) (hc3 : 0 ≤ band1C3 v)
    (hdisc : 0 ≤ band1C1 v ∨ 0 ≤ 4 * band1C0 v * band1C2 v - band1C1 v ^ 2)
    {u w x y : ℝ} (huw : u ^ 2 + w ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (hx : 0 < x) (hy : 0 ≤ y) (ht_hi : y ≤ x / 5) :
    (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) ≤
      x ^ 2 + (v.q - 1) * y ^ 2 := by
  set s := sParam v
  have hqs : v.q - 2 = s := rfl
  have hq1 : v.q - 1 = s + 1 := by simp only [s, sParam]; ring
  set t := y / x
  have ht0 : 0 ≤ t := div_nonneg hy hx.le
  have ht5 : t ≤ 1 / 5 := (div_le_iff₀ hx).mpr (by linarith)
  have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
  have hx2_eq : x ^ 2 = (1 + t ^ 2)⁻¹ := by
    have : x ^ 2 * (1 + t ^ 2) = 1 := by
      simp only [t]; field_simp [hx.ne']; linarith
    exact eq_inv_of_mul_eq_one_left this
  -- Factor `x^s` out of the sum; dividing by `x^2 > 0` gives `(1 + t^2)^(1 - s/2)`.
  have hgs_nn : ∀ k : Count 4, 0 ≤ gsG0 v k := by
    intro k; have := v.Z_pos; have := v.t1_pos; have := v.t2_pos
    fin_cases k <;> simp [gsG0] <;> positivity
  have hq1_nn : 0 ≤ v.q - 1 := by linarith [v.q_gt_one]
  have hxs_div : x ^ s / x ^ 2 = (1 + t ^ 2) ^ (1 - s / 2) := by
    have hx_pow : x ^ s = (x ^ 2) ^ (s / 2) := by
      rw [← rpow_natCast x 2, ← rpow_mul hx.le]; congr 1; push_cast; ring
    rw [hx_pow, hx2_eq, inv_rpow h1t2_pos.le, div_inv_eq_mul, inv_mul_eq_div]
    have h1 : (1 + t ^ 2) / (1 + t ^ 2) ^ (s / 2) = (1 + t ^ 2) ^ (1 - s / 2) := by
      rw [rpow_sub h1t2_pos, rpow_one]
    exact h1
  have hsum_fac : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ s =
      x ^ s * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
    have h1 : x + y * ((u * v.he k + w * v.ho k) * invG v k) =
        x * (1 + t * ((u * v.he k + w * v.ho k) * invG v k)) := by
      simp only [t]; field_simp [hx.ne']
    rw [h1, abs_mul, abs_of_pos hx, mul_rpow hx.le (abs_nonneg _)]; ring
  -- Bound `|1 + t * r_k|^s` by negative-curvature Taylor bound.
  have hsum_le : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s ≤
      ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        (1 + s * (t * ((u * v.he k + w * v.ho k) * invG v k)) -
          cNeg v * (t * ((u * v.he k + w * v.ho k) * invG v k)) ^ 2) := by
    apply Finset.sum_le_sum; intro k _
    set rk := (u * v.he k + w * v.ho k) * invG v k
    have hrk_sq : rk ^ 2 ≤ 16 := by
      have hcs : rk ^ 2 ≤ (u ^ 2 + w ^ 2) * ((v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2) := by
        have : (u ^ 2 + w ^ 2) * ((v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2) - rk ^ 2 =
            (u * (v.ho k * invG v k) - w * (v.he k * invG v k)) ^ 2 := by
          simp only [rk]; ring
        nlinarith [sq_nonneg (u * (v.ho k * invG v k) - w * (v.he k * invG v k))]
      rw [huw, one_mul] at hcs
      exact hcs.trans (hR k)
    have hrk_abs : |rk| ≤ 4 := by
      rw [← sq_abs] at hrk_sq
      nlinarith [abs_nonneg rk]
    have hδ_abs : |t * rk| ≤ 4 / 5 := by
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [abs_nonneg rk]
    have hδ_lo : -1 ≤ t * rk := by linarith [(abs_le.mp hδ_abs).1]
    have hδ_hi : t * rk ≤ 4 / 5 := (abs_le.mp hδ_abs).2
    have h1δ_nn : 0 ≤ 1 + t * rk := by linarith [(abs_le.mp hδ_abs).1]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hgs_nn k) (sq_nonneg _))
    rw [abs_of_nonneg h1δ_nn]
    exact one_add_rpow_le_neg_curv hs0 hs1 hδ_lo hδ_hi
  have hsum_nn : 0 ≤ ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
      |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s :=
    Finset.sum_nonneg fun k _ ↦ by positivity [hgs_nn k]
  -- Evaluate the Taylor upper bound via weighted moments.
  set S0 := wE2 v wtOne * u ^ 2 + wO2 v wtOne * w ^ 2
  set S1 := u * √(v.p0 * v.p1) * (wE3r v wtOne * u ^ 2 + 3 * wM3r v wtOne * w ^ 2)
  set S2 := wE4 v wtOne * u ^ 4 + 6 * wM4e v wtOne * u ^ 2 * w ^ 2 + wO4 v wtOne * w ^ 4
  have hS2_nn : 0 ≤ S2 := by
    change 0 ≤ wE4 v wtOne * u ^ 4 + 6 * wM4e v wtOne * u ^ 2 * w ^ 2 + wO4 v wtOne * w ^ 4
    rw [← sum_weighted_d4 v wtOne rfl rfl u w]
    exact Finset.sum_nonneg fun k _ ↦ by
      simp only [wtOne, mul_one]; exact mul_nonneg (mul_nonneg (hgs_nn k) (by positivity)) (sq_nonneg _)
  have hsum_eval : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        (1 + s * (t * ((u * v.he k + w * v.ho k) * invG v k)) -
          cNeg v * (t * ((u * v.he k + w * v.ho k) * invG v k)) ^ 2) =
      S0 + s * t * S1 - cNeg v * t ^ 2 * S2 := by
    have hsplit : ∀ k : Count 4,
        gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          (1 + s * (t * ((u * v.he k + w * v.ho k) * invG v k)) -
            cNeg v * (t * ((u * v.he k + w * v.ho k) * invG v k)) ^ 2) =
        gsG0 v k * wtOne k * (u * v.he k + w * v.ho k) ^ 2 +
        s * t * (gsG0 v k * wtOne k * (u * v.he k + w * v.ho k) ^ 3 * invG v k) +
        (-(cNeg v * t ^ 2)) * (gsG0 v k * wtOne k * (u * v.he k + w * v.ho k) ^ 4 * invG v k ^ 2) := by
      intro k; simp only [wtOne]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_weighted_d2 v wtOne rfl rfl, sum_weighted_d3 v hm4 hp0 wtOne rfl rfl,
      sum_weighted_d4 v wtOne rfl rfl]
    simp only [S0, S1, S2]; ring
  -- Combine `(1 + t^2)^(1 - s/2) ≤ 1 + (1 - s/2) * t^2` with `hsum_le`.
  have h1st_nn : 0 ≤ 1 + (1 - s / 2) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hprod_le : (1 + t ^ 2) ^ (1 - s / 2) *
        ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s ≤
      (1 + (1 - s / 2) * t ^ 2) * (S0 + s * t * S1 - cNeg v * t ^ 2 * S2) := by
    calc _ ≤ (1 + (1 - s / 2) * t ^ 2) *
            ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
              |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s :=
          mul_le_mul_of_nonneg_right (one_add_sq_rpow_le hs0 hs1 t) hsum_nn
      _ ≤ (1 + (1 - s / 2) * t ^ 2) * (S0 + s * t * S1 - cNeg v * t ^ 2 * S2) := by
          rw [← hsum_eval]; exact mul_le_mul_of_nonneg_left hsum_le h1st_nn
  -- Bound the product by a quadratic in `t`: drop `-(1 - s/2) * cNeg * t^4 * S2 ≤ 0`
  -- and bound `s * S1 * (t + (1 - s/2) * t^3) ≤ s * |S1| * (1 + (1 - s/2)/25) * t`.
  have hcNeg_nn : 0 ≤ cNeg v := by unfold cNeg; nlinarith only [hs0, hs1]
  have ht4_np : -((1 - s / 2) * cNeg v * t ^ 4 * S2) ≤ 0 := by
    have h1s : 0 ≤ 1 - s / 2 := by linarith only [hs1]
    have hmul : 0 ≤ (1 - s / 2) * cNeg v * t ^ 4 * S2 :=
      mul_nonneg (mul_nonneg (mul_nonneg h1s hcNeg_nn) (by positivity)) hS2_nn
    linarith only [hmul]
  have hlin_le : s * S1 * (t + (1 - s / 2) * t ^ 3) ≤
      s * |S1| * (1 + (1 - s / 2) / 25) * t := by
    have ht3 : t ^ 3 ≤ t / 25 := by
      have : t ^ 2 ≤ 1 / 25 := by nlinarith only [ht0, ht5]
      nlinarith only [ht0, this]
    have ht_fac : 0 ≤ t + (1 - s / 2) * t ^ 3 := by
      have : 0 ≤ 1 - s / 2 := by linarith only [hs1]
      positivity
    have h1 : s * S1 * (t + (1 - s / 2) * t ^ 3) ≤ s * |S1| * (t + (1 - s / 2) * t ^ 3) := by
      apply mul_le_mul_of_nonneg_right _ ht_fac
      exact mul_le_mul_of_nonneg_left (le_abs_self S1) hs0
    have h2 : t + (1 - s / 2) * t ^ 3 ≤ (1 + (1 - s / 2) / 25) * t := by
      nlinarith only [hs1, ht3]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 (abs_nonneg S1))
    linarith only [h1, h3]
  -- Quadratic in `t`: `A0 - B1 * t + A2 * t^2 ≥ 0`.
  set A0 := band1A0u v * u ^ 2 + band1A0w v * w ^ 2
  set A2 := band1A2uu v * u ^ 4 + band1A2uw v * u ^ 2 * w ^ 2 + band1A2ww v * w ^ 4
  set B1 := (v.q - 1) * s * |S1| * (1 + (1 - s / 2) / 25)
  have hA0_pos : 0 < A0 := by
    change 0 < band1A0u v * u ^ 2 + band1A0w v * w ^ 2
    rcases lt_or_eq_of_le (sq_nonneg u) with hu | hu
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0u hu) (mul_nonneg ha0w.le (sq_nonneg w))
    · have hw : 0 < w ^ 2 := by linarith only [huw, hu]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha0u.le (sq_nonneg u)) (mul_pos ha0w hw)
  have hdisc_nn : 0 ≤ 4 * A0 * A2 - B1 ^ 2 := by
    have hp1 : 0 ≤ v.p1 := by unfold Param.p1; positivity [hm4]
    have hsq : √(v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
    have hB1sq : B1 ^ 2 = band1K v * u ^ 2 * (wE3r v wtOne * u ^ 2 + 3 * wM3r v wtOne * w ^ 2) ^ 2 := by
      simp only [B1, band1K, S1]
      rw [mul_pow, mul_pow, mul_pow, sq_abs]
      have : (u * √(v.p0 * v.p1) * (wE3r v wtOne * u ^ 2 + 3 * wM3r v wtOne * w ^ 2)) ^ 2 =
          u ^ 2 * √(v.p0 * v.p1) ^ 2 * (wE3r v wtOne * u ^ 2 + 3 * wM3r v wtOne * w ^ 2) ^ 2 := by ring
      rw [this, hsq]; ring
    have hexp4 : 4 * A0 * A2 - B1 ^ 2 =
        band1C0 v * w ^ 6 + band1C1 v * u ^ 2 * w ^ 4 +
        band1C2 v * u ^ 4 * w ^ 2 + band1C3 v * u ^ 6 := by
      rw [hB1sq]
      simp only [A0, A2, band1C0, band1C1, band1C2, band1C3]; ring
    rw [hexp4]
    rcases hdisc with hc1 | h402
    · positivity
    · -- `c0 * w^6 + c1 * u^2 * w^4 + c2 * u^4 * w^2 ≥ 0` via `4 * c0 * c2 ≥ c1^2`
      have hquad : 0 ≤ band1C0 v * w ^ 6 + band1C1 v * u ^ 2 * w ^ 4 + band1C2 v * u ^ 4 * w ^ 2 := by
        by_cases hc0z : band1C0 v = 0
        · have hc1z : band1C1 v = 0 := by
            rw [hc0z] at h402
            exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h402]) (sq_nonneg _))
          rw [hc0z, hc1z]; positivity
        · have hc0p : 0 < band1C0 v := lt_of_le_of_ne hc0 (Ne.symm hc0z)
          have hmul : 0 ≤ 4 * band1C0 v *
              (band1C0 v * w ^ 6 + band1C1 v * u ^ 2 * w ^ 4 + band1C2 v * u ^ 4 * w ^ 2) := by
            have : 4 * band1C0 v *
                (band1C0 v * w ^ 6 + band1C1 v * u ^ 2 * w ^ 4 + band1C2 v * u ^ 4 * w ^ 2) =
                w ^ 2 * ((2 * band1C0 v * w ^ 2 + band1C1 v * u ^ 2) ^ 2 +
                  (4 * band1C0 v * band1C2 v - band1C1 v ^ 2) * u ^ 4) := by ring
            rw [this]; positivity
          exact nonneg_of_mul_nonneg_right hmul (by linarith only [hc0p])
      have h3 : 0 ≤ band1C3 v * u ^ 6 := by positivity
      linarith only [hquad, h3]
  have hquad_t : 0 ≤ A0 - B1 * t + A2 * t ^ 2 := by
    have hmul : 0 ≤ 4 * A0 * (A0 - B1 * t + A2 * t ^ 2) := by
      have : 4 * A0 * (A0 - B1 * t + A2 * t ^ 2) =
          (2 * A0 - B1 * t) ^ 2 + (4 * A0 * A2 - B1 ^ 2) * t ^ 2 := by ring
      rw [this]; positivity
    exact nonneg_of_mul_nonneg_right hmul (by linarith only [hA0_pos])
  -- Relate `1 + (v.q - 1) * t^2 - (v.q - 1) * (...)` to `A0 - B1 * t + A2 * t^2`.
  have hdiff_t : 1 + (v.q - 1) * t ^ 2 -
      (v.q - 1) * ((1 + (1 - s / 2) * t ^ 2) * (S0 + s * t * S1 - cNeg v * t ^ 2 * S2)) ≥
      A0 - B1 * t + A2 * t ^ 2 := by
    have hident : 1 + (v.q - 1) * t ^ 2 -
        (v.q - 1) * ((1 + (1 - s / 2) * t ^ 2) * (S0 + s * t * S1 - cNeg v * t ^ 2 * S2)) =
        A0 + A2 * t ^ 2 - (v.q - 1) * (s * S1 * (t + (1 - s / 2) * t ^ 3)) +
        (v.q - 1) * ((1 - s / 2) * cNeg v * t ^ 4 * S2) := by
      simp only [A0, A2, S0, S2, band1A0u, band1A0w, band1A2uu, band1A2uw, band1A2ww]
      linear_combination
        (1 + (v.q - 1) * t ^ 2 * (u ^ 2 + w ^ 2 + 1) -
          (v.q - 1) * t ^ 2 * (1 - s / 2) * (wE2 v wtOne * u ^ 2 + wO2 v wtOne * w ^ 2)) * huw.symm
    rw [hident]
    have h1 := mul_le_mul_of_nonneg_left hlin_le hq1_nn
    have h2 : 0 ≤ (v.q - 1) * ((1 - s / 2) * cNeg v * t ^ 4 * S2) := by
      have := mul_nonpos_of_nonneg_of_nonpos hq1_nn ht4_np
      linarith only [this]
    have hB1 : (v.q - 1) * (s * |S1| * (1 + (1 - s / 2) / 25) * t) = B1 * t := by
      simp only [B1]; ring
    linarith only [h1, h2, hB1]
  -- Multiply back by `x^2 > 0`.
  have hdiv_ineq : (v.q - 1) * ((1 + t ^ 2) ^ (1 - s / 2) *
      ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s) ≤
      1 + (v.q - 1) * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hprod_le hq1_nn
    linarith
  have hmulx2 := mul_le_mul_of_nonneg_left hdiv_ineq (sq_nonneg x)
  have hLHS : x ^ 2 * ((v.q - 1) * ((1 + t ^ 2) ^ (1 - s / 2) *
      ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s)) =
      (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ s := by
    rw [hsum_fac, ← hxs_div]
    set S := ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
      |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s
    field_simp [hx.ne']
  have hRHS : x ^ 2 * (1 + (v.q - 1) * t ^ 2) = x ^ 2 + (v.q - 1) * y ^ 2 := by
    simp only [t]; field_simp [hx.ne']
  rw [hLHS, hRHS] at hmulx2
  exact hmulx2

/-! #### Band 3 (`0 ≤ x`, `0 < y`, `x ≤ 4/3 * y`) -/

def rk3 : Count 4 → ℝ := ![4, 1, 1 / 4, 1, 4]
def ak3 (v : Param) (k : Count 4) : ℝ := rk3 k ^ (sParam v / 2) * (1 - sParam v / 2)
def bk3 (v : Param) (k : Count 4) : ℝ := rk3 k ^ (sParam v / 2 - 1) * (sParam v / 2)
def abk3 (v : Param) (k : Count 4) : ℝ := ak3 v k + bk3 v k

def band3Au (v : Param) : ℝ := 1 - (v.q - 1) * wE2 v (abk3 v)
def band3Aw (v : Param) : ℝ := 1 - (v.q - 1) * wO2 v (abk3 v)
def band3Cuu (v : Param) : ℝ := (v.q - 1) * (1 - wE2 v (ak3 v) - wE4 v (bk3 v))
def band3Cuw (v : Param) : ℝ :=
  (v.q - 1) * (2 - wE2 v (ak3 v) - wO2 v (ak3 v) - 6 * wM4e v (bk3 v)) + (16 / 9 : ℝ) * band3Aw v
def band3Cww (v : Param) : ℝ :=
  (v.q - 1) * (1 - wO2 v (ak3 v) - wO4 v (bk3 v)) + (16 / 9 : ℝ) * band3Aw v
def band3K (v : Param) : ℝ := (v.q - 1) ^ 2 * (v.p0 * v.p1)

def band3Duu (v : Param) : ℝ := band3Au v * band3Cuu v - band3K v * wE3r v (bk3 v) ^ 2
def band3Duw (v : Param) : ℝ :=
  band3Au v * band3Cuw v - band3K v * (2 * wE3r v (bk3 v) * (3 * wM3r v (bk3 v)))
def band3Dww (v : Param) : ℝ := band3Au v * band3Cww v - band3K v * (3 * wM3r v (bk3 v)) ^ 2

theorem band3_sound (v : Param)
    (hs0 : 0 ≤ sParam v) (hs1 : sParam v ≤ 1) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0)
    (hau : 0 < band3Au v) (haw : band3Aw v ≤ 0) (hcww : 0 ≤ band3Cww v)
    (hduu : 0 ≤ band3Duu v) (hduw : 0 ≤ band3Duw v) (hdww : 0 ≤ band3Dww v)
    {u w x y : ℝ} (huw : u ^ 2 + w ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (hx : 0 ≤ x) (hy : 0 < y) (hz_hi : x ≤ 4 / 3 * y) :
    (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) ≤
      x ^ 2 + (v.q - 1) * y ^ 2 := by
  have hgs_nn : ∀ k : Count 4, 0 ≤ gsG0 v k := by
    intro k; have := v.Z_pos; have := v.t1_pos; have := v.t2_pos
    fin_cases k <;> simp [gsG0] <;> positivity
  have hrk_pos : ∀ k : Count 4, 0 < rk3 k := by
    intro k; fin_cases k <;> simp [rk3]
  have hq1_nn : 0 ≤ v.q - 1 := by linarith [v.q_gt_one]
  -- Pointwise quadratic tangent bound at `rk3 k`:
  have hpt : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) ≤
      ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        (ak3 v k + bk3 v k * (x + y * ((u * v.he k + w * v.ho k) * invG v k)) ^ 2) := by
    apply Finset.sum_le_sum; intro k _
    apply mul_le_mul_of_nonneg_left
      (rpow_le_quad_tangent (hrk_pos k) hs0 hs1 _)
      (mul_nonneg (hgs_nn k) (sq_nonneg _))
  -- Expand the RHS using `1 = x^2 + y^2` and the weighted moment identities.
  have hak04 : ak3 v 4 = ak3 v 0 := by simp [ak3, rk3]
  have hak13 : ak3 v 3 = ak3 v 1 := by simp [ak3, rk3]
  have hbk04 : bk3 v 4 = bk3 v 0 := by simp [bk3, rk3]
  have hbk13 : bk3 v 3 = bk3 v 1 := by simp [bk3, rk3]
  have hab04 : abk3 v 4 = abk3 v 0 := by simp [abk3, hak04, hbk04]
  have hab13 : abk3 v 3 = abk3 v 1 := by simp [abk3, hak13, hbk13]
  have hexp : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        (ak3 v k + bk3 v k * (x + y * ((u * v.he k + w * v.ho k) * invG v k)) ^ 2) =
      x ^ 2 * (wE2 v (abk3 v) * u ^ 2 + wO2 v (abk3 v) * w ^ 2) +
      2 * x * y * (u * √(v.p0 * v.p1) * (wE3r v (bk3 v) * u ^ 2 + 3 * wM3r v (bk3 v) * w ^ 2)) +
      y ^ 2 * (wE2 v (ak3 v) * u ^ 2 + wO2 v (ak3 v) * w ^ 2 +
        (wE4 v (bk3 v) * u ^ 4 + 6 * wM4e v (bk3 v) * u ^ 2 * w ^ 2 + wO4 v (bk3 v) * w ^ 4)) := by
    have hsplit : ∀ k : Count 4,
        gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          (ak3 v k + bk3 v k * (x + y * ((u * v.he k + w * v.ho k) * invG v k)) ^ 2) =
        x ^ 2 * (gsG0 v k * abk3 v k * (u * v.he k + w * v.ho k) ^ 2) +
        2 * x * y * (gsG0 v k * bk3 v k * (u * v.he k + w * v.ho k) ^ 3 * invG v k) +
        y ^ 2 * (gsG0 v k * ak3 v k * (u * v.he k + w * v.ho k) ^ 2) +
        y ^ 2 * (gsG0 v k * bk3 v k * (u * v.he k + w * v.ho k) ^ 4 * invG v k ^ 2) := by
      intro k
      unfold abk3
      linear_combination gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 * ak3 v k * hxy.symm
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_weighted_d2 v (abk3 v) hab04 hab13,
      sum_weighted_d3 v hm4 hp0 (bk3 v) hbk04 hbk13,
      sum_weighted_d2 v (ak3 v) hak04 hak13,
      sum_weighted_d4 v (bk3 v) hbk04 hbk13]
    ring
  -- Reduce to `A * x^2 - 2 * B * x * y + C * y^2 ≥ 0`.
  set Apos := band3Au v * u ^ 2
  set B := (v.q - 1) * (u * √(v.p0 * v.p1) * (wE3r v (bk3 v) * u ^ 2 + 3 * wM3r v (bk3 v) * w ^ 2))
  set Ceff := band3Cuu v * u ^ 4 + band3Cuw v * u ^ 2 * w ^ 2 + band3Cww v * w ^ 4
  have hdiff : x ^ 2 + (v.q - 1) * y ^ 2 -
      (v.q - 1) * (x ^ 2 * (wE2 v (abk3 v) * u ^ 2 + wO2 v (abk3 v) * w ^ 2) +
        2 * x * y * (u * √(v.p0 * v.p1) * (wE3r v (bk3 v) * u ^ 2 + 3 * wM3r v (bk3 v) * w ^ 2)) +
        y ^ 2 * (wE2 v (ak3 v) * u ^ 2 + wO2 v (ak3 v) * w ^ 2 +
          (wE4 v (bk3 v) * u ^ 4 + 6 * wM4e v (bk3 v) * u ^ 2 * w ^ 2 + wO4 v (bk3 v) * w ^ 4))) =
      (Apos * x ^ 2 - 2 * B * x * y + Ceff * y ^ 2) +
      band3Aw v * w ^ 2 * (x ^ 2 - (16 / 9 : ℝ) * y ^ 2) := by
    simp only [Apos, B, Ceff, band3Au, band3Aw, band3Cuu, band3Cuw, band3Cww]
    linear_combination
      (x ^ 2 + (v.q - 1) * y ^ 2 * (u ^ 2 + w ^ 2 + 1) -
        (v.q - 1) * y ^ 2 * (wE2 v (ak3 v) * u ^ 2 + wO2 v (ak3 v) * w ^ 2) +
        (16 / 9 : ℝ) * (1 - (v.q - 1) * wO2 v (abk3 v)) * w ^ 2 * y ^ 2) * huw.symm
  have hshift_nn : 0 ≤ band3Aw v * w ^ 2 * (x ^ 2 - (16 / 9 : ℝ) * y ^ 2) := by
    have hx2_le : x ^ 2 ≤ (16 / 9 : ℝ) * y ^ 2 := by nlinarith only [hx, hy, hz_hi]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg haw (sq_nonneg w))
      (by linarith only [hx2_le])
  have hquad_nn : 0 ≤ Apos * x ^ 2 - 2 * B * x * y + Ceff * y ^ 2 := by
    by_cases hu0 : u = 0
    · have hw2 : w ^ 2 = 1 := by nlinarith only [huw, hu0]
      have hw4 : w ^ 4 = 1 := by linear_combination (w ^ 2 + 1) * hw2
      have hA0 : Apos = 0 := by simp [Apos, hu0]
      have hB0 : B = 0 := by simp [B, hu0]
      have hC0 : Ceff = band3Cww v := by simp [Ceff, hu0, hw4]
      rw [hA0, hB0, hC0]; nlinarith only [hcww, sq_nonneg y]
    · have hApos : 0 < Apos := mul_pos hau (sq_pos_of_ne_zero hu0)
      have hp1 : 0 ≤ v.p1 := by unfold Param.p1; positivity [hm4]
      have hsq : √(v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
      have hdisc : 0 ≤ Apos * Ceff - B ^ 2 := by
        have heq : Apos * Ceff - B ^ 2 =
            u ^ 2 * (band3Duu v * u ^ 4 + band3Duw v * u ^ 2 * w ^ 2 + band3Dww v * w ^ 4) := by
          simp only [Apos, Ceff, B, band3Duu, band3Duw, band3Dww, band3K]
          have hBsq : ((v.q - 1) * (u * √(v.p0 * v.p1) *
              (wE3r v (bk3 v) * u ^ 2 + 3 * wM3r v (bk3 v) * w ^ 2))) ^ 2 =
              u ^ 2 * ((v.q - 1) ^ 2 * √(v.p0 * v.p1) ^ 2 *
              (wE3r v (bk3 v) * u ^ 2 + 3 * wM3r v (bk3 v) * w ^ 2) ^ 2) := by ring
          rw [hBsq, hsq]; ring
        rw [heq]
        positivity
      have hmul : 0 ≤ Apos * (Apos * x ^ 2 - 2 * B * x * y + Ceff * y ^ 2) := by
        have : Apos * (Apos * x ^ 2 - 2 * B * x * y + Ceff * y ^ 2) =
            (Apos * x - B * y) ^ 2 + (Apos * Ceff - B ^ 2) * y ^ 2 := by ring
        rw [this]; positivity
      exact nonneg_of_mul_nonneg_right hmul hApos
  have hfinal := mul_le_mul_of_nonneg_left hpt hq1_nn
  rw [hexp] at hfinal
  linarith

/-! #### 1D and 2D Bernstein positivity on rational boxes -/

def evalPoly4 (p : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 5, p i * t ^ (i : ℕ)

def evalPoly8 (p : Fin 9 → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin 9, p j * z ^ (j : ℕ)

def evalPoly48 (P : Fin 5 → Fin 9 → ℝ) (t z : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 9, P i j * t ^ (i : ℕ) * z ^ (j : ℕ)

def bernCoeff4 (a b : ℚ) (p : Fin 5 → ℝ) (j : Fin 5) : ℝ :=
  ∑ m : Fin 5, (bernMatQ 4 a b j m : ℝ) * p m

def bernCoeff8 (a b : ℚ) (p : Fin 9 → ℝ) (j : Fin 9) : ℝ :=
  ∑ m : Fin 9, (bernMatQ 8 a b j m : ℝ) * p m

def bernCoeff48 (a1 b1 a2 b2 : ℚ) (P : Fin 5 → Fin 9 → ℝ) (i : Fin 5) (j : Fin 9) : ℝ :=
  ∑ m : Fin 5, (bernMatQ 4 a1 b1 i m : ℝ) * (∑ r : Fin 9, (bernMatQ 8 a2 b2 j r : ℝ) * P m r)

private theorem sum_fin9 (f : Fin 9 → ℝ) :
    ∑ j : Fin 9, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
  ring

theorem evalPoly4_eq_bern (a b : ℚ) (p : Fin 5 → ℝ) (s : ℝ) :
    evalPoly4 p ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * s) =
      ∑ j : Fin 5, bernCoeff4 a b p j * (Nat.choose 4 j : ℝ) * s ^ (j : ℕ) * (1 - s) ^ (4 - (j : ℕ)) := by
  simp only [evalPoly4, bernCoeff4, Fin.sum_univ_five]
  norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose]
  ring

theorem evalPoly8_eq_bern (a b : ℚ) (p : Fin 9 → ℝ) (s : ℝ) :
    evalPoly8 p ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * s) =
      ∑ j : Fin 9, bernCoeff8 a b p j * (Nat.choose 8 j : ℝ) * s ^ (j : ℕ) * (1 - s) ^ (8 - (j : ℕ)) := by
  simp only [evalPoly8, bernCoeff8, sum_fin9]
  norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose]
  ring

theorem evalPoly48_nonneg_of_bern (a1 b1 a2 b2 : ℚ) (h1 : a1 < b1) (h2 : a2 < b2)
    (P : Fin 5 → Fin 9 → ℝ)
    (hB : ∀ i : Fin 5, ∀ j : Fin 9, 0 ≤ bernCoeff48 a1 b1 a2 b2 P i j)
    {t z : ℝ} (ht_lo : (a1 : ℝ) ≤ t) (ht_hi : t ≤ (b1 : ℝ))
    (hz_lo : (a2 : ℝ) ≤ z) (hz_hi : z ≤ (b2 : ℝ)) :
    0 ≤ evalPoly48 P t z := by
  have h1R : (0 : ℝ) < (b1 : ℝ) - (a1 : ℝ) := by
    have : (a1 : ℝ) < (b1 : ℝ) := Rat.cast_lt.mpr h1; linarith
  have h2R : (0 : ℝ) < (b2 : ℝ) - (a2 : ℝ) := by
    have : (a2 : ℝ) < (b2 : ℝ) := Rat.cast_lt.mpr h2; linarith
  set s1 := (t - (a1 : ℝ)) / ((b1 : ℝ) - (a1 : ℝ))
  set s2 := (z - (a2 : ℝ)) / ((b2 : ℝ) - (a2 : ℝ))
  have hs1_0 : 0 ≤ s1 := div_nonneg (by linarith) h1R.le
  have hs1_1 : s1 ≤ 1 := (div_le_one h1R).mpr (by linarith)
  have hs2_0 : 0 ≤ s2 := div_nonneg (by linarith) h2R.le
  have hs2_1 : s2 ≤ 1 := (div_le_one h2R).mpr (by linarith)
  have ht_eq : t = (a1 : ℝ) + ((b1 : ℝ) - (a1 : ℝ)) * s1 := by
    simp only [s1]; field_simp [h1R.ne']; ring
  have hz_eq : z = (a2 : ℝ) + ((b2 : ℝ) - (a2 : ℝ)) * s2 := by
    simp only [s2]; field_simp [h2R.ne']; ring
  have hrewrite : evalPoly48 P t z =
      ∑ i : Fin 5, ∑ j : Fin 9,
        bernCoeff48 a1 b1 a2 b2 P i j *
          ((Nat.choose 4 i : ℝ) * s1 ^ (i : ℕ) * (1 - s1) ^ (4 - (i : ℕ))) *
          ((Nat.choose 8 j : ℝ) * s2 ^ (j : ℕ) * (1 - s2) ^ (8 - (j : ℕ))) := by
    rw [ht_eq, hz_eq]
    have hstep1 : evalPoly48 P ((a1 : ℝ) + ((b1 : ℝ) - (a1 : ℝ)) * s1)
          ((a2 : ℝ) + ((b2 : ℝ) - (a2 : ℝ)) * s2) =
        evalPoly4 (fun m ↦ evalPoly8 (fun r ↦ P m r) ((a2 : ℝ) + ((b2 : ℝ) - (a2 : ℝ)) * s2))
          ((a1 : ℝ) + ((b1 : ℝ) - (a1 : ℝ)) * s1) := by
      simp only [evalPoly48, evalPoly4, evalPoly8]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hstep1, evalPoly4_eq_bern]
    apply Finset.sum_congr rfl; intro i _
    simp only [bernCoeff4]
    have hstep2 : (∑ m : Fin 5, (bernMatQ 4 a1 b1 i m : ℝ) *
          evalPoly8 (fun r ↦ P m r) ((a2 : ℝ) + ((b2 : ℝ) - (a2 : ℝ)) * s2)) =
        ∑ j : Fin 9, bernCoeff48 a1 b1 a2 b2 P i j *
          ((Nat.choose 8 j : ℝ) * s2 ^ (j : ℕ) * (1 - s2) ^ (8 - (j : ℕ))) := by
      simp_rw [evalPoly8_eq_bern, bernCoeff8, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp only [bernCoeff48, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hstep2, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hrewrite]
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  have h1s1 : 0 ≤ 1 - s1 := by linarith
  have h1s2 : 0 ≤ 1 - s2 := by linarith
  have hB_ij := hB i j
  positivity

/-! #### Band 2 (`0 < x`, `x / 5 ≤ y ≤ 3 / 4 * x`, stereographic 2D Bernstein) -/

def p2z (a b : ℝ) : Fin 9 → ℝ :=
  ![a ^ 2, 2 * a * b, b ^ 2, 2 * a * b, 2 * b ^ 2 - 2 * a ^ 2,
    -(2 * a * b), b ^ 2, -(2 * a * b), a ^ 2]

def p3z (a b : ℝ) : Fin 9 → ℝ :=
  ![a ^ 3, 3 * a ^ 2 * b, 3 * a * b ^ 2 - 2 * a ^ 3, b ^ 3 - 3 * a ^ 2 * b, 0,
    b ^ 3 - 3 * a ^ 2 * b, 2 * a ^ 3 - 3 * a * b ^ 2, 3 * a ^ 2 * b, -a ^ 3]

def p4z (a b : ℝ) : Fin 9 → ℝ :=
  ![a ^ 4, 4 * a ^ 3 * b, 6 * a ^ 2 * b ^ 2 - 4 * a ^ 4, 4 * a * b ^ 3 - 12 * a ^ 3 * b,
    6 * a ^ 4 - 12 * a ^ 2 * b ^ 2 + b ^ 4, 12 * a ^ 3 * b - 4 * a * b ^ 3,
    6 * a ^ 2 * b ^ 2 - 4 * a ^ 4, -(4 * a ^ 3 * b), a ^ 4]

def onePlusZ2Pow4 : Fin 9 → ℝ := ![1, 0, 4, 0, 6, 0, 4, 0, 1]

theorem evalPoly8_p2z (a b z : ℝ) :
    evalPoly8 (p2z a b) z = (a * (1 - z ^ 2) + b * z) ^ 2 * (1 + z ^ 2) ^ 2 := by
  simp only [evalPoly8, sum_fin9, p2z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

theorem evalPoly8_p3z (a b z : ℝ) :
    evalPoly8 (p3z a b) z = (a * (1 - z ^ 2) + b * z) ^ 3 * (1 + z ^ 2) := by
  simp only [evalPoly8, sum_fin9, p3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

theorem evalPoly8_p4z (a b z : ℝ) :
    evalPoly8 (p4z a b) z = (a * (1 - z ^ 2) + b * z) ^ 4 := by
  simp only [evalPoly8, sum_fin9, p4z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

theorem evalPoly8_onePlusZ2Pow4 (z : ℝ) :
    evalPoly8 onePlusZ2Pow4 z = (1 + z ^ 2) ^ 4 := by
  simp only [evalPoly8, sum_fin9, onePlusZ2Pow4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num; ring

/-- Per-`k` scalar weights for the Band 2 upper bound on `|1 + t * r_k|^s`. -/
def band2W0 (v : Param) (k : Count 4) : ℝ :=
  if k = 4 then gsG0 v 4 * ((2 : ℝ) ^ sParam v * (1 - 3 * sParam v / 8)) else gsG0 v k

def band2W1 (v : Param) (k : Count 4) : ℝ :=
  if k = 4 then gsG0 v 4 * invG v 4 * ((2 : ℝ) ^ sParam v * (sParam v / 4))
  else gsG0 v k * invG v k * sParam v

def band2W2 (v : Param) (k : Count 4) : ℝ :=
  if k = 0 then gsG0 v 0 * invG v 0 ^ 2 * (sParam v / 2)
  else if k = 4 then gsG0 v 4 * invG v 4 ^ 2 * ((2 : ℝ) ^ sParam v * (sParam v / 8))
  else gsG0 v k * invG v k ^ 2 * (-cNeg v)

def band2P0 (v : Param) (σ : ℝ) (j : Fin 9) : ℝ :=
  ∑ k : Count 4, band2W0 v k * p2z (σ * v.he k) (2 * v.ho k) j

def band2P1 (v : Param) (σ : ℝ) (j : Fin 9) : ℝ :=
  ∑ k : Count 4, band2W1 v k * p3z (σ * v.he k) (2 * v.ho k) j

def band2P2 (v : Param) (σ : ℝ) (j : Fin 9) : ℝ :=
  ∑ k : Count 4, band2W2 v k * p4z (σ * v.he k) (2 * v.ho k) j

/-- Degree-4 in `t`, degree-8 in `z` Band 2 margin polynomial `Q_σ(t, z)` for `σ ∈ {+1, -1}`. -/
def band2Poly (v : Param) (σ : ℝ) : Fin 5 → Fin 9 → ℝ :=
  ![fun j ↦ onePlusZ2Pow4 j - (v.q - 1) * band2P0 v σ j,
    fun j ↦ -((v.q - 1) * band2P1 v σ j),
    fun j ↦ (v.q - 1) * (onePlusZ2Pow4 j - (1 - sParam v / 2) * band2P0 v σ j - band2P2 v σ j),
    fun j ↦ -((v.q - 1) * (1 - sParam v / 2) * band2P1 v σ j),
    fun j ↦ -((v.q - 1) * (1 - sParam v / 2) * band2P2 v σ j)]

theorem band2_sound (v : Param)
    (hs0 : 0 ≤ sParam v) (hs1 : sParam v ≤ 1)
    (hR123 : ∀ k : Count 4, k ≠ 0 → k ≠ 4 →
      (v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2 ≤ 64 / 57)
    (hpos : ∀ t z : ℝ, 1 / 5 ≤ t → t ≤ 3 / 4 → 0 ≤ z → z ≤ 1 →
      0 ≤ evalPoly48 (band2Poly v 1) t z)
    (hneg : ∀ t z : ℝ, 1 / 5 ≤ t → t ≤ 3 / 4 → 0 ≤ z → z ≤ 1 →
      0 ≤ evalPoly48 (band2Poly v (-1)) t z)
    {u w x y : ℝ} (huw : u ^ 2 + w ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (hx : 0 < x) (hw : 0 ≤ w) (ht_lo : x / 5 ≤ y) (ht_hi : y ≤ 3 / 4 * x) :
    (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ (v.q - 2) ≤
      x ^ 2 + (v.q - 1) * y ^ 2 := by
  set s := sParam v
  set t := y / x
  have ht_l : 1 / 5 ≤ t := (le_div_iff₀ hx).mpr (by linarith)
  have ht_u : t ≤ 3 / 4 := (div_le_iff₀ hx).mpr (by linarith)
  have ht0 : 0 ≤ t := by linarith
  have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
  have hq1_nn : 0 ≤ v.q - 1 := by linarith [v.q_gt_one]
  have hgs_nn : ∀ k : Count 4, 0 ≤ gsG0 v k := by
    intro k; have := v.Z_pos; have := v.t1_pos; have := v.t2_pos
    fin_cases k <;> simp [gsG0] <;> positivity
  have hx2_eq : x ^ 2 = (1 + t ^ 2)⁻¹ := by
    have : x ^ 2 * (1 + t ^ 2) = 1 := by simp only [t]; field_simp [hx.ne']; linarith
    exact eq_inv_of_mul_eq_one_left this
  have hxs_div : x ^ s / x ^ 2 = (1 + t ^ 2) ^ (1 - s / 2) := by
    have hx_pow : x ^ s = (x ^ 2) ^ (s / 2) := by
      rw [← rpow_natCast x 2, ← rpow_mul hx.le]; congr 1; push_cast; ring
    rw [hx_pow, hx2_eq, inv_rpow h1t2_pos.le, div_inv_eq_mul, inv_mul_eq_div,
      rpow_sub h1t2_pos, rpow_one]
  have hsum_fac : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ s =
      x ^ s * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
    have h1 : x + y * ((u * v.he k + w * v.ho k) * invG v k) =
        x * (1 + t * ((u * v.he k + w * v.ho k) * invG v k)) := by
      simp only [t]; field_simp [hx.ne']
    rw [h1, abs_mul, abs_of_pos hx, mul_rpow hx.le (abs_nonneg _)]; ring
  -- Pointwise upper bound on `|1 + t * r_k|^s` for all 5 `k`.
  have h4pow : (4 : ℝ) ^ (s / 2) = (2 : ℝ) ^ s := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have h4pow1 : (4 : ℝ) ^ (s / 2 - 1) = (2 : ℝ) ^ s / 4 := by
    rw [rpow_sub (by norm_num : (0 : ℝ) < 4), rpow_one, h4pow]
  have hsum_le : ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s ≤
      ∑ k : Count 4, (band2W0 v k * (u * v.he k + w * v.ho k) ^ 2 +
        band2W1 v k * (u * v.he k + w * v.ho k) ^ 3 * t +
        band2W2 v k * (u * v.he k + w * v.ho k) ^ 4 * t ^ 2) := by
    apply Finset.sum_le_sum; intro k _
    set dk := u * v.he k + w * v.ho k
    set rk := dk * invG v k
    by_cases hk0 : k = 0
    · subst hk0
      have hq := rpow_le_quad_tangent (by norm_num : (0 : ℝ) < 1) hs0 hs1 (1 + t * rk)
      simp only [one_rpow, one_mul] at hq
      have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (hgs_nn 0) (sq_nonneg dk))
      convert hmul using 1
      simp only [band2W0, band2W1, band2W2, rk, s]; norm_num; ring
    · by_cases hk4 : k = 4
      · subst hk4
        have hq := rpow_le_quad_tangent (by norm_num : (0 : ℝ) < 4) hs0 hs1 (1 + t * rk)
        rw [h4pow, h4pow1] at hq
        have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (hgs_nn 4) (sq_nonneg dk))
        convert hmul using 1
        simp only [band2W0, band2W1, band2W2, rk, s]; norm_num; ring
      · have hrk_sq : rk ^ 2 ≤ 64 / 57 := by
          have hcs : rk ^ 2 ≤ (u ^ 2 + w ^ 2) *
              ((v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2) := by
            have : (u ^ 2 + w ^ 2) * ((v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2) - rk ^ 2 =
                (u * (v.ho k * invG v k) - w * (v.he k * invG v k)) ^ 2 := by
              simp only [rk, dk]; ring
            nlinarith [sq_nonneg (u * (v.ho k * invG v k) - w * (v.he k * invG v k))]
          rw [huw, one_mul] at hcs
          exact hcs.trans (hR123 k hk0 hk4)
        have hδ_sq : (t * rk) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
          have ht2 : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith only [ht0, ht_u]
          have : t ^ 2 * rk ^ 2 ≤ (3 / 4 : ℝ) ^ 2 * (64 / 57) :=
            mul_le_mul ht2 hrk_sq (sq_nonneg rk) (by norm_num)
          nlinarith only [this]
        have hδ_abs : |t * rk| ≤ 4 / 5 := by
          rw [← sq_abs] at hδ_sq; nlinarith [abs_nonneg (t * rk)]
        have h1δ_nn : 0 ≤ 1 + t * rk := by linarith [(abs_le.mp hδ_abs).1]
        have hnc := one_add_rpow_le_neg_curv hs0 hs1 (by linarith [(abs_le.mp hδ_abs).1])
          (abs_le.mp hδ_abs).2
        rw [← abs_of_nonneg h1δ_nn] at hnc
        have hmul := mul_le_mul_of_nonneg_left hnc (mul_nonneg (hgs_nn k) (sq_nonneg dk))
        convert hmul using 1
        simp only [band2W0, band2W1, band2W2, hk0, hk4, ↓reduceIte, rk, s, cNeg]; ring
  -- Stereographic coordinates: `σ ∈ {+1, -1}` and `z ∈ [0, 1]` with `|u| = (1-z^2)/(1+z^2)`, `w = 2z/(1+z^2)`.
  set σ : ℝ := if 0 ≤ u then 1 else -1
  have hσu : 0 ≤ σ * u := by
    by_cases hu : 0 ≤ u <;> simp only [σ, hu, ↓reduceIte] <;> linarith
  have hσ2 : σ ^ 2 = 1 := by by_cases hu : 0 ≤ u <;> simp [σ, hu]
  set z : ℝ := w / (1 + σ * u)
  have h1σu_pos : 0 < 1 + σ * u := by linarith
  have hz0 : 0 ≤ z := div_nonneg hw h1σu_pos.le
  have hz1 : z ≤ 1 := by
    rw [div_le_one h1σu_pos]
    have hsu1 : (σ * u) ^ 2 + w ^ 2 = 1 := by rw [mul_pow, hσ2, one_mul]; exact huw
    have hw1 : w ≤ 1 := by nlinarith only [huw, hw, sq_nonneg u]
    nlinarith only [hsu1, hw, hσu, hw1]
  have h1z2_pos : 0 < 1 + z ^ 2 := by positivity
  have hu_eq : u = σ * (1 - z ^ 2) / (1 + z ^ 2) := by
    have hsu2 : (σ * u) ^ 2 = 1 - w ^ 2 := by rw [mul_pow, hσ2, one_mul]; linarith
    have hw2 : w ^ 2 = (1 - σ * u) * (1 + σ * u) := by linarith
    have h1z2 : 1 + z ^ 2 = 2 / (1 + σ * u) := by
      simp only [z]; field_simp [h1σu_pos.ne']; linarith
    have h1mz2 : 1 - z ^ 2 = 2 * (σ * u) / (1 + σ * u) := by
      simp only [z]; field_simp [h1σu_pos.ne']; linarith
    rw [h1z2, h1mz2]
    have : σ * (2 * (σ * u) / (1 + σ * u)) / (2 / (1 + σ * u)) = σ ^ 2 * u := by
      field_simp [h1σu_pos.ne']
    rw [this, hσ2, one_mul]
  have hw_eq : w = 2 * z / (1 + z ^ 2) := by
    have hsu2 : (σ * u) ^ 2 = 1 - w ^ 2 := by rw [mul_pow, hσ2, one_mul]; linarith
    have h1z2 : 1 + z ^ 2 = 2 / (1 + σ * u) := by
      simp only [z]; field_simp [h1σu_pos.ne']; linarith
    rw [h1z2]; simp only [z]; field_simp [h1σu_pos.ne']
  -- Evaluate `(1 + z^2)^4 * (RHS - LHS_poly) = evalPoly48 (band2Poly v σ) t z ≥ 0`.
  have hQ_nn : 0 ≤ evalPoly48 (band2Poly v σ) t z := by
    by_cases hu : 0 ≤ u
    · simp only [σ, hu, ↓reduceIte]; exact hpos t z ht_l ht_u hz0 hz1
    · simp only [σ, hu, ↓reduceIte]; exact hneg t z ht_l ht_u hz0 hz1
  have hdk_eq : ∀ k : Count 4,
      (1 + z ^ 2) * (u * v.he k + w * v.ho k) = σ * v.he k * (1 - z ^ 2) + 2 * v.ho k * z := by
    intro k; rw [hu_eq, hw_eq]; field_simp [h1z2_pos.ne']
  have hP0_eval : evalPoly8 (band2P0 v σ) z =
      (1 + z ^ 2) ^ 4 * ∑ k : Count 4, band2W0 v k * (u * v.he k + w * v.ho k) ^ 2 := by
    simp only [evalPoly8, band2P0]
    trans ∑ k : Count 4, band2W0 v k * evalPoly8 (p2z (σ * v.he k) (2 * v.ho k)) z
    · simp only [evalPoly8, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [evalPoly8_p2z, ← hdk_eq k]; ring
  have hP1_eval : evalPoly8 (band2P1 v σ) z =
      (1 + z ^ 2) ^ 4 * ∑ k : Count 4, band2W1 v k * (u * v.he k + w * v.ho k) ^ 3 := by
    simp only [evalPoly8, band2P1]
    trans ∑ k : Count 4, band2W1 v k * evalPoly8 (p3z (σ * v.he k) (2 * v.ho k)) z
    · simp only [evalPoly8, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [evalPoly8_p3z, ← hdk_eq k]; ring
  have hP2_eval : evalPoly8 (band2P2 v σ) z =
      (1 + z ^ 2) ^ 4 * ∑ k : Count 4, band2W2 v k * (u * v.he k + w * v.ho k) ^ 4 := by
    simp only [evalPoly8, band2P2]
    trans ∑ k : Count 4, band2W2 v k * evalPoly8 (p4z (σ * v.he k) (2 * v.ho k)) z
    · simp only [evalPoly8, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [evalPoly8_p4z, ← hdk_eq k]; ring
  set U0 := ∑ k : Count 4, band2W0 v k * (u * v.he k + w * v.ho k) ^ 2
  set U1 := ∑ k : Count 4, band2W1 v k * (u * v.he k + w * v.ho k) ^ 3
  set U2 := ∑ k : Count 4, band2W2 v k * (u * v.he k + w * v.ho k) ^ 4
  have hQ_eq : evalPoly48 (band2Poly v σ) t z =
      (1 + z ^ 2) ^ 4 * (1 + (v.q - 1) * t ^ 2 -
        (v.q - 1) * ((1 + (1 - s / 2) * t ^ 2) * (U0 + U1 * t + U2 * t ^ 2))) := by
    have hsplit : evalPoly48 (band2Poly v σ) t z =
        ∑ i : Fin 5, (evalPoly8 (band2Poly v σ i) z) * t ^ (i : ℕ) := by
      simp only [evalPoly48, evalPoly8]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsplit, Fin.sum_univ_five]
    simp only [band2Poly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have he0 : evalPoly8 (fun j ↦ onePlusZ2Pow4 j - (v.q - 1) * band2P0 v σ j) z =
        evalPoly8 onePlusZ2Pow4 z - (v.q - 1) * evalPoly8 (band2P0 v σ) z := by
      simp only [evalPoly8, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have he1 : evalPoly8 (fun j ↦ -((v.q - 1) * band2P1 v σ j)) z =
        -((v.q - 1) * evalPoly8 (band2P1 v σ) z) := by
      simp only [evalPoly8, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    have he2 : evalPoly8 (fun j ↦ (v.q - 1) * (onePlusZ2Pow4 j -
          (1 - s / 2) * band2P0 v σ j - band2P2 v σ j)) z =
        (v.q - 1) * (evalPoly8 onePlusZ2Pow4 z - (1 - s / 2) * evalPoly8 (band2P0 v σ) z -
          evalPoly8 (band2P2 v σ) z) := by
      simp only [evalPoly8, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have he3 : evalPoly8 (fun j ↦ -((v.q - 1) * (1 - s / 2) * band2P1 v σ j)) z =
        -((v.q - 1) * (1 - s / 2) * evalPoly8 (band2P1 v σ) z) := by
      simp only [evalPoly8, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    have he4 : evalPoly8 (fun j ↦ -((v.q - 1) * (1 - s / 2) * band2P2 v σ j)) z =
        -((v.q - 1) * (1 - s / 2) * evalPoly8 (band2P2 v σ) z) := by
      simp only [evalPoly8, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    rw [he0, he1, he2, he3, he4, evalPoly8_onePlusZ2Pow4, hP0_eval, hP1_eval, hP2_eval]
    norm_num
    ring
  rw [hQ_eq] at hQ_nn
  have hmargin_nn : 0 ≤ 1 + (v.q - 1) * t ^ 2 -
      (v.q - 1) * ((1 + (1 - s / 2) * t ^ 2) * (U0 + U1 * t + U2 * t ^ 2)) :=
    nonneg_of_mul_nonneg_right hQ_nn (by positivity)
  have hsum_nn : 0 ≤ ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
      |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s :=
    Finset.sum_nonneg fun k _ ↦ by positivity [hgs_nn k]
  have hU_eq : ∑ k : Count 4, (band2W0 v k * (u * v.he k + w * v.ho k) ^ 2 +
        band2W1 v k * (u * v.he k + w * v.ho k) ^ 3 * t +
        band2W2 v k * (u * v.he k + w * v.ho k) ^ 4 * t ^ 2) =
      U0 + U1 * t + U2 * t ^ 2 := by
    simp only [U0, U1, U2, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1st_nn : 0 ≤ 1 + (1 - s / 2) * t ^ 2 := by nlinarith only [hs1, sq_nonneg t]
  have hprod_le : (1 + t ^ 2) ^ (1 - s / 2) *
        ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
          |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s ≤
      (1 + (1 - s / 2) * t ^ 2) * (U0 + U1 * t + U2 * t ^ 2) := by
    calc _ ≤ (1 + (1 - s / 2) * t ^ 2) *
            ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
              |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s :=
          mul_le_mul_of_nonneg_right (one_add_sq_rpow_le hs0 hs1 t) hsum_nn
      _ ≤ (1 + (1 - s / 2) * t ^ 2) * (U0 + U1 * t + U2 * t ^ 2) := by
          rw [← hU_eq]; exact mul_le_mul_of_nonneg_left hsum_le h1st_nn
  have hdiv_ineq : (v.q - 1) * ((1 + t ^ 2) ^ (1 - s / 2) *
      ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s) ≤
      1 + (v.q - 1) * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hprod_le hq1_nn
    linarith only [h1, hmargin_nn]
  have hmulx2 := mul_le_mul_of_nonneg_left hdiv_ineq (sq_nonneg x)
  have hLHS : x ^ 2 * ((v.q - 1) * ((1 + t ^ 2) ^ (1 - s / 2) *
      ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s)) =
      (v.q - 1) * ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
        |x + y * ((u * v.he k + w * v.ho k) * invG v k)| ^ s := by
    rw [hsum_fac, ← hxs_div]
    set S := ∑ k : Count 4, gsG0 v k * (u * v.he k + w * v.ho k) ^ 2 *
      |1 + t * ((u * v.he k + w * v.ho k) * invG v k)| ^ s
    field_simp [hx.ne']
  have hRHS : x ^ 2 * (1 + (v.q - 1) * t ^ 2) = x ^ 2 + (v.q - 1) * y ^ 2 := by
    simp only [t]; field_simp [hx.ne']
  rw [hLHS, hRHS] at hmulx2
  exact hmulx2

/-- Combines Bands 1, 2, and 3 into `v.kernel3.Bounded v.a v.C`. -/
theorem bounded_of_three_bands (v : Param)
    (hb_lt : v.b < 1) (hs0 : 0 ≤ sParam v) (hs1 : sParam v ≤ 1)
    (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0)
    (hR : ∀ k : Count 4, (v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2 ≤ 16)
    (hR123 : ∀ k : Count 4, k ≠ 0 → k ≠ 4 →
      (v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2 ≤ 64 / 57)
    (ha0u : 0 < band1A0u v) (ha0w : 0 < band1A0w v)
    (hc0 : 0 ≤ band1C0 v) (hc2 : 0 ≤ band1C2 v) (hc3 : 0 ≤ band1C3 v)
    (hdisc : 0 ≤ band1C1 v ∨ 0 ≤ 4 * band1C0 v * band1C2 v - band1C1 v ^ 2)
    (hB2p : ∀ t z : ℝ, 1 / 5 ≤ t → t ≤ 3 / 4 → 0 ≤ z → z ≤ 1 →
      0 ≤ evalPoly48 (band2Poly v 1) t z)
    (hB2n : ∀ t z : ℝ, 1 / 5 ≤ t → t ≤ 3 / 4 → 0 ≤ z → z ≤ 1 →
      0 ≤ evalPoly48 (band2Poly v (-1)) t z)
    (hau : 0 < band3Au v) (haw : band3Aw v ≤ 0) (hcww : 0 ≤ band3Cww v)
    (hduu : 0 ≤ band3Duu v) (hduw : 0 ≤ band3Duw v) (hdww : 0 ≤ band3Dww v) :
    v.kernel3.Bounded v.a v.C := by
  apply bounded_of_second_deriv_nonneg v hb_lt hm4 hp0
  intro u w x y huw hxy hx hy hw
  by_cases h1 : y ≤ x / 5
  · have hxpos : 0 < x := by
      rcases lt_or_eq_of_le hx with h | h
      · exact h
      · have hy0 : y = 0 := by linarith only [hy, h1, h]
        nlinarith only [hxy, h, hy0]
    exact band1_sound v hs0 hs1 hm4 hp0 hR ha0u ha0w hc0 hc2 hc3 hdisc huw hxy hxpos hy h1
  · by_cases h2 : y ≤ 3 / 4 * x
    · have hxpos : 0 < x := by linarith only [hy, h1, h2]
      exact band2_sound v hs0 hs1 hR123 hB2p hB2n huw hxy hxpos hw (by linarith only [h1]) h2
    · have hypos : 0 < y := by linarith only [hx, h2]
      exact band3_sound v hs0 hs1 hm4 hp0 hau haw hcww hduu hduw hdww huw hxy hx hypos
        (by linarith only [h2])

end RealMoments

end

/-! ### 4. Computable `IAff` extensions (`sqrt`, `expTaylor7`, `linComb5`, `linComb9`) -/

section IAffExtra

private theorem iaffS_pos : (0 : ℝ) < (iaffScale : ℝ) := by
  unfold iaffScale; norm_num

private theorem ediv_bound (n d : ℤ) (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
    (n : ℝ) / (d : ℝ) - ((n / d : ℤ) : ℝ) ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h1 : d * (n / d) ≤ n := by
    have := Int.emod_add_mul_ediv n d
    have hmod : 0 ≤ n % d := Int.emod_nonneg n hd.ne'
    omega
  have h2 : n ≤ d * (n / d) + d := by
    have := Int.emod_add_mul_ediv n d
    have hmod : n % d < d := Int.emod_lt_of_pos n hd
    omega
  have h1R : (d : ℝ) * ((n / d : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2R : (n : ℝ) ≤ (d : ℝ) * ((n / d : ℤ) : ℝ) + (d : ℝ) := by exact_mod_cast h2
  exact ⟨(le_div_iff₀ hdR).mpr (by linarith), by rw [sub_le_iff_le_add, div_le_iff₀ hdR]; linarith⟩

private theorem cdiv_bound (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((cdiv n d : ℤ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h : n ≤ d * cdiv n d := by
    unfold cdiv
    have := Int.emod_add_mul_ediv (n + d - 1) d
    have hmod : (n + d - 1) % d < d := Int.emod_lt_of_pos (n + d - 1) hd
    omega
  have hR : (n : ℝ) ≤ (d : ℝ) * ((cdiv n d : ℤ) : ℝ) := by exact_mod_cast h
  exact (div_le_iff₀ hdR).mpr (by linarith)

private theorem le_hi {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    x ≤ (a.hi : ℝ) / (iaffScale : ℝ) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have habs := (abs_le.mp ha).2
  have hlin : (a.c0 : ℝ) + (a.c1 : ℝ) * t ≤ (max a.c0 (a.c0 + a.c1) : ℤ) := by
    have h0 : (a.c0 : ℝ) ≤ (max a.c0 (a.c0 + a.c1) : ℤ) := by exact_mod_cast le_max_left a.c0 (a.c0 + a.c1)
    have h1 : (a.c0 : ℝ) + (a.c1 : ℝ) ≤ (max a.c0 (a.c0 + a.c1) : ℤ) := by
      exact_mod_cast le_max_right a.c0 (a.c0 + a.c1)
    nlinarith
  have hhi : (a.hi : ℝ) = ((max a.c0 (a.c0 + a.c1) : ℤ) : ℝ) + (a.e : ℝ) := by
    unfold IAff.hi; push_cast; rfl
  rw [hhi, add_div]
  have : ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ) ≤
      ((max a.c0 (a.c0 + a.c1) : ℤ) : ℝ) / (iaffScale : ℝ) :=
    div_le_div_of_nonneg_right hlin hS.le
  linarith

private theorem lo_nonneg {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hlo : 0 ≤ a.lo) : 0 ≤ x := by
  have h := IAff.lo_le ht0 ht1 ha
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have h0 : (0 : ℝ) ≤ (a.lo : ℝ) / (iaffScale : ℝ) :=
    div_nonneg (by exact_mod_cast hlo) hS.le
  linarith

private theorem hi_nonpos {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hhi : a.hi ≤ 0) : x ≤ 0 := by
  have h := le_hi ht0 ht1 ha
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have h0 : (a.hi : ℝ) / (iaffScale : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hhi) hS.le
  linarith

private theorem mem_eq {a : IAff} {t x y : ℝ} (h : a.Mem t x) (heq : x = y) : a.Mem t y :=
  heq ▸ h

private theorem mem_scale' {a : IAff} {t x : ℝ} (num den : ℤ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) (hden : 0 < den := by norm_num) :
    (a.scale num den).Mem t (x * ((num : ℝ) / (den : ℝ))) :=
  IAff.mem_scale ht0 ht1 hden ha

/-- Exact integer-weighted linear combination of 5 `IAff` values divided by `D > 0`. -/
def linComb5 (D : ℤ) (w : Fin 5 → ℤ) (a : Fin 5 → IAff) : IAff :=
  let c0 := w 0 * (a 0).c0 + w 1 * (a 1).c0 + w 2 * (a 2).c0 + w 3 * (a 3).c0 + w 4 * (a 4).c0
  let c1 := w 0 * (a 0).c1 + w 1 * (a 1).c1 + w 2 * (a 2).c1 + w 3 * (a 3).c1 + w 4 * (a 4).c1
  let e := |w 0| * (a 0).e + |w 1| * (a 1).e + |w 2| * (a 2).e + |w 3| * (a 3).e + |w 4| * (a 4).e
  ⟨c0 / D, c1 / D, cdiv e D + 2⟩

/-- Exact integer-weighted linear combination of 9 `IAff` values divided by `D > 0`. -/
def linComb9 (D : ℤ) (w : Fin 9 → ℤ) (a : Fin 9 → IAff) : IAff :=
  let c0 := w 0 * (a 0).c0 + w 1 * (a 1).c0 + w 2 * (a 2).c0 + w 3 * (a 3).c0 + w 4 * (a 4).c0 +
            w 5 * (a 5).c0 + w 6 * (a 6).c0 + w 7 * (a 7).c0 + w 8 * (a 8).c0
  let c1 := w 0 * (a 0).c1 + w 1 * (a 1).c1 + w 2 * (a 2).c1 + w 3 * (a 3).c1 + w 4 * (a 4).c1 +
            w 5 * (a 5).c1 + w 6 * (a 6).c1 + w 7 * (a 7).c1 + w 8 * (a 8).c1
  let e := |w 0| * (a 0).e + |w 1| * (a 1).e + |w 2| * (a 2).e + |w 3| * (a 3).e + |w 4| * (a 4).e +
           |w 5| * (a 5).e + |w 6| * (a 6).e + |w 7| * (a 7).e + |w 8| * (a 8).e
  ⟨c0 / D, c1 / D, cdiv e D + 2⟩

private theorem mem_linComb_gen {ι : Type*} [Fintype ι] (D : ℤ) (hD : 0 < D)
    (w : ι → ℤ) (a : ι → IAff) (x : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmem : ∀ i, (a i).Mem t (x i)) :
    (IAff.mk ((∑ i, w i * (a i).c0) / D) ((∑ i, w i * (a i).c1) / D)
      (cdiv (∑ i, |w i| * (a i).e) D + 2)).Mem t (∑ i, ((w i : ℝ) / (D : ℝ)) * x i) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  set c0 := ∑ i, w i * (a i).c0
  set c1 := ∑ i, w i * (a i).c1
  set e := ∑ i, |w i| * (a i).e
  have hdiff : (∑ i, ((w i : ℝ) / (D : ℝ)) * x i) -
      (((c0 / D : ℤ) : ℝ) + ((c1 / D : ℤ) : ℝ) * t) / (iaffScale : ℝ) =
      (∑ i, ((w i : ℝ) / (D : ℝ)) * (x i - (((a i).c0 : ℝ) + ((a i).c1 : ℝ) * t) / (iaffScale : ℝ))) +
      (((c0 : ℝ) / (D : ℝ) - ((c0 / D : ℤ) : ℝ)) +
       ((c1 : ℝ) / (D : ℝ) - ((c1 / D : ℤ) : ℝ)) * t) / (iaffScale : ℝ) := by
    have hc0 : (c0 : ℝ) = ∑ i, (w i : ℝ) * ((a i).c0 : ℝ) := by simp [c0]
    have hc1 : (c1 : ℝ) = ∑ i, (w i : ℝ) * ((a i).c1 : ℝ) := by simp [c1]
    simp only [mul_sub, Finset.sum_sub_distrib, add_div, mul_add, Finset.sum_add_distrib]
    rw [hc0, hc1]
    have h1 : (∑ i, (w i : ℝ) / (D : ℝ) * (((a i).c0 : ℝ) / (iaffScale : ℝ))) =
        (∑ i, (w i : ℝ) * ((a i).c0 : ℝ)) / (D : ℝ) / (iaffScale : ℝ) := by
      rw [Finset.sum_div, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
    have h2 : (∑ i, (w i : ℝ) / (D : ℝ) * (((a i).c1 : ℝ) * t / (iaffScale : ℝ))) =
        (∑ i, (w i : ℝ) * ((a i).c1 : ℝ)) / (D : ℝ) * t / (iaffScale : ℝ) := by
      rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, h2]; ring
  have hmain : |∑ i, ((w i : ℝ) / (D : ℝ)) *
        (x i - (((a i).c0 : ℝ) + ((a i).c1 : ℝ) * t) / (iaffScale : ℝ))| ≤
      ((e : ℝ) / (D : ℝ)) / (iaffScale : ℝ) := by
    calc |∑ i, ((w i : ℝ) / (D : ℝ)) *
            (x i - (((a i).c0 : ℝ) + ((a i).c1 : ℝ) * t) / (iaffScale : ℝ))|
        ≤ ∑ i, |((w i : ℝ) / (D : ℝ)) *
            (x i - (((a i).c0 : ℝ) + ((a i).c1 : ℝ) * t) / (iaffScale : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (|(w i : ℝ)| / (D : ℝ)) * (((a i).e : ℝ) / (iaffScale : ℝ)) := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul, abs_div, abs_of_pos hDR]
          exact mul_le_mul_of_nonneg_left (hmem i) (div_nonneg (abs_nonneg _) hDR.le)
      _ = ((e : ℝ) / (D : ℝ)) / (iaffScale : ℝ) := by
          have he : (e : ℝ) = ∑ i, |(w i : ℝ)| * ((a i).e : ℝ) := by
            simp [e, Int.cast_abs]
          rw [he, Finset.sum_div, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i _; ring
  have hrem0 := ediv_bound c0 D hD
  have hrem1 := ediv_bound c1 D hD
  have hrem : |((c0 : ℝ) / (D : ℝ) - ((c0 / D : ℤ) : ℝ)) +
      ((c1 : ℝ) / (D : ℝ) - ((c1 / D : ℤ) : ℝ)) * t| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hcdiv := cdiv_bound e D hD
  unfold IAff.Mem
  rw [hdiff]
  calc _ ≤ |∑ i, ((w i : ℝ) / (D : ℝ)) *
            (x i - (((a i).c0 : ℝ) + ((a i).c1 : ℝ) * t) / (iaffScale : ℝ))| +
          |(((c0 : ℝ) / (D : ℝ) - ((c0 / D : ℤ) : ℝ)) +
           ((c1 : ℝ) / (D : ℝ) - ((c1 / D : ℤ) : ℝ)) * t) / (iaffScale : ℝ)| := abs_add_le _ _
    _ ≤ ((e : ℝ) / (D : ℝ)) / (iaffScale : ℝ) + 2 / (iaffScale : ℝ) := by
          rw [abs_div, abs_of_pos hS]
          exact add_le_add hmain (div_le_div_of_nonneg_right hrem hS.le)
    _ ≤ (((cdiv e D + 2 : ℤ) : ℝ)) / (iaffScale : ℝ) := by
          push_cast; rw [add_div]
          exact add_le_add (div_le_div_of_nonneg_right hcdiv hS.le) le_rfl

private theorem mem_linComb5 (D : ℤ) (hD : 0 < D) (w : Fin 5 → ℤ) (a : Fin 5 → IAff)
    (x : Fin 5 → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmem : ∀ i, (a i).Mem t (x i)) :
    (linComb5 D w a).Mem t (∑ i : Fin 5, ((w i : ℝ) / (D : ℝ)) * x i) := by
  have h := mem_linComb_gen D hD w a x ht0 ht1 hmem
  convert h using 2
  · simp [linComb5, Fin.sum_univ_five]
  · simp [linComb5, Fin.sum_univ_five]
  · simp [linComb5, Fin.sum_univ_five]

private theorem mem_linComb9 (D : ℤ) (hD : 0 < D) (w : Fin 9 → ℤ) (a : Fin 9 → IAff)
    (x : Fin 9 → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmem : ∀ i, (a i).Mem t (x i)) :
    (linComb9 D w a).Mem t (∑ i : Fin 9, ((w i : ℝ) / (D : ℝ)) * x i) := by
  have h := mem_linComb_gen D hD w a x ht0 ht1 hmem
  have hsum : ∀ f : Fin 9 → ℤ,
      ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _; omega
  convert h using 2
  · simp only [linComb9, hsum]
  · simp only [linComb9, hsum]
  · simp only [linComb9, hsum]

/-- 8-step Newton integer square root (reduces cleanly in Lean's kernel, unlike `Nat.sqrt`). -/
def isqrtNewton (n : ℤ) : ℤ :=
  let r := iaffScale
  let r := (r + n / r) / 2
  let r := (r + n / r) / 2
  let r := (r + n / r) / 2
  let r := (r + n / r) / 2
  let r := (r + n / r) / 2
  let r := (r + n / r) / 2
  let r := (r + n / r) / 2
  (r + n / r) / 2

/-- Affine enclosure for `√x` on a positive interval (`a.lo > 0`). -/
def sqrtA (a : IAff) : IAff :=
  let S := iaffScale
  let L := a.lo
  if L ≤ 0 then ⟨0, 0, S * S⟩
  else
    let U := a.hi
    let x0_2 := 2 * a.c0 + a.c1
    let r0 : ℤ := isqrtNewton (x0_2 * S / 2)
    if r0 ≤ 0 then ⟨0, 0, S * S⟩
    else
      let c0 := (r0 * r0 + a.c0 * S) / (2 * r0)
      let c1 := (a.c1 * S) / (2 * r0)
      let Dsq := max |L * S - r0 * r0| |U * S - r0 * r0|
      let e := cdiv (a.e * S) (2 * r0) + cdiv (Dsq * Dsq) (2 * r0 * r0 * r0) + 2
      ⟨c0, c1, e⟩

private theorem mem_sqrtA {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hlo : 0 < a.lo)
    (hr0 : 0 < isqrtNewton ((2 * a.c0 + a.c1) * iaffScale / 2)) :
    (sqrtA a).Mem t (√x) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have hx_lo : (a.lo : ℝ) / (iaffScale : ℝ) ≤ x := IAff.lo_le ht0 ht1 ha
  have hx_hi : x ≤ (a.hi : ℝ) / (iaffScale : ℝ) := le_hi ht0 ht1 ha
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast hlo) hS) hx_lo
  set r0 : ℤ := isqrtNewton ((2 * a.c0 + a.c1) * iaffScale / 2)
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := Int.cast_pos.mpr hr0
  set y0 : ℝ := (r0 : ℝ) / (iaffScale : ℝ)
  have hy0_pos : 0 < y0 := div_pos hr0_pos hS
  set Dsq : ℤ := max |a.lo * iaffScale - r0 * r0| |a.hi * iaffScale - r0 * r0|
  have hDsq_nn : 0 ≤ (Dsq : ℝ) := by
    have : (0 : ℤ) ≤ Dsq := le_trans (abs_nonneg _) (le_max_left _ _)
    exact_mod_cast this
  have hxy0 : |x - y0 ^ 2| ≤ (Dsq : ℝ) / (iaffScale : ℝ) ^ 2 := by
    have hL : (a.lo : ℝ) / (iaffScale : ℝ) - y0 ^ 2 =
        ((a.lo * iaffScale - r0 * r0 : ℤ) : ℝ) / (iaffScale : ℝ) ^ 2 := by
      simp only [y0]; push_cast; field_simp [hS.ne']
    have hU : (a.hi : ℝ) / (iaffScale : ℝ) - y0 ^ 2 =
        ((a.hi * iaffScale - r0 * r0 : ℤ) : ℝ) / (iaffScale : ℝ) ^ 2 := by
      simp only [y0]; push_cast; field_simp [hS.ne']
    have hDL : |((a.lo * iaffScale - r0 * r0 : ℤ) : ℝ)| ≤ (Dsq : ℝ) := by
      have : |a.lo * iaffScale - r0 * r0| ≤ Dsq := le_max_left _ _
      exact_mod_cast this
    have hDU : |((a.hi * iaffScale - r0 * r0 : ℤ) : ℝ)| ≤ (Dsq : ℝ) := by
      have : |a.hi * iaffScale - r0 * r0| ≤ Dsq := le_max_right _ _
      exact_mod_cast this
    rw [abs_le]
    have h1 := (abs_le.mp hDL).1
    have h2 := (abs_le.mp hDU).2
    have hS2 : (0 : ℝ) < (iaffScale : ℝ) ^ 2 := sq_pos_of_pos hS
    constructor
    · have : -((Dsq : ℝ) / (iaffScale : ℝ) ^ 2) ≤ (a.lo : ℝ) / (iaffScale : ℝ) - y0 ^ 2 := by
        rw [hL, ← neg_div]; exact div_le_div_of_nonneg_right h1 hS2.le
      linarith
    · have : (a.hi : ℝ) / (iaffScale : ℝ) - y0 ^ 2 ≤ (Dsq : ℝ) / (iaffScale : ℝ) ^ 2 := by
        rw [hU]; exact div_le_div_of_nonneg_right h2 hS2.le
      linarith
  -- Pure algebraic error bound: `|√x - (y0/2 + x/(2*y0))| ≤ (x - y0^2)^2 / (2 * y0^3)`.
  have hsqrt_err : |√x - (y0 / 2 + x / (2 * y0))| ≤ (x - y0 ^ 2) ^ 2 / (2 * y0 ^ 3) := by
    have hsq : √x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hid : y0 / 2 + x / (2 * y0) - √x = (√x - y0) ^ 2 / (2 * y0) := by
      field_simp [hy0_pos.ne']; linarith [hsq]
    have hdiff : √x - y0 = (x - y0 ^ 2) / (√x + y0) := by
      have hden : 0 < √x + y0 := by positivity
      field_simp [hden.ne']; linarith [hsq]
    have hden_ge : y0 ≤ √x + y0 := by linarith [Real.sqrt_nonneg x]
    have hquot : (√x - y0) ^ 2 ≤ (x - y0 ^ 2) ^ 2 / y0 ^ 2 := by
      rw [hdiff, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hy0_pos)
        (sq_le_sq' (by linarith [Real.sqrt_nonneg x]) hden_ge)
    have hnn : 0 ≤ y0 / 2 + x / (2 * y0) - √x := by rw [hid]; positivity
    rw [abs_sub_comm, abs_of_nonneg hnn, hid]
    calc (√x - y0) ^ 2 / (2 * y0)
        ≤ ((x - y0 ^ 2) ^ 2 / y0 ^ 2) / (2 * y0) :=
          div_le_div_of_nonneg_right hquot (by positivity)
      _ = (x - y0 ^ 2) ^ 2 / (2 * y0 ^ 3) := by field_simp [hy0_pos.ne']
  have hquad_bound : (x - y0 ^ 2) ^ 2 / (2 * y0 ^ 3) ≤
      (((Dsq * Dsq : ℤ) : ℝ) / ((2 * r0 * r0 * r0 : ℤ) : ℝ)) / (iaffScale : ℝ) := by
    have hsq1 : (x - y0 ^ 2) ^ 2 ≤ ((Dsq : ℝ) / (iaffScale : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs (x - y0 ^ 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (x - y0 ^ 2), hDsq_nn, sq_pos_of_pos hS]) hxy0
    calc (x - y0 ^ 2) ^ 2 / (2 * y0 ^ 3)
        ≤ ((Dsq : ℝ) / (iaffScale : ℝ) ^ 2) ^ 2 / (2 * y0 ^ 3) :=
          div_le_div_of_nonneg_right hsq1 (by positivity)
      _ = (((Dsq * Dsq : ℤ) : ℝ) / ((2 * r0 * r0 * r0 : ℤ) : ℝ)) / (iaffScale : ℝ) := by
          simp only [y0]; push_cast; field_simp [hS.ne', hr0_pos.ne']
  -- Unfold `sqrtA` and combine linear error, quadratic error, and rounding error.
  set n0 : ℤ := r0 * r0 + a.c0 * iaffScale
  set n1 : ℤ := a.c1 * iaffScale
  have hsqrt_def : sqrtA a =
      ⟨n0 / (2 * r0), n1 / (2 * r0),
        cdiv (a.e * iaffScale) (2 * r0) + cdiv (Dsq * Dsq) (2 * r0 * r0 * r0) + 2⟩ := by
    unfold sqrtA
    simp only [not_le.mpr hlo, ↓reduceIte]
    exact ite_eq_right (fun h ↦ absurd hr0 (not_lt.mpr h))
  rw [hsqrt_def]
  have h2r0 : 0 < 2 * r0 := by omega
  have h2r03 : 0 < 2 * r0 * r0 * r0 := by positivity
  have hrem0 := ediv_bound n0 (2 * r0) h2r0
  have hrem1 := ediv_bound n1 (2 * r0) h2r0
  have hrem : |((n0 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n0 / (2 * r0) : ℤ) : ℝ)) +
      ((n1 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n1 / (2 * r0) : ℤ) : ℝ)) * t| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hrem_div : |(((n0 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n0 / (2 * r0) : ℤ) : ℝ)) +
      ((n1 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n1 / (2 * r0) : ℤ) : ℝ)) * t) / (iaffScale : ℝ)| ≤
      2 / (iaffScale : ℝ) := by
    rw [abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right hrem hS.le
  have hsplit : √x - (((n0 / (2 * r0) : ℤ) : ℝ) + ((n1 / (2 * r0) : ℤ) : ℝ) * t) / (iaffScale : ℝ) =
      (√x - (y0 / 2 + x / (2 * y0))) +
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)) / (2 * y0) +
      (((n0 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n0 / (2 * r0) : ℤ) : ℝ)) +
       ((n1 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n1 / (2 * r0) : ℤ) : ℝ)) * t) / (iaffScale : ℝ) := by
    simp only [y0, n0, n1]; push_cast; field_simp [hS.ne', hr0_pos.ne']; ring
  have h2y0 : 0 < 2 * y0 := by linarith
  have hlin_err : |(x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)) / (2 * y0)| ≤
      (((a.e * iaffScale : ℤ) : ℝ) / ((2 * r0 : ℤ) : ℝ)) / (iaffScale : ℝ) := by
    rw [abs_div, abs_of_pos h2y0]
    calc |x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)| / (2 * y0)
        ≤ ((a.e : ℝ) / (iaffScale : ℝ)) / (2 * y0) :=
          div_le_div_of_nonneg_right ha h2y0.le
      _ = (((a.e * iaffScale : ℤ) : ℝ) / ((2 * r0 : ℤ) : ℝ)) / (iaffScale : ℝ) := by
          simp only [y0]; push_cast; field_simp [hS.ne', hr0_pos.ne']
  have hc1 := cdiv_bound (a.e * iaffScale) (2 * r0) h2r0
  have hc2 := cdiv_bound (Dsq * Dsq) (2 * r0 * r0 * r0) h2r03
  unfold IAff.Mem
  rw [hsplit]
  calc _ ≤ |√x - (y0 / 2 + x / (2 * y0))| +
          |(x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)) / (2 * y0)| +
          |(((n0 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n0 / (2 * r0) : ℤ) : ℝ)) +
           ((n1 : ℝ) / ((2 * r0 : ℤ) : ℝ) - ((n1 / (2 * r0) : ℤ) : ℝ)) * t) / (iaffScale : ℝ)| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (((Dsq * Dsq : ℤ) : ℝ) / ((2 * r0 * r0 * r0 : ℤ) : ℝ)) / (iaffScale : ℝ) +
        (((a.e * iaffScale : ℤ) : ℝ) / ((2 * r0 : ℤ) : ℝ)) / (iaffScale : ℝ) +
        2 / (iaffScale : ℝ) :=
          add_le_add (add_le_add (hsqrt_err.trans hquad_bound) hlin_err) hrem_div
    _ ≤ (((cdiv (a.e * iaffScale) (2 * r0) + cdiv (Dsq * Dsq) (2 * r0 * r0 * r0) + 2 : ℤ) : ℝ)) /
          (iaffScale : ℝ) := by
          rw [Int.cast_add, Int.cast_add, Int.cast_ofNat, add_div, add_div]
          have h1 := div_le_div_of_nonneg_right hc1 hS.le
          have h2 := div_le_div_of_nonneg_right hc2 hS.le
          linarith

/-- Degree-7 Horner Taylor enclosure for `exp x` on `x ∈ [0, 1]`. -/
def expTaylor7 (a : IAff) : IAff :=
  let c1 := IAff.const 1
  let h7 := c1.add (a.scale 1 7)
  let h6 := c1.add ((a.mul h7).scale 1 6)
  let h5 := c1.add ((a.mul h6).scale 1 5)
  let h4 := c1.add ((a.mul h5).scale 1 4)
  let h3 := c1.add ((a.mul h4).scale 1 3)
  let h2 := c1.add ((a.mul h3).scale 1 2)
  let h1 := c1.add (a.mul h2)
  ⟨h1.c0 + 37203, h1.c1, h1.e + 37203⟩

private theorem exp_sub_taylor7_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.exp x - (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) / 2)) ∧
    Real.exp x - (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) / 2)) ≤
      74406 / 1000000000 := by
  have hsum_eq : ∑ i ∈ Finset.range 8, x ^ i / (i.factorial : ℝ) =
      1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) / 2) := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [← hsum_eq]
  constructor
  · linarith [Real.sum_le_exp_of_nonneg hx0 8]
  · have hb := Real.exp_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0]) (show 0 < 8 by norm_num)
    have hle := (abs_le.mp hb).2
    have hpow : |x| ^ 8 ≤ 1 := by
      rw [abs_of_nonneg hx0]; exact pow_le_one₀ hx0 hx1
    have hfac : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hfac] at hle
    nlinarith [hpow]

private theorem mem_expTaylor7 {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (expTaylor7 a).Mem t (Real.exp x) := by
  have hc1 : (IAff.const 1).Mem t (1 : ℝ) := by simpa using IAff.mem_const 1 t
  have h7 : ((IAff.const 1).add (a.scale 1 7)).Mem t (1 + x / 7) :=
    IAff.mem_add hc1 (mem_eq (mem_scale' 1 7 ht0 ht1 ha) (by push_cast; ring))
  have h6 : ((IAff.const 1).add ((a.mul ((IAff.const 1).add (a.scale 1 7))).scale 1 6)).Mem t
      (1 + x * (1 + x / 7) / 6) :=
    IAff.mem_add hc1 (mem_eq (mem_scale' 1 6 ht0 ht1 (IAff.mem_mul ht0 ht1 ha h7)) (by push_cast; ring))
  have h5 : ((IAff.const 1).add ((a.mul _).scale 1 5)).Mem t (1 + x * (1 + x * (1 + x / 7) / 6) / 5) :=
    IAff.mem_add hc1 (mem_eq (mem_scale' 1 5 ht0 ht1 (IAff.mem_mul ht0 ht1 ha h6)) (by push_cast; ring))
  have h4 : ((IAff.const 1).add ((a.mul _).scale 1 4)).Mem t
      (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) :=
    IAff.mem_add hc1 (mem_eq (mem_scale' 1 4 ht0 ht1 (IAff.mem_mul ht0 ht1 ha h5)) (by push_cast; ring))
  have h3 : ((IAff.const 1).add ((a.mul _).scale 1 3)).Mem t
      (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) :=
    IAff.mem_add hc1 (mem_eq (mem_scale' 1 3 ht0 ht1 (IAff.mem_mul ht0 ht1 ha h4)) (by push_cast; ring))
  have h2 : ((IAff.const 1).add ((a.mul _).scale 1 2)).Mem t
      (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) / 2) :=
    IAff.mem_add hc1 (mem_eq (mem_scale' 1 2 ht0 ht1 (IAff.mem_mul ht0 ht1 ha h3)) (by push_cast; ring))
  have h1 := IAff.mem_add hc1 (IAff.mem_mul ht0 ht1 ha h2)
  set P := 1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) / 2)
  have hrem := exp_sub_taylor7_bounds hx0 hx1
  unfold expTaylor7 IAff.Mem
  set H1 := (IAff.const 1).add (a.mul ((IAff.const 1).add ((a.mul ((IAff.const 1).add ((a.mul ((IAff.const 1).add ((a.mul ((IAff.const 1).add ((a.mul ((IAff.const 1).add ((a.mul ((IAff.const 1).add (a.scale 1 7))).scale 1 6))).scale 1 5))).scale 1 4))).scale 1 3))).scale 1 2)))
  have hrem_abs : |(Real.exp x - P) - (37203 : ℝ) / (iaffScale : ℝ)| ≤ (37203 : ℝ) / (iaffScale : ℝ) := by
    have hrem' : 0 ≤ Real.exp x - P ∧ Real.exp x - P ≤ 74406 / 1000000000 := hrem
    rw [abs_le]; unfold iaffScale; push_cast; constructor <;> linarith [hrem'.1, hrem'.2]
  have hsplit : Real.exp x - (((H1.c0 + 37203 : ℤ) : ℝ) + (H1.c1 : ℝ) * t) / (iaffScale : ℝ) =
      (P - ((H1.c0 : ℝ) + (H1.c1 : ℝ) * t) / (iaffScale : ℝ)) +
      ((Real.exp x - P) - (37203 : ℝ) / (iaffScale : ℝ)) := by
    push_cast; ring
  rw [hsplit]
  calc _ ≤ |P - ((H1.c0 : ℝ) + (H1.c1 : ℝ) * t) / (iaffScale : ℝ)| +
          |(Real.exp x - P) - (37203 : ℝ) / (iaffScale : ℝ)| := abs_add_le _ _
    _ ≤ (H1.e : ℝ) / (iaffScale : ℝ) + (37203 : ℝ) / (iaffScale : ℝ) := add_le_add h1 hrem_abs
    _ = ((H1.e + 37203 : ℤ) : ℝ) / (iaffScale : ℝ) := by push_cast; rw [add_div]

end IAffExtra

/-! ### 5. Certified grid computation (`a ∈ [3/2, 17/10]`, `D = 400`, `k = 200..279`) -/

section CertData

open Finset Function Real Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder TruthMines.AdderFourth

private def gridD : ℤ := 400
private def a4Step : ℤ := 1003471748
private def b4Step : ℤ := 1003471749
private def a6Step : ℤ := 1004489446
private def b6Step : ℤ := 1004489447
private def ln2Lo : ℤ := 693147180
private def ln4Lo : ℤ := 1386294360
private def ln6Lo : ℤ := 1791759468

private def m4_15_34Den : ℤ := 480000
private def m4_15_34 : Fin 5 → Fin 5 → ℤ :=
  ![
    ![480000, 96000, 19200, 3840, 768],
    ![480000, 162000, 45600, 11760, 2880],
    ![480000, 228000, 96200, 34200, 10800],
    ![480000, 294000, 171000, 91125, 40500],
    ![480000, 360000, 270000, 202500, 151875]
  ]
private def m4_15_12Den : ℤ := 20000
private def m4_15_12 : Fin 5 → Fin 5 → ℤ :=
  ![
    ![20000, 4000, 800, 160, 32],
    ![20000, 5500, 1400, 340, 80],
    ![20000, 7000, 2300, 700, 200],
    ![20000, 8500, 3500, 1375, 500],
    ![20000, 10000, 5000, 2500, 1250]
  ]
private def m4_12_34Den : ℤ := 768
private def m4_12_34 : Fin 5 → Fin 5 → ℤ :=
  ![
    ![768, 384, 192, 96, 48],
    ![768, 432, 240, 132, 72],
    ![768, 480, 296, 180, 108],
    ![768, 528, 360, 243, 162],
    ![768, 576, 432, 324, 243]
  ]
private def m8_0_12Den : ℤ := 35840
private def m8_0_12 : Fin 9 → Fin 9 → ℤ :=
  ![
    ![35840, 0, 0, 0, 0, 0, 0, 0, 0],
    ![35840, 2240, 0, 0, 0, 0, 0, 0, 0],
    ![35840, 4480, 320, 0, 0, 0, 0, 0, 0],
    ![35840, 6720, 960, 80, 0, 0, 0, 0, 0],
    ![35840, 8960, 1920, 320, 32, 0, 0, 0, 0],
    ![35840, 11200, 3200, 800, 160, 20, 0, 0, 0],
    ![35840, 13440, 4800, 1600, 480, 120, 20, 0, 0],
    ![35840, 15680, 6720, 2800, 1120, 420, 140, 35, 0],
    ![35840, 17920, 8960, 4480, 2240, 1120, 560, 280, 140]
  ]
private def m8_12_1Den : ℤ := 35840
private def m8_12_1 : Fin 9 → Fin 9 → ℤ :=
  ![
    ![35840, 17920, 8960, 4480, 2240, 1120, 560, 280, 140],
    ![35840, 20160, 11200, 6160, 3360, 1820, 980, 525, 280],
    ![35840, 22400, 13760, 8320, 4960, 2920, 1700, 980, 560],
    ![35840, 24640, 16640, 11040, 7200, 4620, 2920, 1820, 1120],
    ![35840, 26880, 19840, 14400, 10272, 7200, 4960, 3360, 2240],
    ![35840, 29120, 23360, 18480, 14400, 11040, 8320, 6160, 4480],
    ![35840, 31360, 27200, 23360, 19840, 16640, 13760, 11200, 8960],
    ![35840, 33600, 31360, 29120, 26880, 24640, 22400, 20160, 17920],
    ![35840, 35840, 35840, 35840, 35840, 35840, 35840, 35840, 35840]
  ]
private def m8_0_14Den : ℤ := 4587520
private def m8_0_14 : Fin 9 → Fin 9 → ℤ :=
  ![
    ![4587520, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4587520, 143360, 0, 0, 0, 0, 0, 0, 0],
    ![4587520, 286720, 10240, 0, 0, 0, 0, 0, 0],
    ![4587520, 430080, 30720, 1280, 0, 0, 0, 0, 0],
    ![4587520, 573440, 61440, 5120, 256, 0, 0, 0, 0],
    ![4587520, 716800, 102400, 12800, 1280, 80, 0, 0, 0],
    ![4587520, 860160, 153600, 25600, 3840, 480, 40, 0, 0],
    ![4587520, 1003520, 215040, 44800, 8960, 1680, 280, 35, 0],
    ![4587520, 1146880, 286720, 71680, 17920, 4480, 1120, 280, 70]
  ]
private def m8_14_12Den : ℤ := 4587520
private def m8_14_12 : Fin 9 → Fin 9 → ℤ :=
  ![
    ![4587520, 1146880, 286720, 71680, 17920, 4480, 1120, 280, 70],
    ![4587520, 1290240, 358400, 98560, 26880, 7280, 1960, 525, 140],
    ![4587520, 1433600, 440320, 133120, 39680, 11680, 3400, 980, 280],
    ![4587520, 1576960, 532480, 176640, 57600, 18480, 5840, 1820, 560],
    ![4587520, 1720320, 634880, 230400, 82176, 28800, 9920, 3360, 1120],
    ![4587520, 1863680, 747520, 295680, 115200, 44160, 16640, 6160, 2240],
    ![4587520, 2007040, 870400, 373760, 158720, 66560, 27520, 11200, 4480],
    ![4587520, 2150400, 1003520, 465920, 215040, 98560, 44800, 20160, 8960],
    ![4587520, 2293760, 1146880, 573440, 286720, 143360, 71680, 35840, 17920]
  ]
private def m8_12_34Den : ℤ := 4587520
private def m8_12_34 : Fin 9 → Fin 9 → ℤ :=
  ![
    ![4587520, 2293760, 1146880, 573440, 286720, 143360, 71680, 35840, 17920],
    ![4587520, 2437120, 1290240, 680960, 358400, 188160, 98560, 51520, 26880],
    ![4587520, 2580480, 1443840, 803840, 445440, 245760, 135040, 73920, 40320],
    ![4587520, 2723840, 1607680, 943360, 550400, 319360, 184320, 105840, 60480],
    ![4587520, 2867200, 1781760, 1100800, 676096, 412800, 250560, 151200, 90720],
    ![4587520, 3010560, 1966080, 1277440, 825600, 530640, 339120, 215460, 136080],
    ![4587520, 3153920, 2160640, 1474560, 1002240, 678240, 456840, 306180, 204120],
    ![4587520, 3297280, 2365440, 1693440, 1209600, 861840, 612360, 433755, 306180],
    ![4587520, 3440640, 2580480, 1935360, 1451520, 1088640, 816480, 612360, 459270]
  ]
private def m8_34_1Den : ℤ := 4587520
private def m8_34_1 : Fin 9 → Fin 9 → ℤ :=
  ![
    ![4587520, 3440640, 2580480, 1935360, 1451520, 1088640, 816480, 612360, 459270],
    ![4587520, 3584000, 2795520, 2177280, 1693440, 1315440, 1020600, 790965, 612360],
    ![4587520, 3727360, 3020800, 2442240, 1969920, 1585440, 1273320, 1020600, 816480],
    ![4587520, 3870720, 3256320, 2731520, 2284800, 1905840, 1585440, 1315440, 1088640],
    ![4587520, 4014080, 3502080, 3046400, 2642176, 2284800, 1969920, 1693440, 1451520],
    ![4587520, 4157440, 3758080, 3388160, 3046400, 2731520, 2442240, 2177280, 1935360],
    ![4587520, 4300800, 4024320, 3758080, 3502080, 3256320, 3020800, 2795520, 2580480],
    ![4587520, 4444160, 4300800, 4157440, 4014080, 3870720, 3727360, 3584000, 3440640],
    ![4587520, 4587520, 4587520, 4587520, 4587520, 4587520, 4587520, 4587520, 4587520]
  ]

private theorem m4_15_34_eq : ∀ i m : Fin 5, bernMatQ 4 (1 / 5) (3 / 4) i m = (m4_15_34 i m : ℚ) / m4_15_34Den := by
  intro i m; fin_cases i <;> fin_cases m <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m4_15_34, m4_15_34Den]
private theorem m4_15_12_eq : ∀ i m : Fin 5, bernMatQ 4 (1 / 5) (1 / 2) i m = (m4_15_12 i m : ℚ) / m4_15_12Den := by
  intro i m; fin_cases i <;> fin_cases m <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m4_15_12, m4_15_12Den]
private theorem m4_12_34_eq : ∀ i m : Fin 5, bernMatQ 4 (1 / 2) (3 / 4) i m = (m4_12_34 i m : ℚ) / m4_12_34Den := by
  intro i m; fin_cases i <;> fin_cases m <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m4_12_34, m4_12_34Den]
private theorem m8_0_12_eq : ∀ j r : Fin 9, bernMatQ 8 0 (1 / 2) j r = (m8_0_12 j r : ℚ) / m8_0_12Den := by
  intro j r; fin_cases j <;> fin_cases r <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m8_0_12, m8_0_12Den]
private theorem m8_12_1_eq : ∀ j r : Fin 9, bernMatQ 8 (1 / 2) 1 j r = (m8_12_1 j r : ℚ) / m8_12_1Den := by
  intro j r; fin_cases j <;> fin_cases r <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m8_12_1, m8_12_1Den]
private theorem m8_0_14_eq : ∀ j r : Fin 9, bernMatQ 8 0 (1 / 4) j r = (m8_0_14 j r : ℚ) / m8_0_14Den := by
  intro j r; fin_cases j <;> fin_cases r <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m8_0_14, m8_0_14Den]
private theorem m8_14_12_eq : ∀ j r : Fin 9, bernMatQ 8 (1 / 4) (1 / 2) j r = (m8_14_12 j r : ℚ) / m8_14_12Den := by
  intro j r; fin_cases j <;> fin_cases r <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m8_14_12, m8_14_12Den]
private theorem m8_12_34_eq : ∀ j r : Fin 9, bernMatQ 8 (1 / 2) (3 / 4) j r = (m8_12_34 j r : ℚ) / m8_12_34Den := by
  intro j r; fin_cases j <;> fin_cases r <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m8_12_34, m8_12_34Den]
private theorem m8_34_1_eq : ∀ j r : Fin 9, bernMatQ 8 (3 / 4) 1 j r = (m8_34_1 j r : ℚ) / m8_34_1Den := by
  intro j r; fin_cases j <;> fin_cases r <;> norm_num [bernMatQ, Finset.sum_range_succ, Nat.choose, m8_34_1, m8_34_1Den]

private def sum5A (f : Fin 5 → IAff) : IAff :=
  (((f 0).add (f 1)).add (f 2)).add ((f 3).add (f 4))

private def p2zA (a b : IAff) : Fin 9 → IAff :=
  let a2 := a.sq
  let ab2 := (a.mul b).scale 2 1
  let b2 := b.sq
  ![a2, ab2, b2, ab2, (b2.sub a2).scale 2 1, ab2.neg, b2, ab2.neg, a2]

private def p3zA (a b : IAff) : Fin 9 → IAff :=
  let a2 := a.sq
  let b2 := b.sq
  let a3 := a2.mul a
  let a2b := a2.mul b
  let ab2 := a.mul b2
  let b3 := b2.mul b
  let c2 := (ab2.scale 3 1).sub (a3.scale 2 1)
  let c3 := b3.sub (a2b.scale 3 1)
  ![a3, a2b.scale 3 1, c2, c3, IAff.const 0, c3, c2.neg, a2b.scale 3 1, a3.neg]

private def p4zA (a b : IAff) : Fin 9 → IAff :=
  let a2 := a.sq
  let b2 := b.sq
  let ab := a.mul b
  let a4 := a2.sq
  let a3b := a2.mul ab
  let a2b2 := a2.mul b2
  let ab3 := b2.mul ab
  let b4 := b2.sq
  let c2 := (a2b2.scale 6 1).sub (a4.scale 4 1)
  let c3 := (ab3.scale 4 1).sub (a3b.scale 12 1)
  let c4 := ((a4.scale 6 1).sub (a2b2.scale 12 1)).add b4
  ![a4, a3b.scale 4 1, c2, c3, c4, c3.neg, c2, a3b.scale (-4) 1, a4]

private def onePlusZ2Pow4A : Fin 9 → IAff :=
  ![IAff.const 1, IAff.const 0, IAff.const 4, IAff.const 0, IAff.const 6,
    IAff.const 0, IAff.const 4, IAff.const 0, IAff.const 1]

private def tabulate9 (f : Fin 9 → IAff) : Fin 9 → IAff :=
  ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8]

private def zTransformA (D8 : ℤ) (M8 : Fin 9 → Fin 9 → ℤ) (P : Fin 5 → Fin 9 → IAff) :
    Fin 5 → Fin 9 → IAff :=
  let row (p : Fin 9 → IAff) : Fin 9 → IAff := tabulate9 fun j ↦ linComb9 D8 (M8 j) p
  ![row (P 0), row (P 1), row (P 2), row (P 3), row (P 4)]

private def checkBoxFromQ (D4 : ℤ) (M4 : Fin 5 → Fin 5 → ℤ) (Q : Fin 5 → Fin 9 → IAff) : Bool :=
  decide (∀ i : Fin 5, ∀ j : Fin 9, 0 ≤ (linComb5 D4 (M4 i) (fun m ↦ Q m j)).lo)

private structure StepData2c where
  bA : IAff
  t1A : IAff
  t2A : IAff
  numM4A : IAff
  nm2NumA : IAff
  denP1A : IAff
  p0A : IAff
  p01A : IAff
  p1r2A : IAff
  twoSA : IAff
  RkA : Fin 5 → IAff
  a0u : IAff
  a0w : IAff
  C0 : IAff
  C1 : IAff
  C2 : IAff
  C3 : IAff
  disc : IAff
  Qp1 : Fin 5 → Fin 9 → IAff
  Qp2 : Fin 5 → Fin 9 → IAff
  Qn1 : Fin 5 → Fin 9 → IAff
  Qn2 : Fin 5 → Fin 9 → IAff
  Qn3 : Fin 5 → Fin 9 → IAff
  Qn4 : Fin 5 → Fin 9 → IAff
  Au3 : IAff
  Aw3 : IAff
  Cww3 : IAff
  Duu3 : IAff
  Duw3 : IAff
  Dww3 : IAff

private def computeStep (k : ℕ) : StepData2c :=
  let one := IAff.const 1
  let bA : IAff := ⟨((k : ℤ) * iaffScale) / gridD, iaffScale / gridD, 2⟩
  let t1A := IAff.rpowStep a4Step b4Step ln4Lo gridD k
  let t2A := IAff.rpowStep a6Step b6Step ln6Lo gridD k
  let ZA := ((IAff.const 2).add (t1A.scale 8 1)).add (t2A.scale 6 1)
  let numM4A := ((IAff.const 2).add (t2A.scale 6 1)).sub (t1A.scale 8 1)
  let nm2NumA := (t2A.sub one).scale 2 1
  let r2A := numM4A.div nm2NumA
  let denP1A := numM4A.mul ZA
  let p1A := nm2NumA.sq.div denP1A
  let p0A := one.sub p1A
  let q1A := bA.inv
  let sA := q1A.sub one
  let oneMS := one.sub sA
  let halfS := sA.scale 1 2
  let oneMhalfS := one.sub halfS
  let cNegA := (sA.mul oneMS).scale 25 162
  let invT1 := t1A.inv
  let invT2 := t2A.inv
  let z256 := ZA.scale 1 256
  let z16 := ZA.scale 1 16
  let gs0 := z256
  let gs1 := z256.mul (invT1.scale 4 1)
  let gs2 := z256.mul (invT2.scale 6 1)
  let gsG0A : Fin 5 → IAff := ![gs0, gs1, gs2, gs1, gs0]
  let ig0 := z16
  let ig1 := z16.mul invT1
  let ig2 := z16.mul invT2
  let invGA : Fin 5 → IAff := ![ig0, ig1, ig2, ig1, ig0]
  let r2sq := r2A.sq
  let e0 := r2sq.sub (r2A.scale 6 1)
  let e1 := r2sq.neg
  let e2 := (r2A.scale 2 1).add r2sq
  let eRawA : Fin 5 → IAff := ![e0, e1, e2, e1, e0]
  let o0 := (one.sub r2A).scale (-4) 1
  let o1 := (one.add r2A).scale (-2) 1
  let oRawA : Fin 5 → IAff := ![o0, o1, IAff.const 0, o1.neg, o0.neg]
  let p01A := p0A.mul p1A
  let p1r2A := p1A.mul r2A
  let sqrtE := sqrtA p01A
  let sqrtO := sqrtA p1r2A
  let heA : Fin 5 → IAff := fun i ↦ sqrtE.mul (eRawA i)
  let hoA : Fin 5 → IAff := fun i ↦ sqrtO.mul (oRawA i)
  let RkA : Fin 5 → IAff := fun i ↦ ((heA i).mul (invGA i)).sq.add ((hoA i).mul (invGA i)).sq
  let wE2A (wt : Fin 5 → IAff) : IAff := sum5A fun i ↦ ((gsG0A i).mul (wt i)).mul (heA i).sq
  let wO2A (wt : Fin 5 → IAff) : IAff := sum5A fun i ↦ ((gsG0A i).mul (wt i)).mul (hoA i).sq
  let wE4A (wt : Fin 5 → IAff) : IAff :=
    sum5A fun i ↦ (((gsG0A i).mul (wt i)).mul (heA i).sq.sq).mul (invGA i).sq
  let wO4A (wt : Fin 5 → IAff) : IAff :=
    sum5A fun i ↦ (((gsG0A i).mul (wt i)).mul (hoA i).sq.sq).mul (invGA i).sq
  let wM4eA (wt : Fin 5 → IAff) : IAff :=
    sum5A fun i ↦ ((((gsG0A i).mul (wt i)).mul (heA i).sq).mul (hoA i).sq).mul (invGA i).sq
  let wE3rA (wt : Fin 5 → IAff) : IAff :=
    p01A.mul (sum5A fun i ↦ (((gsG0A i).mul (wt i)).mul ((eRawA i).sq.mul (eRawA i))).mul (invGA i))
  let wM3rA (wt : Fin 5 → IAff) : IAff :=
    p1r2A.mul (sum5A fun i ↦ ((((gsG0A i).mul (wt i)).mul (eRawA i)).mul (oRawA i).sq).mul (invGA i))
  let ones : Fin 5 → IAff := fun _ ↦ one
  let E2_1 := wE2A ones
  let O2_1 := wO2A ones
  let E4_1 := wE4A ones
  let O4_1 := wO4A ones
  let M4e_1 := wM4eA ones
  let E3r_1 := wE3rA ones
  let M3r_1 := wM3rA ones
  let a0u := one.sub (q1A.mul E2_1)
  let a0w := one.sub (q1A.mul O2_1)
  let a2uu := q1A.mul ((one.sub (oneMhalfS.mul E2_1)).add (cNegA.mul E4_1))
  let a2uw := q1A.mul (((IAff.const 2).sub (oneMhalfS.mul (E2_1.add O2_1))).add ((cNegA.mul M4e_1).scale 6 1))
  let a2ww := q1A.mul ((one.sub (oneMhalfS.mul O2_1)).add (cNegA.mul O4_1))
  let K1 := ((q1A.mul sA).mul (one.add (oneMhalfS.scale 1 25))).sq.mul p01A
  let C0 := (a0w.mul a2ww).scale 4 1
  let C1 := (((a0w.mul a2uw).add (a0u.mul a2ww)).scale 4 1).sub (K1.mul (M3r_1.scale 3 1).sq)
  let C2 := (((a0w.mul a2uu).add (a0u.mul a2uw)).scale 4 1).sub (K1.mul ((E3r_1.mul M3r_1).scale 6 1))
  let C3 := ((a0u.mul a2uu).scale 4 1).sub (K1.mul E3r_1.sq)
  let disc := ((C0.mul C2).scale 4 1).sub C1.sq
  let ln2A : IAff := ⟨ln2Lo, 0, 1⟩
  let twoSA := expTaylor7 (sA.mul ln2A)
  let invTwoSA := twoSA.inv
  let ak3A : Fin 5 → IAff :=
    ![twoSA.mul oneMhalfS, oneMhalfS, invTwoSA.mul oneMhalfS, oneMhalfS, twoSA.mul oneMhalfS]
  let bk3A : Fin 5 → IAff :=
    ![(twoSA.scale 1 4).mul halfS, halfS, (invTwoSA.scale 4 1).mul halfS, halfS, (twoSA.scale 1 4).mul halfS]
  let abk3A : Fin 5 → IAff := fun i ↦ (ak3A i).add (bk3A i)
  let Au3 := one.sub (q1A.mul (wE2A abk3A))
  let Aw3 := one.sub (q1A.mul (wO2A abk3A))
  let Cuu3 := q1A.mul ((one.sub (wE2A ak3A)).sub (wE4A bk3A))
  let Cuw3 := (q1A.mul ((((IAff.const 2).sub (wE2A ak3A)).sub (wO2A ak3A)).sub ((wM4eA bk3A).scale 6 1))).add
    (Aw3.scale 16 9)
  let Cww3 := (q1A.mul ((one.sub (wO2A ak3A)).sub (wO4A bk3A))).add (Aw3.scale 16 9)
  let K3 := q1A.sq.mul p01A
  let E3r3 := wE3rA bk3A
  let M3r3 := wM3rA bk3A
  let Duu3 := (Au3.mul Cuu3).sub (K3.mul E3r3.sq)
  let Duw3 := (Au3.mul Cuw3).sub (K3.mul ((E3r3.mul M3r3).scale 6 1))
  let Dww3 := (Au3.mul Cww3).sub (K3.mul (M3r3.scale 3 1).sq)
  let w20A : Fin 5 → IAff :=
    ![gs0, gs1, gs2, gs1, gs0.mul (twoSA.mul (one.sub (sA.scale 3 8)))]
  let w21A : Fin 5 → IAff :=
    ![(gs0.mul ig0).mul sA, (gs1.mul ig1).mul sA, (gs2.mul ig2).mul sA, (gs1.mul ig1).mul sA,
      (gs0.mul ig0).mul (twoSA.mul (sA.scale 1 4))]
  let w22A : Fin 5 → IAff :=
    ![(gs0.mul ig0.sq).mul halfS, (gs1.mul ig1.sq).mul cNegA.neg, (gs2.mul ig2.sq).mul cNegA.neg,
      (gs1.mul ig1.sq).mul cNegA.neg, (gs0.mul ig0.sq).mul (twoSA.mul (sA.scale 1 8))]
  let makePolyA (negE : Bool) : Fin 5 → Fin 9 → IAff :=
    let hE : Fin 5 → IAff := fun i ↦ if negE then (heA i).neg else heA i
    let hO2 : Fin 5 → IAff := fun i ↦ (hoA i).scale 2 1
    let p2k : Fin 5 → Fin 9 → IAff :=
      ![p2zA (hE 0) (hO2 0), p2zA (hE 1) (hO2 1), p2zA (hE 2) (hO2 2),
        p2zA (hE 3) (hO2 3), p2zA (hE 4) (hO2 4)]
    let p3k : Fin 5 → Fin 9 → IAff :=
      ![p3zA (hE 0) (hO2 0), p3zA (hE 1) (hO2 1), p3zA (hE 2) (hO2 2),
        p3zA (hE 3) (hO2 3), p3zA (hE 4) (hO2 4)]
    let p4k : Fin 5 → Fin 9 → IAff :=
      ![p4zA (hE 0) (hO2 0), p4zA (hE 1) (hO2 1), p4zA (hE 2) (hO2 2),
        p4zA (hE 3) (hO2 3), p4zA (hE 4) (hO2 4)]
    let P0 : Fin 9 → IAff := tabulate9 fun j ↦ sum5A fun i ↦ (w20A i).mul (p2k i j)
    let P1 : Fin 9 → IAff := tabulate9 fun j ↦ sum5A fun i ↦ (w21A i).mul (p3k i j)
    let P2 : Fin 9 → IAff := tabulate9 fun j ↦ sum5A fun i ↦ (w22A i).mul (p4k i j)
    ![tabulate9 fun j ↦ (onePlusZ2Pow4A j).sub (q1A.mul (P0 j)),
      tabulate9 fun j ↦ (q1A.mul (P1 j)).neg,
      tabulate9 fun j ↦ q1A.mul (((onePlusZ2Pow4A j).sub (oneMhalfS.mul (P0 j))).sub (P2 j)),
      tabulate9 fun j ↦ ((q1A.mul oneMhalfS).mul (P1 j)).neg,
      tabulate9 fun j ↦ ((q1A.mul oneMhalfS).mul (P2 j)).neg]
  let Pp := makePolyA false
  let Pn := makePolyA true
  let Qp1 := zTransformA m8_0_12Den m8_0_12 Pp
  let Qp2 := zTransformA m8_12_1Den m8_12_1 Pp
  let Qn1 := zTransformA m8_0_14Den m8_0_14 Pn
  let Qn2 := zTransformA m8_14_12Den m8_14_12 Pn
  let Qn3 := zTransformA m8_12_34Den m8_12_34 Pn
  let Qn4 := zTransformA m8_34_1Den m8_34_1 Pn
  { bA, t1A, t2A, numM4A, nm2NumA, denP1A, p0A, p01A, p1r2A, twoSA, RkA,
    a0u, a0w, C0, C1, C2, C3, disc, Qp1, Qp2, Qn1, Qn2, Qn3, Qn4,
    Au3, Aw3, Cww3, Duu3, Duw3, Dww3 }

/-- Single-step affine certificate for `b = (k + t) / 400`, `t ∈ [0, 1]`. -/
private def checkStep (k : ℕ) : Bool :=
  let s := computeStep k
  decide (0 < s.bA.lo) && decide (0 < s.t1A.lo) && decide (0 < s.t2A.lo) &&
  decide (0 < s.numM4A.lo) && decide (0 < s.nm2NumA.lo) && decide (0 < s.denP1A.lo) &&
  decide (0 < s.p0A.lo) && decide (0 < s.p01A.lo) && decide (0 < s.p1r2A.lo) &&
  decide (0 < isqrtNewton ((2 * s.p01A.c0 + s.p01A.c1) * iaffScale / 2)) &&
  decide (0 < isqrtNewton ((2 * s.p1r2A.c0 + s.p1r2A.c1) * iaffScale / 2)) &&
  decide (0 < s.twoSA.lo) &&
  decide (∀ i : Fin 5, (s.RkA i).hi ≤ 16 * iaffScale) &&
  decide ((s.RkA 1).hi * 57 ≤ 64 * iaffScale) &&
  decide ((s.RkA 2).hi * 57 ≤ 64 * iaffScale) &&
  decide ((s.RkA 3).hi * 57 ≤ 64 * iaffScale) &&
  decide (0 < s.a0u.lo) && decide (0 < s.a0w.lo) &&
  decide (0 ≤ s.C0.lo) && decide (0 ≤ s.C2.lo) && decide (0 ≤ s.C3.lo) &&
  (decide (0 ≤ s.C1.lo) || decide (0 ≤ s.disc.lo)) &&
  checkBoxFromQ m4_15_34Den m4_15_34 s.Qp1 &&
  checkBoxFromQ m4_15_34Den m4_15_34 s.Qp2 &&
  checkBoxFromQ m4_15_12Den m4_15_12 s.Qn1 &&
  checkBoxFromQ m4_12_34Den m4_12_34 s.Qn1 &&
  checkBoxFromQ m4_15_12Den m4_15_12 s.Qn2 &&
  checkBoxFromQ m4_12_34Den m4_12_34 s.Qn2 &&
  checkBoxFromQ m4_15_12Den m4_15_12 s.Qn3 &&
  checkBoxFromQ m4_12_34Den m4_12_34 s.Qn3 &&
  checkBoxFromQ m4_15_12Den m4_15_12 s.Qn4 &&
  checkBoxFromQ m4_12_34Den m4_12_34 s.Qn4 &&
  decide (0 < s.Au3.lo) && decide (s.Aw3.hi ≤ 0) && decide (0 ≤ s.Cww3.lo) &&
  decide (0 ≤ s.Duu3.lo) && decide (0 ≤ s.Duw3.lo) && decide (0 ≤ s.Dww3.lo)

set_option exponentiation.threshold 512 in
private theorem a4_pow_le : a4Step.toNat ^ 400 ≤ 4 * iaffScale.toNat ^ 400 := by decide
set_option exponentiation.threshold 512 in
private theorem b4_pow_ge : 4 * iaffScale.toNat ^ 400 ≤ b4Step.toNat ^ 400 := by decide
set_option exponentiation.threshold 512 in
private theorem a6_pow_le : a6Step.toNat ^ 400 ≤ 6 * iaffScale.toNat ^ 400 := by decide
set_option exponentiation.threshold 512 in
private theorem b6_pow_ge : 6 * iaffScale.toNat ^ 400 ≤ b6Step.toNat ^ 400 := by decide

private theorem rpow_bound_of_nat_pow {base : ℝ} {n : ℕ} (hb : 0 ≤ base) {num : ℤ}
    (hnum : 0 ≤ num) (hpow : (num.toNat) ^ 400 ≤ n * (iaffScale.toNat) ^ 400)
    (hbn : (n : ℝ) = base) :
    (num : ℝ) / (iaffScale : ℝ) ≤ base ^ (1 / (gridD : ℝ)) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hle : ((num : ℝ) / (iaffScale : ℝ)) ^ (400 : ℕ) ≤ base := by
    rw [div_pow, div_le_iff₀ (pow_pos hS 400), ← hbn]
    have hcast : ((num.toNat : ℝ)) ^ 400 ≤ (n : ℝ) * ((iaffScale.toNat : ℝ)) ^ 400 := by
      exact_mod_cast hpow
    have h1 : (num.toNat : ℝ) = (num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    have h2 : (iaffScale.toNat : ℝ) = (iaffScale : ℝ) := by unfold iaffScale; norm_num
    rw [h1, h2] at hcast
    linarith
  have h400 : ((base ^ (1 / (gridD : ℝ))) : ℝ) ^ (400 : ℕ) = base := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    have : 1 / (gridD : ℝ) * (400 : ℕ) = 1 := by unfold gridD; norm_num
    rw [this, Real.rpow_one]
  exact le_of_pow_le_pow_left₀ (by norm_num : 400 ≠ 0) (Real.rpow_nonneg hb _) (by rw [h400]; exact hle)

private theorem rpow_bound_ge_of_nat_pow {base : ℝ} {n : ℕ} (hb : 0 ≤ base) {num : ℤ}
    (hnum : 0 ≤ num) (hpow : n * (iaffScale.toNat) ^ 400 ≤ (num.toNat) ^ 400)
    (hbn : (n : ℝ) = base) :
    base ^ (1 / (gridD : ℝ)) ≤ (num : ℝ) / (iaffScale : ℝ) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hle : base ≤ ((num : ℝ) / (iaffScale : ℝ)) ^ (400 : ℕ) := by
    rw [div_pow, le_div_iff₀ (pow_pos hS 400), ← hbn]
    have hcast : (n : ℝ) * ((iaffScale.toNat : ℝ)) ^ 400 ≤ ((num.toNat : ℝ)) ^ 400 := by
      exact_mod_cast hpow
    have h1 : (num.toNat : ℝ) = (num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    have h2 : (iaffScale.toNat : ℝ) = (iaffScale : ℝ) := by unfold iaffScale; norm_num
    rw [h1, h2] at hcast
    linarith
  have h400 : ((base ^ (1 / (gridD : ℝ))) : ℝ) ^ (400 : ℕ) = base := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    have : 1 / (gridD : ℝ) * (400 : ℕ) = 1 := by unfold gridD; norm_num
    rw [this, Real.rpow_one]
  exact le_of_pow_le_pow_left₀ (by norm_num : 400 ≠ 0) (div_nonneg hnumR hS.le)
    (by rw [h400]; exact hle)

private theorem ln2_mem {t : ℝ} : (IAff.mk ln2Lo 0 1).Mem t (Real.log 2) := by
  unfold IAff.Mem ln2Lo iaffScale
  have hgt := Real.log_two_gt_d9
  have hlt := Real.log_two_lt_d9
  rw [abs_le]
  constructor <;> norm_num <;> linarith

private theorem ln4_bound : (ln4Lo : ℝ) / (iaffScale : ℝ) ≤ Real.log 4 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [h4]
  have h2 := Real.log_two_gt_d9
  unfold ln4Lo iaffScale
  norm_num; linarith

private theorem ln6_bound : (ln6Lo : ℝ) / (iaffScale : ℝ) ≤ Real.log 6 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h6]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  unfold ln6Lo iaffScale
  norm_num; linarith

private theorem mem_bA (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (IAff.mk (((k : ℤ) * iaffScale) / gridD) (iaffScale / gridD) 2).Mem t
      (((k : ℝ) + t) / (gridD : ℝ)) := by
  unfold IAff.Mem
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  have hD : (0 : ℤ) < gridD := by unfold gridD; norm_num
  have hDR : (0 : ℝ) < (gridD : ℝ) := Int.cast_pos.mpr hD
  have h0 := ediv_bound ((k : ℤ) * iaffScale) gridD hD
  have h1 := ediv_bound iaffScale gridD hD
  have hdiff : ((k : ℝ) + t) / (gridD : ℝ) -
      ((((k : ℤ) * iaffScale / gridD : ℤ) : ℝ) + ((iaffScale / gridD : ℤ) : ℝ) * t) /
        (iaffScale : ℝ) =
      ((((k : ℤ) * iaffScale : ℤ) : ℝ) / (gridD : ℝ) -
          (((k : ℤ) * iaffScale / gridD : ℤ) : ℝ) +
       ((iaffScale : ℝ) / (gridD : ℝ) - ((iaffScale / gridD : ℤ) : ℝ)) * t) /
        (iaffScale : ℝ) := by
    push_cast; field_simp [hS.ne', hDR.ne']; ring
  rw [hdiff, abs_div, abs_of_pos hS]
  apply div_le_div_of_nonneg_right _ hS.le
  rw [abs_le]; constructor <;> nlinarith

private theorem mem_sum5A {f : Fin 5 → IAff} {g : Fin 5 → ℝ} {t : ℝ}
    (h : ∀ i : Fin 5, (f i).Mem t (g i)) :
    (sum5A f).Mem t (∑ i : Fin 5, g i) := by
  rw [Fin.sum_univ_five]
  exact mem_eq (IAff.mem_add (IAff.mem_add (IAff.mem_add (h 0) (h 1)) (h 2))
    (IAff.mem_add (h 3) (h 4))) (by ring)

private theorem mem_tabulate9 {f : Fin 9 → IAff} {g : Fin 9 → ℝ} {t : ℝ}
    (h : ∀ j : Fin 9, (f j).Mem t (g j)) :
    ∀ j : Fin 9, (tabulate9 f j).Mem t (g j) := by
  intro j; fin_cases j <;> exact h _

private theorem mem_p2zA {aA bA : IAff} {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : aA.Mem t a) (hb : bA.Mem t b) :
    ∀ j : Fin 9, (p2zA aA bA j).Mem t (p2z a b j) := by
  have ha2 := IAff.mem_sq ht0 ht1 ha
  have hb2 := IAff.mem_sq ht0 ht1 hb
  have hab2 := mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 ha hb)
  intro j; fin_cases j
  · exact mem_eq ha2 (by simp [p2z])
  · exact mem_eq hab2 (by simp [p2z]; ring)
  · exact mem_eq hb2 (by simp [p2z])
  · exact mem_eq hab2 (by simp [p2z]; ring)
  · exact mem_eq (mem_scale' 2 1 ht0 ht1 (IAff.mem_sub hb2 ha2)) (by simp [p2z]; ring)
  · exact mem_eq (IAff.mem_neg hab2) (by simp [p2z]; ring)
  · exact mem_eq hb2 (by simp [p2z])
  · exact mem_eq (IAff.mem_neg hab2) (by simp [p2z]; ring)
  · exact mem_eq ha2 (by simp [p2z])

private theorem mem_p3zA {aA bA : IAff} {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : aA.Mem t a) (hb : bA.Mem t b) :
    ∀ j : Fin 9, (p3zA aA bA j).Mem t (p3z a b j) := by
  have ha2 := IAff.mem_sq ht0 ht1 ha
  have hb2 := IAff.mem_sq ht0 ht1 hb
  have ha3 := IAff.mem_mul ht0 ht1 ha2 ha
  have ha2b := IAff.mem_mul ht0 ht1 ha2 hb
  have hab2 := IAff.mem_mul ht0 ht1 ha hb2
  have hb3 := IAff.mem_mul ht0 ht1 hb2 hb
  have hc2 := IAff.mem_sub (mem_scale' 3 1 ht0 ht1 hab2) (mem_scale' 2 1 ht0 ht1 ha3)
  have hc3 := IAff.mem_sub hb3 (mem_scale' 3 1 ht0 ht1 ha2b)
  intro j; fin_cases j
  · exact mem_eq ha3 (by simp [p3z]; ring)
  · exact mem_eq (mem_scale' 3 1 ht0 ht1 ha2b) (by simp [p3z]; ring)
  · exact mem_eq hc2 (by simp [p3z]; ring)
  · exact mem_eq hc3 (by simp [p3z]; ring)
  · exact mem_eq (IAff.mem_const 0 t) (by simp [p3z])
  · exact mem_eq hc3 (by simp [p3z]; ring)
  · exact mem_eq (IAff.mem_neg hc2) (by simp [p3z]; ring)
  · exact mem_eq (mem_scale' 3 1 ht0 ht1 ha2b) (by simp [p3z]; ring)
  · exact mem_eq (IAff.mem_neg ha3) (by simp [p3z]; ring)

private theorem mem_p4zA {aA bA : IAff} {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : aA.Mem t a) (hb : bA.Mem t b) :
    ∀ j : Fin 9, (p4zA aA bA j).Mem t (p4z a b j) := by
  have ha2 := IAff.mem_sq ht0 ht1 ha
  have hb2 := IAff.mem_sq ht0 ht1 hb
  have hab := IAff.mem_mul ht0 ht1 ha hb
  have ha4 := IAff.mem_sq ht0 ht1 ha2
  have ha3b := IAff.mem_mul ht0 ht1 ha2 hab
  have ha2b2 := IAff.mem_mul ht0 ht1 ha2 hb2
  have hab3 := IAff.mem_mul ht0 ht1 hb2 hab
  have hb4 := IAff.mem_sq ht0 ht1 hb2
  have hc2 := IAff.mem_sub (mem_scale' 6 1 ht0 ht1 ha2b2) (mem_scale' 4 1 ht0 ht1 ha4)
  have hc3 := IAff.mem_sub (mem_scale' 4 1 ht0 ht1 hab3) (mem_scale' 12 1 ht0 ht1 ha3b)
  have hc4 := IAff.mem_add
    (IAff.mem_sub (mem_scale' 6 1 ht0 ht1 ha4) (mem_scale' 12 1 ht0 ht1 ha2b2)) hb4
  intro j; fin_cases j
  · exact mem_eq ha4 (by simp [p4z]; ring)
  · exact mem_eq (mem_scale' 4 1 ht0 ht1 ha3b) (by simp [p4z]; ring)
  · exact mem_eq hc2 (by simp [p4z]; ring)
  · exact mem_eq hc3 (by simp [p4z]; ring)
  · exact mem_eq hc4 (by simp [p4z]; ring)
  · exact mem_eq (IAff.mem_neg hc3) (by simp [p4z]; ring)
  · exact mem_eq hc2 (by simp [p4z]; ring)
  · exact mem_eq (mem_scale' (-4) 1 ht0 ht1 ha3b) (by simp [p4z]; ring)
  · exact mem_eq ha4 (by simp [p4z]; ring)

private theorem mem_onePlusZ2Pow4A {t : ℝ} :
    ∀ j : Fin 9, (onePlusZ2Pow4A j).Mem t (onePlusZ2Pow4 j) := by
  intro j; fin_cases j <;>
    exact mem_eq (IAff.mem_const _ t) (by simp [onePlusZ2Pow4])

private theorem mem_zTransformA {D8 : ℤ} (hD8 : 0 < D8) {a2 b2 : ℚ}
    {M8 : Fin 9 → Fin 9 → ℤ}
    (hM8 : ∀ j r : Fin 9, bernMatQ 8 a2 b2 j r = (M8 j r : ℚ) / D8)
    {PA : Fin 5 → Fin 9 → IAff} {P : Fin 5 → Fin 9 → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hP : ∀ m j, (PA m j).Mem t (P m j)) :
    ∀ m : Fin 5, ∀ j : Fin 9,
      (zTransformA D8 M8 PA m j).Mem t
        (∑ r : Fin 9, (bernMatQ 8 a2 b2 j r : ℝ) * P m r) := by
  have hcast : ∀ j r : Fin 9, (bernMatQ 8 a2 b2 j r : ℝ) = (M8 j r : ℝ) / (D8 : ℝ) := by
    intro j r; rw [hM8 j r]; push_cast; rfl
  have hrow (m : Fin 5) :
      ∀ j : Fin 9,
        (tabulate9 (fun j' ↦ linComb9 D8 (M8 j') (PA m)) j).Mem t
          (∑ r : Fin 9, (bernMatQ 8 a2 b2 j r : ℝ) * P m r) := by
    refine mem_tabulate9 fun j' ↦ ?_
    have hsum : (∑ r : Fin 9, (bernMatQ 8 a2 b2 j' r : ℝ) * P m r) =
        ∑ r : Fin 9, ((M8 j' r : ℝ) / (D8 : ℝ)) * P m r := by
      apply Finset.sum_congr rfl; intro r _; rw [hcast j' r]
    rw [hsum]
    exact mem_linComb9 D8 hD8 (M8 j') (PA m) (P m) ht0 ht1 (hP m)
  intro m j
  unfold zTransformA
  fin_cases m
  · exact hrow 0 j
  · exact hrow 1 j
  · exact hrow 2 j
  · exact hrow 3 j
  · exact hrow 4 j

private theorem bernCoeff48_nonneg_of_checkBoxFromQ
    {D4 : ℤ} (hD4 : 0 < D4) {a1 b1 a2 b2 : ℚ}
    {M4 : Fin 5 → Fin 5 → ℤ}
    (hM4 : ∀ i m : Fin 5, bernMatQ 4 a1 b1 i m = (M4 i m : ℚ) / D4)
    {QA : Fin 5 → Fin 9 → IAff} {P : Fin 5 → Fin 9 → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hQ : ∀ m : Fin 5, ∀ j : Fin 9,
      (QA m j).Mem t (∑ r : Fin 9, (bernMatQ 8 a2 b2 j r : ℝ) * P m r))
    (hchk : checkBoxFromQ D4 M4 QA = true) :
    ∀ i : Fin 5, ∀ j : Fin 9, 0 ≤ bernCoeff48 a1 b1 a2 b2 P i j := by
  have hlo : ∀ i : Fin 5, ∀ j : Fin 9,
      0 ≤ (linComb5 D4 (M4 i) (fun m ↦ QA m j)).lo :=
    of_decide_eq_true hchk
  have hcast4 : ∀ i m : Fin 5, (bernMatQ 4 a1 b1 i m : ℝ) = (M4 i m : ℝ) / (D4 : ℝ) := by
    intro i m; rw [hM4 i m]; push_cast; rfl
  intro i j
  have hmem : (linComb5 D4 (M4 i) (fun m ↦ QA m j)).Mem t
      (bernCoeff48 a1 b1 a2 b2 P i j) := by
    unfold bernCoeff48
    simp_rw [hcast4]
    exact mem_linComb5 D4 hD4 (M4 i) (fun m ↦ QA m j)
      (fun m ↦ ∑ r : Fin 9, (bernMatQ 8 a2 b2 j r : ℝ) * P m r) ht0 ht1 (fun m ↦ hQ m j)
  exact lo_nonneg ht0 ht1 hmem (hlo i j)

set_option maxHeartbeats 1600000 in
/-- Soundness of a single `checkStep k = true` certificate: implies `v.kernel3.Bounded v.a v.C`
together with `0 < v.m4` and `0 ≤ v.p0`. -/
private theorem bounded_of_checkStep (v : Param) (k : ℕ) (t : ℝ)
    (hb_lo : (1 / 2 : ℝ) ≤ v.b) (hb_hi : v.b ≤ 7 / 10)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hb_eq : v.b = ((k : ℝ) + t) / (gridD : ℝ))
    (hchk : checkStep k = true) :
    v.kernel3.Bounded v.a v.C ∧ 0 < v.m4 ∧ 0 ≤ v.p0 := by
  have hb_lt : v.b < 1 := by linarith
  have hs0 : 0 ≤ sParam v := by
    unfold sParam Param.q
    have hb_pos : 0 < v.b := by linarith
    have : (1 : ℝ) ≤ 1 / v.b := (le_div_iff₀ hb_pos).mpr (by linarith)
    rw [one_div] at this; linarith
  have hs1 : sParam v ≤ 1 := by
    unfold sParam Param.q
    have hb_pos : 0 < v.b := by linarith
    have : 1 / v.b ≤ 2 := (div_le_iff₀ hb_pos).mpr (by linarith)
    rw [one_div] at this; linarith
  have hS : (0 : ℝ) < (iaffScale : ℝ) := iaffS_pos
  simp only [checkStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbPos, ht1Pos⟩, ht2Pos⟩, hnumM4Pos⟩, hnm2Pos⟩,
      hdenP1Pos⟩, hp0Pos⟩, hp01Pos⟩, hp1r2Pos⟩, hsqrtEPos⟩, hsqrtOPos⟩, htwoSPos⟩,
      hRkBnd⟩, hRk1Bnd⟩, hRk2Bnd⟩, hRk3Bnd⟩, ha0uPos⟩, ha0wPos⟩,
      hC0nn⟩, hC2nn⟩, hC3nn⟩, hC1OrDisc⟩,
      hQp1⟩, hQp2⟩, hQn1a⟩, hQn1b⟩, hQn2a⟩, hQn2b⟩, hQn3a⟩, hQn3b⟩, hQn4a⟩, hQn4b⟩,
      hAu3Pos⟩, hAw3Np⟩, hCww3nn⟩, hDuu3nn⟩, hDuw3nn⟩, hDww3nn⟩
  let one := IAff.const 1
  let bA : IAff := ⟨((k : ℤ) * iaffScale) / gridD, iaffScale / gridD, 2⟩
  let t1A := IAff.rpowStep a4Step b4Step ln4Lo gridD k
  let t2A := IAff.rpowStep a6Step b6Step ln6Lo gridD k
  let ZA := ((IAff.const 2).add (t1A.scale 8 1)).add (t2A.scale 6 1)
  let numM4A := ((IAff.const 2).add (t2A.scale 6 1)).sub (t1A.scale 8 1)
  let nm2NumA := (t2A.sub one).scale 2 1
  let r2A := numM4A.div nm2NumA
  let denP1A := numM4A.mul ZA
  let p1A := nm2NumA.sq.div denP1A
  let p0A := one.sub p1A
  let q1A := bA.inv
  let sA := q1A.sub one
  let oneMS := one.sub sA
  let halfS := sA.scale 1 2
  let oneMhalfS := one.sub halfS
  let cNegA := (sA.mul oneMS).scale 25 162
  let invT1 := t1A.inv
  let invT2 := t2A.inv
  let z256 := ZA.scale 1 256
  let z16 := ZA.scale 1 16
  let gs0 := z256
  let gs1 := z256.mul (invT1.scale 4 1)
  let gs2 := z256.mul (invT2.scale 6 1)
  let gsG0A : Fin 5 → IAff := ![gs0, gs1, gs2, gs1, gs0]
  let ig0 := z16
  let ig1 := z16.mul invT1
  let ig2 := z16.mul invT2
  let invGA : Fin 5 → IAff := ![ig0, ig1, ig2, ig1, ig0]
  let r2sq := r2A.sq
  let e0 := r2sq.sub (r2A.scale 6 1)
  let e1 := r2sq.neg
  let e2 := (r2A.scale 2 1).add r2sq
  let eRawA : Fin 5 → IAff := ![e0, e1, e2, e1, e0]
  let o0 := (one.sub r2A).scale (-4) 1
  let o1 := (one.add r2A).scale (-2) 1
  let oRawA : Fin 5 → IAff := ![o0, o1, IAff.const 0, o1.neg, o0.neg]
  let p01A := p0A.mul p1A
  let p1r2A := p1A.mul r2A
  let sqrtE := sqrtA p01A
  let sqrtO := sqrtA p1r2A
  let heA : Fin 5 → IAff := fun i ↦ sqrtE.mul (eRawA i)
  let hoA : Fin 5 → IAff := fun i ↦ sqrtO.mul (oRawA i)
  let RkA : Fin 5 → IAff := fun i ↦ ((heA i).mul (invGA i)).sq.add ((hoA i).mul (invGA i)).sq
  let wE2A (wt : Fin 5 → IAff) : IAff := sum5A fun i ↦ ((gsG0A i).mul (wt i)).mul (heA i).sq
  let wO2A (wt : Fin 5 → IAff) : IAff := sum5A fun i ↦ ((gsG0A i).mul (wt i)).mul (hoA i).sq
  let wE4A (wt : Fin 5 → IAff) : IAff :=
    sum5A fun i ↦ (((gsG0A i).mul (wt i)).mul (heA i).sq.sq).mul (invGA i).sq
  let wO4A (wt : Fin 5 → IAff) : IAff :=
    sum5A fun i ↦ (((gsG0A i).mul (wt i)).mul (hoA i).sq.sq).mul (invGA i).sq
  let wM4eA (wt : Fin 5 → IAff) : IAff :=
    sum5A fun i ↦ ((((gsG0A i).mul (wt i)).mul (heA i).sq).mul (hoA i).sq).mul (invGA i).sq
  let wE3rA (wt : Fin 5 → IAff) : IAff :=
    p01A.mul (sum5A fun i ↦ (((gsG0A i).mul (wt i)).mul ((eRawA i).sq.mul (eRawA i))).mul (invGA i))
  let wM3rA (wt : Fin 5 → IAff) : IAff :=
    p1r2A.mul (sum5A fun i ↦ ((((gsG0A i).mul (wt i)).mul (eRawA i)).mul (oRawA i).sq).mul (invGA i))
  let ones : Fin 5 → IAff := fun _ ↦ one
  let E2_1 := wE2A ones
  let O2_1 := wO2A ones
  let E4_1 := wE4A ones
  let O4_1 := wO4A ones
  let M4e_1 := wM4eA ones
  let E3r_1 := wE3rA ones
  let M3r_1 := wM3rA ones
  let a0u := one.sub (q1A.mul E2_1)
  let a0w := one.sub (q1A.mul O2_1)
  let a2uu := q1A.mul ((one.sub (oneMhalfS.mul E2_1)).add (cNegA.mul E4_1))
  let a2uw := q1A.mul (((IAff.const 2).sub (oneMhalfS.mul (E2_1.add O2_1))).add ((cNegA.mul M4e_1).scale 6 1))
  let a2ww := q1A.mul ((one.sub (oneMhalfS.mul O2_1)).add (cNegA.mul O4_1))
  let K1 := ((q1A.mul sA).mul (one.add (oneMhalfS.scale 1 25))).sq.mul p01A
  let C0 := (a0w.mul a2ww).scale 4 1
  let C1 := (((a0w.mul a2uw).add (a0u.mul a2ww)).scale 4 1).sub (K1.mul (M3r_1.scale 3 1).sq)
  let C2 := (((a0w.mul a2uu).add (a0u.mul a2uw)).scale 4 1).sub (K1.mul ((E3r_1.mul M3r_1).scale 6 1))
  let C3 := ((a0u.mul a2uu).scale 4 1).sub (K1.mul E3r_1.sq)
  let disc := ((C0.mul C2).scale 4 1).sub C1.sq
  let ln2A : IAff := ⟨ln2Lo, 0, 1⟩
  let twoSA := expTaylor7 (sA.mul ln2A)
  let invTwoSA := twoSA.inv
  let ak3A : Fin 5 → IAff :=
    ![twoSA.mul oneMhalfS, oneMhalfS, invTwoSA.mul oneMhalfS, oneMhalfS, twoSA.mul oneMhalfS]
  let bk3A : Fin 5 → IAff :=
    ![(twoSA.scale 1 4).mul halfS, halfS, (invTwoSA.scale 4 1).mul halfS, halfS, (twoSA.scale 1 4).mul halfS]
  let abk3A : Fin 5 → IAff := fun i ↦ (ak3A i).add (bk3A i)
  let Au3 := one.sub (q1A.mul (wE2A abk3A))
  let Aw3 := one.sub (q1A.mul (wO2A abk3A))
  let Cuu3 := q1A.mul ((one.sub (wE2A ak3A)).sub (wE4A bk3A))
  let Cuw3 := (q1A.mul ((((IAff.const 2).sub (wE2A ak3A)).sub (wO2A ak3A)).sub ((wM4eA bk3A).scale 6 1))).add
    (Aw3.scale 16 9)
  let Cww3 := (q1A.mul ((one.sub (wO2A ak3A)).sub (wO4A bk3A))).add (Aw3.scale 16 9)
  let K3 := q1A.sq.mul p01A
  let E3r3 := wE3rA bk3A
  let M3r3 := wM3rA bk3A
  let Duu3 := (Au3.mul Cuu3).sub (K3.mul E3r3.sq)
  let Duw3 := (Au3.mul Cuw3).sub (K3.mul ((E3r3.mul M3r3).scale 6 1))
  let Dww3 := (Au3.mul Cww3).sub (K3.mul (M3r3.scale 3 1).sq)
  let w20A : Fin 5 → IAff :=
    ![gs0, gs1, gs2, gs1, gs0.mul (twoSA.mul (one.sub (sA.scale 3 8)))]
  let w21A : Fin 5 → IAff :=
    ![(gs0.mul ig0).mul sA, (gs1.mul ig1).mul sA, (gs2.mul ig2).mul sA, (gs1.mul ig1).mul sA,
      (gs0.mul ig0).mul (twoSA.mul (sA.scale 1 4))]
  let w22A : Fin 5 → IAff :=
    ![(gs0.mul ig0.sq).mul halfS, (gs1.mul ig1.sq).mul cNegA.neg, (gs2.mul ig2.sq).mul cNegA.neg,
      (gs1.mul ig1.sq).mul cNegA.neg, (gs0.mul ig0.sq).mul (twoSA.mul (sA.scale 1 8))]
  let makePolyA (negE : Bool) : Fin 5 → Fin 9 → IAff :=
    let hE : Fin 5 → IAff := fun i ↦ if negE then (heA i).neg else heA i
    let hO2 : Fin 5 → IAff := fun i ↦ (hoA i).scale 2 1
    let p2k : Fin 5 → Fin 9 → IAff :=
      ![p2zA (hE 0) (hO2 0), p2zA (hE 1) (hO2 1), p2zA (hE 2) (hO2 2),
        p2zA (hE 3) (hO2 3), p2zA (hE 4) (hO2 4)]
    let p3k : Fin 5 → Fin 9 → IAff :=
      ![p3zA (hE 0) (hO2 0), p3zA (hE 1) (hO2 1), p3zA (hE 2) (hO2 2),
        p3zA (hE 3) (hO2 3), p3zA (hE 4) (hO2 4)]
    let p4k : Fin 5 → Fin 9 → IAff :=
      ![p4zA (hE 0) (hO2 0), p4zA (hE 1) (hO2 1), p4zA (hE 2) (hO2 2),
        p4zA (hE 3) (hO2 3), p4zA (hE 4) (hO2 4)]
    let P0 : Fin 9 → IAff := tabulate9 fun j ↦ sum5A fun i ↦ (w20A i).mul (p2k i j)
    let P1 : Fin 9 → IAff := tabulate9 fun j ↦ sum5A fun i ↦ (w21A i).mul (p3k i j)
    let P2 : Fin 9 → IAff := tabulate9 fun j ↦ sum5A fun i ↦ (w22A i).mul (p4k i j)
    ![tabulate9 fun j ↦ (onePlusZ2Pow4A j).sub (q1A.mul (P0 j)),
      tabulate9 fun j ↦ (q1A.mul (P1 j)).neg,
      tabulate9 fun j ↦ q1A.mul (((onePlusZ2Pow4A j).sub (oneMhalfS.mul (P0 j))).sub (P2 j)),
      tabulate9 fun j ↦ ((q1A.mul oneMhalfS).mul (P1 j)).neg,
      tabulate9 fun j ↦ ((q1A.mul oneMhalfS).mul (P2 j)).neg]
  let Pp := makePolyA false
  let Pn := makePolyA true
  -- 1. Enclosures for basic `Param` quantities
  have hone_mem : one.Mem t (1 : ℝ) := by simpa [one] using IAff.mem_const 1 t
  have htwo_mem : (IAff.const 2).Mem t (2 : ℝ) := by simpa using IAff.mem_const 2 t
  have hb_mem : bA.Mem t v.b := by rw [hb_eq]; exact mem_bA k ht0 ht1
  have ha4_le : (a4Step : ℝ) / (iaffScale : ℝ) ≤ (4 : ℝ) ^ (1 / (gridD : ℝ)) :=
    rpow_bound_of_nat_pow (by norm_num) (by unfold a4Step; norm_num) a4_pow_le (by norm_num)
  have hb4_ge : (4 : ℝ) ^ (1 / (gridD : ℝ)) ≤ (b4Step : ℝ) / (iaffScale : ℝ) :=
    rpow_bound_ge_of_nat_pow (by norm_num) (by unfold b4Step; norm_num) b4_pow_ge (by norm_num)
  have ha6_le : (a6Step : ℝ) / (iaffScale : ℝ) ≤ (6 : ℝ) ^ (1 / (gridD : ℝ)) :=
    rpow_bound_of_nat_pow (by norm_num) (by unfold a6Step; norm_num) a6_pow_le (by norm_num)
  have hb6_ge : (6 : ℝ) ^ (1 / (gridD : ℝ)) ≤ (b6Step : ℝ) / (iaffScale : ℝ) :=
    rpow_bound_ge_of_nat_pow (by norm_num) (by unfold b6Step; norm_num) b6_pow_ge (by norm_num)
  have hD : (0 : ℤ) < gridD := by unfold gridD; norm_num
  have ht1_mem : t1A.Mem t v.t1 := by
    unfold Param.t1; rw [hb_eq]
    exact IAff.mem_rpowStep (by norm_num) hD ht0 ht1 (by unfold a4Step; norm_num)
      ha4_le hb4_ge ln4_bound
  have ht2_mem : t2A.Mem t v.t2 := by
    unfold Param.t2; rw [hb_eq]
    exact IAff.mem_rpowStep (by norm_num) hD ht0 ht1 (by unfold a6Step; norm_num)
      ha6_le hb6_ge ln6_bound
  have hZ_mem : ZA.Mem t v.Z := mem_eq
    (IAff.mem_add (IAff.mem_add htwo_mem (mem_scale' 8 1 ht0 ht1 ht1_mem))
      (mem_scale' 6 1 ht0 ht1 ht2_mem))
    (by unfold Param.Z; ring)
  have hnumM4_mem : numM4A.Mem t (2 + 6 * v.t2 - 8 * v.t1) := mem_eq
    (IAff.mem_sub (IAff.mem_add htwo_mem (mem_scale' 6 1 ht0 ht1 ht2_mem))
      (mem_scale' 8 1 ht0 ht1 ht1_mem)) (by ring)
  have hnm2Num_mem : nm2NumA.Mem t (2 * (v.t2 - 1)) := mem_eq
    (mem_scale' 2 1 ht0 ht1 (IAff.mem_sub ht2_mem hone_mem)) (by ring)
  have hnum_pos : 0 < 2 + 6 * v.t2 - 8 * v.t1 := IAff.lo_pos ht0 ht1 hnumM4_mem hnumM4Pos
  have hm4_pos : 0 < v.m4 := by
    unfold Param.m4
    exact div_pos hnum_pos (by linarith [v.Z_pos])
  have hr2_mem : r2A.Mem t v.r2 := mem_eq
    (IAff.mem_div ht0 ht1 hnumM4_mem hnm2Num_mem hnm2Pos)
    (by
      unfold Param.r2 Param.m4 Param.m2
      have hne : v.t2 - 1 ≠ 0 := by linarith [v.t2_gt_one]
      have hne' : 1 - v.t2 ≠ 0 := by linarith [v.t2_gt_one]
      field_simp [v.Z_pos.ne', hne, hne']
      ring)
  have hdenP1_mem : denP1A.Mem t ((2 + 6 * v.t2 - 8 * v.t1) * v.Z) :=
    IAff.mem_mul ht0 ht1 hnumM4_mem hZ_mem
  have hp1_mem : p1A.Mem t v.p1 := mem_eq
    (IAff.mem_div ht0 ht1 (IAff.mem_sq ht0 ht1 hnm2Num_mem) hdenP1_mem hdenP1Pos)
    (by unfold Param.p1 Param.m4 Param.m2; field_simp [v.Z_pos.ne', hnum_pos.ne']; ring)
  have hp0_mem : p0A.Mem t v.p0 := mem_eq
    (IAff.mem_sub hone_mem hp1_mem) (by unfold Param.p0; ring)
  have hp0_pos : 0 < v.p0 := IAff.lo_pos ht0 ht1 hp0_mem hp0Pos
  have hq1_mem : q1A.Mem t (v.q - 1) := mem_eq
    (IAff.mem_inv ht0 ht1 hb_mem hbPos) (by unfold Param.q; ring)
  have hs_mem : sA.Mem t (sParam v) := mem_eq
    (IAff.mem_sub hq1_mem hone_mem) (by unfold sParam; ring)
  have honeMS_mem : oneMS.Mem t (1 - sParam v) := IAff.mem_sub hone_mem hs_mem
  have hhalfS_mem : halfS.Mem t (sParam v / 2) := mem_eq (mem_scale' 1 2 ht0 ht1 hs_mem) (by ring)
  have honeMhalfS_mem : oneMhalfS.Mem t (1 - sParam v / 2) := IAff.mem_sub hone_mem hhalfS_mem
  have hcNeg_mem : cNegA.Mem t (cNeg v) := mem_eq
    (mem_scale' 25 162 ht0 ht1 (IAff.mem_mul ht0 ht1 hs_mem honeMS_mem))
    (by unfold cNeg; ring)
  -- 2. Enclosures for `gsG0`, `invG`, `eRaw`, `oRaw`, `he`, `ho`, `Rk`
  have hinvT1_mem : invT1.Mem t (1 / v.t1) := mem_eq (IAff.mem_inv ht0 ht1 ht1_mem ht1Pos) (by ring)
  have hinvT2_mem : invT2.Mem t (1 / v.t2) := mem_eq (IAff.mem_inv ht0 ht1 ht2_mem ht2Pos) (by ring)
  have hz256_mem : z256.Mem t (v.Z / 256) := mem_eq (mem_scale' 1 256 ht0 ht1 hZ_mem) (by ring)
  have hz16_mem : z16.Mem t (v.Z / 16) := mem_eq (mem_scale' 1 16 ht0 ht1 hZ_mem) (by ring)
  have hgsG0_mem : ∀ i : Fin 5, (gsG0A i).Mem t (gsG0 v i) := by
    intro i; fin_cases i
    · exact mem_eq hz256_mem (by simp [gsG0])
    · exact mem_eq (IAff.mem_mul ht0 ht1 hz256_mem (mem_scale' 4 1 ht0 ht1 hinvT1_mem))
        (by simp [gsG0, div_eq_mul_inv]; left; ring)
    · exact mem_eq (IAff.mem_mul ht0 ht1 hz256_mem (mem_scale' 6 1 ht0 ht1 hinvT2_mem))
        (by simp [gsG0, div_eq_mul_inv]; left; ring)
    · exact mem_eq (IAff.mem_mul ht0 ht1 hz256_mem (mem_scale' 4 1 ht0 ht1 hinvT1_mem))
        (by simp [gsG0, div_eq_mul_inv]; left; ring)
    · exact mem_eq hz256_mem (by simp [gsG0])
  have hinvG_mem : ∀ i : Fin 5, (invGA i).Mem t (invG v i) := by
    intro i; fin_cases i
    · exact mem_eq hz16_mem (by simp [invG])
    · exact mem_eq (IAff.mem_mul ht0 ht1 hz16_mem hinvT1_mem)
        (by simp [invG, div_eq_mul_inv])
    · exact mem_eq (IAff.mem_mul ht0 ht1 hz16_mem hinvT2_mem)
        (by simp [invG, div_eq_mul_inv])
    · exact mem_eq (IAff.mem_mul ht0 ht1 hz16_mem hinvT1_mem)
        (by simp [invG, div_eq_mul_inv])
    · exact mem_eq hz16_mem (by simp [invG])
  have hr2sq_mem : r2sq.Mem t (v.r2 ^ 2) := IAff.mem_sq ht0 ht1 hr2_mem
  have heRaw_mem : ∀ i : Fin 5, (eRawA i).Mem t (eRaw v i) := by
    intro i; fin_cases i
    · exact mem_eq (IAff.mem_sub hr2sq_mem (mem_scale' 6 1 ht0 ht1 hr2_mem)) (by simp [eRaw]; ring)
    · exact mem_eq (IAff.mem_neg hr2sq_mem) (by simp [eRaw])
    · exact mem_eq (IAff.mem_add (mem_scale' 2 1 ht0 ht1 hr2_mem) hr2sq_mem) (by simp [eRaw]; ring)
    · exact mem_eq (IAff.mem_neg hr2sq_mem) (by simp [eRaw])
    · exact mem_eq (IAff.mem_sub hr2sq_mem (mem_scale' 6 1 ht0 ht1 hr2_mem)) (by simp [eRaw]; ring)
  have hoRaw_mem : ∀ i : Fin 5, (oRawA i).Mem t (oRaw v i) := by
    intro i; fin_cases i
    · exact mem_eq (mem_scale' (-4) 1 ht0 ht1 (IAff.mem_sub hone_mem hr2_mem)) (by simp [oRaw]; ring)
    · exact mem_eq (mem_scale' (-2) 1 ht0 ht1 (IAff.mem_add hone_mem hr2_mem)) (by simp [oRaw]; ring)
    · exact mem_eq (IAff.mem_const 0 t) (by simp [oRaw])
    · exact mem_eq (IAff.mem_neg (mem_scale' (-2) 1 ht0 ht1 (IAff.mem_add hone_mem hr2_mem)))
        (by simp [oRaw]; ring)
    · exact mem_eq (IAff.mem_neg (mem_scale' (-4) 1 ht0 ht1 (IAff.mem_sub hone_mem hr2_mem)))
        (by simp [oRaw]; ring)
  have hp01_mem : p01A.Mem t (v.p0 * v.p1) := IAff.mem_mul ht0 ht1 hp0_mem hp1_mem
  have hp1r2_mem : p1r2A.Mem t (v.p1 * v.r2) := IAff.mem_mul ht0 ht1 hp1_mem hr2_mem
  have hsqrtE_mem : sqrtE.Mem t √(v.p0 * v.p1) :=
    mem_sqrtA ht0 ht1 hp01_mem hp01Pos hsqrtEPos
  have hsqrtO_mem : sqrtO.Mem t √(v.p1 * v.r2) :=
    mem_sqrtA ht0 ht1 hp1r2_mem hp1r2Pos hsqrtOPos
  have hhe_mem : ∀ i : Fin 5, (heA i).Mem t (v.he i) := fun i ↦
    mem_eq (IAff.mem_mul ht0 ht1 hsqrtE_mem (heRaw_mem i)) (he_eq v i).symm
  have hho_mem : ∀ i : Fin 5, (hoA i).Mem t (v.ho i) := fun i ↦
    mem_eq (IAff.mem_mul ht0 ht1 hsqrtO_mem (hoRaw_mem i)) (ho_eq v hm4_pos i).symm
  have hRk_mem : ∀ i : Fin 5,
      (RkA i).Mem t ((v.he i * invG v i) ^ 2 + (v.ho i * invG v i) ^ 2) := fun i ↦
    IAff.mem_add
      (IAff.mem_sq ht0 ht1 (IAff.mem_mul ht0 ht1 (hhe_mem i) (hinvG_mem i)))
      (IAff.mem_sq ht0 ht1 (IAff.mem_mul ht0 ht1 (hho_mem i) (hinvG_mem i)))
  have hR : ∀ k : Count 4, (v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2 ≤ 16 := by
    intro i
    have hle := le_hi ht0 ht1 (hRk_mem i)
    have hhi : ((RkA i).hi : ℝ) / (iaffScale : ℝ) ≤ 16 := by
      rw [div_le_iff₀ hS]
      have : ((RkA i).hi : ℝ) ≤ 16 * (iaffScale : ℝ) := by exact_mod_cast hRkBnd i
      linarith
    exact hle.trans hhi
  have hR123 : ∀ k : Count 4, k ≠ 0 → k ≠ 4 →
      (v.he k * invG v k) ^ 2 + (v.ho k * invG v k) ^ 2 ≤ 64 / 57 := by
    intro i hi0 hi4
    have hle := le_hi ht0 ht1 (hRk_mem i)
    have hhi_int : (RkA i).hi * 57 ≤ 64 * iaffScale := by
      fin_cases i
      · exact absurd rfl hi0
      · exact hRk1Bnd
      · exact hRk2Bnd
      · exact hRk3Bnd
      · exact absurd rfl hi4
    have hhi : ((RkA i).hi : ℝ) / (iaffScale : ℝ) ≤ 64 / 57 := by
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 57)]
      exact_mod_cast hhi_int
    exact hle.trans hhi
  -- 3. Generic weighted moment enclosures
  have hwE2_mem : ∀ (wtA : Fin 5 → IAff) (wt : Count 4 → ℝ),
      (∀ i, (wtA i).Mem t (wt i)) → (wE2A wtA).Mem t (wE2 v wt) := fun wtA wt hwt ↦
    mem_sum5A fun i ↦ IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (hgsG0_mem i) (hwt i)) (IAff.mem_sq ht0 ht1 (hhe_mem i))
  have hwO2_mem : ∀ (wtA : Fin 5 → IAff) (wt : Count 4 → ℝ),
      (∀ i, (wtA i).Mem t (wt i)) → (wO2A wtA).Mem t (wO2 v wt) := fun wtA wt hwt ↦
    mem_sum5A fun i ↦ IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (hgsG0_mem i) (hwt i)) (IAff.mem_sq ht0 ht1 (hho_mem i))
  have hwE4_mem : ∀ (wtA : Fin 5 → IAff) (wt : Count 4 → ℝ),
      (∀ i, (wtA i).Mem t (wt i)) → (wE4A wtA).Mem t (wE4 v wt) := fun wtA wt hwt ↦
    mem_sum5A fun i ↦ mem_eq
      (IAff.mem_mul ht0 ht1
        (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem i) (hwt i))
          (IAff.mem_sq ht0 ht1 (IAff.mem_sq ht0 ht1 (hhe_mem i))))
        (IAff.mem_sq ht0 ht1 (hinvG_mem i)))
      (by ring)
  have hwO4_mem : ∀ (wtA : Fin 5 → IAff) (wt : Count 4 → ℝ),
      (∀ i, (wtA i).Mem t (wt i)) → (wO4A wtA).Mem t (wO4 v wt) := fun wtA wt hwt ↦
    mem_sum5A fun i ↦ mem_eq
      (IAff.mem_mul ht0 ht1
        (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem i) (hwt i))
          (IAff.mem_sq ht0 ht1 (IAff.mem_sq ht0 ht1 (hho_mem i))))
        (IAff.mem_sq ht0 ht1 (hinvG_mem i)))
      (by ring)
  have hwM4e_mem : ∀ (wtA : Fin 5 → IAff) (wt : Count 4 → ℝ),
      (∀ i, (wtA i).Mem t (wt i)) → (wM4eA wtA).Mem t (wM4e v wt) := fun wtA wt hwt ↦
    mem_sum5A fun i ↦ mem_eq
      (IAff.mem_mul ht0 ht1
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem i) (hwt i))
            (IAff.mem_sq ht0 ht1 (hhe_mem i)))
          (IAff.mem_sq ht0 ht1 (hho_mem i)))
        (IAff.mem_sq ht0 ht1 (hinvG_mem i)))
      (by ring)
  have hwE3r_mem : ∀ (wtA : Fin 5 → IAff) (wt : Count 4 → ℝ),
      (∀ i, (wtA i).Mem t (wt i)) → (wE3rA wtA).Mem t (wE3r v wt) := fun wtA wt hwt ↦
    IAff.mem_mul ht0 ht1 hp01_mem
      (mem_sum5A fun i ↦ mem_eq
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem i) (hwt i))
            (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 (heRaw_mem i)) (heRaw_mem i)))
          (hinvG_mem i))
        (by ring))
  have hwM3r_mem : ∀ (wtA : Fin 5 → IAff) (wt : Count 4 → ℝ),
      (∀ i, (wtA i).Mem t (wt i)) → (wM3rA wtA).Mem t (wM3r v wt) := fun wtA wt hwt ↦
    IAff.mem_mul ht0 ht1 hp1r2_mem
      (mem_sum5A fun i ↦ mem_eq
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1
            (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem i) (hwt i)) (heRaw_mem i))
            (IAff.mem_sq ht0 ht1 (hoRaw_mem i)))
          (hinvG_mem i))
        (by ring))
  -- 4. Band 1 soundness
  have hones_mem : ∀ i : Fin 5, (ones i).Mem t (wtOne i) := fun _ ↦ hone_mem
  have hE2_1 := hwE2_mem ones wtOne hones_mem
  have hO2_1 := hwO2_mem ones wtOne hones_mem
  have hE4_1 := hwE4_mem ones wtOne hones_mem
  have hO4_1 := hwO4_mem ones wtOne hones_mem
  have hM4e_1 := hwM4e_mem ones wtOne hones_mem
  have hE3r_1 := hwE3r_mem ones wtOne hones_mem
  have hM3r_1 := hwM3r_mem ones wtOne hones_mem
  have ha0u_mem : a0u.Mem t (band1A0u v) := IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 hq1_mem hE2_1)
  have ha0w_mem : a0w.Mem t (band1A0w v) := IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 hq1_mem hO2_1)
  have ha2uu_mem : a2uu.Mem t (band1A2uu v) := mem_eq
    (IAff.mem_mul ht0 ht1 hq1_mem
      (IAff.mem_add (IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 honeMhalfS_mem hE2_1))
        (IAff.mem_mul ht0 ht1 hcNeg_mem hE4_1)))
    (by unfold band1A2uu; ring)
  have ha2uw_mem : a2uw.Mem t (band1A2uw v) := mem_eq
    (IAff.mem_mul ht0 ht1 hq1_mem
      (IAff.mem_add
        (IAff.mem_sub htwo_mem
          (IAff.mem_mul ht0 ht1 honeMhalfS_mem (IAff.mem_add hE2_1 hO2_1)))
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 hcNeg_mem hM4e_1))))
    (by unfold band1A2uw; ring)
  have ha2ww_mem : a2ww.Mem t (band1A2ww v) := mem_eq
    (IAff.mem_mul ht0 ht1 hq1_mem
      (IAff.mem_add (IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 honeMhalfS_mem hO2_1))
        (IAff.mem_mul ht0 ht1 hcNeg_mem hO4_1)))
    (by unfold band1A2ww; ring)
  have hK1_mem : K1.Mem t (band1K v) := mem_eq
    (IAff.mem_mul ht0 ht1
      (IAff.mem_sq ht0 ht1
        (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hq1_mem hs_mem)
          (IAff.mem_add hone_mem (mem_scale' 1 25 ht0 ht1 honeMhalfS_mem))))
      hp01_mem)
    (by unfold band1K; ring)
  have hC0_mem : C0.Mem t (band1C0 v) := mem_eq
    (mem_scale' 4 1 ht0 ht1 (IAff.mem_mul ht0 ht1 ha0w_mem ha2ww_mem))
    (by unfold band1C0; ring)
  have hC1_mem : C1.Mem t (band1C1 v) := mem_eq
    (IAff.mem_sub
      (mem_scale' 4 1 ht0 ht1
        (IAff.mem_add (IAff.mem_mul ht0 ht1 ha0w_mem ha2uw_mem)
          (IAff.mem_mul ht0 ht1 ha0u_mem ha2ww_mem)))
      (IAff.mem_mul ht0 ht1 hK1_mem (IAff.mem_sq ht0 ht1 (mem_scale' 3 1 ht0 ht1 hM3r_1))))
    (by unfold band1C1; ring)
  have hC2_mem : C2.Mem t (band1C2 v) := mem_eq
    (IAff.mem_sub
      (mem_scale' 4 1 ht0 ht1
        (IAff.mem_add (IAff.mem_mul ht0 ht1 ha0w_mem ha2uu_mem)
          (IAff.mem_mul ht0 ht1 ha0u_mem ha2uw_mem)))
      (IAff.mem_mul ht0 ht1 hK1_mem
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 hE3r_1 hM3r_1))))
    (by unfold band1C2; ring)
  have hC3_mem : C3.Mem t (band1C3 v) := mem_eq
    (IAff.mem_sub (mem_scale' 4 1 ht0 ht1 (IAff.mem_mul ht0 ht1 ha0u_mem ha2uu_mem))
      (IAff.mem_mul ht0 ht1 hK1_mem (IAff.mem_sq ht0 ht1 hE3r_1)))
    (by unfold band1C3; ring)
  have hdisc_mem : disc.Mem t (4 * band1C0 v * band1C2 v - band1C1 v ^ 2) := mem_eq
    (IAff.mem_sub (mem_scale' 4 1 ht0 ht1 (IAff.mem_mul ht0 ht1 hC0_mem hC2_mem))
      (IAff.mem_sq ht0 ht1 hC1_mem))
    (by ring)
  have ha0u_pos : 0 < band1A0u v := IAff.lo_pos ht0 ht1 ha0u_mem ha0uPos
  have ha0w_pos : 0 < band1A0w v := IAff.lo_pos ht0 ht1 ha0w_mem ha0wPos
  have hC0_nn : 0 ≤ band1C0 v := lo_nonneg ht0 ht1 hC0_mem hC0nn
  have hC2_nn : 0 ≤ band1C2 v := lo_nonneg ht0 ht1 hC2_mem hC2nn
  have hC3_nn : 0 ≤ band1C3 v := lo_nonneg ht0 ht1 hC3_mem hC3nn
  have hdisc_or : 0 ≤ band1C1 v ∨ 0 ≤ 4 * band1C0 v * band1C2 v - band1C1 v ^ 2 := by
    rcases hC1OrDisc with h | h
    · exact Or.inl (lo_nonneg ht0 ht1 hC1_mem h)
    · exact Or.inr (lo_nonneg ht0 ht1 hdisc_mem h)
  -- 5. `2^s` and Band 3 soundness
  have hs_ln2_nn : 0 ≤ sParam v * Real.log 2 :=
    mul_nonneg hs0 (Real.log_nonneg (by norm_num))
  have hs_ln2_le : sParam v * Real.log 2 ≤ 1 := by
    have hlt := Real.log_two_lt_d9
    nlinarith [hs0, hs1]
  have htwoS_mem : twoSA.Mem t ((2 : ℝ) ^ sParam v) := mem_eq
    (mem_expTaylor7 ht0 ht1 (IAff.mem_mul ht0 ht1 hs_mem ln2_mem) hs_ln2_nn hs_ln2_le)
    (by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf)
  have hinvTwoS_mem : invTwoSA.Mem t (((2 : ℝ) ^ sParam v)⁻¹) :=
    IAff.mem_inv ht0 ht1 htwoS_mem htwoSPos
  have h4pow : (4 : ℝ) ^ (sParam v / 2) = (2 : ℝ) ^ sParam v := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (sParam v / 2) = sParam v by ring]
  have h4pow1 : (4 : ℝ) ^ (sParam v / 2 - 1) = (2 : ℝ) ^ sParam v / 4 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one, h4pow]
  have hqpow : (4 : ℝ)⁻¹ ^ (sParam v / 2) = ((2 : ℝ) ^ sParam v)⁻¹ := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), h4pow]
  have hqpow1 : (4 : ℝ)⁻¹ ^ (sParam v / 2 - 1) = ((2 : ℝ) ^ sParam v)⁻¹ * 4 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4⁻¹), Real.rpow_one, hqpow]; ring
  have hak3_mem : ∀ i : Fin 5, (ak3A i).Mem t (ak3 v i) := by
    intro i; fin_cases i
    · exact mem_eq (IAff.mem_mul ht0 ht1 htwoS_mem honeMhalfS_mem)
        (by simp [ak3, rk3, h4pow])
    · exact mem_eq honeMhalfS_mem (by simp [ak3, rk3])
    · exact mem_eq (IAff.mem_mul ht0 ht1 hinvTwoS_mem honeMhalfS_mem)
        (by simp [ak3, rk3, hqpow])
    · exact mem_eq honeMhalfS_mem (by simp [ak3, rk3])
    · exact mem_eq (IAff.mem_mul ht0 ht1 htwoS_mem honeMhalfS_mem)
        (by simp [ak3, rk3, h4pow])
  have hbk3_mem : ∀ i : Fin 5, (bk3A i).Mem t (bk3 v i) := by
    intro i; fin_cases i
    · exact mem_eq (IAff.mem_mul ht0 ht1 (mem_scale' 1 4 ht0 ht1 htwoS_mem) hhalfS_mem)
        (by simp only [bk3, rk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [h4pow1]; ring)
    · exact mem_eq hhalfS_mem (by simp [bk3, rk3])
    · exact mem_eq (IAff.mem_mul ht0 ht1 (mem_scale' 4 1 ht0 ht1 hinvTwoS_mem) hhalfS_mem)
        (by simp only [bk3, rk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hqpow1]; ring)
    · exact mem_eq hhalfS_mem (by simp [bk3, rk3])
    · exact mem_eq (IAff.mem_mul ht0 ht1 (mem_scale' 1 4 ht0 ht1 htwoS_mem) hhalfS_mem)
        (by simp only [bk3, rk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [h4pow1]; ring)
  have habk3_mem : ∀ i : Fin 5, (abk3A i).Mem t (abk3 v i) := fun i ↦
    IAff.mem_add (hak3_mem i) (hbk3_mem i)
  have hAu3_mem : Au3.Mem t (band3Au v) :=
    IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 hq1_mem (hwE2_mem abk3A (abk3 v) habk3_mem))
  have hAw3_mem : Aw3.Mem t (band3Aw v) :=
    IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 hq1_mem (hwO2_mem abk3A (abk3 v) habk3_mem))
  have hCuu3_mem : Cuu3.Mem t (band3Cuu v) := mem_eq
    (IAff.mem_mul ht0 ht1 hq1_mem
      (IAff.mem_sub (IAff.mem_sub hone_mem (hwE2_mem ak3A (ak3 v) hak3_mem))
        (hwE4_mem bk3A (bk3 v) hbk3_mem)))
    (by unfold band3Cuu; ring)
  have hCuw3_mem : Cuw3.Mem t (band3Cuw v) := mem_eq
    (IAff.mem_add
      (IAff.mem_mul ht0 ht1 hq1_mem
        (IAff.mem_sub
          (IAff.mem_sub (IAff.mem_sub htwo_mem (hwE2_mem ak3A (ak3 v) hak3_mem))
            (hwO2_mem ak3A (ak3 v) hak3_mem))
          (mem_scale' 6 1 ht0 ht1 (hwM4e_mem bk3A (bk3 v) hbk3_mem))))
      (mem_scale' 16 9 ht0 ht1 hAw3_mem))
    (by unfold band3Cuw; ring)
  have hCww3_mem : Cww3.Mem t (band3Cww v) := mem_eq
    (IAff.mem_add
      (IAff.mem_mul ht0 ht1 hq1_mem
        (IAff.mem_sub (IAff.mem_sub hone_mem (hwO2_mem ak3A (ak3 v) hak3_mem))
          (hwO4_mem bk3A (bk3 v) hbk3_mem)))
      (mem_scale' 16 9 ht0 ht1 hAw3_mem))
    (by unfold band3Cww; ring)
  have hK3_mem : K3.Mem t (band3K v) :=
    IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 hq1_mem) hp01_mem
  have hE3r3_mem : E3r3.Mem t (wE3r v (bk3 v)) := hwE3r_mem bk3A (bk3 v) hbk3_mem
  have hM3r3_mem : M3r3.Mem t (wM3r v (bk3 v)) := hwM3r_mem bk3A (bk3 v) hbk3_mem
  have hDuu3_mem : Duu3.Mem t (band3Duu v) :=
    IAff.mem_sub (IAff.mem_mul ht0 ht1 hAu3_mem hCuu3_mem)
      (IAff.mem_mul ht0 ht1 hK3_mem (IAff.mem_sq ht0 ht1 hE3r3_mem))
  have hDuw3_mem : Duw3.Mem t (band3Duw v) := mem_eq
    (IAff.mem_sub (IAff.mem_mul ht0 ht1 hAu3_mem hCuw3_mem)
      (IAff.mem_mul ht0 ht1 hK3_mem
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 hE3r3_mem hM3r3_mem))))
    (by unfold band3Duw; ring)
  have hDww3_mem : Dww3.Mem t (band3Dww v) := mem_eq
    (IAff.mem_sub (IAff.mem_mul ht0 ht1 hAu3_mem hCww3_mem)
      (IAff.mem_mul ht0 ht1 hK3_mem (IAff.mem_sq ht0 ht1 (mem_scale' 3 1 ht0 ht1 hM3r3_mem))))
    (by unfold band3Dww; ring)
  have hau3_pos : 0 < band3Au v := IAff.lo_pos ht0 ht1 hAu3_mem hAu3Pos
  have haw3_np : band3Aw v ≤ 0 := hi_nonpos ht0 ht1 hAw3_mem hAw3Np
  have hcww3_nn : 0 ≤ band3Cww v := lo_nonneg ht0 ht1 hCww3_mem hCww3nn
  have hduu3_nn : 0 ≤ band3Duu v := lo_nonneg ht0 ht1 hDuu3_mem hDuu3nn
  have hduw3_nn : 0 ≤ band3Duw v := lo_nonneg ht0 ht1 hDuw3_mem hDuw3nn
  have hdww3_nn : 0 ≤ band3Dww v := lo_nonneg ht0 ht1 hDww3_mem hDww3nn
  -- 6. Band 2 soundness
  have hw20_mem : ∀ i : Fin 5, (w20A i).Mem t (band2W0 v i) := by
    intro i; fin_cases i
    · exact mem_eq (hgsG0_mem 0) (by simp [band2W0])
    · exact mem_eq (hgsG0_mem 1) (by simp [band2W0])
    · exact mem_eq (hgsG0_mem 2) (by simp [band2W0])
    · exact mem_eq (hgsG0_mem 3) (by simp [band2W0])
    · exact mem_eq
        (IAff.mem_mul ht0 ht1 (hgsG0_mem 4)
          (IAff.mem_mul ht0 ht1 htwoS_mem
            (IAff.mem_sub hone_mem (mem_scale' 3 8 ht0 ht1 hs_mem))))
        (by dsimp [band2W0]; norm_num; ring)
  have hw21_mem : ∀ i : Fin 5, (w21A i).Mem t (band2W1 v i) := by
    intro i; fin_cases i
    · exact mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem 0) (hinvG_mem 0)) hs_mem)
        (by simp [band2W1])
    · exact mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem 1) (hinvG_mem 1)) hs_mem)
        (by simp [band2W1])
    · exact mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem 2) (hinvG_mem 2)) hs_mem)
        (by simp [band2W1])
    · exact mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem 3) (hinvG_mem 3)) hs_mem)
        (by simp [band2W1])
    · exact mem_eq
        (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (hgsG0_mem 4) (hinvG_mem 4))
          (IAff.mem_mul ht0 ht1 htwoS_mem (mem_scale' 1 4 ht0 ht1 hs_mem)))
        (by dsimp [band2W1]; norm_num; ring)
  have hw22_mem : ∀ i : Fin 5, (w22A i).Mem t (band2W2 v i) := by
    intro i; fin_cases i
    · exact mem_eq
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 (hgsG0_mem 0) (IAff.mem_sq ht0 ht1 (hinvG_mem 0))) hhalfS_mem)
        (by simp [band2W2])
    · exact mem_eq
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 (hgsG0_mem 1) (IAff.mem_sq ht0 ht1 (hinvG_mem 1)))
          (IAff.mem_neg hcNeg_mem))
        (by simp [band2W2])
    · exact mem_eq
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 (hgsG0_mem 2) (IAff.mem_sq ht0 ht1 (hinvG_mem 2)))
          (IAff.mem_neg hcNeg_mem))
        (by simp [band2W2])
    · exact mem_eq
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 (hgsG0_mem 3) (IAff.mem_sq ht0 ht1 (hinvG_mem 3)))
          (IAff.mem_neg hcNeg_mem))
        (by simp [band2W2])
    · exact mem_eq
        (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 (hgsG0_mem 4) (IAff.mem_sq ht0 ht1 (hinvG_mem 4)))
          (IAff.mem_mul ht0 ht1 htwoS_mem (mem_scale' 1 8 ht0 ht1 hs_mem)))
        (by dsimp [band2W2]; norm_num; ring)
  have hmakePoly_mem : ∀ (negE : Bool),
      ∀ m : Fin 5, ∀ j : Fin 9,
        (makePolyA negE m j).Mem t (band2Poly v (if negE then -1 else 1) m j) := by
    intro negE
    set σ : ℝ := if negE then -1 else 1
    have hhE : ∀ i : Fin 5, (if negE then (heA i).neg else heA i).Mem t (σ * v.he i) := by
      intro i; cases negE
      · exact mem_eq (hhe_mem i) (by simp [σ])
      · exact mem_eq (IAff.mem_neg (hhe_mem i)) (by simp [σ])
    have hhO2 : ∀ i : Fin 5, ((hoA i).scale 2 1).Mem t (2 * v.ho i) := fun i ↦
      mem_eq (mem_scale' 2 1 ht0 ht1 (hho_mem i)) (by ring)
    have hP0 : ∀ j : Fin 9,
        (tabulate9 (fun j' ↦ sum5A fun i ↦ (w20A i).mul
          ((![p2zA (if negE then (heA 0).neg else heA 0) ((hoA 0).scale 2 1),
              p2zA (if negE then (heA 1).neg else heA 1) ((hoA 1).scale 2 1),
              p2zA (if negE then (heA 2).neg else heA 2) ((hoA 2).scale 2 1),
              p2zA (if negE then (heA 3).neg else heA 3) ((hoA 3).scale 2 1),
              p2zA (if negE then (heA 4).neg else heA 4) ((hoA 4).scale 2 1)] : Fin 5 → Fin 9 → IAff) i j')) j).Mem
          t (band2P0 v σ j) :=
      mem_tabulate9 fun j ↦ mem_sum5A fun i ↦ by
        fin_cases i <;>
          exact IAff.mem_mul ht0 ht1 (hw20_mem _) (mem_p2zA ht0 ht1 (hhE _) (hhO2 _) j)
    have hP1 : ∀ j : Fin 9,
        (tabulate9 (fun j' ↦ sum5A fun i ↦ (w21A i).mul
          ((![p3zA (if negE then (heA 0).neg else heA 0) ((hoA 0).scale 2 1),
              p3zA (if negE then (heA 1).neg else heA 1) ((hoA 1).scale 2 1),
              p3zA (if negE then (heA 2).neg else heA 2) ((hoA 2).scale 2 1),
              p3zA (if negE then (heA 3).neg else heA 3) ((hoA 3).scale 2 1),
              p3zA (if negE then (heA 4).neg else heA 4) ((hoA 4).scale 2 1)] : Fin 5 → Fin 9 → IAff) i j')) j).Mem
          t (band2P1 v σ j) :=
      mem_tabulate9 fun j ↦ mem_sum5A fun i ↦ by
        fin_cases i <;>
          exact IAff.mem_mul ht0 ht1 (hw21_mem _) (mem_p3zA ht0 ht1 (hhE _) (hhO2 _) j)
    have hP2 : ∀ j : Fin 9,
        (tabulate9 (fun j' ↦ sum5A fun i ↦ (w22A i).mul
          ((![p4zA (if negE then (heA 0).neg else heA 0) ((hoA 0).scale 2 1),
              p4zA (if negE then (heA 1).neg else heA 1) ((hoA 1).scale 2 1),
              p4zA (if negE then (heA 2).neg else heA 2) ((hoA 2).scale 2 1),
              p4zA (if negE then (heA 3).neg else heA 3) ((hoA 3).scale 2 1),
              p4zA (if negE then (heA 4).neg else heA 4) ((hoA 4).scale 2 1)] : Fin 5 → Fin 9 → IAff) i j')) j).Mem
          t (band2P2 v σ j) :=
      mem_tabulate9 fun j ↦ mem_sum5A fun i ↦ by
        fin_cases i <;>
          exact IAff.mem_mul ht0 ht1 (hw22_mem _) (mem_p4zA ht0 ht1 (hhE _) (hhO2 _) j)
    intro m j; fin_cases m
    · exact mem_tabulate9 (fun j' ↦
        IAff.mem_sub (mem_onePlusZ2Pow4A j') (IAff.mem_mul ht0 ht1 hq1_mem (hP0 j'))) j
    · exact mem_tabulate9 (fun j' ↦
        IAff.mem_neg (IAff.mem_mul ht0 ht1 hq1_mem (hP1 j'))) j
    · exact mem_tabulate9 (fun j' ↦
        IAff.mem_mul ht0 ht1 hq1_mem
          (IAff.mem_sub
            (IAff.mem_sub (mem_onePlusZ2Pow4A j') (IAff.mem_mul ht0 ht1 honeMhalfS_mem (hP0 j')))
            (hP2 j'))) j
    · exact mem_tabulate9 (fun j' ↦
        IAff.mem_neg (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hq1_mem honeMhalfS_mem) (hP1 j'))) j
    · exact mem_tabulate9 (fun j' ↦
        IAff.mem_neg (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hq1_mem honeMhalfS_mem) (hP2 j'))) j
  have hPp_mem : ∀ m j, (Pp m j).Mem t (band2Poly v 1 m j) := hmakePoly_mem false
  have hPn_mem : ∀ m j, (Pn m j).Mem t (band2Poly v (-1) m j) := hmakePoly_mem true
  have hQp1_mem : ∀ m j, ((computeStep k).Qp1 m j).Mem t
      (∑ r : Fin 9, (bernMatQ 8 0 (1 / 2) j r : ℝ) * band2Poly v 1 m r) :=
    mem_zTransformA (by unfold m8_0_12Den; norm_num) m8_0_12_eq ht0 ht1 hPp_mem
  have hQp2_mem : ∀ m j, ((computeStep k).Qp2 m j).Mem t
      (∑ r : Fin 9, (bernMatQ 8 (1 / 2) 1 j r : ℝ) * band2Poly v 1 m r) :=
    mem_zTransformA (by unfold m8_12_1Den; norm_num) m8_12_1_eq ht0 ht1 hPp_mem
  have hQn1_mem : ∀ m j, ((computeStep k).Qn1 m j).Mem t
      (∑ r : Fin 9, (bernMatQ 8 0 (1 / 4) j r : ℝ) * band2Poly v (-1) m r) :=
    mem_zTransformA (by unfold m8_0_14Den; norm_num) m8_0_14_eq ht0 ht1 hPn_mem
  have hQn2_mem : ∀ m j, ((computeStep k).Qn2 m j).Mem t
      (∑ r : Fin 9, (bernMatQ 8 (1 / 4) (1 / 2) j r : ℝ) * band2Poly v (-1) m r) :=
    mem_zTransformA (by unfold m8_14_12Den; norm_num) m8_14_12_eq ht0 ht1 hPn_mem
  have hQn3_mem : ∀ m j, ((computeStep k).Qn3 m j).Mem t
      (∑ r : Fin 9, (bernMatQ 8 (1 / 2) (3 / 4) j r : ℝ) * band2Poly v (-1) m r) :=
    mem_zTransformA (by unfold m8_12_34Den; norm_num) m8_12_34_eq ht0 ht1 hPn_mem
  have hQn4_mem : ∀ m j, ((computeStep k).Qn4 m j).Mem t
      (∑ r : Fin 9, (bernMatQ 8 (3 / 4) 1 j r : ℝ) * band2Poly v (-1) m r) :=
    mem_zTransformA (by unfold m8_34_1Den; norm_num) m8_34_1_eq ht0 ht1 hPn_mem
  have hB2p : ∀ t' z' : ℝ, 1 / 5 ≤ t' → t' ≤ 3 / 4 → 0 ≤ z' → z' ≤ 1 →
      0 ≤ evalPoly48 (band2Poly v 1) t' z' := by
    intro t' z' ht'l ht'u hz'0 hz'1
    by_cases hz : z' ≤ 1 / 2
    · exact evalPoly48_nonneg_of_bern (1 / 5) (3 / 4) 0 (1 / 2) (by norm_num) (by norm_num)
        (band2Poly v 1)
        (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_15_34Den; norm_num)
          m4_15_34_eq ht0 ht1 hQp1_mem hQp1)
        (by norm_num; exact ht'l) (by norm_num; exact ht'u)
        (by norm_num; exact hz'0) (by norm_num; exact hz)
    · exact evalPoly48_nonneg_of_bern (1 / 5) (3 / 4) (1 / 2) 1 (by norm_num) (by norm_num)
        (band2Poly v 1)
        (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_15_34Den; norm_num)
          m4_15_34_eq ht0 ht1 hQp2_mem hQp2)
        (by norm_num; exact ht'l) (by norm_num; exact ht'u)
        (by norm_num; linarith) (by norm_num; exact hz'1)
  have hB2n : ∀ t' z' : ℝ, 1 / 5 ≤ t' → t' ≤ 3 / 4 → 0 ≤ z' → z' ≤ 1 →
      0 ≤ evalPoly48 (band2Poly v (-1)) t' z' := by
    intro t' z' ht'l ht'u hz'0 hz'1
    by_cases hz1 : z' ≤ 1 / 4
    · by_cases ht' : t' ≤ 1 / 2
      · exact evalPoly48_nonneg_of_bern (1 / 5) (1 / 2) 0 (1 / 4) (by norm_num) (by norm_num)
          (band2Poly v (-1))
          (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_15_12Den; norm_num)
            m4_15_12_eq ht0 ht1 hQn1_mem hQn1a)
          (by norm_num; exact ht'l) (by norm_num; exact ht')
          (by norm_num; exact hz'0) (by norm_num; exact hz1)
      · exact evalPoly48_nonneg_of_bern (1 / 2) (3 / 4) 0 (1 / 4) (by norm_num) (by norm_num)
          (band2Poly v (-1))
          (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_12_34Den; norm_num)
            m4_12_34_eq ht0 ht1 hQn1_mem hQn1b)
          (by norm_num; linarith) (by norm_num; exact ht'u)
          (by norm_num; exact hz'0) (by norm_num; exact hz1)
    · by_cases hz2 : z' ≤ 1 / 2
      · by_cases ht' : t' ≤ 1 / 2
        · exact evalPoly48_nonneg_of_bern (1 / 5) (1 / 2) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
            (band2Poly v (-1))
            (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_15_12Den; norm_num)
              m4_15_12_eq ht0 ht1 hQn2_mem hQn2a)
            (by norm_num; exact ht'l) (by norm_num; exact ht')
            (by norm_num; linarith) (by norm_num; exact hz2)
        · exact evalPoly48_nonneg_of_bern (1 / 2) (3 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
            (band2Poly v (-1))
            (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_12_34Den; norm_num)
              m4_12_34_eq ht0 ht1 hQn2_mem hQn2b)
            (by norm_num; linarith) (by norm_num; exact ht'u)
            (by norm_num; linarith) (by norm_num; exact hz2)
      · by_cases hz3 : z' ≤ 3 / 4
        · by_cases ht' : t' ≤ 1 / 2
          · exact evalPoly48_nonneg_of_bern (1 / 5) (1 / 2) (1 / 2) (3 / 4) (by norm_num) (by norm_num)
              (band2Poly v (-1))
              (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_15_12Den; norm_num)
                m4_15_12_eq ht0 ht1 hQn3_mem hQn3a)
              (by norm_num; exact ht'l) (by norm_num; exact ht')
              (by norm_num; linarith) (by norm_num; exact hz3)
          · exact evalPoly48_nonneg_of_bern (1 / 2) (3 / 4) (1 / 2) (3 / 4) (by norm_num) (by norm_num)
              (band2Poly v (-1))
              (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_12_34Den; norm_num)
                m4_12_34_eq ht0 ht1 hQn3_mem hQn3b)
              (by norm_num; linarith) (by norm_num; exact ht'u)
              (by norm_num; linarith) (by norm_num; exact hz3)
        · by_cases ht' : t' ≤ 1 / 2
          · exact evalPoly48_nonneg_of_bern (1 / 5) (1 / 2) (3 / 4) 1 (by norm_num) (by norm_num)
              (band2Poly v (-1))
              (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_15_12Den; norm_num)
                m4_15_12_eq ht0 ht1 hQn4_mem hQn4a)
              (by norm_num; exact ht'l) (by norm_num; exact ht')
              (by norm_num; linarith) (by norm_num; exact hz'1)
          · exact evalPoly48_nonneg_of_bern (1 / 2) (3 / 4) (3 / 4) 1 (by norm_num) (by norm_num)
              (band2Poly v (-1))
              (bernCoeff48_nonneg_of_checkBoxFromQ (by unfold m4_12_34Den; norm_num)
                m4_12_34_eq ht0 ht1 hQn4_mem hQn4b)
              (by norm_num; linarith) (by norm_num; exact ht'u)
              (by norm_num; linarith) (by norm_num; exact hz'1)
  exact ⟨bounded_of_three_bands v hb_lt hs0 hs1 hm4_pos hp0_pos.le hR hR123
    ha0u_pos ha0w_pos hC0_nn hC2_nn hC3_nn hdisc_or hB2p hB2n
    hau3_pos haw3_np hcww3_nn hduu3_nn hduw3_nn hdww3_nn, hm4_pos, hp0_pos.le⟩

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => checkStep start && checkRange (start + 1) count

private theorem checkRange_sound {start count k : ℕ} (h : checkRange start count = true)
    (hlo : start ≤ k) (hhi : k < start + count) : checkStep k = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk : k = start
    · subst hk; exact h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_200 : checkRange 200 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_205 : checkRange 205 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_210 : checkRange 210 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_215 : checkRange 215 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_220 : checkRange 220 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_225 : checkRange 225 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_230 : checkRange 230 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_235 : checkRange 235 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_240 : checkRange 240 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_245 : checkRange 245 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_250 : checkRange 250 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_255 : checkRange 255 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_260 : checkRange 260 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_265 : checkRange 265 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_270 : checkRange 270 5 = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem regime2c_cert_275 : checkRange 275 5 = true := by decide

/-- Kernel-checked certificate covering all 80 steps `k ∈ [200, 279]` (`b ∈ [1/2, 7/10]`). -/
private theorem regime2c_cert {k : ℕ} (hlo : 200 ≤ k) (hhi : k < 280) : checkStep k = true := by
  by_cases h1 : k < 240
  · by_cases h2 : k < 220
    · by_cases h3 : k < 210
      · by_cases h4 : k < 205
        · exact checkRange_sound regime2c_cert_200 hlo h4
        · exact checkRange_sound regime2c_cert_205 (by omega) h3
      · by_cases h4 : k < 215
        · exact checkRange_sound regime2c_cert_210 (by omega) h4
        · exact checkRange_sound regime2c_cert_215 (by omega) h2
    · by_cases h3 : k < 230
      · by_cases h4 : k < 225
        · exact checkRange_sound regime2c_cert_220 (by omega) h4
        · exact checkRange_sound regime2c_cert_225 (by omega) h3
      · by_cases h4 : k < 235
        · exact checkRange_sound regime2c_cert_230 (by omega) h4
        · exact checkRange_sound regime2c_cert_235 (by omega) h1
  · by_cases h2 : k < 260
    · by_cases h3 : k < 250
      · by_cases h4 : k < 245
        · exact checkRange_sound regime2c_cert_240 (by omega) h4
        · exact checkRange_sound regime2c_cert_245 (by omega) h3
      · by_cases h4 : k < 255
        · exact checkRange_sound regime2c_cert_250 (by omega) h4
        · exact checkRange_sound regime2c_cert_255 (by omega) h2
    · by_cases h3 : k < 270
      · by_cases h4 : k < 265
        · exact checkRange_sound regime2c_cert_260 (by omega) h4
        · exact checkRange_sound regime2c_cert_265 (by omega) h3
      · by_cases h4 : k < 275
        · exact checkRange_sound regime2c_cert_270 (by omega) h4
        · exact checkRange_sound regime2c_cert_275 (by omega) hhi

/-- For any `v : Param` with `v.b ∈ [1/2, 7/10]`, `v.kernel3.Bounded v.a v.C`. -/
theorem kernel3_bounded_regime2c (v : Param)
    (hb_lo : (1 / 2 : ℝ) ≤ v.b) (hb_hi : v.b ≤ 7 / 10) :
    v.kernel3.Bounded v.a v.C ∧ 0 < v.m4 ∧ 0 ≤ v.p0 := by
  by_cases htop : v.b = 7 / 10
  · exact bounded_of_checkStep v 279 1 hb_lo hb_hi (by norm_num) (by norm_num)
      (by unfold gridD; rw [htop]; norm_num) (regime2c_cert (by norm_num) (by norm_num))
  · have hlt : v.b < 7 / 10 := lt_of_le_of_ne hb_hi htop
    set x : ℝ := 400 * v.b
    have hx_lo : (200 : ℝ) ≤ x := by simp only [x]; linarith
    have hx_hi : x < 280 := by simp only [x]; linarith
    set k : ℕ := Nat.floor x
    have hk_lo : 200 ≤ k := Nat.le_floor hx_lo
    have hk_hi : k < 280 := (Nat.floor_lt (by linarith)).mpr hx_hi
    set t : ℝ := x - (k : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have ht1 : t ≤ 1 := by
      have := Nat.lt_floor_add_one x
      simp only [t]; linarith
    have hb_eq : v.b = ((k : ℝ) + t) / (gridD : ℝ) := by
      unfold gridD; simp only [t, x]; ring
    exact bounded_of_checkStep v k t hb_lo hb_hi ht0 ht1 hb_eq (regime2c_cert hk_lo hk_hi)

/-- Gu's Conjecture 5.4 for `h = 4`, all dimensions `n ≥ 1`, and all orders `a ∈ [3/2, 17/10]`:
the uniform distribution on `{0,1}ⁿ` minimizes the `a`-power sum (equivalently maximizes the
Rényi entropy `Hₐ`) of the 4-fold integer sum of i.i.d. binary vectors. -/
theorem uniform_maximizes_regime2c {n : ℕ} {a : ℝ}
    (ha_lo : (3 / 2 : ℝ) ≤ a) (ha_hi : a ≤ (17 / 10 : ℝ)) (p : Law (Word n)) :
    sumEntropy a (fun _ : Fin 4 ↦ p) ≤ sumEntropy a (fair 4 n) := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  have ⟨hb, hm4, hp0⟩ := kernel3_bounded_regime2c v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.uniform_maximizes_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

end CertData

end TruthMines.AdderFourth.Regime2c
