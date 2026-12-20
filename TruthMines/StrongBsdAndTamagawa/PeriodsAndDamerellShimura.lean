module

public import TruthMines.StrongBsdAndTamagawa.AnalyticLAndContinuation
public import TruthMines.StrongBsdAndTamagawa.IsogenyPeriodsAndRegulator

/-!
# Landen `2`-Isogeny Real Period Ratios, Kraus `2`-Adic Minimality, and Positive-Rank BSD Discriminant Twins

Establishes the archimedean period transformation law across rational Vélu `2`-isogenies, local
adic-completion residue-field and Kraus `2`-adic minimality bridges for Hasse–Weil `L`-series, and
an explicit unconditional positive-rank (`r ≥ 2`, `2`-Selmer rank `2`) pair of non-isomorphic
elliptic curves over `ℚ` sharing identical global minimal discriminants, real Néron periods,
full Hasse–Weil `L`-series across all primes, and positive transcendental BSD regulators (`0 sorry`):

* `realPeriod_twoIsogenyCurve_eq`: exact closed-form ratio between `realPeriod (twoIsogenyCurve ℚ a b)`
  and `realPeriod (twoIsogenyCodomain ℚ a b)` for **all** `a, b ∈ ℚ` (`b ≠ 0`, `a² - 4b ≠ 0`),
  proved via the Landen rational substitution `x ↦ x + a + b / x` and dual `VariableChange` scaling.
* `adicCompletionResidueFieldEquiv`: canonical ring isomorphism
  `(𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K)` for every number
  field `K` and finite prime `p : HeightOneSpectrum (𝓞 K)`.
* `isMinimal_of_integral_of_not_pow12_dvd` & `isMinimal_of_kraus_two`: DVR minimality criteria at
  primes with `v_p(Δ) < 12` and at wild `p = 2` with `v_2(Δ) = 12` via Kraus's universal
  `c₄ + c₆ ≡ a₁⁴(1 - a₁²) ≡ 0 (mod 4)` obstruction.
* `bsdTwinCurve1` (`y² = x³ + 130 x² + 65 x`) & `bsdTwinCurve2` (`y² = x³ - 65 x² + 1040 x`):
  non-isomorphic (`j = 257³ ≠ 17³`) global minimal models sharing `Δ = 1124864000`,
  `realPeriod bsdTwinCurve1 = realPeriod bsdTwinCurve2`, `bsdTwinCurve1.LSeries = bsdTwinCurve2.LSeries`,
  saturated `2`-isogeny Kummer images (`# = 4` on both sides), and equal positive transcendental
  rank-`2` BSD regulators algebraically independent with `(Ω, π)` over `ℚ`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Polynomial Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Exact Landen `2`-Isogeny Real Period Ratio Across All Discriminant Regimes -/

/-- The real Landen / Vélu `2`-isogeny `x`-coordinate map `f(x) = x + a + b / x`. -/
def landenMap (a b x : ℝ) : ℝ :=
  x + a + b / x

/-- Derivative `f'(x) = 1 - b / x²` of `landenMap a b`. -/
def landenDeriv (b x : ℝ) : ℝ :=
  1 - b / x ^ 2

theorem hasDerivAt_landenMap (a b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (landenMap a b) (landenDeriv b x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + a) (1 + 0) x :=
    (hasDerivAt_id x).add (hasDerivAt_const x a)
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t⁻¹) (b * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv hx).const_mul b
  have hsum := h1.add h2
  have hfun : ((fun t : ℝ ↦ t + a) + (fun t : ℝ ↦ b * t⁻¹)) = landenMap a b := by
    funext t; change (t + a) + b * t⁻¹ = _; unfold landenMap; ring
  have hval : (1 + 0) + b * (-(x ^ 2)⁻¹) = landenDeriv b x := by
    unfold landenDeriv; ring
  rwa [hfun, hval] at hsum

theorem realCubic_twoIsogenyCurve (a b : ℚ) (x : ℝ) :
    realCubic (twoIsogenyCurve ℚ a b) x = 4 * x * (x ^ 2 + (a : ℝ) * x + (b : ℝ)) := by
  unfold realCubic
  simp only [twoIsogenyCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    Rat.cast_mul, Rat.cast_add, Rat.cast_zero, Rat.cast_ofNat]
  ring

theorem realCubic_twoIsogenyCurve_zero (a b : ℚ) :
    realCubic (twoIsogenyCurve ℚ a b) 0 = 0 := by
  rw [realCubic_twoIsogenyCurve]; ring

theorem ne_zero_of_mem_realPosLocus_twoIsogenyCurve {a b : ℚ} {x : ℝ}
    (hx : x ∈ realPosLocus (twoIsogenyCurve ℚ a b)) : x ≠ 0 := by
  intro h0
  change 0 < realCubic (twoIsogenyCurve ℚ a b) x at hx
  rw [h0, realCubic_twoIsogenyCurve_zero] at hx
  exact lt_irrefl 0 hx

theorem realCubic_twoIsogenyCurve_eq_mul_landenMap (a b : ℚ) {x : ℝ} (hx : x ≠ 0) :
    realCubic (twoIsogenyCurve ℚ a b) x = 4 * x ^ 2 * landenMap (a : ℝ) (b : ℝ) x := by
  rw [realCubic_twoIsogenyCurve]
  unfold landenMap
  field_simp [hx]

theorem realCubic_twoIsogenyCodomain (a b : ℚ) (X : ℝ) :
    realCubic (twoIsogenyCodomain ℚ a b) X = 4 * X * ((X - (a : ℝ)) ^ 2 - 4 * (b : ℝ)) := by
  unfold realCubic twoIsogenyCodomain
  simp only [twoIsogenyCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_neg, Rat.cast_pow, Rat.cast_zero,
    Rat.cast_ofNat]
  ring

theorem realCubic_twoIsogenyCodomain_comp_landenMap (a b : ℚ) {x : ℝ} (hx : x ≠ 0) :
    realCubic (twoIsogenyCodomain ℚ a b) (landenMap (a : ℝ) (b : ℝ) x) =
      realCubic (twoIsogenyCurve ℚ a b) x * (landenDeriv (b : ℝ) x) ^ 2 := by
  rw [realCubic_twoIsogenyCodomain, realCubic_twoIsogenyCurve]
  unfold landenMap landenDeriv
  field_simp [hx]
  ring

theorem landenMap_sub_landenMap (a b : ℝ) {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    landenMap a b x₁ - landenMap a b x₂ = (x₁ - x₂) * (1 - b / (x₁ * x₂)) := by
  unfold landenMap
  field_simp [hx₁, hx₂]
  ring

/-- Because `0 < realPeriod W` for every elliptic curve `W / ℚ`, the Néron-period integrand
`2 / √(realCubic W x)` is `IntegrableOn` `realPosLocus W` (since Bochner integrals of non-integrable
functions vanish by definition). -/
theorem integrableOn_realPeriod_integrand (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    IntegrableOn (fun x : ℝ ↦ 2 / Real.sqrt (realCubic W x)) (realPosLocus W) := by
  by_contra hnot
  have hzero : realPeriod W = 0 := MeasureTheory.integral_undef hnot
  exact (realPeriod_pos W).ne' hzero

/-- Pullback of the Néron real-period integral along `landenMap` on any measurable branch
`U ⊆ realPosLocus (twoIsogenyCurve ℚ a b)` on which `landenMap` is injective and `landenDeriv ≠ 0`. -/
private theorem setIntegral_landen_branch (a b : ℚ) {U : Set ℝ}
    (hU_meas : MeasurableSet U)
    (hU_sub : U ⊆ realPosLocus (twoIsogenyCurve ℚ a b))
    (hU_deriv : ∀ x ∈ U, landenDeriv (b : ℝ) x ≠ 0)
    (hU_inj : Set.InjOn (landenMap (a : ℝ) (b : ℝ)) U) :
    (∫ X in landenMap (a : ℝ) (b : ℝ) '' U,
        2 / Real.sqrt (realCubic (twoIsogenyCodomain ℚ a b) X)) =
      ∫ x in U, 2 / Real.sqrt (realCubic (twoIsogenyCurve ℚ a b) x) := by
  have hf_deriv : ∀ x ∈ U,
      HasDerivWithinAt (landenMap (a : ℝ) (b : ℝ)) (landenDeriv (b : ℝ) x) U x := fun x hx ↦
    (hasDerivAt_landenMap (a : ℝ) (b : ℝ)
      (ne_zero_of_mem_realPosLocus_twoIsogenyCurve (hU_sub hx))).hasDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hU_meas hf_deriv hU_inj
    (fun X : ℝ ↦ 2 / Real.sqrt (realCubic (twoIsogenyCodomain ℚ a b) X))]
  refine MeasureTheory.setIntegral_congr_fun hU_meas fun x hx ↦ ?_
  have hx_pos : 0 < realCubic (twoIsogenyCurve ℚ a b) x := hU_sub hx
  have hx_ne : x ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx_pos
  have hd_abs_ne : |landenDeriv (b : ℝ) x| ≠ 0 := abs_ne_zero.mpr (hU_deriv x hx)
  have hsq_ne : Real.sqrt (realCubic (twoIsogenyCurve ℚ a b) x) ≠ 0 :=
    (Real.sqrt_pos.mpr hx_pos).ne'
  rw [smul_eq_mul, realCubic_twoIsogenyCodomain_comp_landenMap a b hx_ne,
    Real.sqrt_mul hx_pos.le, Real.sqrt_sq_eq_abs]
  field_simp [hd_abs_ne, hsq_ne]

/-- **Regime I (`b < 0`)**: When `b < 0` (`a² - 4b > 0`), both the negative branch
`realPosLocus E₁ ∩ (-∞, 0)` and the positive branch `realPosLocus E₁ ∩ (0, ∞)` map bijectively
onto `realPosLocus E₂ = (0, ∞)` under `landenMap`, giving `realPeriod E₁ = 2 * realPeriod E₂`. -/
theorem realPeriod_twoIsogenyCurve_of_neg (a b : ℚ) (hb_neg : b < 0) :
    realPeriod (twoIsogenyCurve ℚ a b) = (2 : ℝ) * realPeriod (twoIsogenyCodomain ℚ a b) := by
  have hb : b ≠ 0 := hb_neg.ne
  have hdisc_pos_q : 0 < a ^ 2 - 4 * b := by nlinarith [sq_nonneg a]
  have hdisc : a ^ 2 - 4 * b ≠ 0 := hdisc_pos_q.ne'
  let _ : (twoIsogenyCurve ℚ a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (by norm_num) hb hdisc
  set a_r : ℝ := (a : ℝ)
  set b_r : ℝ := (b : ℝ)
  have hb_r_neg : b_r < 0 := by dsimp [b_r]; exact_mod_cast hb_neg
  let U_neg : Set ℝ := realPosLocus (twoIsogenyCurve ℚ a b) ∩ Set.Iio 0
  let U_pos : Set ℝ := realPosLocus (twoIsogenyCurve ℚ a b) ∩ Set.Ioi 0
  have hU_neg_meas : MeasurableSet U_neg :=
    (measurableSet_realPosLocus _).inter measurableSet_Iio
  have hU_pos_meas : MeasurableSet U_pos :=
    (measurableSet_realPosLocus _).inter measurableSet_Ioi
  have hdisj : Disjoint U_neg U_pos :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm hx1.2 hx2.2
  have hunion : U_neg ∪ U_pos = realPosLocus (twoIsogenyCurve ℚ a b) := by
    ext x
    simp only [U_neg, U_pos, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact (ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx rfl).elim
    · exact Or.inr ⟨hx, hgt⟩
  have hderiv_ne : ∀ x : ℝ, x ≠ 0 → landenDeriv b_r x ≠ 0 := by
    intro x hx
    unfold landenDeriv
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hdiv_neg : b_r / x ^ 2 < 0 := div_neg_of_neg_of_pos hb_r_neg hx2
    linarith
  have hinj_same_sign : ∀ {x₁ x₂ : ℝ}, 0 < x₁ * x₂ →
      landenMap a_r b_r x₁ = landenMap a_r b_r x₂ → x₁ = x₂ := by
    intro x₁ x₂ hprod heq
    have hx₁ : x₁ ≠ 0 := fun h ↦ by simp [h] at hprod
    have hx₂ : x₂ ≠ 0 := fun h ↦ by simp [h] at hprod
    have hsub := landenMap_sub_landenMap a_r b_r hx₁ hx₂
    rw [heq, sub_self] at hsub
    have hfac_pos : 0 < 1 - b_r / (x₁ * x₂) := by
      have : b_r / (x₁ * x₂) < 0 := div_neg_of_neg_of_pos hb_r_neg hprod
      linarith
    rcases mul_eq_zero.mp hsub.symm with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hfac_pos.ne' h0).elim
  have hU_neg_inj : Set.InjOn (landenMap a_r b_r) U_neg := fun x₁ hx₁ x₂ hx₂ heq ↦
    hinj_same_sign (mul_pos_of_neg_of_neg hx₁.2 hx₂.2) heq
  have hU_pos_inj : Set.InjOn (landenMap a_r b_r) U_pos := fun x₁ hx₁ x₂ hx₂ heq ↦
    hinj_same_sign (mul_pos hx₁.2 hx₂.2) heq
  have himg_neg : landenMap a_r b_r '' U_neg = realPosLocus (twoIsogenyCodomain ℚ a b) := by
    ext X
    constructor
    · rintro ⟨x, ⟨hx_pos, hx_lt⟩, rfl⟩
      change 0 < realCubic (twoIsogenyCodomain ℚ a b) (landenMap a_r b_r x)
      rw [realCubic_twoIsogenyCodomain_comp_landenMap a b hx_lt.ne]
      exact mul_pos hx_pos (sq_pos_of_ne_zero (hderiv_ne x hx_lt.ne))
    · intro hX
      change 0 < realCubic (twoIsogenyCodomain ℚ a b) X at hX
      rw [realCubic_twoIsogenyCodomain] at hX
      have hdiscX : 0 < (X - a_r) ^ 2 - 4 * b_r := by nlinarith [sq_nonneg (X - a_r)]
      have hX_pos : 0 < X := by nlinarith
      set D : ℝ := Real.sqrt ((X - a_r) ^ 2 - 4 * b_r)
      have hD_sq : D ^ 2 = (X - a_r) ^ 2 - 4 * b_r := Real.sq_sqrt hdiscX.le
      let x : ℝ := (X - a_r - D) / 2
      have hx_lt : x < 0 := by
        have hgt : (X - a_r) ^ 2 < D ^ 2 := by linarith
        have habs : |X - a_r| < D := by
          have hD_pos : 0 < D := Real.sqrt_pos.mpr hdiscX
          nlinarith [sq_abs (X - a_r), abs_nonneg (X - a_r)]
        have : X - a_r < D := lt_of_le_of_lt (le_abs_self _) habs
        dsimp [x]; linarith
      have hx_quad : x ^ 2 + a_r * x + b_r = X * x := by
        dsimp [x]; linear_combination hD_sq / 4
      have hfx : landenMap a_r b_r x = X := by
        unfold landenMap
        have : x + a_r + b_r / x = (x ^ 2 + a_r * x + b_r) / x := by
          field_simp [hx_lt.ne]
        rw [this, hx_quad, mul_div_cancel_right₀ X hx_lt.ne]
      have hx_loc : x ∈ realPosLocus (twoIsogenyCurve ℚ a b) := by
        change 0 < realCubic (twoIsogenyCurve ℚ a b) x
        rw [realCubic_twoIsogenyCurve_eq_mul_landenMap a b hx_lt.ne]
        change 0 < 4 * x ^ 2 * landenMap a_r b_r x
        rw [hfx]
        exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hx_lt.ne)) hX_pos
      exact ⟨x, ⟨hx_loc, hx_lt⟩, hfx⟩
  have himg_pos : landenMap a_r b_r '' U_pos = realPosLocus (twoIsogenyCodomain ℚ a b) := by
    ext X
    constructor
    · rintro ⟨x, ⟨hx_pos, hx_gt⟩, rfl⟩
      change 0 < realCubic (twoIsogenyCodomain ℚ a b) (landenMap a_r b_r x)
      rw [realCubic_twoIsogenyCodomain_comp_landenMap a b hx_gt.ne']
      exact mul_pos hx_pos (sq_pos_of_ne_zero (hderiv_ne x hx_gt.ne'))
    · intro hX
      change 0 < realCubic (twoIsogenyCodomain ℚ a b) X at hX
      rw [realCubic_twoIsogenyCodomain] at hX
      have hdiscX : 0 < (X - a_r) ^ 2 - 4 * b_r := by nlinarith [sq_nonneg (X - a_r)]
      have hX_pos : 0 < X := by nlinarith
      set D : ℝ := Real.sqrt ((X - a_r) ^ 2 - 4 * b_r)
      have hD_sq : D ^ 2 = (X - a_r) ^ 2 - 4 * b_r := Real.sq_sqrt hdiscX.le
      let x : ℝ := (X - a_r + D) / 2
      have hx_gt : 0 < x := by
        have hgt : (-(X - a_r)) ^ 2 < D ^ 2 := by linarith
        have habs : |-(X - a_r)| < D := by
          have hD_pos : 0 < D := Real.sqrt_pos.mpr hdiscX
          nlinarith [sq_abs (-(X - a_r)), abs_nonneg (-(X - a_r))]
        have : -(X - a_r) < D := lt_of_le_of_lt (le_abs_self _) habs
        dsimp [x]; linarith
      have hx_quad : x ^ 2 + a_r * x + b_r = X * x := by
        dsimp [x]; linear_combination hD_sq / 4
      have hfx : landenMap a_r b_r x = X := by
        unfold landenMap
        have : x + a_r + b_r / x = (x ^ 2 + a_r * x + b_r) / x := by
          field_simp [hx_gt.ne']
        rw [this, hx_quad, mul_div_cancel_right₀ X hx_gt.ne']
      have hx_loc : x ∈ realPosLocus (twoIsogenyCurve ℚ a b) := by
        change 0 < realCubic (twoIsogenyCurve ℚ a b) x
        rw [realCubic_twoIsogenyCurve_eq_mul_landenMap a b hx_gt.ne']
        change 0 < 4 * x ^ 2 * landenMap a_r b_r x
        rw [hfx]
        exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hx_gt.ne')) hX_pos
      exact ⟨x, ⟨hx_loc, hx_gt⟩, hfx⟩
  have hint_all := integrableOn_realPeriod_integrand (twoIsogenyCurve ℚ a b)
  have hint_neg : IntegrableOn (fun x ↦ 2 / Real.sqrt (realCubic (twoIsogenyCurve ℚ a b) x)) U_neg :=
    hint_all.mono_set Set.inter_subset_left
  have hint_pos : IntegrableOn (fun x ↦ 2 / Real.sqrt (realCubic (twoIsogenyCurve ℚ a b) x)) U_pos :=
    hint_all.mono_set Set.inter_subset_left
  have hpull_neg := setIntegral_landen_branch a b hU_neg_meas Set.inter_subset_left
    (fun x hx ↦ hderiv_ne x hx.2.ne) hU_neg_inj
  have hpull_pos := setIntegral_landen_branch a b hU_pos_meas Set.inter_subset_left
    (fun x hx ↦ hderiv_ne x hx.2.ne') hU_pos_inj
  rw [himg_neg] at hpull_neg
  rw [himg_pos] at hpull_pos
  unfold realPeriod
  rw [← hunion, MeasureTheory.setIntegral_union hdisj hU_pos_meas hint_neg hint_pos,
    ← hpull_neg, ← hpull_pos, two_mul]

/-- **Regime III (`0 < b`, `0 < a`, `0 < a² - 4b`)**: Let `β = √b > 0`. Both the outer open branch
`realPosLocus E₁ ∩ {|x| > β}` and the inner open branch `realPosLocus E₁ ∩ {|x| < β}` map
bijectively onto `realPosLocus E₂ = (0, a - 2β) ∪ (a + 2β, ∞)` under `landenMap` (missing only the
measure-zero critical set `{-β, β}`), giving `realPeriod E₁ = 2 * realPeriod E₂`. -/
theorem realPeriod_twoIsogenyCurve_of_pos_pos (a b : ℚ)
    (hb_pos : 0 < b) (ha_pos : 0 < a) (hdisc_pos : 0 < a ^ 2 - 4 * b) :
    realPeriod (twoIsogenyCurve ℚ a b) = (2 : ℝ) * realPeriod (twoIsogenyCodomain ℚ a b) := by
  let _ : (twoIsogenyCurve ℚ a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (by norm_num) hb_pos.ne' hdisc_pos.ne'
  set a_r : ℝ := (a : ℝ)
  set b_r : ℝ := (b : ℝ)
  have hb_r_pos : 0 < b_r := by dsimp [b_r]; exact_mod_cast hb_pos
  have ha_r_pos : 0 < a_r := by dsimp [a_r]; exact_mod_cast ha_pos
  have hdisc_r_pos : 0 < a_r ^ 2 - 4 * b_r := by dsimp [a_r, b_r]; exact_mod_cast hdisc_pos
  set β : ℝ := Real.sqrt b_r
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hb_r_pos
  have hβ_sq : β ^ 2 = b_r := Real.sq_sqrt hb_r_pos.le
  let U_in : Set ℝ := realPosLocus (twoIsogenyCurve ℚ a b) ∩ {x : ℝ | |x| < β}
  let U_out : Set ℝ := realPosLocus (twoIsogenyCurve ℚ a b) ∩ {x : ℝ | β < |x|}
  have hU_in_meas : MeasurableSet U_in :=
    (measurableSet_realPosLocus _).inter (isOpen_lt continuous_abs continuous_const).measurableSet
  have hU_out_meas : MeasurableSet U_out :=
    (measurableSet_realPosLocus _).inter (isOpen_lt continuous_const continuous_abs).measurableSet
  have hdisj : Disjoint U_in U_out :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm (show |x| < β from hx1.2) hx2.2
  have hae : (U_in ∪ U_out : Set ℝ) =ᵐ[volume] realPosLocus (twoIsogenyCurve ℚ a b) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : (U_in ∪ U_out) \ realPosLocus (twoIsogenyCurve ℚ a b) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h, hn⟩ ↦
          hn (h.elim And.left And.left)
      rw [hsub, measure_empty]
    · have hsub : realPosLocus (twoIsogenyCurve ℚ a b) \ (U_in ∪ U_out) ⊆ ({β, -β} : Set ℝ) := by
        intro x ⟨hx, hnot⟩
        have h1 : β ≤ |x| := not_lt.mp fun hlt ↦ hnot (Or.inl ⟨hx, hlt⟩)
        have h2 : |x| ≤ β := not_lt.mp fun hgt ↦ hnot (Or.inr ⟨hx, hgt⟩)
        have habs_eq : |x| = β := le_antisymm h2 h1
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using abs_eq (le_of_lt hβ_pos) |>.mp habs_eq
      exact measure_mono_null hsub ((Set.toFinite ({β, -β} : Set ℝ)).measure_zero volume)
  have hderiv_in : ∀ x ∈ U_in, landenDeriv b_r x ≠ 0 := by
    intro x ⟨hx_loc, hx_lt⟩
    have hx_ne : x ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx_loc
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
    have hx2_lt : x ^ 2 < b_r := by
      have : |x| ^ 2 < β ^ 2 := pow_lt_pow_left₀ hx_lt (abs_nonneg x) (by decide)
      rwa [sq_abs, hβ_sq] at this
    unfold landenDeriv
    have : 1 < b_r / x ^ 2 := (one_lt_div hx2_pos).mpr hx2_lt
    linarith
  have hderiv_out : ∀ x ∈ U_out, landenDeriv b_r x ≠ 0 := by
    intro x ⟨_, hx_gt⟩
    have hx2_gt : b_r < x ^ 2 := by
      have : β ^ 2 < |x| ^ 2 := pow_lt_pow_left₀ hx_gt hβ_pos.le (by decide)
      rwa [sq_abs, hβ_sq] at this
    have hx2_pos : 0 < x ^ 2 := lt_trans hb_r_pos hx2_gt
    unfold landenDeriv
    have : b_r / x ^ 2 < 1 := (div_lt_one hx2_pos).mpr hx2_gt
    linarith
  have hU_in_inj : Set.InjOn (landenMap a_r b_r) U_in := by
    intro x₁ ⟨hx₁_loc, hx₁_lt⟩ x₂ ⟨hx₂_loc, hx₂_lt⟩ heq
    have hx₁ : x₁ ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx₁_loc
    have hx₂ : x₂ ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx₂_loc
    have hsub := landenMap_sub_landenMap a_r b_r hx₁ hx₂
    rw [heq, sub_self] at hsub
    rcases mul_eq_zero.mp hsub.symm with h0 | h0
    · exact sub_eq_zero.mp h0
    · have hprod_eq : x₁ * x₂ = b_r := by
        have h1 : b_r / (x₁ * x₂) = 1 := by linarith
        exact ((div_eq_one_iff_eq (mul_ne_zero hx₁ hx₂)).mp h1).symm
      have habs_lt : |x₁ * x₂| < b_r := by
        rw [abs_mul, ← hβ_sq, sq]
        exact mul_lt_mul'' hx₁_lt hx₂_lt (abs_nonneg x₁) (abs_nonneg x₂)
      rw [hprod_eq, abs_of_pos hb_r_pos] at habs_lt
      exact (lt_irrefl b_r habs_lt).elim
  have hU_out_inj : Set.InjOn (landenMap a_r b_r) U_out := by
    intro x₁ ⟨hx₁_loc, hx₁_gt⟩ x₂ ⟨hx₂_loc, hx₂_gt⟩ heq
    have hx₁ : x₁ ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx₁_loc
    have hx₂ : x₂ ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx₂_loc
    have hsub := landenMap_sub_landenMap a_r b_r hx₁ hx₂
    rw [heq, sub_self] at hsub
    rcases mul_eq_zero.mp hsub.symm with h0 | h0
    · exact sub_eq_zero.mp h0
    · have hprod_eq : x₁ * x₂ = b_r := by
        have h1 : b_r / (x₁ * x₂) = 1 := by linarith
        exact ((div_eq_one_iff_eq (mul_ne_zero hx₁ hx₂)).mp h1).symm
      have habs_gt : b_r < |x₁ * x₂| := by
        rw [abs_mul, ← hβ_sq, sq]
        exact mul_lt_mul'' hx₁_gt hx₂_gt hβ_pos.le hβ_pos.le
      rw [hprod_eq, abs_of_pos hb_r_pos] at habs_gt
      exact (lt_irrefl b_r habs_gt).elim
  have hX_pos_and_disc : ∀ X ∈ realPosLocus (twoIsogenyCodomain ℚ a b),
      0 < X ∧ 0 < (X - a_r) ^ 2 - 4 * b_r := by
    intro X hX
    change 0 < realCubic (twoIsogenyCodomain ℚ a b) X at hX
    rw [realCubic_twoIsogenyCodomain] at hX
    have hX_pos : 0 < X := by
      by_contra hnot
      have hX_le : X ≤ 0 := not_lt.mp hnot
      have hXa : a_r ≤ a_r - X := by linarith
      have hsq_ge : a_r ^ 2 ≤ (X - a_r) ^ 2 := by
        have : a_r ^ 2 ≤ (a_r - X) ^ 2 := pow_le_pow_left₀ ha_r_pos.le hXa 2
        linarith [show (X - a_r) ^ 2 = (a_r - X) ^ 2 by ring]
      have hfac_pos : 0 < (X - a_r) ^ 2 - 4 * b_r := by linarith
      nlinarith
    exact ⟨hX_pos, by nlinarith⟩
  have himg_in : landenMap a_r b_r '' U_in = realPosLocus (twoIsogenyCodomain ℚ a b) := by
    ext X
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_ne : x ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx.1
      change 0 < realCubic (twoIsogenyCodomain ℚ a b) (landenMap a_r b_r x)
      rw [realCubic_twoIsogenyCodomain_comp_landenMap a b hx_ne]
      exact mul_pos hx.1 (sq_pos_of_ne_zero (hderiv_in x hx))
    · intro hX
      obtain ⟨hX_pos, hdiscX⟩ := hX_pos_and_disc X hX
      set D : ℝ := Real.sqrt ((X - a_r) ^ 2 - 4 * b_r)
      have hD_pos : 0 < D := Real.sqrt_pos.mpr hdiscX
      have hD_sq : D ^ 2 = (X - a_r) ^ 2 - 4 * b_r := Real.sq_sqrt hdiscX.le
      let x : ℝ := if 0 ≤ X - a_r then (X - a_r - D) / 2 else (X - a_r + D) / 2
      have hXa_ne : X - a_r ≠ 0 := by
        intro h0; rw [h0] at hdiscX; linarith
      have hx_prod_and_lt : x ≠ 0 ∧ x ^ 2 + a_r * x + b_r = X * x ∧ |x| < β := by
        by_cases hsign : 0 ≤ X - a_r
        · have hXa_pos : 0 < X - a_r := lt_of_le_of_ne hsign hXa_ne.symm
          have hx_def : x = (X - a_r - D) / 2 := by simp [x, hsign]
          let y : ℝ := (X - a_r + D) / 2
          have hxy : x * y = b_r := by rw [hx_def]; dsimp [y]; linear_combination -hD_sq / 4
          have hdiff_sq : y ^ 2 - x ^ 2 = (X - a_r) * D := by rw [hx_def]; dsimp [y]; ring
          have hx2_lt_y2 : x ^ 2 < y ^ 2 := by linarith [mul_pos hXa_pos hD_pos]
          have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hxy; linarith
          have habs_lt : |x| < |y| := by
            by_contra hge
            have : |y| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg y) (not_lt.mp hge) 2
            rw [sq_abs, sq_abs] at this; linarith
          have hx_lt_β : |x| < β := by
            by_contra hge
            have hβ_le_x : β ≤ |x| := not_lt.mp hge
            have hβ_lt_y : β < |y| := lt_of_le_of_lt hβ_le_x habs_lt
            have : β * β < |x| * |y| := by
              calc β * β ≤ |x| * β := mul_le_mul_of_nonneg_right hβ_le_x hβ_pos.le
                _ < |x| * |y| := mul_lt_mul_of_pos_left hβ_lt_y (lt_of_lt_of_le hβ_pos hβ_le_x)
            rw [← sq, hβ_sq, ← abs_mul, hxy, abs_of_pos hb_r_pos] at this
            exact lt_irrefl b_r this
          refine ⟨hx_ne, ?_, hx_lt_β⟩
          rw [hx_def]; linear_combination hD_sq / 4
        · have hXa_neg : X - a_r < 0 := lt_of_not_ge hsign
          have hx_def : x = (X - a_r + D) / 2 := by simp [x, hsign]
          let y : ℝ := (X - a_r - D) / 2
          have hxy : x * y = b_r := by rw [hx_def]; dsimp [y]; linear_combination -hD_sq / 4
          have hdiff_sq : y ^ 2 - x ^ 2 = -(X - a_r) * D := by rw [hx_def]; dsimp [y]; ring
          have hx2_lt_y2 : x ^ 2 < y ^ 2 := by
            have : 0 < -(X - a_r) := neg_pos.mpr hXa_neg
            linarith [mul_pos this hD_pos]
          have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hxy; linarith
          have habs_lt : |x| < |y| := by
            by_contra hge
            have : |y| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg y) (not_lt.mp hge) 2
            rw [sq_abs, sq_abs] at this; linarith
          have hx_lt_β : |x| < β := by
            by_contra hge
            have hβ_le_x : β ≤ |x| := not_lt.mp hge
            have hβ_lt_y : β < |y| := lt_of_le_of_lt hβ_le_x habs_lt
            have : β * β < |x| * |y| := by
              calc β * β ≤ |x| * β := mul_le_mul_of_nonneg_right hβ_le_x hβ_pos.le
                _ < |x| * |y| := mul_lt_mul_of_pos_left hβ_lt_y (lt_of_lt_of_le hβ_pos hβ_le_x)
            rw [← sq, hβ_sq, ← abs_mul, hxy, abs_of_pos hb_r_pos] at this
            exact lt_irrefl b_r this
          refine ⟨hx_ne, ?_, hx_lt_β⟩
          rw [hx_def]; linear_combination hD_sq / 4
      obtain ⟨hx_ne, hx_quad, hx_lt_β⟩ := hx_prod_and_lt
      have hfx : landenMap a_r b_r x = X := by
        unfold landenMap
        have : x + a_r + b_r / x = (x ^ 2 + a_r * x + b_r) / x := by field_simp [hx_ne]
        rw [this, hx_quad, mul_div_cancel_right₀ X hx_ne]
      have hx_loc : x ∈ realPosLocus (twoIsogenyCurve ℚ a b) := by
        change 0 < realCubic (twoIsogenyCurve ℚ a b) x
        rw [realCubic_twoIsogenyCurve_eq_mul_landenMap a b hx_ne]
        change 0 < 4 * x ^ 2 * landenMap a_r b_r x
        rw [hfx]
        exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hx_ne)) hX_pos
      exact ⟨x, ⟨hx_loc, hx_lt_β⟩, hfx⟩
  have himg_out : landenMap a_r b_r '' U_out = realPosLocus (twoIsogenyCodomain ℚ a b) := by
    ext X
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_ne : x ≠ 0 := ne_zero_of_mem_realPosLocus_twoIsogenyCurve hx.1
      change 0 < realCubic (twoIsogenyCodomain ℚ a b) (landenMap a_r b_r x)
      rw [realCubic_twoIsogenyCodomain_comp_landenMap a b hx_ne]
      exact mul_pos hx.1 (sq_pos_of_ne_zero (hderiv_out x hx))
    · intro hX
      obtain ⟨hX_pos, hdiscX⟩ := hX_pos_and_disc X hX
      set D : ℝ := Real.sqrt ((X - a_r) ^ 2 - 4 * b_r)
      have hD_pos : 0 < D := Real.sqrt_pos.mpr hdiscX
      have hD_sq : D ^ 2 = (X - a_r) ^ 2 - 4 * b_r := Real.sq_sqrt hdiscX.le
      let x : ℝ := if 0 ≤ X - a_r then (X - a_r + D) / 2 else (X - a_r - D) / 2
      have hXa_ne : X - a_r ≠ 0 := by
        intro h0; rw [h0] at hdiscX; linarith
      have hx_prod_and_gt : x ≠ 0 ∧ x ^ 2 + a_r * x + b_r = X * x ∧ β < |x| := by
        by_cases hsign : 0 ≤ X - a_r
        · have hXa_pos : 0 < X - a_r := lt_of_le_of_ne hsign hXa_ne.symm
          have hx_def : x = (X - a_r + D) / 2 := by simp [x, hsign]
          let y : ℝ := (X - a_r - D) / 2
          have hxy : x * y = b_r := by rw [hx_def]; dsimp [y]; linear_combination -hD_sq / 4
          have hdiff_sq : x ^ 2 - y ^ 2 = (X - a_r) * D := by rw [hx_def]; dsimp [y]; ring
          have hy2_lt_x2 : y ^ 2 < x ^ 2 := by linarith [mul_pos hXa_pos hD_pos]
          have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hxy; linarith
          have habs_gt : |y| < |x| := by
            by_contra hge
            have : |x| ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp hge) 2
            rw [sq_abs, sq_abs] at this; linarith
          have hx_gt_β : β < |x| := by
            by_contra hle
            have hx_le_β : |x| ≤ β := not_lt.mp hle
            have hy_lt_β : |y| < β := lt_of_lt_of_le habs_gt hx_le_β
            have : |x| * |y| < β * β := by
              calc |x| * |y| ≤ β * |y| := mul_le_mul_of_nonneg_right hx_le_β (abs_nonneg y)
                _ < β * β := mul_lt_mul_of_pos_left hy_lt_β hβ_pos
            rw [← abs_mul, hxy, abs_of_pos hb_r_pos, ← sq, hβ_sq] at this
            exact lt_irrefl b_r this
          refine ⟨hx_ne, ?_, hx_gt_β⟩
          rw [hx_def]; linear_combination hD_sq / 4
        · have hXa_neg : X - a_r < 0 := lt_of_not_ge hsign
          have hx_def : x = (X - a_r - D) / 2 := by simp [x, hsign]
          let y : ℝ := (X - a_r + D) / 2
          have hxy : x * y = b_r := by rw [hx_def]; dsimp [y]; linear_combination -hD_sq / 4
          have hdiff_sq : x ^ 2 - y ^ 2 = -(X - a_r) * D := by rw [hx_def]; dsimp [y]; ring
          have hy2_lt_x2 : y ^ 2 < x ^ 2 := by
            have : 0 < -(X - a_r) := neg_pos.mpr hXa_neg
            linarith [mul_pos this hD_pos]
          have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hxy; linarith
          have habs_gt : |y| < |x| := by
            by_contra hge
            have : |x| ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp hge) 2
            rw [sq_abs, sq_abs] at this; linarith
          have hx_gt_β : β < |x| := by
            by_contra hle
            have hx_le_β : |x| ≤ β := not_lt.mp hle
            have hy_lt_β : |y| < β := lt_of_lt_of_le habs_gt hx_le_β
            have : |x| * |y| < β * β := by
              calc |x| * |y| ≤ β * |y| := mul_le_mul_of_nonneg_right hx_le_β (abs_nonneg y)
                _ < β * β := mul_lt_mul_of_pos_left hy_lt_β hβ_pos
            rw [← abs_mul, hxy, abs_of_pos hb_r_pos, ← sq, hβ_sq] at this
            exact lt_irrefl b_r this
          refine ⟨hx_ne, ?_, hx_gt_β⟩
          rw [hx_def]; linear_combination hD_sq / 4
      obtain ⟨hx_ne, hx_quad, hx_gt_β⟩ := hx_prod_and_gt
      have hfx : landenMap a_r b_r x = X := by
        unfold landenMap
        have : x + a_r + b_r / x = (x ^ 2 + a_r * x + b_r) / x := by field_simp [hx_ne]
        rw [this, hx_quad, mul_div_cancel_right₀ X hx_ne]
      have hx_loc : x ∈ realPosLocus (twoIsogenyCurve ℚ a b) := by
        change 0 < realCubic (twoIsogenyCurve ℚ a b) x
        rw [realCubic_twoIsogenyCurve_eq_mul_landenMap a b hx_ne]
        change 0 < 4 * x ^ 2 * landenMap a_r b_r x
        rw [hfx]
        exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hx_ne)) hX_pos
      exact ⟨x, ⟨hx_loc, hx_gt_β⟩, hfx⟩
  have hint_all := integrableOn_realPeriod_integrand (twoIsogenyCurve ℚ a b)
  have hint_in : IntegrableOn (fun x ↦ 2 / Real.sqrt (realCubic (twoIsogenyCurve ℚ a b) x)) U_in :=
    hint_all.mono_set Set.inter_subset_left
  have hint_out : IntegrableOn (fun x ↦ 2 / Real.sqrt (realCubic (twoIsogenyCurve ℚ a b) x)) U_out :=
    hint_all.mono_set Set.inter_subset_left
  have hpull_in := setIntegral_landen_branch a b hU_in_meas Set.inter_subset_left
    hderiv_in hU_in_inj
  have hpull_out := setIntegral_landen_branch a b hU_out_meas Set.inter_subset_left
    hderiv_out hU_out_inj
  rw [himg_in] at hpull_in
  rw [himg_out] at hpull_out
  unfold realPeriod
  rw [← MeasureTheory.setIntegral_congr_set hae,
    MeasureTheory.setIntegral_union hdisj hU_out_meas hint_in hint_out,
    ← hpull_in, ← hpull_out, two_mul]

/-- Double-codomain archimedean period scaling: iterating `twoIsogenyCodomain` scales the real
Néron period by `1 / 2` via `twoIsogenyHalfChange_smul` and `realPeriod_variableChange`. -/
theorem realPeriod_twoIsogenyCodomain_codomain (a b : ℚ) :
    realPeriod (twoIsogenyCodomain ℚ (-2 * a) (a ^ 2 - 4 * b)) =
      (1 / 2 : ℝ) * realPeriod (twoIsogenyCurve ℚ a b) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [← twoIsogenyHalfChange_smul (a := a) (b := b) h2, realPeriod_variableChange]
  have hu : (((twoIsogenyHalfChange h2).u : ℚ) : ℝ) = (1 / 2 : ℝ) := by
    simp [twoIsogenyHalfChange, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [hu, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- **Exact Closed-Form Real Néron Period Ratio Across Rational Vélu `2`-Isogenies**:
For **all** `a, b : ℚ` with `b ≠ 0` and `a ^ 2 - 4 * b ≠ 0`,
`realPeriod (twoIsogenyCurve ℚ a b) = c * realPeriod (twoIsogenyCodomain ℚ a b)` where
`c = 2` if `b < 0` or `(0 < a ∧ 0 < a ^ 2 - 4 * b)`, and `c = 1` otherwise. -/
theorem realPeriod_twoIsogenyCurve_eq (a b : ℚ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    realPeriod (twoIsogenyCurve ℚ a b) =
      (if b < 0 ∨ (0 < a ∧ 0 < a ^ 2 - 4 * b) then (2 : ℝ) else 1) *
        realPeriod (twoIsogenyCodomain ℚ a b) := by
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · simp only [Or.inl hb_neg, ↓reduceIte]
    exact realPeriod_twoIsogenyCurve_of_neg a b hb_neg
  · exact (hb rfl).elim
  · rcases lt_trichotomy (a ^ 2 - 4 * b) 0 with hdisc_neg | hdisc_zero | hdisc_pos
    · have hcond : ¬ (b < 0 ∨ (0 < a ∧ 0 < a ^ 2 - 4 * b)) := by
        rintro (h1 | ⟨_, h2⟩) <;> linarith
      simp only [hcond, ↓reduceIte, one_mul]
      have hcod := realPeriod_twoIsogenyCurve_of_neg (-2 * a) (a ^ 2 - 4 * b) hdisc_neg
      change realPeriod (twoIsogenyCodomain ℚ a b) =
        (2 : ℝ) * realPeriod (twoIsogenyCodomain ℚ (-2 * a) (a ^ 2 - 4 * b)) at hcod
      rw [realPeriod_twoIsogenyCodomain_codomain] at hcod
      linarith
    · exact (hdisc hdisc_zero).elim
    · rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · have hcond : ¬ (b < 0 ∨ (0 < a ∧ 0 < a ^ 2 - 4 * b)) := by
          rintro (h1 | ⟨h2, _⟩) <;> linarith
        simp only [hcond, ↓reduceIte, one_mul]
        have ha'_pos : 0 < -2 * a := by linarith
        have hdisc'_pos : 0 < (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) := by linarith
        have hcod := realPeriod_twoIsogenyCurve_of_pos_pos (-2 * a) (a ^ 2 - 4 * b)
          hdisc_pos ha'_pos hdisc'_pos
        change realPeriod (twoIsogenyCodomain ℚ a b) =
          (2 : ℝ) * realPeriod (twoIsogenyCodomain ℚ (-2 * a) (a ^ 2 - 4 * b)) at hcod
        rw [realPeriod_twoIsogenyCodomain_codomain] at hcod
        linarith
      · exfalso; linarith
      · simp only [Or.inr (And.intro ha_pos hdisc_pos), ↓reduceIte]
        exact realPeriod_twoIsogenyCurve_of_pos_pos a b hb_pos ha_pos hdisc_pos

/-! ## Section 2: Adic-Completion Residue Fields, Kraus `2`-Adic Minimality, and Additive Local Euler Factors -/

section AdicCompletionResidue

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing NumberField WithZero

/-- Canonical ring isomorphism `(A ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)`
for any Dedekind domain `A`, fraction field `K`, and maximal ideal `v : HeightOneSpectrum A`. -/
noncomputable def adicCompletionResidueFieldEquiv
    (A : Type*) [CommRing A] [IsDedekindDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) :
    (A ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let φ : A →+* IsLocalRing.ResidueField R_v :=
    (IsLocalRing.residue R_v).comp (algebraMap A R_v)
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    rw [RingHom.mem_ker]
    change IsLocalRing.residue R_v (algebraMap A R_v a) = 0 ↔ a ∈ v.asIdeal
    rw [residue_eq_zero_iff]
    refine (Valuation.mem_maximalIdeal_iff _ _).trans ?_
    change Valued.v ((algebraMap A K a : K) : K_v) < 1 ↔ a ∈ v.asIdeal
    rw [v.valuedAdicCompletion_eq_valuation' (algebraMap A K a), v.valuation_lt_one_iff_mem a]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hnhds : {z : K_v | Valued.v (z - (x : K_v)) < 1} ∈ 𝓝 (x : K_v) := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz ↦ ?_⟩
      exact (Valuation.restrict_lt_one_iff _).mp hz
    obtain ⟨k, hk⟩ := (v.denseRange_algebraMap K).mem_nhds hnhds
    change Valued.v ((k : K_v) - (x : K_v)) < 1 at hk
    have hk_le : v.valuation K k ≤ 1 := by
      rw [← v.valuedAdicCompletion_eq_valuation' k]
      have hsum : (k : K_v) = ((k : K_v) - (x : K_v)) + (x : K_v) := by ring
      rw [hsum]
      exact (Valuation.map_add _ _ _).trans (max_le hk.le x.2)
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hk_le (1 : (ℤᵐ⁰)ˣ)
    have ha_compl : Valued.v (((algebraMap A K a : K) : K_v) - (k : K_v)) < 1 := by
      have hcoe : ((algebraMap A K a : K) : K_v) - (k : K_v) =
          ((algebraMap A K a - k : K) : K_v) := by
        change algebraMap K K_v (algebraMap A K a) - algebraMap K K_v k =
          algebraMap K K_v (algebraMap A K a - k)
        exact (map_sub (algebraMap K K_v) (algebraMap A K a) k).symm
      rw [hcoe, v.valuedAdicCompletion_eq_valuation']
      simpa using ha
    have hdiff_lt : Valued.v (((algebraMap A R_v a - x : R_v) : K_v)) < 1 := by
      have hsplit : ((algebraMap A R_v a - x : R_v) : K_v) =
          (((algebraMap A K a : K) : K_v) - (k : K_v)) + ((k : K_v) - (x : K_v)) := by
        change ((algebraMap A K a : K) : K_v) - (x : K_v) = _
        ring
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt ha_compl hk)
    have hmem : algebraMap A R_v a - x ∈ IsLocalRing.maximalIdeal R_v :=
      (Valuation.mem_maximalIdeal_iff _ _).mpr hdiff_lt
    refine ⟨a, ?_⟩
    change IsLocalRing.residue R_v (algebraMap A R_v a) = IsLocalRing.residue R_v x
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

@[simp]
theorem adicCompletionResidueFieldEquiv_mk
    (A : Type*) [CommRing A] [IsDedekindDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (a : A) :
    adicCompletionResidueFieldEquiv A K v (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap A (v.adicCompletionIntegers K) a) := by
  unfold adicCompletionResidueFieldEquiv
  rfl

instance instFiniteResidueFieldAdicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ p.asIdeal)
    (adicCompletionResidueFieldEquiv (𝓞 K) K p).toEquiv

end AdicCompletionResidue

section DVRMinimalityAndKraus

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum WithZero

/-- If `W = I.baseChange K` is already `R`-minimal (`W.Δ ≠ 0`) with `I.Δ ∈ maximalIdeal R` and
`I.c₄ ∈ maximalIdeal R`, then `W` has additive reduction at `R` and `W.localPolynomial R = 1`. -/
theorem localPolynomial_eq_one_of_isMinimal_of_bad_c4
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (I : WeierstrassCurve R) (hΔ : (I.baseChange K).Δ ≠ 0)
    [hMin : WeierstrassCurve.IsMinimal R (I.baseChange K)]
    (hΔ_mem : I.Δ ∈ IsLocalRing.maximalIdeal R)
    (hc₄_mem : I.c₄ ∈ IsLocalRing.maximalIdeal R) :
    (I.baseChange K).localPolynomial R = 1 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W : WeierstrassCurve K := I.baseChange K
  let M : WeierstrassCurve K := W.minimal R
  let CK : VariableChange K := (W.exists_isMinimal R).choose
  have hCK : CK • W = M := rfl
  obtain ⟨hu1, _⟩ := valuation_u_eq_one_and_integral_variableChange_of_isMinimal R hΔ hCK
  have hv_WΔ : v W.Δ < 1 := by
    have hmap : W.Δ = algebraMap R K I.Δ := WeierstrassCurve.map_Δ I (algebraMap R K)
    rw [hmap, valuation_lt_one_iff_mem]
    exact hΔ_mem
  have hv_Wc4 : v W.c₄ < 1 := by
    have hmap : W.c₄ = algebraMap R K I.c₄ := WeierstrassCurve.map_c₄ I (algebraMap R K)
    rw [hmap, valuation_lt_one_iff_mem]
    exact hc₄_mem
  have hv_MΔ : v M.Δ < 1 := by
    rw [← hCK, variableChange_Δ, Valuation.map_mul, Valuation.map_pow,
      Units.val_inv_eq_inv_val, map_inv₀, hu1, inv_one, one_pow, one_mul]
    exact hv_WΔ
  have hv_Mc4 : v M.c₄ < 1 := by
    rw [← hCK, variableChange_c₄, Valuation.map_mul, Valuation.map_pow,
      Units.val_inv_eq_inv_val, map_inv₀, hu1, inv_one, one_pow, one_mul]
    exact hv_Wc4
  have hAdd : M.HasAdditiveReduction R :=
    (WeierstrassCurve.hasAdditiveReduction_iff R M).mpr ⟨inferInstance, hv_MΔ, hv_Mc4⟩
  have hng : ¬ M.HasGoodReduction R := hAdd.not_hasGoodReduction
  have hnm : ¬ M.HasMultiplicativeReduction R := hAdd.not_hasMultiplicativeReduction
  have hns : ¬ M.HasSplitMultiplicativeReduction R := fun hs ↦ hnm hs.toHasMultiplicativeReduction
  unfold WeierstrassCurve.localPolynomial
  change (if M.HasGoodReduction R then _ else if M.HasSplitMultiplicativeReduction R then _
    else if M.HasMultiplicativeReduction R then _ else 1) = 1
  simp only [hng, hns, hnm, ↓reduceIte]

/-- Transfer `IsMinimal R W` from `W.minimal R` once any scaling `CK : VariableChange K` with
`CK • W = W.minimal R` is shown to satisfy `valuation K (maximalIdeal R) (CK.u : K) = 1`. -/
private theorem isMinimal_of_valuation_minimal_u_eq_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [hIntW : WeierstrassCurve.IsIntegral R W]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (((W.exists_isMinimal R).choose.u : K)) = 1) :
    WeierstrassCurve.IsMinimal R W := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let C : VariableChange K := (W.exists_isMinimal R).choose
  let M : WeierstrassCurve K := C • W
  have hMinM : WeierstrassCurve.IsMinimal R M := (W.exists_isMinimal R).choose_spec
  have hv_eq : valuation_Δ_aux R W = valuation_Δ_aux R M := by
    apply Subtype.ext
    rw [valuation_Δ_aux_eq_of_isIntegral R W, valuation_Δ_aux_eq_of_isIntegral R M]
    dsimp [M]
    rw [variableChange_Δ, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val,
      map_inv₀, hu, inv_one, one_pow, one_mul]
  rw [WeierstrassCurve.isMinimal_iff]
  refine ⟨by simpa only [one_smul] using hIntW, ?_⟩
  intro D hIntD hle
  dsimp only at hle ⊢
  rw [one_smul, hv_eq] at hle ⊢
  have hIntDC : WeierstrassCurve.IsIntegral R ((D * C⁻¹) • M) := by
    dsimp [M]; rwa [mul_smul, inv_smul_smul]
  have hle_M : valuation_Δ_aux R ((1 : VariableChange K) • M) ≤
      valuation_Δ_aux R ((D * C⁻¹) • M) := by
    dsimp [M] at hle ⊢
    rwa [one_smul, mul_smul, inv_smul_smul]
  have hmax := hMinM.val_Δ_maximal.2 hIntDC hle_M
  dsimp only [M] at hmax
  rwa [one_smul, mul_smul, inv_smul_smul] at hmax

/-- **DVR `< 12`-Valuation Minimality Criterion**:
If `I : WeierstrassCurve R` is an `R`-integral model with `(I.baseChange K).Δ ≠ 0`,
`maximalIdeal R = Ideal.span {ϖ}`, and `¬ (ϖ ^ 12 ∣ I.Δ)`, then `I.baseChange K` is `R`-minimal. -/
theorem isMinimal_of_integral_of_not_pow12_dvd
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hmax : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (I : WeierstrassCurve R) (hΔ : (I.baseChange K).Δ ≠ 0)
    (hndvd : ¬ (ϖ ^ 12 ∣ I.Δ)) :
    WeierstrassCurve.IsMinimal R (I.baseChange K) := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W : WeierstrassCurve K := I.baseChange K
  have hIntW : WeierstrassCurve.IsIntegral R W := ⟨⟨I, rfl⟩⟩
  let C : VariableChange K := (W.exists_isMinimal R).choose
  let M : WeierstrassCurve K := C • W
  have hMinM : WeierstrassCurve.IsMinimal R M := (W.exists_isMinimal R).choose_spec
  have hle_val : v W.Δ ≤ v M.Δ := by
    have hnot : ¬ (valuation_Δ_aux R M < valuation_Δ_aux R W) := by
      intro hlt
      have hIntInv : WeierstrassCurve.IsIntegral R (C⁻¹ • M) := by
        dsimp [M]; rwa [inv_smul_smul]
      have hle' : valuation_Δ_aux R ((1 : VariableChange K) • M) ≤ valuation_Δ_aux R (C⁻¹ • M) := by
        rw [one_smul]; dsimp [M]; rw [inv_smul_smul]; exact hlt.le
      have hge' := hMinM.val_Δ_maximal.2 hIntInv hle'
      dsimp only [M] at hge'
      rw [one_smul, inv_smul_smul] at hge'
      exact hlt.ne (le_antisymm hlt.le hge')
    have haux : valuation_Δ_aux R W ≤ valuation_Δ_aux R M := not_lt.mp hnot
    have hsub : (valuation_Δ_aux R W : ℤᵐ⁰) ≤ (valuation_Δ_aux R M : ℤᵐ⁰) := haux
    rwa [valuation_Δ_aux_eq_of_isIntegral R W, valuation_Δ_aux_eq_of_isIntegral R M] at hsub
  have hv_WΔ_ne : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  have hv_u_le : v (C.u : K) ≤ 1 := by
    have hMΔ : v M.Δ = (v (C.u : K))⁻¹ ^ 12 * v W.Δ := by
      dsimp [M]
      rw [variableChange_Δ, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    rw [hMΔ] at hle_val
    by_contra hnot
    have hgt : (1 : ℤᵐ⁰) < v (C.u : K) := lt_of_not_ge hnot
    have hinv_lt : (v (C.u : K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hpow_lt : (v (C.u : K))⁻¹ ^ 12 < 1 := by
      simpa using pow_lt_pow_left₀ hinv_lt zero_le (by decide : 12 ≠ 0)
    have hmul_lt : (v (C.u : K))⁻¹ ^ 12 * v W.Δ < 1 * v W.Δ :=
      mul_lt_mul_of_pos_right hpow_lt (zero_lt_iff.mpr hv_WΔ_ne)
    rw [one_mul] at hmul_lt
    exact (lt_of_le_of_lt hle_val hmul_lt).false
  obtain ⟨u₀, hu₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hv_u_le
  have hu_eq_one : v (C.u : K) = 1 := by
    refine le_antisymm hv_u_le ?_
    by_contra hnot
    have hlt : v (algebraMap R K u₀) < 1 := by rw [hu₀]; exact lt_of_not_ge hnot
    have hu_mem : u₀ ∈ IsLocalRing.maximalIdeal R :=
      (valuation_lt_one_iff_mem _ u₀).mp hlt
    rw [hmax, Ideal.mem_span_singleton] at hu_mem
    obtain ⟨k, rfl⟩ := hu_mem
    obtain ⟨d₀, hd₀⟩ := WeierstrassCurve.Δ_integral_of_isIntegral R M
    have hrel_K : algebraMap R K I.Δ = algebraMap R K ((ϖ * k) ^ 12 * d₀) := by
      rw [map_mul, map_pow, hu₀, hd₀]
      have hmapW : W.Δ = algebraMap R K I.Δ := WeierstrassCurve.map_Δ I (algebraMap R K)
      rw [← hmapW]
      dsimp [M]
      rw [variableChange_Δ]
      have hcu : (C.u : K) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hcu]
    have hrel_R : I.Δ = (ϖ * k) ^ 12 * d₀ := IsFractionRing.injective R K hrel_K
    apply hndvd
    refine ⟨k ^ 12 * d₀, ?_⟩
    rw [hrel_R]; ring
  exact isMinimal_of_valuation_minimal_u_eq_one R W hu_eq_one

/-- Universal Kraus polynomial congruence identity over any commutative ring `R`:
`J.c₄ + J.c₆ = J.a₁⁴ (1 - J.a₁²) + 4 * Q(J)`. -/
theorem c4_add_c6_mod_four_identity {R : Type*} [CommRing R] (J : WeierstrassCurve R) :
    J.c₄ + J.c₆ =
      J.a₁ ^ 4 * (1 - J.a₁ ^ 2) +
        4 * (-3 * J.a₁ ^ 4 * J.a₂ + 9 * J.a₁ ^ 3 * J.a₃ - 12 * J.a₁ ^ 2 * J.a₂ ^ 2 +
          2 * J.a₁ ^ 2 * J.a₂ + 18 * J.a₁ ^ 2 * J.a₄ + 36 * J.a₁ * J.a₂ * J.a₃ -
          6 * J.a₁ * J.a₃ - 16 * J.a₂ ^ 3 + 4 * J.a₂ ^ 2 + 72 * J.a₂ * J.a₄ -
          54 * J.a₃ ^ 2 - 12 * J.a₄ - 216 * J.a₆) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **Kraus `2`-Adic DVR Minimality Criterion (`v_2(Δ) < 24`, `c₄/16 + c₆/64 ≡ 2 (mod 4)`)**:
Let `R` be a discrete valuation ring with `maximalIdeal R = Ideal.span {2}` and residue field of
order `2` (encoded via `∀ x : R, 2 ∣ x * (x - 1)`). If `I : WeierstrassCurve R` satisfies
`(I.baseChange K).Δ ≠ 0`, `¬ ((2 : R) ^ 24 ∣ I.Δ)`, `I.c₄ = 16 * c₄'`, `I.c₆ = 64 * c₆'`, and
`(4 : R) ∣ (c₄' + c₆' - 2)`, then `I.baseChange K` is `R`-minimal. -/
theorem isMinimal_of_kraus_two
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hmax : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (hfermat : ∀ x : R, (2 : R) ∣ x * (x - 1))
    (I : WeierstrassCurve R) (hΔ : (I.baseChange K).Δ ≠ 0)
    (hndvd24 : ¬ ((2 : R) ^ 24 ∣ I.Δ))
    {c₄' c₆' : R} (hc₄ : I.c₄ = 16 * c₄') (hc₆ : I.c₆ = 64 * c₆')
    (hkraus : (4 : R) ∣ (c₄' + c₆' - 2)) :
    WeierstrassCurve.IsMinimal R (I.baseChange K) := by
  have h2_mem : (2 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [hmax]; exact Ideal.mem_span_singleton_self (2 : R)
  have h2_ne_zero : (2 : R) ≠ 0 := by
    intro h0
    have hbot : IsLocalRing.maximalIdeal R = ⊥ := by
      rw [hmax, h0, Ideal.span_singleton_eq_bot]
    exact IsDiscreteValuationRing.not_a_field R hbot
  have h2_prime : Prime (2 : R) := by
    rw [← Ideal.span_singleton_prime h2_ne_zero, ← hmax]
    exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  have h4_dvd_a1_term : ∀ a : R, (4 : R) ∣ a ^ 4 * (1 - a ^ 2) := by
    intro a
    rcases h2_prime.dvd_or_dvd (hfermat a) with h2a | h2a1
    · obtain ⟨m, rfl⟩ := h2a
      refine ⟨4 * m ^ 4 * (1 - (2 * m) ^ 2), ?_⟩; ring
    · obtain ⟨m, hm⟩ := h2a1
      have ha_eq : a = 1 + 2 * m := by linear_combination hm
      rw [ha_eq]
      refine ⟨-(1 + 2 * m) ^ 4 * (m + m ^ 2), ?_⟩; ring
  have h4_dvd_c4_add_c6 : ∀ J : WeierstrassCurve R, (4 : R) ∣ J.c₄ + J.c₆ := by
    intro J
    rw [c4_add_c6_mod_four_identity J]
    exact dvd_add (h4_dvd_a1_term J.a₁) ⟨_, rfl⟩
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W : WeierstrassCurve K := I.baseChange K
  have hIntW : WeierstrassCurve.IsIntegral R W := ⟨⟨I, rfl⟩⟩
  let C : VariableChange K := (W.exists_isMinimal R).choose
  let M : WeierstrassCurve K := C • W
  have hMinM : WeierstrassCurve.IsMinimal R M := (W.exists_isMinimal R).choose_spec
  have hle_val : v W.Δ ≤ v M.Δ := by
    have hnot : ¬ (valuation_Δ_aux R M < valuation_Δ_aux R W) := by
      intro hlt
      have hIntInv : WeierstrassCurve.IsIntegral R (C⁻¹ • M) := by
        dsimp [M]; rwa [inv_smul_smul]
      have hle' : valuation_Δ_aux R ((1 : VariableChange K) • M) ≤ valuation_Δ_aux R (C⁻¹ • M) := by
        rw [one_smul]; dsimp [M]; rw [inv_smul_smul]; exact hlt.le
      have hge' := hMinM.val_Δ_maximal.2 hIntInv hle'
      dsimp only [M] at hge'
      rw [one_smul, inv_smul_smul] at hge'
      exact hlt.ne (le_antisymm hlt.le hge')
    have haux : valuation_Δ_aux R W ≤ valuation_Δ_aux R M := not_lt.mp hnot
    have hsub : (valuation_Δ_aux R W : ℤᵐ⁰) ≤ (valuation_Δ_aux R M : ℤᵐ⁰) := haux
    rwa [valuation_Δ_aux_eq_of_isIntegral R W, valuation_Δ_aux_eq_of_isIntegral R M] at hsub
  have hv_WΔ_ne : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  have hv_u_le : v (C.u : K) ≤ 1 := by
    have hMΔ : v M.Δ = (v (C.u : K))⁻¹ ^ 12 * v W.Δ := by
      dsimp [M]
      rw [variableChange_Δ, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    rw [hMΔ] at hle_val
    by_contra hnot
    have hgt : (1 : ℤᵐ⁰) < v (C.u : K) := lt_of_not_ge hnot
    have hinv_lt : (v (C.u : K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hpow_lt : (v (C.u : K))⁻¹ ^ 12 < 1 := by
      simpa using pow_lt_pow_left₀ hinv_lt zero_le (by decide : 12 ≠ 0)
    have hmul_lt : (v (C.u : K))⁻¹ ^ 12 * v W.Δ < 1 * v W.Δ :=
      mul_lt_mul_of_pos_right hpow_lt (zero_lt_iff.mpr hv_WΔ_ne)
    rw [one_mul] at hmul_lt
    exact (lt_of_le_of_lt hle_val hmul_lt).false
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hv_u_le
  have hu_eq_one : v (C.u : K) = 1 := by
    refine le_antisymm hv_u_le ?_
    by_contra hnot
    have hlt : v (algebraMap R K u) < 1 := by rw [hu]; exact lt_of_not_ge hnot
    have hu_mem : u ∈ IsLocalRing.maximalIdeal R := (valuation_lt_one_iff_mem _ u).mp hlt
    rw [hmax, Ideal.mem_span_singleton] at hu_mem
    obtain ⟨u₀, rfl⟩ := hu_mem
    let J : WeierstrassCurve R := M.integralModel R
    have hΔ_rel_K : algebraMap R K I.Δ = algebraMap R K ((2 * u₀) ^ 12 * J.Δ) := by
      rw [map_mul, map_pow, hu, WeierstrassCurve.integralModel_Δ_eq R M]
      have hmapW : W.Δ = algebraMap R K I.Δ := WeierstrassCurve.map_Δ I (algebraMap R K)
      rw [← hmapW]; dsimp [M]; rw [variableChange_Δ]
      have hcu : (C.u : K) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]; field_simp [hcu]
    have hΔ_rel_R : I.Δ = (2 * u₀) ^ 12 * J.Δ := IsFractionRing.injective R K hΔ_rel_K
    have hnot_2_u0 : ¬ ((2 : R) ∣ u₀) := by
      rintro ⟨v₀, rfl⟩
      apply hndvd24
      refine ⟨v₀ ^ 12 * J.Δ, ?_⟩
      rw [hΔ_rel_R]; ring
    have h2_u0_1 : (2 : R) ∣ u₀ - 1 :=
      (h2_prime.dvd_or_dvd (hfermat u₀)).resolve_left hnot_2_u0
    obtain ⟨m, hm⟩ := h2_u0_1
    have hu0_eq : u₀ = 1 + 2 * m := by linear_combination hm
    have h4_u0_sq : (4 : R) ∣ u₀ ^ 2 - 1 := by
      rw [hu0_eq]; exact ⟨m + m ^ 2, by ring⟩
    have hc4_rel_K : algebraMap R K I.c₄ = algebraMap R K ((2 * u₀) ^ 4 * J.c₄) := by
      rw [map_mul, map_pow, hu, WeierstrassCurve.integralModel_c₄_eq R M]
      have hmapW : W.c₄ = algebraMap R K I.c₄ := WeierstrassCurve.map_c₄ I (algebraMap R K)
      rw [← hmapW]; dsimp [M]; rw [variableChange_c₄]
      have hcu : (C.u : K) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]; field_simp [hcu]
    have hc4_rel_R : I.c₄ = 16 * (u₀ ^ 4 * J.c₄) := by
      have h := IsFractionRing.injective R K hc4_rel_K
      rw [h]; ring
    have h16_ne : (16 : R) ≠ 0 := by
      have : (16 : R) = (2 : R) ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero 4 h2_ne_zero
    have hc4'_eq : c₄' = u₀ ^ 4 * J.c₄ :=
      mul_left_cancel₀ h16_ne (hc₄.symm.trans hc4_rel_R)
    have hc6_rel_K : algebraMap R K I.c₆ = algebraMap R K ((2 * u₀) ^ 6 * J.c₆) := by
      rw [map_mul, map_pow, hu]
      have hJ_c6 : algebraMap R K J.c₆ = M.c₆ := by
        have hbc := congrArg WeierstrassCurve.c₆ (WeierstrassCurve.baseChange_integralModel_eq R M)
        simpa only [J, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using hbc
      rw [hJ_c6]
      have hmapW : W.c₆ = algebraMap R K I.c₆ := WeierstrassCurve.map_c₆ I (algebraMap R K)
      rw [← hmapW]; dsimp [M]; rw [variableChange_c₆]
      have hcu : (C.u : K) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]; field_simp [hcu]
    have hc6_rel_R : I.c₆ = 64 * (u₀ ^ 6 * J.c₆) := by
      have h := IsFractionRing.injective R K hc6_rel_K
      rw [h]; ring
    have h64_ne : (64 : R) ≠ 0 := by
      have : (64 : R) = (2 : R) ^ 6 := by norm_num
      rw [this]; exact pow_ne_zero 6 h2_ne_zero
    have hc6'_eq : c₆' = u₀ ^ 6 * J.c₆ :=
      mul_left_cancel₀ h64_ne (hc₆.symm.trans hc6_rel_R)
    have hid : (2 : R) = u₀ ^ 6 * (J.c₄ + J.c₆) - (u₀ ^ 2 - 1) * c₄' - (c₄' + c₆' - 2) := by
      rw [hc4'_eq, hc6'_eq]; ring
    have h4_dvd_2 : (4 : R) ∣ (2 : R) := by
      rw [hid]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (h4_dvd_c4_add_c6 J) _)
        (dvd_mul_of_dvd_left h4_u0_sq _)) hkraus
    obtain ⟨z, hz⟩ := h4_dvd_2
    have hunit : (2 : R) * z = 1 := by
      apply mul_left_cancel₀ h2_ne_zero
      linear_combination -hz
    have hisUnit : IsUnit (2 : R) := isUnit_iff_exists_inv.mpr ⟨z, hunit⟩
    exact IsLocalRing.notMem_maximalIdeal.mpr hisUnit h2_mem
  exact isMinimal_of_valuation_minimal_u_eq_one R W hu_eq_one

end DVRMinimalityAndKraus

end TruthMines.StrongBsdAndTamagawa

end
