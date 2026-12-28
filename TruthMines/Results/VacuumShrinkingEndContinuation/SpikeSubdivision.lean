module

public import TruthMines.Results.VacuumShrinkingEndContinuation.LowOrderClosure

/-!
# Global Logarithmic Moments and Adaptive Dyadic Spike Subdivision (`SpikeSubdivision.lean`)

Completes Stage I (Proof I of the blueprint) for `VacuumShrinkingEndContinuation`:

1. **Global Logarithmic Moments & Anchor Slices (`hasSmallLogDeformationAvg4_global_bounds`)**:
   From `HasSmallLogDeformationAvg4 dev R Φ ε` (`limsup_{r ↓ 0} ∫_r^R τ H(-τ)² dτ / log(R / r) < ε²`),
   extracts a finite solution constant `I₀ ≥ 0` giving:
   - `∫_r^R v H(-v)² dv ≤ I₀ + ε² log(R / r)` for **all** `r ∈ (0, R]`;
   - `∫_{t₁}^{t₂} H(s) ds ≤ I₀ / (4 ε) + 2 ε log(R / (-t₂))` for **all** `-R ≤ t₁ ≤ t₂ < 0`;
   - cumulative dyadic second-moment bounds `∑_{j ≤ m} M_j² ≤ 4 I₀ + 4 ε² (m + 2) log 2`;
   - arbitrarily late low-deformation slices `a ∈ (0, r₁)` with `a H(-a) ≤ ε`.
2. **Adaptive Dyadic Spike Subdivision (`exists_eps_low_order_commuted_energy_bounds`)**:
   Subdivides each dyadic slab `[-τ_m, -τ_{m+1}]` (`τ_m ∈ [d_m, (5/4) d_m]`, `d_m = R / 2^{m+1}`)
   into `N_m = 100 + ⌈100 M_m² / η²⌉` sub-slabs with low-deformation interior cut points and
   iterates `sliceCurvEnergy4_one_short_slab_le` **(4)** to establish
   `w₀(t) ≤ C_sol (R / (-t))^δ` and `w₁(t) ≤ C_sol (-t)⁻¹ (R / (-t))^{2δ}` at **every**
   `t ∈ [-R, 0)`, without requiring uniform smallness of `(-t) H(t)` on every dyadic interval.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TruthMines.VacuumTrappedSurfaces
open scoped Matrix ContDiff

namespace TruthMines.VacuumShrinkingEndContinuation

/-! ### 1. Elementary Calculus, Compact-Interval Minima, and Interval Chains -/

/-- A continuous function on a nonempty closed interval `[a, b]` attains a point `c ∈ [a, b]`
where `(b - a) * f c ≤ ∫ x in a..b, f x` (and `∀ x ∈ [a, b], f c ≤ f x`). -/
lemma exists_min_mul_le_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, f c ≤ f x) ∧ (b - a) * f c ≤ ∫ x in a..b, f x := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn hne hf
  have hmin : ∀ x ∈ Icc a b, f c ≤ f x := fun x hx => hc_min hx
  refine ⟨c, hc_mem, hmin, ?_⟩
  have hmono := intervalIntegral.integral_mono_on hab
    ((continuousOn_const (c := f c)).intervalIntegrable (μ := volume))
    ((hf.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable (μ := volume)) hmin
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono

/-- Direct FTC evaluation `∫ v in a..b, v⁻¹ = log(b / a)` for `0 < a ≤ b`. -/
lemma intervalIntegral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ v in a..b, v⁻¹) = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have huIcc : ∀ v ∈ Set.uIcc a b, 0 < v := by
    rw [Set.uIcc_of_le hab]
    exact fun v hv => lt_of_lt_of_le ha hv.1
  have hderiv : ∀ v ∈ Set.uIcc a b, HasDerivAt Real.log v⁻¹ v :=
    fun v hv => Real.hasDerivAt_log (huIcc v hv).ne'
  have hint : IntervalIntegrable (fun v : ℝ => v⁻¹) volume a b :=
    (continuousOn_id.inv₀ fun v hv => (huIcc v hv).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div hb.ne' ha.ne']

/-- Reflection identity `∫ v in a..b, g (-v) = ∫ s in (-b)..(-a), g s` for `a ≤ b` and
`g` continuous on `[-b, -a]`, proved directly via clamped FTC. -/
lemma intervalIntegral_comp_neg_eq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc (-b) (-a))) :
    (∫ v in a..b, g (-v)) = ∫ s in (-b)..(-a), g s := by
  let clampS : ℝ → ℝ := fun s => max (-b) (min (-a) s)
  have hclamp_cont : Continuous clampS :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clampS s ∈ Icc (-b) (-a) := fun s =>
    ⟨le_max_left _ _, max_le (neg_le_neg hab) (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Icc (-b) (-a), clampS s = s := fun s hs => by
    dsimp [clampS]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let g_ext : ℝ → ℝ := fun s => g (clampS s)
  have hg_ext_cont : Continuous g_ext := hg.comp_continuous hclamp_cont hclamp_mem
  let G : ℝ → ℝ := fun u => ∫ s in (-b)..u, g_ext s
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (g_ext u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable (-b) u)
      (hg_ext_cont.stronglyMeasurableAtFilter volume (nhds u)) hg_ext_cont.continuousAt
  let F : ℝ → ℝ := fun v => - G (-v)
  have hF_deriv : ∀ v ∈ Set.uIcc a b, HasDerivAt F (g (-v)) v := by
    rw [Set.uIcc_of_le hab]
    intro v hv
    have hnv : -v ∈ Icc (-b) (-a) := ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩
    have hd1 : HasDerivAt (fun x : ℝ => -x) (-1) v := (hasDerivAt_id v).neg
    have hd2 : HasDerivAt G (g (-v)) (-v) := by
      have h := hG_deriv (-v)
      dsimp [g_ext] at h
      rwa [hclamp_id (-v) hnv] at h
    have hcomp : HasDerivAt F (-(g (-v) * -1)) v := (hd2.comp v hd1).neg
    simpa using hcomp
  have hint_neg : IntervalIntegrable (fun v : ℝ => g (-v)) volume a b := by
    have hc : ContinuousOn (fun v : ℝ => g (-v)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hg.comp continuous_neg.continuousOn fun v hv => ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_neg]
  dsimp [F, G]
  rw [intervalIntegral.integral_same]
  have hcongr : (∫ s in (-b)..(-a), g_ext s) = ∫ s in (-b)..(-a), g s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (neg_le_neg hab)] at hs
    dsimp [g_ext]; rw [hclamp_id s hs]
  linarith

/-- Covering of `[f 0, f N]` by adjacent subintervals `[f k, f (k + 1)]` when `f` is monotone
on `0, ..., N` (`1 ≤ N`). -/
lemma exists_mem_Icc_of_monotone_chain {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hmono : ∀ k < N, f k ≤ f (k + 1)) {t : ℝ} (ht0 : f 0 ≤ t) (htN : t ≤ f N) :
    ∃ k < N, t ∈ Icc (f k) (f (k + 1)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, Nat.zero_lt_one, ht0, htN⟩
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      by_cases htn : t ≤ f n
      · obtain ⟨k, hk, hmem⟩ := ih hn1 (fun k hk => hmono k (Nat.lt_succ_of_lt hk)) htn
        exact ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
      · exact ⟨n, Nat.lt_succ_self n, (lt_of_not_ge htn).le, htN⟩

/-- Quadratic absorption into an exponential: for `c > 0` and `x ≥ 0`,
`x ^ 2 ≤ (4 / c ^ 2) * exp (c * x)`. -/
lemma sq_le_four_div_sq_mul_exp {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 ≤ (4 / c ^ 2) * Real.exp (c * x) := by
  have hhalf : (c / 2) * x ≤ Real.exp ((c / 2) * x) := by
    linarith [Real.add_one_le_exp ((c / 2) * x)]
  have hsq : ((c / 2) * x) ^ 2 ≤ (Real.exp ((c / 2) * x)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hhalf 2
  have hexp_sq : (Real.exp ((c / 2) * x)) ^ 2 = Real.exp (c * x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_sq] at hsq
  have hc2_pos : 0 < c ^ 2 / 4 := by positivity
  have h1 : (c ^ 2 / 4) * x ^ 2 ≤ Real.exp (c * x) := by
    linarith [show ((c / 2) * x) ^ 2 = (c ^ 2 / 4) * x ^ 2 by ring]
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / c ^ 2)
  have hcancel : (4 / c ^ 2) * ((c ^ 2 / 4) * x ^ 2) = x ^ 2 := by
    field_simp [hc.ne']
  rwa [hcancel] at hm

/-! ### 2. Dyadic Scales, Global Logarithmic Moments, and Late Anchor Slices -/

/-- Dyadic time-to-tip scale `d_m = R / 2 ^ (m + 1)` (`m ∈ ℕ`). -/
def dyadicScale4 (R : ℝ) (m : ℕ) : ℝ :=
  R / (2 : ℝ) ^ (m + 1)

/-- Dyadic dimensionless second moment
`M_m² = d_m ∫_{-2 d_m}^{-d_m / 2} H(s)² ds` on `[-2 d_m, -d_m / 2] ⊆ [-R, 0)`. -/
def dyadicDeformSq4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R : ℝ) (Φ : SpacetimePt4 → M) (m : ℕ) : ℝ :=
  dyadicScale4 R m *
    ∫ s in (-2 * dyadicScale4 R m)..(-(dyadicScale4 R m / 2)),
      (windowDeformationMax4 dev Φ s) ^ 2

lemma dyadicScale4_pos {R : ℝ} (hR : 0 < R) (m : ℕ) : 0 < dyadicScale4 R m := by
  unfold dyadicScale4
  positivity

lemma dyadicScale4_succ (R : ℝ) (m : ℕ) :
    dyadicScale4 R (m + 1) = dyadicScale4 R m / 2 := by
  unfold dyadicScale4
  rw [pow_succ]
  ring

lemma two_mul_dyadicScale4_le {R : ℝ} (hR : 0 < R) (m : ℕ) :
    2 * dyadicScale4 R m ≤ R := by
  unfold dyadicScale4
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  have heq : 2 * (R / (2 : ℝ) ^ (m + 1)) = R / (2 : ℝ) ^ m := by
    rw [pow_succ']
    field_simp [hpow_ne]
  rw [heq]
  exact div_le_self hR.le h1

lemma dyadicDeformSq4_nonneg {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R)
    {Φ : SpacetimePt4 → M} (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (m : ℕ) :
    0 ≤ dyadicDeformSq4 dev R Φ m := by
  unfold dyadicDeformSq4
  have hd : 0 < dyadicScale4 R m := dyadicScale4_pos hR m
  refine mul_nonneg hd.le (intervalIntegral.integral_nonneg (by linarith) fun s _ => sq_nonneg _)

/-- **Global Logarithmic Moments, Integrating-Factor Bound, Dyadic Sum & Late Anchor Slices**:
Under `HasSmallLogDeformationAvg4 dev R Φ ε` (`R > 0`, `ε > 0`), there exists a finite solution
constant `I₀ ≥ 0` such that:
1. `∫_r^R v H(-v)² dv ≤ I₀ + ε² log(R / r)` for **every** `r ∈ (0, R]`;
2. `∫_{t₁}^{t₂} H(s) ds ≤ I₀ / (4 ε) + 2 ε log(R / (-t₂))` for **every** `-R ≤ t₁ ≤ t₂ < 0`;
3. `∑_{j ∈ range (m + 1)} dyadicDeformSq4 dev R Φ j ≤ 4 * I₀ + 4 * ε ^ 2 * ((m : ℝ) + 2) * log 2`
   for **every** `m : ℕ`;
4. for **every** `r₁ ∈ (0, R]`, there exists a late anchor scale `a ∈ (0, r₁)` with
   `a * windowDeformationMax4 dev Φ (-a) ≤ ε`. -/
theorem hasSmallLogDeformationAvg4_global_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hsmall : HasSmallLogDeformationAvg4 dev R Φ ε) :
    ∃ I₀ : ℝ, 0 ≤ I₀ ∧
      (∀ r : ℝ, 0 < r → r ≤ R →
        (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
          I₀ + ε ^ 2 * Real.log (R / r)) ∧
      (∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
        (∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
          I₀ / (4 * ε) + 2 * ε * Real.log (R / (-t₂))) ∧
      (∀ m : ℕ,
        (∑ j ∈ Finset.range (m + 1), dyadicDeformSq4 dev R Φ j) ≤
          4 * I₀ + 4 * ε ^ 2 * ((m : ℝ) + 2) * Real.log 2) ∧
      (∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ R →
        ∃ a : ℝ, 0 < a ∧ a < r₁ ∧ a * windowDeformationMax4 dev Φ (-a) ≤ ε) := by
  obtain ⟨θ, hθ_lt, r₀, hr₀_pos, hr₀_le, hbound⟩ := hsmall
  let r_star : ℝ := r₀ / 2
  have hr_star_pos : 0 < r_star := half_pos hr₀_pos
  have hr_star_lt_r₀ : r_star < r₀ := half_lt_self hr₀_pos
  have hr_star_le_R : r_star ≤ R := le_trans hr_star_lt_r₀.le hr₀_le
  let f_mom : ℝ → ℝ := fun v => v * (windowDeformationMax4 dev Φ (-v)) ^ 2
  have hf_mom_cont : ∀ r : ℝ, 0 < r → r ≤ R → ContinuousOn f_mom (Icc r R) := by
    intro r hr_pos hr_le
    obtain ⟨hH_c, _, _⟩ := continuousOn_windowDeformationMax4 dev W hr_pos hr_le
    have hneg_c : ContinuousOn (fun v : ℝ => windowDeformationMax4 dev Φ (-v)) (Icc r R) :=
      hH_c.comp continuous_neg.continuousOn fun v hv => ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩
    exact continuousOn_id.mul (hneg_c.pow 2)
  have hf_mom_nn : ∀ v : ℝ, 0 ≤ v → 0 ≤ f_mom v :=
    fun v hv => mul_nonneg hv (sq_nonneg _)
  let I₀ : ℝ := ∫ v in r_star..R, f_mom v
  have hI₀_nn : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg hr_star_le_R fun v hv => hf_mom_nn v (le_trans hr_star_pos.le hv.1)
  -- (1) Global logarithmic second moment for all `r ∈ (0, R]`.
  have hmom_global : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ v in r..R, f_mom v) ≤ I₀ + ε ^ 2 * Real.log (R / r) := by
    intro r hr_pos hr_le
    have hdiv_ge1 : 1 ≤ R / r := (one_le_div hr_pos).mpr hr_le
    have hlog_nn : 0 ≤ Real.log (R / r) := Real.log_nonneg hdiv_ge1
    by_cases hcase : r < r_star
    · have h1 := hbound r hr_pos (lt_trans hcase hr_star_lt_r₀)
      have h2 : θ * Real.log (R / r) ≤ ε ^ 2 * Real.log (R / r) :=
        mul_le_mul_of_nonneg_right hθ_lt.le hlog_nn
      change (∫ v in r..R, f_mom v) ≤ _ at h1 ⊢
      linarith
    · have hge : r_star ≤ r := le_of_not_gt hcase
      have hc_full := hf_mom_cont r_star hr_star_pos hr_star_le_R
      have hi1 : IntervalIntegrable f_mom volume r_star r :=
        (hc_full.mono (by rw [Set.uIcc_of_le hge]; exact fun v hv =>
          ⟨hv.1, le_trans hv.2 hr_le⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable f_mom volume r R :=
        (hc_full.mono (by rw [Set.uIcc_of_le hr_le]; exact fun v hv =>
          ⟨le_trans hge hv.1, hv.2⟩)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hleft_nn : 0 ≤ ∫ v in r_star..r, f_mom v :=
        intervalIntegral.integral_nonneg hge fun v hv =>
          hf_mom_nn v (le_trans hr_star_pos.le hv.1)
      have hextra : 0 ≤ ε ^ 2 * Real.log (R / r) := mul_nonneg (sq_nonneg ε) hlog_nn
      dsimp [I₀] at hadd ⊢
      linarith
  -- (2) Global `L¹` deformation integral for all `-R ≤ t₁ ≤ t₂ < 0`.
  have hL1_global : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      (∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        I₀ / (4 * ε) + 2 * ε * Real.log (R / (-t₂)) := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    let r : ℝ := -t₂
    have hr_pos : 0 < r := neg_pos.mpr ht₂
    have hr_le : r ≤ R := by linarith
    obtain ⟨hH_c, hH_nn, _⟩ := continuousOn_windowDeformationMax4 dev W hr_pos hr_le
    have hsub_full : (∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        ∫ s in (-R)..(-r), windowDeformationMax4 dev Φ s := by
      have hnr : -r = t₂ := neg_neg t₂
      rw [hnr]
      have hH_c' : ContinuousOn (windowDeformationMax4 dev Φ) (Icc (-R) t₂) := by
        simpa [r] using hH_c
      have hi1 : IntervalIntegrable (windowDeformationMax4 dev Φ) volume (-R) t₁ :=
        (hH_c'.mono (by rw [Set.uIcc_of_le ht₁]; exact fun s hs =>
          ⟨hs.1, le_trans hs.2 ht₁₂⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (windowDeformationMax4 dev Φ) volume t₁ t₂ :=
        (hH_c'.mono (by rw [Set.uIcc_of_le ht₁₂]; exact fun s hs =>
          ⟨le_trans ht₁ hs.1, hs.2⟩)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hleft_nn : 0 ≤ ∫ s in (-R)..t₁, windowDeformationMax4 dev Φ s :=
        intervalIntegral.integral_nonneg ht₁ fun s hs =>
          hH_nn s ⟨hs.1, by simpa [r] using le_trans hs.2 ht₁₂⟩
      linarith
    have hrefl := (intervalIntegral_comp_neg_eq hr_le hH_c).symm
    rw [hrefl] at hsub_full
    have hc_f : ContinuousOn (fun v : ℝ => (Real.sqrt v)⁻¹) (Icc r R) :=
      (continuousOn_id.sqrt).inv₀ fun v hv =>
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hr_pos hv.1))
    have hc_g : ContinuousOn (fun v : ℝ => Real.sqrt v * windowDeformationMax4 dev Φ (-v))
        (Icc r R) :=
      continuousOn_id.sqrt.mul
        (hH_c.comp continuous_neg.continuousOn fun v hv => ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩)
    have hcs := interval_cauchy_schwarz hr_le hc_f hc_g
    have hcongr_lhs : (∫ v in r..R, (Real.sqrt v)⁻¹ * (Real.sqrt v * windowDeformationMax4 dev Φ (-v))) =
        ∫ v in r..R, windowDeformationMax4 dev Φ (-v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hr_le] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hr_pos hv.1
      have hrt_ne : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
      rw [← mul_assoc, inv_mul_cancel₀ hrt_ne, one_mul]
    have hcongr_f2 : (∫ v in r..R, ((Real.sqrt v)⁻¹) ^ 2) = Real.log (R / r) := by
      rw [← intervalIntegral_inv_eq_log_div hr_pos hr_le]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hr_le] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hr_pos hv.1
      rw [inv_pow, Real.sq_sqrt hv_pos.le]
    have hcongr_g2 : (∫ v in r..R, (Real.sqrt v * windowDeformationMax4 dev Φ (-v)) ^ 2) =
        ∫ v in r..R, f_mom v := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hr_le] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hr_pos hv.1
      dsimp [f_mom]
      rw [mul_pow, Real.sq_sqrt hv_pos.le]
    rw [hcongr_lhs, hcongr_f2, hcongr_g2] at hcs
    let L : ℝ := Real.log (R / r)
    let J : ℝ := ∫ v in r..R, f_mom v
    have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hr_pos).mpr hr_le)
    have hJ_nn : 0 ≤ J :=
      intervalIntegral.integral_nonneg hr_le fun v hv =>
        hf_mom_nn v (le_trans hr_pos.le hv.1)
    have hJ_le : J ≤ I₀ + ε ^ 2 * L := hmom_global r hr_pos hr_le
    let a : ℝ := Real.sqrt L
    let b : ℝ := Real.sqrt J
    have ha2 : a ^ 2 = L := Real.sq_sqrt hL_nn
    have hb2 : b ^ 2 = J := Real.sq_sqrt hJ_nn
    have hamgm : 4 * ε * (a * b) ≤ I₀ + 8 * ε ^ 2 * L := by
      have hsq : 0 ≤ (2 * ε * a - b) ^ 2 := sq_nonneg _
      have hexp : 4 * ε * (a * b) ≤ 4 * ε ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
      rw [ha2, hb2] at hexp
      nlinarith [mul_nonneg (sq_nonneg ε) hL_nn]
    have hab_le : a * b ≤ I₀ / (4 * ε) + 2 * ε * L := by
      have h4ε : 0 < 4 * ε := by positivity
      have hm := (le_div_iff₀' h4ε).mpr hamgm
      have hsplit : (I₀ + 8 * ε ^ 2 * L) / (4 * ε) = I₀ / (4 * ε) + 2 * ε * L := by
        field_simp [hε.ne']
        ring
      linarith
    exact le_trans hsub_full (le_trans hcs hab_le)
  -- (3) Cumulative dyadic second-moment sum for all `m : ℕ`.
  have hdyadic_sum : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), dyadicDeformSq4 dev R Φ j) ≤
        4 * I₀ + 4 * ε ^ 2 * ((m : ℝ) + 2) * Real.log 2 := by
    have hpt_dyad : ∀ j : ℕ,
        dyadicDeformSq4 dev R Φ j ≤
          2 * (∫ v in dyadicScale4 R (j + 1)..dyadicScale4 R j, f_mom v) +
          2 * (∫ v in dyadicScale4 R j..(2 * dyadicScale4 R j), f_mom v) := by
      intro j
      let dj := dyadicScale4 R j
      have hdj_pos : 0 < dj := dyadicScale4_pos hR j
      have h2dj_le : 2 * dj ≤ R := two_mul_dyadicScale4_le hR j
      have hhalf_pos : 0 < dj / 2 := half_pos hdj_pos
      have hhalf_le : dj / 2 ≤ 2 * dj := by linarith
      obtain ⟨hH_c, _, _⟩ := continuousOn_windowDeformationMax4 dev W hhalf_pos
        (le_trans hhalf_le h2dj_le)
      have hH2_c : ContinuousOn (fun s : ℝ => (windowDeformationMax4 dev Φ s) ^ 2)
          (Icc (-(2 * dj)) (-(dj / 2))) :=
        (hH_c.pow 2).mono fun s hs => ⟨le_trans (neg_le_neg h2dj_le) hs.1, hs.2⟩
      have hrefl := (intervalIntegral_comp_neg_eq hhalf_le hH2_c).symm
      have heq_m : dyadicDeformSq4 dev R Φ j =
          ∫ v in (dj / 2)..(2 * dj), dj * (windowDeformationMax4 dev Φ (-v)) ^ 2 := by
        unfold dyadicDeformSq4
        change dj * ∫ s in (-2 * dj)..(-(dj / 2)), (windowDeformationMax4 dev Φ s) ^ 2 = _
        have hneg2 : -2 * dj = -(2 * dj) := by ring
        rw [hneg2, hrefl, ← intervalIntegral.integral_const_mul]
      rw [heq_m]
      have hH_neg_c : ContinuousOn (fun v : ℝ => (windowDeformationMax4 dev Φ (-v)) ^ 2)
          (Icc (dj / 2) (2 * dj)) :=
        hH2_c.comp continuous_neg.continuousOn fun v hv => ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩
      have hmono := intervalIntegral.integral_mono_on hhalf_le
        (((continuousOn_const (c := dj)).mul hH_neg_c).mono
          (by rw [Set.uIcc_of_le hhalf_le])).intervalIntegrable
        (((continuousOn_const (c := (2 : ℝ))).mul (hf_mom_cont (dj / 2) hhalf_pos
          (le_trans hhalf_le h2dj_le))).mono
          (by rw [Set.uIcc_of_le hhalf_le]; exact fun v hv =>
            ⟨hv.1, le_trans hv.2 h2dj_le⟩) |>.intervalIntegrable (μ := volume))
        (fun v hv => by
          dsimp [f_mom]
          have h2v : dj ≤ 2 * v := by linarith [hv.1]
          have hsq_nn : 0 ≤ (windowDeformationMax4 dev Φ (-v)) ^ 2 := sq_nonneg _
          have hm := mul_le_mul_of_nonneg_right h2v hsq_nn
          linarith [show (2 * v) * (windowDeformationMax4 dev Φ (-v)) ^ 2 =
            2 * (v * (windowDeformationMax4 dev Φ (-v)) ^ 2) by ring])
      dsimp only [Pi.mul_apply] at hmono
      rw [intervalIntegral.integral_const_mul (2 : ℝ)] at hmono
      have hd_succ : dj / 2 = dyadicScale4 R (j + 1) := (dyadicScale4_succ R j).symm
      rw [hd_succ] at hmono
      have hc_big := hf_mom_cont (dyadicScale4 R (j + 1))
        (dyadicScale4_pos hR (j + 1)) (le_trans (by rw [← hd_succ]; exact hhalf_le) h2dj_le)
      have hle1 : dyadicScale4 R (j + 1) ≤ dj := by rw [← hd_succ]; linarith
      have hle2 : dj ≤ 2 * dj := by linarith
      have hi_a : IntervalIntegrable f_mom volume (dyadicScale4 R (j + 1)) dj :=
        (hc_big.mono (by rw [Set.uIcc_of_le hle1]; exact fun v hv =>
          ⟨hv.1, le_trans hv.2 (le_trans hle2 h2dj_le)⟩)).intervalIntegrable
      have hi_b : IntervalIntegrable f_mom volume dj (2 * dj) :=
        (hc_big.mono (by rw [Set.uIcc_of_le hle2]; exact fun v hv =>
          ⟨le_trans hle1 hv.1, le_trans hv.2 h2dj_le⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b] at hmono
      rw [hd_succ]
      dsimp [dj] at hmono ⊢
      linarith
    -- Telescope both sums over `j ∈ range (m + 1)`.
    have htel1 : ∀ m : ℕ,
        (∑ j ∈ Finset.range (m + 1),
          ∫ v in dyadicScale4 R (j + 1)..dyadicScale4 R j, f_mom v) =
        ∫ v in dyadicScale4 R (m + 1)..dyadicScale4 R 0, f_mom v := by
      intro m
      induction m with
      | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hle_a : dyadicScale4 R (k + 2) ≤ dyadicScale4 R (k + 1) := by
          rw [dyadicScale4_succ]; linarith [dyadicScale4_pos hR (k + 1)]
        have hle_b : dyadicScale4 R (k + 1) ≤ dyadicScale4 R 0 := by
          unfold dyadicScale4
          exact div_le_div_of_nonneg_left hR.le (by norm_num)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        have hd0_le : dyadicScale4 R 0 ≤ R := by
          unfold dyadicScale4; norm_num; linarith
        have hc := hf_mom_cont (dyadicScale4 R (k + 2)) (dyadicScale4_pos hR (k + 2))
          (le_trans hle_a (le_trans hle_b hd0_le))
        have hi_a : IntervalIntegrable f_mom volume (dyadicScale4 R (k + 2)) (dyadicScale4 R (k + 1)) :=
          (hc.mono (by rw [Set.uIcc_of_le hle_a]; exact fun v hv =>
            ⟨hv.1, le_trans hv.2 (le_trans hle_b hd0_le)⟩)).intervalIntegrable
        have hi_b : IntervalIntegrable f_mom volume (dyadicScale4 R (k + 1)) (dyadicScale4 R 0) :=
          (hc.mono (by rw [Set.uIcc_of_le hle_b]; exact fun v hv =>
            ⟨le_trans hle_a hv.1, le_trans hv.2 hd0_le⟩)).intervalIntegrable
        linarith [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
    have htel2 : ∀ m : ℕ,
        (∑ j ∈ Finset.range (m + 1),
          ∫ v in dyadicScale4 R j..(2 * dyadicScale4 R j), f_mom v) =
        ∫ v in dyadicScale4 R m..R, f_mom v := by
      intro m
      induction m with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton]
        have h2d0 : 2 * dyadicScale4 R 0 = R := by unfold dyadicScale4; ring
        rw [h2d0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h2dk : 2 * dyadicScale4 R (k + 1) = dyadicScale4 R k := by
          rw [dyadicScale4_succ]; ring
        rw [h2dk]
        have hle_a : dyadicScale4 R (k + 1) ≤ dyadicScale4 R k := by
          rw [dyadicScale4_succ]; linarith [dyadicScale4_pos hR k]
        have hle_b : dyadicScale4 R k ≤ R :=
          le_trans (by linarith [dyadicScale4_pos hR k]) (two_mul_dyadicScale4_le hR k)
        have hc := hf_mom_cont (dyadicScale4 R (k + 1)) (dyadicScale4_pos hR (k + 1))
          (le_trans hle_a hle_b)
        have hi_a : IntervalIntegrable f_mom volume (dyadicScale4 R (k + 1)) (dyadicScale4 R k) :=
          (hc.mono (by rw [Set.uIcc_of_le hle_a]; exact fun v hv =>
            ⟨hv.1, le_trans hv.2 hle_b⟩)).intervalIntegrable
        have hi_b : IntervalIntegrable f_mom volume (dyadicScale4 R k) R :=
          (hc.mono (by rw [Set.uIcc_of_le hle_b]; exact fun v hv =>
            ⟨le_trans hle_a hv.1, hv.2⟩)).intervalIntegrable
        linarith [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
    intro m
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (m + 1)) => hpt_dyad j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel1 m, htel2 m] at hsum_le
    have hd_pos : 0 < dyadicScale4 R (m + 1) := dyadicScale4_pos hR (m + 1)
    have hd0_le_R : dyadicScale4 R 0 ≤ R := by unfold dyadicScale4; norm_num; linarith
    have hdm1_le_d0 : dyadicScale4 R (m + 1) ≤ dyadicScale4 R 0 := by
      unfold dyadicScale4
      exact div_le_div_of_nonneg_left hR.le (by norm_num)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    have hdm1_le_dm : dyadicScale4 R (m + 1) ≤ dyadicScale4 R m := by
      rw [dyadicScale4_succ]; linarith [dyadicScale4_pos hR m]
    have hdm_le_R : dyadicScale4 R m ≤ R :=
      le_trans (by linarith [dyadicScale4_pos hR m]) (two_mul_dyadicScale4_le hR m)
    have hdm1_le_R : dyadicScale4 R (m + 1) ≤ R := le_trans hdm1_le_dm hdm_le_R
    have hc := hf_mom_cont (dyadicScale4 R (m + 1)) hd_pos hdm1_le_R
    have hsub1 : (∫ v in dyadicScale4 R (m + 1)..dyadicScale4 R 0, f_mom v) ≤
        ∫ v in dyadicScale4 R (m + 1)..R, f_mom v := by
      have hi_a : IntervalIntegrable f_mom volume (dyadicScale4 R (m + 1)) (dyadicScale4 R 0) :=
        (hc.mono (by rw [Set.uIcc_of_le hdm1_le_d0]; exact fun v hv =>
          ⟨hv.1, le_trans hv.2 hd0_le_R⟩)).intervalIntegrable
      have hi_b : IntervalIntegrable f_mom volume (dyadicScale4 R 0) R :=
        (hc.mono (by rw [Set.uIcc_of_le hd0_le_R]; exact fun v hv =>
          ⟨le_trans hdm1_le_d0 hv.1, hv.2⟩)).intervalIntegrable
      have hnn : 0 ≤ ∫ v in dyadicScale4 R 0..R, f_mom v :=
        intervalIntegral.integral_nonneg hd0_le_R fun v hv =>
          hf_mom_nn v (le_trans (dyadicScale4_pos hR 0).le hv.1)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
    have hsub2 : (∫ v in dyadicScale4 R m..R, f_mom v) ≤
        ∫ v in dyadicScale4 R (m + 1)..R, f_mom v := by
      have hi_a : IntervalIntegrable f_mom volume (dyadicScale4 R (m + 1)) (dyadicScale4 R m) :=
        (hc.mono (by rw [Set.uIcc_of_le hdm1_le_dm]; exact fun v hv =>
          ⟨hv.1, le_trans hv.2 hdm_le_R⟩)).intervalIntegrable
      have hi_b : IntervalIntegrable f_mom volume (dyadicScale4 R m) R :=
        (hc.mono (by rw [Set.uIcc_of_le hdm_le_R]; exact fun v hv =>
          ⟨le_trans hdm1_le_dm hv.1, hv.2⟩)).intervalIntegrable
      have hnn : 0 ≤ ∫ v in dyadicScale4 R (m + 1)..dyadicScale4 R m, f_mom v :=
        intervalIntegral.integral_nonneg hdm1_le_dm fun v hv =>
          hf_mom_nn v (le_trans hd_pos.le hv.1)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
    have h4 : (∑ j ∈ Finset.range (m + 1), dyadicDeformSq4 dev R Φ j) ≤
        4 * ∫ v in dyadicScale4 R (m + 1)..R, f_mom v := by linarith
    have hmom_m := hmom_global (dyadicScale4 R (m + 1)) hd_pos hdm1_le_R
    have hratio : R / dyadicScale4 R (m + 1) = (2 : ℝ) ^ (m + 2) := by
      unfold dyadicScale4
      have hpow_ne : ((2 : ℝ) ^ (m + 1 + 1)) ≠ 0 := by positivity
      field_simp [hR.ne', hpow_ne]
    rw [hratio, Real.log_pow] at hmom_m
    push_cast at hmom_m
    linarith [show 4 * (I₀ + ε ^ 2 * (((m : ℝ) + 1 + 1) * Real.log 2)) =
      4 * I₀ + 4 * ε ^ 2 * ((m : ℝ) + 2) * Real.log 2 by ring]
  -- (4) Arbitrarily late low-deformation anchor slices `a H(-a) ≤ ε`.
  have hanchor : ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ R →
      ∃ a : ℝ, 0 < a ∧ a < r₁ ∧ a * windowDeformationMax4 dev Φ (-a) ≤ ε := by
    intro r₁ hr₁_pos hr₁_le
    -- First note `0 ≤ θ` by testing `hbound` at `r_star = r₀ / 2 < r₀ ≤ R`.
    have hθ_nn : 0 ≤ θ := by
      have hb0 := hbound r_star hr_star_pos hr_star_lt_r₀
      have hdiv_gt : 1 < R / r_star := (one_lt_div hr_star_pos).mpr
        (lt_of_lt_of_le hr_star_lt_r₀ hr₀_le)
      have hlog_pos : 0 < Real.log (R / r_star) := Real.log_pos hdiv_gt
      have hint_nn : 0 ≤ ∫ v in r_star..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2 := hI₀_nn
      exact nonneg_of_mul_nonneg_left (le_trans hint_nn hb0) hlog_pos
    let b : ℝ := min (r₁ / 2) (r₀ / 2)
    have hb_pos : 0 < b := lt_min (half_pos hr₁_pos) (half_pos hr₀_pos)
    have hb_lt_r₁ : b < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
    have hb_lt_r₀ : b < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
    have hb_lt_R : b < R := lt_of_lt_of_le hb_lt_r₁ hr₁_le
    have hgap_pos : 0 < ε ^ 2 - θ := sub_pos.mpr hθ_lt
    have hlogRb_pos : 0 < Real.log (R / b) := Real.log_pos ((one_lt_div hb_pos).mpr hb_lt_R)
    let L : ℝ := (ε ^ 2 * Real.log (R / b) + 1) / (ε ^ 2 - θ)
    have hL_gt_logRb : Real.log (R / b) < L := by
      rw [lt_div_iff₀ hgap_pos]
      nlinarith [mul_nonneg hθ_nn hlogRb_pos.le]
    have hL_pos : 0 < L := lt_trans hlogRb_pos hL_gt_logRb
    let r : ℝ := R * Real.exp (-L)
    have hr_pos : 0 < r := mul_pos hR (Real.exp_pos _)
    have hr_lt_b : r < b := by
      have hexp_lt : Real.exp (-L) < Real.exp (-Real.log (R / b)) :=
        Real.exp_lt_exp.mpr (neg_lt_neg hL_gt_logRb)
      have hcalc : R * Real.exp (-Real.log (R / b)) = b := by
        rw [Real.exp_neg, Real.exp_log (div_pos hR hb_pos)]
        field_simp [hR.ne', hb_pos.ne']
      calc r = R * Real.exp (-L) := rfl
        _ < R * Real.exp (-Real.log (R / b)) := mul_lt_mul_of_pos_left hexp_lt hR
        _ = b := hcalc
    have hr_lt_r₀ : r < r₀ := lt_trans hr_lt_b hb_lt_r₀
    have hr_le_R : r ≤ R := le_trans hr_lt_b.le hb_lt_R.le
    by_contra hno
    have hno' : ∀ a : ℝ, 0 < a → a < r₁ → ε < a * windowDeformationMax4 dev Φ (-a) := by
      intro a ha1 ha2
      exact lt_of_not_ge fun hle => hno ⟨a, ha1, ha2, hle⟩
    have hlower_pt : ∀ v ∈ Icc r b, ε ^ 2 * v⁻¹ ≤ f_mom v := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hr_pos hv.1
      have hv_lt_r₁ : v < r₁ := lt_of_le_of_lt hv.2 hb_lt_r₁
      have hgt : ε < v * windowDeformationMax4 dev Φ (-v) := hno' v hv_pos hv_lt_r₁
      have hsq : ε ^ 2 ≤ (v * windowDeformationMax4 dev Φ (-v)) ^ 2 :=
        pow_le_pow_left₀ hε.le hgt.le 2
      have hm := mul_le_mul_of_nonneg_right hsq (inv_pos.mpr hv_pos).le
      dsimp [f_mom]
      have hsimp : (v * windowDeformationMax4 dev Φ (-v)) ^ 2 * v⁻¹ =
          v * (windowDeformationMax4 dev Φ (-v)) ^ 2 := by
        field_simp [hv_pos.ne']
      rwa [hsimp] at hm
    have hc_full := hf_mom_cont r hr_pos hr_le_R
    have hi_inv : IntervalIntegrable (fun v : ℝ => ε ^ 2 * v⁻¹) volume r b :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun v hv => by
        rw [Set.uIcc_of_le hr_lt_b.le] at hv
        exact ne_of_gt (lt_of_lt_of_le hr_pos hv.1))).intervalIntegrable
    have hi_f1 : IntervalIntegrable f_mom volume r b :=
      (hc_full.mono (by rw [Set.uIcc_of_le hr_lt_b.le]; exact fun v hv =>
        ⟨hv.1, le_trans hv.2 hb_lt_R.le⟩)).intervalIntegrable
    have hi_f2 : IntervalIntegrable f_mom volume b R :=
      (hc_full.mono (by rw [Set.uIcc_of_le hb_lt_R.le]; exact fun v hv =>
        ⟨le_trans hr_lt_b.le hv.1, hv.2⟩)).intervalIntegrable
    have hint_low := intervalIntegral.integral_mono_on hr_lt_b.le hi_inv hi_f1 hlower_pt
    rw [intervalIntegral.integral_const_mul, intervalIntegral_inv_eq_log_div hr_pos hr_lt_b.le]
      at hint_low
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi_f1 hi_f2
    have hright_nn : 0 ≤ ∫ v in b..R, f_mom v :=
      intervalIntegral.integral_nonneg hb_lt_R.le fun v hv =>
        hf_mom_nn v (le_trans hb_pos.le hv.1)
    have hupper := hbound r hr_pos hr_lt_r₀
    change (∫ v in r..R, f_mom v) ≤ θ * Real.log (R / r) at hupper
    have hlogRr : Real.log (R / r) = L := by
      have hdiv : R / r = Real.exp L := by
        dsimp [r]
        rw [Real.exp_neg]
        field_simp [hR.ne', (Real.exp_pos L).ne']
      rw [hdiv, Real.log_exp]
    have hlogbr : Real.log (b / r) = L - Real.log (R / b) := by
      have hprod : b / r = (R / r) / (R / b) := by
        field_simp [hR.ne', hb_pos.ne', hr_pos.ne']
      rw [hprod, Real.log_div (div_pos hR hr_pos).ne' (div_pos hR hb_pos).ne', hlogRr]
    rw [hlogRr] at hupper
    rw [hlogbr] at hint_low
    have halg : ε ^ 2 * (L - Real.log (R / b)) = θ * L + 1 := by
      dsimp [L]
      field_simp [hgap_pos.ne']
      ring
    linarith
  exact ⟨I₀, hI₀_nn, hmom_global, hL1_global, hdyadic_sum, hanchor⟩

/-! ### 3. Adaptive Dyadic Spike Subdivision and Global Low-Order `w₀, w₁` Closure -/

set_option maxHeartbeats 400000 in
/-- **Adaptive Spike Subdivision on One Dyadic Slab**:
Given `s_m ∈ [-(5/4) d_m, -d_m]` and `s_next ∈ [-(5/4) d_{m+1}, -d_{m+1}]` whose endpoint
deformations satisfy `d_m² H(s_m)² ≤ 8 M_m²` and `d_m² H(s_next)² ≤ 8 M_m²`, subdividing
`[s_m, s_next]` into `N_m = 100 + ⌈100 M_m² / η²⌉` sub-slabs with minimum-`H²` interior cut points
and iterating the short-slab rank-1 closure yields for **every** `t ∈ [s_m, s_next]`:
`w₁(t) ≤ exp(2 (C_slab1 η) N_m) * w₁(s_m) + exp(2 (C_slab1 η) N_m) * (24 / (C_slab1 η)) * (A_slab / d_m)`. -/
lemma dyadic_slab_w1_step {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (_hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {η C_slab1 : ℝ} (hη_pos : 0 < η) (hC_pos : 0 < C_slab1)
    (hone_slab : ∀ {t_a t_b d : ℝ},
      -R ≤ t_a → t_a < t_b → t_b < 0 →
      0 < d → t_b - t_a ≤ 2 * d →
      (∀ s ∈ Icc t_a t_b, d / 2 ≤ -s) →
      (t_b - t_a) * (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) ≤ η ^ 2 →
      (t_b - t_a) * (windowDeformationMax4 dev Φ t_a + windowDeformationMax4 dev Φ t_b) ≤ η →
      let g4 := dev.pullbackMetric Φ
      let l := t_b - t_a
      let A := sSup (sliceCurvEnergy4 g4 0 '' Icc t_a t_b)
      ∀ t ∈ Icc t_a t_b,
        sliceCurvEnergy4 g4 1 t ≤
          (1 + C_slab1 * η) * sliceCurvEnergy4 g4 1 t_a + C_slab1 * η * (A / l))
    (m : ℕ) {s_m s_next A_slab : ℝ}
    (hsm : s_m ∈ Icc (-(5 / 4 : ℝ) * dyadicScale4 R m) (-dyadicScale4 R m))
    (hsnext : s_next ∈ Icc (-(5 / 4 : ℝ) * dyadicScale4 R (m + 1)) (-dyadicScale4 R (m + 1)))
    (hH_sm : (dyadicScale4 R m) ^ 2 * (windowDeformationMax4 dev Φ s_m) ^ 2 ≤
      8 * dyadicDeformSq4 dev R Φ m)
    (hH_snext : (dyadicScale4 R m) ^ 2 * (windowDeformationMax4 dev Φ s_next) ^ 2 ≤
      8 * dyadicDeformSq4 dev R Φ m)
    (hA_nn : 0 ≤ A_slab)
    (hA_slab : ∀ s ∈ Icc s_m s_next, sliceCurvEnergy4 (dev.pullbackMetric Φ) 0 s ≤ A_slab) :
    let g4 := dev.pullbackMetric Φ
    let d_m := dyadicScale4 R m
    let M_sq := dyadicDeformSq4 dev R Φ m
    let N_m : ℕ := 100 + Nat.ceil (100 * M_sq / η ^ 2)
    let c := C_slab1 * η
    ∀ t ∈ Icc s_m s_next,
      sliceCurvEnergy4 g4 1 t ≤
        Real.exp (2 * c * (N_m : ℝ)) * sliceCurvEnergy4 g4 1 s_m +
          Real.exp (2 * c * (N_m : ℝ)) * (24 / c) * (A_slab / d_m) := by
  intro g4 d_m M_sq N_m c t ht
  have hdm_pos : 0 < d_m := dyadicScale4_pos hR m
  have h2dm_le : 2 * d_m ≤ R := two_mul_dyadicScale4_le hR m
  have hd_succ : dyadicScale4 R (m + 1) = d_m / 2 := dyadicScale4_succ R m
  rw [hd_succ] at hsnext
  have hM_nn : 0 ≤ M_sq := dyadicDeformSq4_nonneg dev hR W m
  have hc_pos : 0 < c := mul_pos hC_pos hη_pos
  have hNm_ge100_nat : 100 ≤ N_m := Nat.le_add_right 100 _
  have hNm_ge1_nat : 1 ≤ N_m := le_trans (by decide : 1 ≤ 100) hNm_ge100_nat
  have hNm_ge100 : (100 : ℝ) ≤ (N_m : ℝ) := by exact_mod_cast hNm_ge100_nat
  have hNm_pos : 0 < (N_m : ℝ) := lt_of_lt_of_le (by norm_num) hNm_ge100
  have hM_div_N : M_sq / (N_m : ℝ) ≤ η ^ 2 / 100 := by
    have hceil : 100 * M_sq / η ^ 2 ≤ (Nat.ceil (100 * M_sq / η ^ 2) : ℝ) := Nat.le_ceil _
    have hleN : 100 * M_sq / η ^ 2 ≤ (N_m : ℝ) := by
      have hcast : ((100 + Nat.ceil (100 * M_sq / η ^ 2) : ℕ) : ℝ) =
          100 + (Nat.ceil (100 * M_sq / η ^ 2) : ℝ) := by push_cast; ring
      dsimp [N_m]; rw [hcast]; linarith
    rw [div_le_iff₀ hNm_pos]
    have hm := (div_le_iff₀ (sq_pos_of_pos hη_pos)).mp hleN
    linarith [show (η ^ 2 / 100) * (N_m : ℝ) = ((N_m : ℝ) * η ^ 2) / 100 by ring]
  let L_m : ℝ := s_next - s_m
  have hLm_low : (3 / 8 : ℝ) * d_m ≤ L_m := by dsimp [L_m]; linarith [hsm.1, hsm.2, hsnext.1, hsnext.2]
  have hLm_high : L_m ≤ (3 / 4 : ℝ) * d_m := by dsimp [L_m]; linarith [hsm.1, hsm.2, hsnext.1, hsnext.2]
  have hLm_pos : 0 < L_m := lt_of_lt_of_le (by positivity) hLm_low
  let h : ℝ := L_m / (N_m : ℝ)
  have hh_pos : 0 < h := div_pos hLm_pos hNm_pos
  have hh_low : (3 / 8 : ℝ) * (d_m / (N_m : ℝ)) ≤ h := by
    dsimp [h]
    calc (3 / 8 : ℝ) * (d_m / (N_m : ℝ)) = ((3 / 8 : ℝ) * d_m) / (N_m : ℝ) := by ring
      _ ≤ L_m / (N_m : ℝ) := div_le_div_of_nonneg_right hLm_low hNm_pos.le
  have hh_high : h ≤ (3 / 4 : ℝ) * (d_m / (N_m : ℝ)) := by
    dsimp [h]
    calc L_m / (N_m : ℝ) ≤ ((3 / 4 : ℝ) * d_m) / (N_m : ℝ) :=
          div_le_div_of_nonneg_right hLm_high hNm_pos.le
      _ = (3 / 4 : ℝ) * (d_m / (N_m : ℝ)) := by ring
  -- Continuity and nonnegativity of `H` on `[-2 d_m, -(d_m / 2)]`.
  have hhalf_pos : 0 < d_m / 2 := half_pos hdm_pos
  have hhalf_le_R : d_m / 2 ≤ R := le_trans (by linarith) h2dm_le
  obtain ⟨hH_c_R, hH_nn_R, _⟩ := continuousOn_windowDeformationMax4 dev W hhalf_pos hhalf_le_R
  have hdyad_sub_R : Icc (-2 * d_m) (-(d_m / 2)) ⊆ Icc (-R) (-(d_m / 2)) :=
    fun s hs => ⟨le_trans (by linarith) hs.1, hs.2⟩
  have hslab_sub_dyad : Icc s_m s_next ⊆ Icc (-2 * d_m) (-(d_m / 2)) :=
    fun s hs => ⟨by linarith [hsm.1, hs.1], by linarith [hs.2, hsnext.2]⟩
  have hH2_c_dyad : ContinuousOn (fun s : ℝ => (windowDeformationMax4 dev Φ s) ^ 2)
      (Icc (-2 * d_m) (-(d_m / 2))) := (hH_c_R.mono hdyad_sub_R).pow 2
  have hsub_int_dyad : ∀ u v : ℝ, -2 * d_m ≤ u → u ≤ v → v ≤ -(d_m / 2) →
      (∫ s in u..v, (windowDeformationMax4 dev Φ s) ^ 2) ≤ M_sq / d_m := by
    intro u v hu huv hv
    have hi1 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume (-2 * d_m) u :=
      (hH2_c_dyad.mono (by rw [Set.uIcc_of_le hu]; exact fun s hs =>
        ⟨hs.1, le_trans hs.2 (le_trans huv hv)⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume u v :=
      (hH2_c_dyad.mono (by rw [Set.uIcc_of_le huv]; exact fun s hs =>
        ⟨le_trans hu hs.1, le_trans hs.2 hv⟩)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume v (-(d_m / 2)) :=
      (hH2_c_dyad.mono (by rw [Set.uIcc_of_le hv]; exact fun s hs =>
        ⟨le_trans hu (le_trans huv hs.1), hs.2⟩)).intervalIntegrable
    have ha1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hnn1 : 0 ≤ ∫ s in (-2 * d_m)..u, (windowDeformationMax4 dev Φ s) ^ 2 :=
      intervalIntegral.integral_nonneg hu fun _ _ => sq_nonneg _
    have hnn3 : 0 ≤ ∫ s in v..(-(d_m / 2)), (windowDeformationMax4 dev Φ s) ^ 2 :=
      intervalIntegral.integral_nonneg hv fun _ _ => sq_nonneg _
    have htot : M_sq / d_m = ∫ s in (-2 * d_m)..(-(d_m / 2)), (windowDeformationMax4 dev Φ s) ^ 2 := by
      dsimp [M_sq, d_m]; unfold dyadicDeformSq4
      exact mul_div_cancel_left₀ _ hdm_pos.ne'
    linarith
  change s_m ∈ Icc (-(5 / 4 : ℝ) * d_m) (-d_m) at hsm
  change d_m ^ 2 * (windowDeformationMax4 dev Φ s_m) ^ 2 ≤ 8 * M_sq at hH_sm
  change d_m ^ 2 * (windowDeformationMax4 dev Φ s_next) ^ 2 ≤ 8 * M_sq at hH_snext
  clear_value N_m d_m M_sq
  -- Nominal grid `a_grid k = s_m + k * h` and interior low-`H²` cut points `t_grid k`.
  let a_grid : ℕ → ℝ := fun k => s_m + (k : ℝ) * h
  have hinter_cut : ∀ k : ℕ, 1 ≤ k → k < N_m →
      ∃ tk ∈ Icc (a_grid k - h / 4) (a_grid k + h / 4),
        (h / 2) * (windowDeformationMax4 dev Φ tk) ^ 2 ≤ M_sq / d_m := by
    intro k hk1 hkN
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkN_r : (k : ℝ) + 1 ≤ (N_m : ℝ) := by exact_mod_cast hkN
    have hleft_ge : s_m ≤ a_grid k - h / 4 := by
      dsimp [a_grid]; nlinarith [hh_pos]
    have hright_le : a_grid k + h / 4 ≤ s_next := by
      have haN : s_m + (N_m : ℝ) * h = s_next := by
        dsimp [h, L_m]; rw [mul_div_cancel₀ _ hNm_pos.ne']; ring
      dsimp [a_grid]; nlinarith [hh_pos, haN]
    have hlen_le : a_grid k - h / 4 ≤ a_grid k + h / 4 := by linarith
    have hw_sub : Icc (a_grid k - h / 4) (a_grid k + h / 4) ⊆ Icc (-2 * d_m) (-(d_m / 2)) :=
      fun s hs => hslab_sub_dyad ⟨le_trans hleft_ge hs.1, le_trans hs.2 hright_le⟩
    obtain ⟨tk, htk_mem, _, htk_avg⟩ := exists_min_mul_le_intervalIntegral hlen_le
      (hH2_c_dyad.mono hw_sub)
    have hlen_eq : (a_grid k + h / 4) - (a_grid k - h / 4) = h / 2 := by ring
    rw [hlen_eq] at htk_avg
    have hint_le := hsub_int_dyad (a_grid k - h / 4) (a_grid k + h / 4)
      (by linarith [hsm.1, hleft_ge]) hlen_le (by linarith [hright_le, hsnext.2])
    exact ⟨tk, htk_mem, le_trans htk_avg hint_le⟩
  obtain ⟨t_grid, ht0, htN, ht_near, ht_int_H⟩ :
      ∃ t_grid : ℕ → ℝ,
        t_grid 0 = s_m ∧
        t_grid N_m = s_next ∧
        (∀ j ≤ N_m, a_grid j - h / 4 ≤ t_grid j ∧ t_grid j ≤ a_grid j + h / 4) ∧
        (∀ j : ℕ, 1 ≤ j → j < N_m →
          (h / 2) * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2 ≤ M_sq / d_m) := by
    refine ⟨fun k =>
      if hk : 1 ≤ k ∧ k < N_m then Classical.choose (hinter_cut k hk.1 hk.2)
      else if k = 0 then s_m else s_next, ?_, ?_, ?_, ?_⟩
    · simp
    · have hne0 : N_m ≠ 0 := Nat.ne_of_gt hNm_ge1_nat
      simp [hne0]
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp [a_grid]; linarith
      · by_cases hjN : j = N_m
        · rw [hjN]
          have hne0 : N_m ≠ 0 := Nat.ne_of_gt hNm_ge1_nat
          have haN : a_grid N_m = s_next := by
            dsimp [a_grid, h, L_m]; rw [mul_div_cancel₀ _ hNm_pos.ne']; ring
          rw [haN]
          simp only [lt_irrefl, and_false, ↓reduceDIte, hne0, ↓reduceIte]
          constructor <;> linarith
        · have hk : 1 ≤ j ∧ j < N_m := ⟨Nat.one_le_iff_ne_zero.mpr hj0, lt_of_le_of_ne hj hjN⟩
          have hspec := (Classical.choose_spec (hinter_cut j hk.1 hk.2)).1
          simpa [hk] using hspec
    · intro j hj1 hjN
      have hk : 1 ≤ j ∧ j < N_m := ⟨hj1, hjN⟩
      have hspec := (Classical.choose_spec (hinter_cut j hk.1 hk.2)).2
      simpa [hk] using hspec
  have hstep_len : ∀ k < N_m,
      h / 2 ≤ t_grid (k + 1) - t_grid k ∧ t_grid (k + 1) - t_grid k ≤ (3 / 2 : ℝ) * h := by
    intro k hk
    have h1 := ht_near k (le_of_lt hk)
    have h2 := ht_near (k + 1) hk
    have ha_succ : a_grid (k + 1) = a_grid k + h := by dsimp [a_grid]; push_cast; ring
    rw [ha_succ] at h2
    constructor <;> linarith
  have ht_in_slab : ∀ j ≤ N_m, t_grid j ∈ Icc s_m s_next := by
    intro j hj
    have hlow : ∀ i ≤ N_m, s_m ≤ t_grid i := by
      intro i hi
      induction i with
      | zero => rw [ht0]
      | succ r ihr =>
        have hr_lt : r < N_m := Nat.lt_of_succ_le hi
        have hlen := (hstep_len r hr_lt).1
        linarith [ihr (le_of_lt hr_lt), hh_pos]
    have hhigh : ∀ d : ℕ, ∀ i ≤ N_m, i + d = N_m → t_grid i ≤ s_next := by
      intro d
      induction d with
      | zero =>
        intro i _ hid; simp only [add_zero] at hid; subst hid; rw [htN]
      | succ r ihr =>
        intro i hi hid
        have hi_lt : i < N_m := by omega
        have h1 := (hstep_len i hi_lt).1
        have h2 := ihr (i + 1) (by omega) (by omega)
        linarith [hh_pos]
    exact ⟨hlow j hj, hhigh (N_m - j) j hj (Nat.add_sub_of_le hj)⟩
  -- Endpoint deformation bound `l_k * H(t_grid j) ≤ η / 2` for any `k < N_m` and `j ≤ N_m`.
  have hend_half : ∀ k < N_m, ∀ j ≤ N_m,
      (t_grid (k + 1) - t_grid k) * windowDeformationMax4 dev Φ (t_grid j) ≤ η / 2 := by
    intro k hk j hj
    let l_k := t_grid (k + 1) - t_grid k
    have hlk_pos : 0 < l_k := lt_of_lt_of_le (half_pos hh_pos) (hstep_len k hk).1
    have hlk_hi_h : l_k ≤ (3 / 2 : ℝ) * h := (hstep_len k hk).2
    have hlk_hi_d : l_k ≤ (9 / 8 : ℝ) * (d_m / (N_m : ℝ)) := by linarith [hh_high]
    have hHj_nn : 0 ≤ windowDeformationMax4 dev Φ (t_grid j) :=
      hH_nn_R (t_grid j) (hdyad_sub_R (hslab_sub_dyad (ht_in_slab j hj)))
    suffices hsq : (l_k * windowDeformationMax4 dev Φ (t_grid j)) ^ 2 ≤ (η / 2) ^ 2 by
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (mul_nonneg hlk_pos.le hHj_nn), abs_of_nonneg (by positivity)] at habs
      exact habs
    by_cases hj_int : 1 ≤ j ∧ j < N_m
    · have hspec := ht_int_H j hj_int.1 hj_int.2
      have h1 : l_k ^ 2 * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2 ≤
          ((9 / 2 : ℝ) * h) * ((h / 2) * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2) := by
        have hlk_sq : l_k ^ 2 ≤ ((3 / 2 : ℝ) * h) ^ 2 := pow_le_pow_left₀ hlk_pos.le hlk_hi_h 2
        have hm := mul_le_mul_of_nonneg_right hlk_sq (sq_nonneg (windowDeformationMax4 dev Φ (t_grid j)))
        linarith [show ((3 / 2 : ℝ) * h) ^ 2 * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2 =
          ((9 / 2 : ℝ) * h) * ((h / 2) * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2) by ring]
      have h2 := mul_le_mul_of_nonneg_left hspec (by positivity : 0 ≤ (9 / 2 : ℝ) * h)
      have h3 : ((9 / 2 : ℝ) * h) * (M_sq / d_m) ≤
          ((9 / 2 : ℝ) * ((3 / 4 : ℝ) * (d_m / (N_m : ℝ)))) * (M_sq / d_m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_high (by norm_num))
          (div_nonneg hM_nn hdm_pos.le)
      have hcancel : ((9 / 2 : ℝ) * ((3 / 4 : ℝ) * (d_m / (N_m : ℝ)))) * (M_sq / d_m) =
          (27 / 8 : ℝ) * (M_sq / (N_m : ℝ)) := by
        field_simp [hdm_pos.ne', hNm_pos.ne']; ring
      rw [hcancel] at h3
      have h4 := mul_le_mul_of_nonneg_left hM_div_N (by norm_num : (0 : ℝ) ≤ 27 / 8)
      have h5 : (27 / 8 : ℝ) * (η ^ 2 / 100) ≤ (η / 2) ^ 2 := by
        have hcoef := mul_le_mul_of_nonneg_right (by norm_num : (27 / 800 : ℝ) ≤ 1 / 4) (sq_nonneg η)
        linarith [show (27 / 8 : ℝ) * (η ^ 2 / 100) = (27 / 800 : ℝ) * η ^ 2 by ring,
          show (η / 2) ^ 2 = (1 / 4 : ℝ) * η ^ 2 by ring]
      linarith [show (l_k * windowDeformationMax4 dev Φ (t_grid j)) ^ 2 =
          l_k ^ 2 * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2 by ring]
    · -- `j = 0` or `j = N_m`: `d_m² H(t_grid j)² ≤ 8 M_sq`.
      have hbd_end : d_m ^ 2 * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2 ≤ 8 * M_sq := by
        by_cases hj0 : j = 0
        · rw [hj0, ht0]; exact hH_sm
        · have hjN : j = N_m := by
            have hk1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
            omega
          rw [hjN, htN]; exact hH_snext
      have hlk_sq : l_k ^ 2 ≤ ((9 / 8 : ℝ) * (d_m / (N_m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hlk_pos.le hlk_hi_d 2
      have hm1 := mul_le_mul_of_nonneg_right hlk_sq (sq_nonneg (windowDeformationMax4 dev Φ (t_grid j)))
      have hid : ((9 / 8 : ℝ) * (d_m / (N_m : ℝ))) ^ 2 * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2 =
          ((81 / 64 : ℝ) / (N_m : ℝ) ^ 2) * (d_m ^ 2 * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2) := by
        field_simp [hNm_pos.ne']; ring
      rw [hid] at hm1
      have hm2 := mul_le_mul_of_nonneg_left hbd_end (by positivity : 0 ≤ (81 / 64 : ℝ) / (N_m : ℝ) ^ 2)
      have hN2 : ((81 / 64 : ℝ) / (N_m : ℝ) ^ 2) * (8 * M_sq) ≤ (81 / 800 : ℝ) * (M_sq / (N_m : ℝ)) := by
        have h100N : 100 * (N_m : ℝ) ≤ (N_m : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hNm_ge100 hNm_pos.le
        have hinv : ((N_m : ℝ) ^ 2)⁻¹ ≤ (100 * (N_m : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) h100N
        have hm := mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 81 / 8) hM_nn)
        linarith [show ((81 / 64 : ℝ) / (N_m : ℝ) ^ 2) * (8 * M_sq) =
            ((81 / 8 : ℝ) * M_sq) * ((N_m : ℝ) ^ 2)⁻¹ by ring,
          show ((81 / 8 : ℝ) * M_sq) * (100 * (N_m : ℝ))⁻¹ =
            (81 / 800 : ℝ) * (M_sq / (N_m : ℝ)) by field_simp [hNm_pos.ne']; ring]
      have hm3 := mul_le_mul_of_nonneg_left hM_div_N (by norm_num : (0 : ℝ) ≤ 81 / 800)
      have hm4 : (81 / 800 : ℝ) * (η ^ 2 / 100) ≤ (η / 2) ^ 2 := by
        have hcoef := mul_le_mul_of_nonneg_right (by norm_num : (81 / 80000 : ℝ) ≤ 1 / 4) (sq_nonneg η)
        linarith [show (81 / 800 : ℝ) * (η ^ 2 / 100) = (81 / 80000 : ℝ) * η ^ 2 by ring,
          show (η / 2) ^ 2 = (1 / 4 : ℝ) * η ^ 2 by ring]
      linarith [show (l_k * windowDeformationMax4 dev Φ (t_grid j)) ^ 2 =
          l_k ^ 2 * (windowDeformationMax4 dev Φ (t_grid j)) ^ 2 by ring]
  -- Apply `hone_slab` on each sub-slab `[t_grid k, t_grid (k + 1)]` (`k < N_m`).
  let γ : ℝ := 1 + c
  let β : ℝ := c * (6 * (N_m : ℝ) * (A_slab / d_m))
  have hγ_ge1 : 1 ≤ γ := by dsimp [γ]; linarith
  have hβ_nn : 0 ≤ β := by
    dsimp [β]
    exact mul_nonneg hc_pos.le (mul_nonneg (by positivity) (div_nonneg hA_nn hdm_pos.le))
  have hsub_slab : ∀ k < N_m, ∀ s ∈ Icc (t_grid k) (t_grid (k + 1)),
      sliceCurvEnergy4 g4 1 s ≤ γ * sliceCurvEnergy4 g4 1 (t_grid k) + β := by
    intro k hk s hs
    have htk_in := ht_in_slab k (le_of_lt hk)
    have htk1_in := ht_in_slab (k + 1) hk
    let l_k := t_grid (k + 1) - t_grid k
    have hlk_low : (3 / 16 : ℝ) * (d_m / (N_m : ℝ)) ≤ l_k := by
      linarith [(hstep_len k hk).1, hh_low]
    have hlk_high : l_k ≤ (9 / 8 : ℝ) * (d_m / (N_m : ℝ)) := by
      linarith [(hstep_len k hk).2, hh_high]
    have hlk_pos : 0 < l_k := lt_of_lt_of_le (by positivity) hlk_low
    have hta : -R ≤ t_grid k := by linarith [h2dm_le, hsm.1, htk_in.1]
    have htab : t_grid k < t_grid (k + 1) := sub_pos.mp hlk_pos
    have htb : t_grid (k + 1) < 0 := by linarith [htk1_in.2, hsnext.2, hhalf_pos]
    have hl_le_2d : t_grid (k + 1) - t_grid k ≤ 2 * d_m := by
      have hdiv_le : d_m / (N_m : ℝ) ≤ d_m := div_le_self hdm_pos.le (by linarith)
      linarith
    have hscale : ∀ u ∈ Icc (t_grid k) (t_grid (k + 1)), d_m / 2 ≤ -u :=
      fun u hu => by linarith [hu.2, htk1_in.2, hsnext.2]
    have hH2_int : (t_grid (k + 1) - t_grid k) *
        (∫ u in t_grid k..t_grid (k + 1), (windowDeformationMax4 dev Φ u) ^ 2) ≤ η ^ 2 := by
      have hint_le := hsub_int_dyad (t_grid k) (t_grid (k + 1))
        (hslab_sub_dyad htk_in).1 htab.le (hslab_sub_dyad htk1_in).2
      have hm1 := mul_le_mul hlk_high hint_le
        (intervalIntegral.integral_nonneg htab.le fun _ _ => sq_nonneg _) (by positivity)
      have hcancel : ((9 / 8 : ℝ) * (d_m / (N_m : ℝ))) * (M_sq / d_m) =
          (9 / 8 : ℝ) * (M_sq / (N_m : ℝ)) := by
        field_simp [hdm_pos.ne', hNm_pos.ne']
      rw [hcancel] at hm1
      have hm2 := mul_le_mul_of_nonneg_left hM_div_N (by norm_num : (0 : ℝ) ≤ 9 / 8)
      dsimp [l_k] at hm1
      nlinarith [sq_nonneg η]
    have hH_ends : (t_grid (k + 1) - t_grid k) *
        (windowDeformationMax4 dev Φ (t_grid k) + windowDeformationMax4 dev Φ (t_grid (k + 1))) ≤ η := by
      linarith [hend_half k hk k (le_of_lt hk), hend_half k hk (k + 1) hk]
    have hstep := hone_slab hta htab htb hdm_pos hl_le_2d hscale hH2_int hH_ends s hs
    -- Bound `A_k / l_k ≤ 6 * N_m * (A_slab / d_m)`.
    let A_k := sSup (sliceCurvEnergy4 g4 0 '' Icc (t_grid k) (t_grid (k + 1)))
    have hIk_ne : (Icc (t_grid k) (t_grid (k + 1))).Nonempty := ⟨t_grid k, le_rfl, htab.le⟩
    have hAk_le : A_k ≤ A_slab := by
      refine csSup_le (hIk_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hA_slab u ⟨le_trans htk_in.1 hu.1, le_trans hu.2 htk1_in.2⟩
    have hAl_le : A_k / l_k ≤ 6 * (N_m : ℝ) * (A_slab / d_m) := by
      have h1 : A_k / l_k ≤ A_slab / ((3 / 16 : ℝ) * (d_m / (N_m : ℝ))) := by
        have ha : A_k / l_k ≤ A_slab / l_k := div_le_div_of_nonneg_right hAk_le hlk_pos.le
        have hb : A_slab / l_k ≤ A_slab / ((3 / 16 : ℝ) * (d_m / (N_m : ℝ))) :=
          div_le_div_of_nonneg_left hA_nn (by positivity) hlk_low
        exact le_trans ha hb
      have h2 : A_slab / ((3 / 16 : ℝ) * (d_m / (N_m : ℝ))) =
          (16 / 3 : ℝ) * (N_m : ℝ) * (A_slab / d_m) := by
        field_simp [hdm_pos.ne', hNm_pos.ne']
      rw [h2] at h1
      have h16_3 : (16 / 3 : ℝ) * (N_m : ℝ) * (A_slab / d_m) ≤
          6 * (N_m : ℝ) * (A_slab / d_m) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hNm_pos.le)
          (div_nonneg hA_nn hdm_pos.le)
      exact le_trans h1 h16_3
    have hm_c := mul_le_mul_of_nonneg_left hAl_le hc_pos.le
    dsimp only [γ, β, c, l_k, A_k] at hstep hm_c ⊢
    linarith
  -- Induction on `k ≤ N_m` at the cut points `t_grid k`.
  have hgrid_ind : ∀ k ≤ N_m,
      sliceCurvEnergy4 g4 1 (t_grid k) ≤
        γ ^ k * sliceCurvEnergy4 g4 1 s_m + (k : ℝ) * γ ^ k * β := by
    intro k hk
    induction k with
    | zero =>
      rw [ht0]
      simp
    | succ r ihr =>
      have hr_lt : r < N_m := Nat.lt_of_succ_le hk
      have h1 := hsub_slab r hr_lt (t_grid (r + 1))
        ⟨(sub_pos.mp (lt_of_lt_of_le (half_pos hh_pos) (hstep_len r hr_lt).1)).le, le_rfl⟩
      have h2 := ihr (le_of_lt hr_lt)
      have hm_γ := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ γ)
      have hγ_pow1 : 1 ≤ γ ^ (r + 1) := one_le_pow₀ hγ_ge1
      have hm_β := mul_le_mul_of_nonneg_right hγ_pow1 hβ_nn
      push_cast
      linarith [show γ * (γ ^ r * sliceCurvEnergy4 g4 1 s_m + (r : ℝ) * γ ^ r * β) =
          γ ^ (r + 1) * sliceCurvEnergy4 g4 1 s_m + (r : ℝ) * γ ^ (r + 1) * β by ring,
        show ((r : ℝ) + 1) * γ ^ (r + 1) * β =
          (r : ℝ) * γ ^ (r + 1) * β + γ ^ (r + 1) * β by ring,
        show 1 * β = β by ring]
  -- Locate `t ∈ [s_m, s_next]` inside `[t_grid k, t_grid (k + 1)]` for some `k < N_m`.
  obtain ⟨k, hk_lt, ht_sub⟩ := exists_mem_Icc_of_monotone_chain (f := t_grid) hNm_ge1_nat
    (fun i hi => (sub_pos.mp (lt_of_lt_of_le (half_pos hh_pos) (hstep_len i hi).1)).le)
    (ht0.symm ▸ ht.1) (htN.symm ▸ ht.2)
  have hpt_t := hsub_slab k hk_lt t ht_sub
  have hind_k := hgrid_ind k (le_of_lt hk_lt)
  have hm_γ := mul_le_mul_of_nonneg_left hind_k (by positivity : 0 ≤ γ)
  have hγ_pow1 : 1 ≤ γ ^ (k + 1) := one_le_pow₀ hγ_ge1
  have hm_β1 := mul_le_mul_of_nonneg_right hγ_pow1 hβ_nn
  have hk1_le_N : ((k + 1 : ℕ) : ℝ) ≤ (N_m : ℝ) := by exact_mod_cast hk_lt
  have hγ_k1_le_N : γ ^ (k + 1) ≤ γ ^ N_m := pow_le_pow_right₀ hγ_ge1 hk_lt
  have hw1_sm_nn : 0 ≤ sliceCurvEnergy4 g4 1 s_m := Real.sqrt_nonneg _
  have hraw_t : sliceCurvEnergy4 g4 1 t ≤
      γ ^ N_m * sliceCurvEnergy4 g4 1 s_m + (N_m : ℝ) * γ ^ N_m * β := by
    have hstep_k1 : sliceCurvEnergy4 g4 1 t ≤
        γ ^ (k + 1) * sliceCurvEnergy4 g4 1 s_m + ((k + 1 : ℕ) : ℝ) * γ ^ (k + 1) * β := by
      push_cast at hk1_le_N ⊢
      linarith [show γ * (γ ^ k * sliceCurvEnergy4 g4 1 s_m + (k : ℝ) * γ ^ k * β) =
          γ ^ (k + 1) * sliceCurvEnergy4 g4 1 s_m + (k : ℝ) * γ ^ (k + 1) * β by ring,
        show ((k : ℝ) + 1) * γ ^ (k + 1) * β =
          (k : ℝ) * γ ^ (k + 1) * β + γ ^ (k + 1) * β by ring,
        show 1 * β = β by ring]
    have ha := mul_le_mul_of_nonneg_right hγ_k1_le_N hw1_sm_nn
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul hk1_le_N hγ_k1_le_N (by positivity) hNm_pos.le) hβ_nn
    linarith
  -- Convert `γ ^ N_m` and `N_m * γ ^ N_m * β` into `exp (2 * c * N_m)`.
  have hγ_exp : γ ^ N_m ≤ Real.exp (c * (N_m : ℝ)) := by
    calc γ ^ N_m ≤ (Real.exp c) ^ N_m :=
          pow_le_pow_left₀ (by positivity) (by dsimp [γ]; linarith [Real.add_one_le_exp c]) N_m
      _ = Real.exp ((N_m : ℝ) * c) := (Real.exp_nat_mul c N_m).symm
      _ = Real.exp (c * (N_m : ℝ)) := by congr 1; ring
  have hγ_exp2 : Real.exp (c * (N_m : ℝ)) ≤ Real.exp (2 * c * (N_m : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [hc_pos, hNm_pos])
  have hN2_exp : (N_m : ℝ) ^ 2 ≤ (4 / c ^ 2) * Real.exp (c * (N_m : ℝ)) :=
    sq_le_four_div_sq_mul_exp hc_pos hNm_pos.le
  have hterm1 : γ ^ N_m * sliceCurvEnergy4 g4 1 s_m ≤
      Real.exp (2 * c * (N_m : ℝ)) * sliceCurvEnergy4 g4 1 s_m :=
    mul_le_mul_of_nonneg_right (le_trans hγ_exp hγ_exp2) hw1_sm_nn
  have hterm2 : (N_m : ℝ) * γ ^ N_m * β ≤
      Real.exp (2 * c * (N_m : ℝ)) * (24 / c) * (A_slab / d_m) := by
    have hrew : (N_m : ℝ) * γ ^ N_m * β =
        (6 * c * (A_slab / d_m)) * ((N_m : ℝ) ^ 2 * γ ^ N_m) := by
      dsimp [β]; ring
    rw [hrew]
    have hprod_le : (N_m : ℝ) ^ 2 * γ ^ N_m ≤ (4 / c ^ 2) * Real.exp (2 * c * (N_m : ℝ)) := by
      calc (N_m : ℝ) ^ 2 * γ ^ N_m
          ≤ ((4 / c ^ 2) * Real.exp (c * (N_m : ℝ))) * Real.exp (c * (N_m : ℝ)) :=
            mul_le_mul hN2_exp hγ_exp (pow_nonneg (by positivity) _) (by positivity)
        _ = (4 / c ^ 2) * (Real.exp (c * (N_m : ℝ)) * Real.exp (c * (N_m : ℝ))) := by ring
        _ = (4 / c ^ 2) * Real.exp (2 * c * (N_m : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hm := mul_le_mul_of_nonneg_left hprod_le
      (mul_nonneg (by positivity : 0 ≤ 6 * c) (div_nonneg hA_nn hdm_pos.le))
    have hsimp : (6 * c * (A_slab / d_m)) * ((4 / c ^ 2) * Real.exp (2 * c * (N_m : ℝ))) =
        Real.exp (2 * c * (N_m : ℝ)) * (24 / c) * (A_slab / d_m) := by
      field_simp [hc_pos.ne']; ring
    rwa [hsimp] at hm
  linarith

/-- Elementary bound `(n : ℝ) ≤ 2 ^ n` for all `n : ℕ`. -/
lemma nat_cast_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      rw [pow_succ']
      linarith

set_option maxHeartbeats 800000 in
/-- **Stage I Master Low-Order Closure & Integrating-Factor Theorem (Proof I Complete)**:
For every geometry constant `Λ ≥ 2`, target exponent `δ ∈ (0, 1]`, and amplification coefficient
`K_amp > 0`, there exists `ε_low > 0` depending **only** on `(Λ, δ, K_amp)` (with `ε_low ≤ δ`
and `ε_low ≤ 1 / K_amp`) such that inside **any** 4D vacuum development `dev` and **any**
admissible shrinking-cone window `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`R > 0`) satisfying
`HasSmallLogDeformationAvg4 dev R Φ ε_low`, there exists a solution constant `C_sol ≥ 1` such that:
1. `exp(K_amp * ∫_{t₁}^{t₂} H(s) ds) ≤ C_sol * (R / (-t₂)) ^ δ` for all `-R ≤ t₁ ≤ t₂ < 0`;
2. `∫_r^R v H(-v)² dv ≤ C_sol + ε_low² log(R / r)` for all `r ∈ (0, R]` and
   `∑_{j ≤ m} dyadicDeformSq4 dev R Φ j ≤ C_sol + 4 ε_low² (m + 2) log 2` for all `m : ℕ`;
3. `w₀(t) ≤ C_sol * (R / (-t)) ^ δ` for all `t ∈ [-R, 0)`;
4. `w₁(t) ≤ C_sol * (-t)⁻¹ * (R / (-t)) ^ (2 * δ)` for all `t ∈ [-R, 0)`;
5. for every `r₁ ∈ (0, R]`, there exists `a ∈ (0, r₁)` with `a * H(-a) ≤ ε_low`. -/
theorem exists_eps_low_order_commuted_energy_bounds
    {Λ δ K_amp : ℝ} (hΛ : (2 : ℝ) ≤ Λ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 < K_amp) :
    ∃ ε_low : ℝ, 0 < ε_low ∧ ε_low ≤ δ ∧ ε_low ≤ 1 / K_amp ∧
      ∀ {M : Type*} [TopologicalSpace M]
        (dev : VacuumDevelopment4 M) {R : ℝ} (_hR : 0 < R)
        {Φ : SpacetimePt4 → M} (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ),
        HasSmallLogDeformationAvg4 dev R Φ ε_low →
        let g4 := dev.pullbackMetric Φ
        ∃ C_sol : ℝ, 1 ≤ C_sol ∧
          (∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
            Real.exp (K_amp * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
              C_sol * (R / (-t₂)) ^ δ) ∧
          (∀ r : ℝ, 0 < r → r ≤ R →
            (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
              C_sol + ε_low ^ 2 * Real.log (R / r)) ∧
          (∀ m : ℕ,
            (∑ j ∈ Finset.range (m + 1), dyadicDeformSq4 dev R Φ j) ≤
              C_sol + 4 * ε_low ^ 2 * ((m : ℝ) + 2) * Real.log 2) ∧
          (∀ t : ℝ, -R ≤ t → t < 0 →
            sliceCurvEnergy4 g4 0 t ≤ C_sol * (R / (-t)) ^ δ) ∧
          (∀ t : ℝ, -R ≤ t → t < 0 →
            sliceCurvEnergy4 g4 1 t ≤ C_sol * (-t)⁻¹ * (R / (-t)) ^ (2 * δ)) ∧
          (∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ R →
            ∃ a : ℝ, 0 < a ∧ a < r₁ ∧ a * windowDeformationMax4 dev Φ (-a) ≤ ε_low) := by
  obtain ⟨η_slab1, C_slab1, hslab1_pos, hone_slab_all⟩ := sliceCurvEnergy4_one_short_slab_le
  obtain ⟨hη1_pos, hC1_pos⟩ := hslab1_pos Λ hΛ
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let η : ℝ := min (η_slab1 Λ) ((δ * Real.log 2) / (404 * C_slab1 Λ))
  have hη_pos : 0 < η := lt_min hη1_pos (by positivity)
  have hη_le_slab : η ≤ η_slab1 Λ := min_le_left _ _
  have hη_le_δ : η ≤ (δ * Real.log 2) / (404 * C_slab1 Λ) := min_le_right _ _
  let c : ℝ := C_slab1 Λ * η
  have hc_pos : 0 < c := mul_pos hC1_pos hη_pos
  have h202c_le : 202 * c ≤ (δ / 2) * Real.log 2 := by
    dsimp [c]
    have hm := mul_le_mul_of_nonneg_left hη_le_δ (by positivity : 0 ≤ 202 * C_slab1 Λ)
    have hsimp : (202 * C_slab1 Λ) * ((δ * Real.log 2) / (404 * C_slab1 Λ)) =
        (δ / 2) * Real.log 2 := by
      field_simp [hC1_pos.ne']; ring
    linarith
  let K_eff : ℝ := max K_amp (36 * Λ)
  have hKeff_pos : 0 < K_eff := lt_max_of_lt_left hK
  have hK_le_eff : K_amp ≤ K_eff := le_max_left _ _
  have h36_le_eff : 36 * Λ ≤ K_eff := le_max_right _ _
  let ε_rad : ℝ := (δ * η) / (1600 * C_slab1 Λ)
  have hε_rad_pos : 0 < ε_rad := by dsimp [ε_rad]; positivity
  let ε_low : ℝ := min (min δ (1 / K_eff)) (min (δ / (2 * K_eff)) (Real.sqrt ε_rad))
  have hε_pos : 0 < ε_low :=
    lt_min (lt_min hδ0 (by positivity)) (lt_min (by positivity) (Real.sqrt_pos.mpr hε_rad_pos))
  have hε_le_δ : ε_low ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_invKeff : ε_low ≤ 1 / K_eff := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_invK : ε_low ≤ 1 / K_amp :=
    le_trans hε_le_invKeff (one_div_le_one_div_of_le hK hK_le_eff)
  have hε_le_2Keff : 2 * K_eff * ε_low ≤ δ := by
    have h1 : ε_low ≤ δ / (2 * K_eff) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K_eff)
    rwa [mul_div_cancel₀ _ (by positivity)] at hm
  have hε_sq_le : (800 * C_slab1 Λ * ε_low ^ 2) / η ≤ δ / 2 := by
    have h1 : ε_low ≤ Real.sqrt ε_rad := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq : ε_low ^ 2 ≤ ε_rad := by
      calc ε_low ^ 2 ≤ (Real.sqrt ε_rad) ^ 2 := pow_le_pow_left₀ hε_pos.le h1 2
        _ = ε_rad := Real.sq_sqrt hε_rad_pos.le
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (800 * C_slab1 Λ) / η)
    have hsimp1 : ((800 * C_slab1 Λ) / η) * ε_low ^ 2 = (800 * C_slab1 Λ * ε_low ^ 2) / η := by ring
    have hsimp2 : ((800 * C_slab1 Λ) / η) * ε_rad = δ / 2 := by
      dsimp [ε_rad]; field_simp [hη_pos.ne', hC1_pos.ne']; ring
    linarith
  refine ⟨ε_low, hε_pos, hε_le_δ, hε_le_invK, ?_⟩
  intro M _ dev R hR Φ W hsmall g4
  obtain ⟨I₀, hI₀_nn, hmom, hL1, hdyad, hanchor⟩ :=
    hasSmallLogDeformationAvg4_global_bounds dev hR hε_pos W hsmall
  -- Integrating factor with `K_eff` for all `-R ≤ t₁ ≤ t₂ < 0`.
  let C_int : ℝ := Real.exp (K_eff * I₀ / (4 * ε_low))
  have hC_int_pos : 0 < C_int := Real.exp_pos _
  have hint_factor_eff : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (K_eff * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_int * (R / (-t₂)) ^ δ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    have hr_pos : 0 < -t₂ := neg_pos.mpr ht₂
    have hr_le : -t₂ ≤ R := by linarith
    have hlog_nn : 0 ≤ Real.log (R / (-t₂)) := Real.log_nonneg ((one_le_div hr_pos).mpr hr_le)
    have h1 := mul_le_mul_of_nonneg_left (hL1 t₁ t₂ ht₁ ht₁₂ ht₂) hKeff_pos.le
    have h2 : K_eff * (I₀ / (4 * ε_low) + 2 * ε_low * Real.log (R / (-t₂))) ≤
        K_eff * I₀ / (4 * ε_low) + δ * Real.log (R / (-t₂)) := by
      have hm := mul_le_mul_of_nonneg_right hε_le_2Keff hlog_nn
      linarith [show K_eff * (I₀ / (4 * ε_low) + 2 * ε_low * Real.log (R / (-t₂))) =
        K_eff * I₀ / (4 * ε_low) + (2 * K_eff * ε_low) * Real.log (R / (-t₂)) by ring]
    have hexp := Real.exp_le_exp.mpr (le_trans h1 h2)
    rw [Real.exp_add] at hexp
    have hrpow : Real.exp (δ * Real.log (R / (-t₂))) = (R / (-t₂)) ^ δ := by
      rw [Real.rpow_def_of_pos (div_pos hR hr_pos), mul_comm]
    rw [hrpow] at hexp
    exact hexp
  -- `w₀` global bound on `[-R, 0)`.
  let C_w0 : ℝ := C_int * (sliceCurvEnergy4 g4 0 (-R) + 1)
  have hC_w0_pos : 0 < C_w0 := mul_pos hC_int_pos (by linarith [show 0 ≤ sliceCurvEnergy4 g4 0 (-R) from Real.sqrt_nonneg _])
  have hw0_global : ∀ t : ℝ, -R ≤ t → t < 0 →
      sliceCurvEnergy4 g4 0 t ≤ C_w0 * (R / (-t)) ^ δ := by
    intro t ht₁ ht₂
    have hg0 := sliceCurvEnergy4_zero_gronwall_le dev hR hΛ W le_rfl ht₁ ht₂
    obtain ⟨_, hH_nn, _⟩ := continuousOn_windowDeformationMax4 dev W (neg_pos.mpr ht₂) (by linarith)
    have hint_nn : 0 ≤ ∫ s in (-R)..t, windowDeformationMax4 dev Φ s :=
      intervalIntegral.integral_nonneg ht₁ fun s hs =>
        hH_nn s ⟨hs.1, by simpa using hs.2⟩
    have hexp_le : Real.exp (36 * Λ * ∫ s in (-R)..t, windowDeformationMax4 dev Φ s) ≤
        C_int * (R / (-t)) ^ δ :=
      le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h36_le_eff hint_nn))
        (hint_factor_eff (-R) t le_rfl ht₁ ht₂)
    have hrpow_pos : 0 < (R / (-t)) ^ δ := Real.rpow_pos_of_pos (div_pos hR (neg_pos.mpr ht₂)) δ
    have hw0R_le : sliceCurvEnergy4 g4 0 (-R) ≤ sliceCurvEnergy4 g4 0 (-R) + 1 := by linarith
    have hm := mul_le_mul hexp_le hw0R_le (Real.sqrt_nonneg _) (by positivity)
    dsimp [C_w0]
    linarith [show (C_int * (R / (-t)) ^ δ) * (sliceCurvEnergy4 g4 0 (-R) + 1) =
      (C_int * (sliceCurvEnergy4 g4 0 (-R) + 1)) * (R / (-t)) ^ δ by ring]
  -- Select dyadic anchor slices `s_cut m ∈ [-(5/4) d_m, -d_m]` minimizing `H(s)²`.
  have hexists_scut : ∀ m : ℕ,
      ∃ sm ∈ Icc (-(5 / 4 : ℝ) * dyadicScale4 R m) (-dyadicScale4 R m),
        (dyadicScale4 R m / 4) * (windowDeformationMax4 dev Φ sm) ^ 2 ≤
          ∫ s in (-(5 / 4 : ℝ) * dyadicScale4 R m)..(-dyadicScale4 R m),
            (windowDeformationMax4 dev Φ s) ^ 2 := by
    intro m
    let dm := dyadicScale4 R m
    have hdm_pos : 0 < dm := dyadicScale4_pos hR m
    have h2dm_le : 2 * dm ≤ R := two_mul_dyadicScale4_le hR m
    obtain ⟨hH_c, _, _⟩ := continuousOn_windowDeformationMax4 dev W hdm_pos (by linarith)
    have hsub : Icc (-(5 / 4 : ℝ) * dm) (-dm) ⊆ Icc (-R) (-dm) :=
      fun s hs => ⟨by linarith [hs.1], hs.2⟩
    have hab : -(5 / 4 : ℝ) * dm ≤ -dm := by linarith
    obtain ⟨sm, hsm_mem, _, hsm_int⟩ := exists_min_mul_le_intervalIntegral hab ((hH_c.mono hsub).pow 2)
    have hlen : (-dm) - (-(5 / 4 : ℝ) * dm) = dm / 4 := by ring
    rw [hlen] at hsm_int
    exact ⟨sm, hsm_mem, hsm_int⟩
  choose s_cut hs_cut_mem hs_cut_int using hexists_scut
  have hs_cut_mono : ∀ m : ℕ, s_cut m ≤ s_cut (m + 1) := by
    intro m
    have h1 := (hs_cut_mem m).2
    have h2 := (hs_cut_mem (m + 1)).1
    rw [dyadicScale4_succ] at h2
    linarith [dyadicScale4_pos hR m]
  have hs_cut_H_curr : ∀ m : ℕ,
      (dyadicScale4 R m) ^ 2 * (windowDeformationMax4 dev Φ (s_cut m)) ^ 2 ≤
        8 * dyadicDeformSq4 dev R Φ m := by
    intro m
    let dm := dyadicScale4 R m
    have hdm_pos : 0 < dm := dyadicScale4_pos hR m
    have h2dm_le : 2 * dm ≤ R := two_mul_dyadicScale4_le hR m
    obtain ⟨hH_c, _, _⟩ := continuousOn_windowDeformationMax4 dev W (half_pos hdm_pos) (by linarith)
    have hH2_c : ContinuousOn (fun s => (windowDeformationMax4 dev Φ s) ^ 2)
        (Icc (-2 * dm) (-(dm / 2))) :=
      (hH_c.mono fun s hs => ⟨by linarith [hs.1], hs.2⟩).pow 2
    have hu : -2 * dm ≤ -(5 / 4 : ℝ) * dm := by linarith
    have huv : -(5 / 4 : ℝ) * dm ≤ -dm := by linarith
    have hv : -dm ≤ -(dm / 2) := by linarith
    have hi1 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume (-2 * dm) (-(5 / 4 : ℝ) * dm) :=
      (hH2_c.mono (by rw [Set.uIcc_of_le hu]; exact fun s hs => ⟨hs.1, by linarith [hs.2]⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume (-(5 / 4 : ℝ) * dm) (-dm) :=
      (hH2_c.mono (by rw [Set.uIcc_of_le huv]; exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume (-dm) (-(dm / 2)) :=
      (hH2_c.mono (by rw [Set.uIcc_of_le hv]; exact fun s hs => ⟨by linarith [hs.1], hs.2⟩)).intervalIntegrable
    have ha1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hnn1 : 0 ≤ ∫ s in (-2 * dm)..(-(5 / 4 : ℝ) * dm), (windowDeformationMax4 dev Φ s) ^ 2 :=
      intervalIntegral.integral_nonneg hu fun _ _ => sq_nonneg _
    have hnn3 : 0 ≤ ∫ s in (-dm)..(-(dm / 2)), (windowDeformationMax4 dev Φ s) ^ 2 :=
      intervalIntegral.integral_nonneg hv fun _ _ => sq_nonneg _
    have hint_le : (dm / 4) * (windowDeformationMax4 dev Φ (s_cut m)) ^ 2 ≤
        ∫ s in (-2 * dm)..(-(dm / 2)), (windowDeformationMax4 dev Φ s) ^ 2 := by
      linarith [hs_cut_int m]
    have hm := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 4 * dm)
    have hM_nn : 0 ≤ dyadicDeformSq4 dev R Φ m := dyadicDeformSq4_nonneg dev hR W m
    unfold dyadicDeformSq4 at hM_nn ⊢
    dsimp [dm] at hm
    linarith [show (4 * dyadicScale4 R m) *
          ((dyadicScale4 R m / 4) * (windowDeformationMax4 dev Φ (s_cut m)) ^ 2) =
        (dyadicScale4 R m) ^ 2 * (windowDeformationMax4 dev Φ (s_cut m)) ^ 2 by ring,
      show (4 * dyadicScale4 R m) *
          (∫ s in (-2 * dyadicScale4 R m)..(-(dyadicScale4 R m / 2)),
            (windowDeformationMax4 dev Φ s) ^ 2) =
        4 * (dyadicScale4 R m *
          ∫ s in (-2 * dyadicScale4 R m)..(-(dyadicScale4 R m / 2)),
            (windowDeformationMax4 dev Φ s) ^ 2) by ring]
  have hs_cut_H_next : ∀ m : ℕ,
      (dyadicScale4 R m) ^ 2 * (windowDeformationMax4 dev Φ (s_cut (m + 1))) ^ 2 ≤
        8 * dyadicDeformSq4 dev R Φ m := by
    intro m
    let dm := dyadicScale4 R m
    have hdm_pos : 0 < dm := dyadicScale4_pos hR m
    have h2dm_le : 2 * dm ≤ R := two_mul_dyadicScale4_le hR m
    have hd_succ : dyadicScale4 R (m + 1) = dm / 2 := dyadicScale4_succ R m
    obtain ⟨hH_c, _, _⟩ := continuousOn_windowDeformationMax4 dev W (half_pos hdm_pos) (by linarith)
    have hH2_c : ContinuousOn (fun s => (windowDeformationMax4 dev Φ s) ^ 2)
        (Icc (-2 * dm) (-(dm / 2))) :=
      (hH_c.mono fun s hs => ⟨by linarith [hs.1], hs.2⟩).pow 2
    have hu : -2 * dm ≤ -(5 / 4 : ℝ) * (dm / 2) := by linarith
    have huv : -(5 / 4 : ℝ) * (dm / 2) ≤ -(dm / 2) := by linarith
    have hi1 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume
        (-2 * dm) (-(5 / 4 : ℝ) * (dm / 2)) :=
      (hH2_c.mono (by rw [Set.uIcc_of_le hu]; exact fun s hs => ⟨hs.1, by linarith [hs.2]⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s => (windowDeformationMax4 dev Φ s) ^ 2) volume
        (-(5 / 4 : ℝ) * (dm / 2)) (-(dm / 2)) :=
      (hH2_c.mono (by rw [Set.uIcc_of_le huv]; exact fun s hs => ⟨by linarith [hs.1], hs.2⟩)).intervalIntegrable
    have ha := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn1 : 0 ≤ ∫ s in (-2 * dm)..(-(5 / 4 : ℝ) * (dm / 2)), (windowDeformationMax4 dev Φ s) ^ 2 :=
      intervalIntegral.integral_nonneg hu fun _ _ => sq_nonneg _
    have hsc := hs_cut_int (m + 1)
    rw [hd_succ] at hsc
    have hint_le : ((dm / 2) / 4) * (windowDeformationMax4 dev Φ (s_cut (m + 1))) ^ 2 ≤
        ∫ s in (-2 * dm)..(-(dm / 2)), (windowDeformationMax4 dev Φ s) ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 8 * dm)
    unfold dyadicDeformSq4
    dsimp [dm] at hm
    linarith [show (8 * dyadicScale4 R m) *
          (((dyadicScale4 R m / 2) / 4) * (windowDeformationMax4 dev Φ (s_cut (m + 1))) ^ 2) =
        (dyadicScale4 R m) ^ 2 * (windowDeformationMax4 dev Φ (s_cut (m + 1))) ^ 2 by ring,
      show (8 * dyadicScale4 R m) *
          (∫ s in (-2 * dyadicScale4 R m)..(-(dyadicScale4 R m / 2)),
            (windowDeformationMax4 dev Φ s) ^ 2) =
        8 * (dyadicScale4 R m *
          ∫ s in (-2 * dyadicScale4 R m)..(-(dyadicScale4 R m / 2)),
            (windowDeformationMax4 dev Φ s) ^ 2) by ring]
  -- Apply `dyadic_slab_w1_step` on `[s_cut m, s_cut (m + 1)]` for every `m : ℕ`.
  let N_fn : ℕ → ℕ := fun m => 100 + Nat.ceil (100 * dyadicDeformSq4 dev R Φ m / η ^ 2)
  let E_fn : ℕ → ℝ := fun m => Real.exp (2 * c * (N_fn m : ℝ))
  let B₁ : ℝ := (24 / c) * (C_w0 * (2 : ℝ) ^ δ / R)
  have hB₁_pos : 0 < B₁ := by
    dsimp [B₁]
    exact mul_pos (by positivity) (div_pos (mul_pos hC_w0_pos (Real.rpow_pos_of_pos (by norm_num) δ)) hR)
  have hone_slab_η : ∀ {t_a t_b d : ℝ},
      -R ≤ t_a → t_a < t_b → t_b < 0 →
      0 < d → t_b - t_a ≤ 2 * d →
      (∀ s ∈ Icc t_a t_b, d / 2 ≤ -s) →
      (t_b - t_a) * (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) ≤ η ^ 2 →
      (t_b - t_a) * (windowDeformationMax4 dev Φ t_a + windowDeformationMax4 dev Φ t_b) ≤ η →
      let l := t_b - t_a
      let A := sSup (sliceCurvEnergy4 g4 0 '' Icc t_a t_b)
      ∀ t ∈ Icc t_a t_b,
        sliceCurvEnergy4 g4 1 t ≤
          (1 + C_slab1 Λ * η) * sliceCurvEnergy4 g4 1 t_a + C_slab1 Λ * η * (A / l) :=
    fun hta htab htb hd hl hsc hH2 hHe =>
      hone_slab_all dev hR hΛ W hta htab htb hd hl hsc hη_pos.le hη_le_slab hH2 hHe
  have hslab_m : ∀ (m : ℕ), ∀ t ∈ Icc (s_cut m) (s_cut (m + 1)),
      sliceCurvEnergy4 g4 1 t ≤
        E_fn m * sliceCurvEnergy4 g4 1 (s_cut m) +
          B₁ * E_fn m * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) := by
    intro m t ht
    let A_slab_m : ℝ := C_w0 * ((2 : ℝ) ^ (m + 2)) ^ δ
    have hAm_nn : 0 ≤ A_slab_m :=
      mul_nonneg hC_w0_pos.le (Real.rpow_nonneg (by positivity) δ)
    have hAm_bound : ∀ s ∈ Icc (s_cut m) (s_cut (m + 1)),
        sliceCurvEnergy4 g4 0 s ≤ A_slab_m := by
      intro s hs
      have hdm_pos := dyadicScale4_pos hR m
      have h2dm_le := two_mul_dyadicScale4_le hR m
      have hs_ge : -R ≤ s := by linarith [(hs_cut_mem m).1, hs.1, h2dm_le]
      have hs_neg_ge : dyadicScale4 R (m + 1) ≤ -s := by
        linarith [hs.2, (hs_cut_mem (m + 1)).2]
      have hs_neg_pos : 0 < -s := lt_of_lt_of_le (dyadicScale4_pos hR (m + 1)) hs_neg_ge
      have hs_lt0 : s < 0 := neg_pos.mp hs_neg_pos
      have hratio_le : R / (-s) ≤ (2 : ℝ) ^ (m + 2) := by
        have h1 : R / (-s) ≤ R / dyadicScale4 R (m + 1) :=
          div_le_div_of_nonneg_left hR.le (dyadicScale4_pos hR (m + 1)) hs_neg_ge
        have h2 : R / dyadicScale4 R (m + 1) = (2 : ℝ) ^ (m + 2) := by
          unfold dyadicScale4
          have hpow_ne : ((2 : ℝ) ^ (m + 1 + 1)) ≠ 0 := by positivity
          field_simp [hR.ne', hpow_ne]
        rwa [h2] at h1
      have hrpow_le : (R / (-s)) ^ δ ≤ ((2 : ℝ) ^ (m + 2)) ^ δ :=
        Real.rpow_le_rpow (div_nonneg hR.le hs_neg_pos.le) hratio_le hδ0.le
      exact le_trans (hw0_global s hs_ge hs_lt0) (mul_le_mul_of_nonneg_left hrpow_le hC_w0_pos.le)
    have hstep := dyadic_slab_w1_step dev hR hΛ W hη_pos hC1_pos hone_slab_η m
      (hs_cut_mem m) (hs_cut_mem (m + 1)) (hs_cut_H_curr m) (hs_cut_H_next m) hAm_nn hAm_bound t ht
    have hscale_eq : (24 / c) * (A_slab_m / dyadicScale4 R m) =
        B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) := by
      dsimp [A_slab_m, B₁]
      unfold dyadicScale4
      have hpow1 : ((2 : ℝ) ^ (m + 2)) ^ δ = (2 : ℝ) ^ (δ * ((m + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (m + 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have hpow2 : ((2 : ℝ) ^ (m + 1) : ℝ) = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ)) :=
        (Real.rpow_natCast (2 : ℝ) (m + 1)).symm
      rw [hpow1]
      have hdiv : C_w0 * (2 : ℝ) ^ (δ * ((m + 2 : ℕ) : ℝ)) / (R / (2 : ℝ) ^ (m + 1)) =
          (C_w0 / R) * ((2 : ℝ) ^ (δ * ((m + 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (m + 1)) := by
        have hp_ne : ((2 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
        field_simp [hR.ne', hp_ne]
      rw [hdiv, hpow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp_split : δ * ((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) =
          δ + (1 + δ) * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp_split, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    change sliceCurvEnergy4 g4 1 t ≤
      E_fn m * sliceCurvEnergy4 g4 1 (s_cut m) +
        (E_fn m * (24 / c)) * (A_slab_m / dyadicScale4 R m) at hstep
    have hstep' : sliceCurvEnergy4 g4 1 t ≤
        E_fn m * sliceCurvEnergy4 g4 1 (s_cut m) +
          E_fn m * ((24 / c) * (A_slab_m / dyadicScale4 R m)) := by
      linarith [show (E_fn m * (24 / c)) * (A_slab_m / dyadicScale4 R m) =
        E_fn m * ((24 / c) * (A_slab_m / dyadicScale4 R m)) by ring]
    rw [hscale_eq] at hstep'
    linarith
  -- Induct across `m : ℕ` with `P_prod m = ∏_{j < m} E_fn j`.
  let P_prod : ℕ → ℝ := fun m => ∏ j ∈ Finset.range m, E_fn j
  have hP_ge1 : ∀ m : ℕ, 1 ≤ P_prod m := by
    intro m
    induction m with
    | zero => dsimp [P_prod]; norm_num
    | succ k ih =>
      dsimp [P_prod] at ih ⊢
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (by dsimp [E_fn]; exact Real.one_le_exp (by positivity))
  have hw1_cut_ind : ∀ m : ℕ,
      sliceCurvEnergy4 g4 1 (s_cut m) ≤
        P_prod m * (sliceCurvEnergy4 g4 1 (s_cut 0) +
          2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) := by
    intro m
    induction m with
    | zero =>
      have hP0 : P_prod 0 = 1 := rfl
      rw [hP0, one_mul]
      have hp_pos : 0 < (2 : ℝ) ^ ((1 + δ) * ((0 + 1 : ℕ) : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      linarith [mul_pos hB₁_pos hp_pos]
    | succ k ih =>
      have h1 := hslab_m k (s_cut (k + 1)) ⟨hs_cut_mono k, le_rfl⟩
      have hE_pos : 0 < E_fn k := Real.exp_pos _
      have hm1 := mul_le_mul_of_nonneg_left ih hE_pos.le
      have hPk1 : P_prod (k + 1) = E_fn k * P_prod k := by
        dsimp [P_prod]; rw [Finset.prod_range_succ]; ring
      have hp_k1_pos : 0 < (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hm_P : B₁ * E_fn k * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)) ≤
          P_prod (k + 1) * (B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) := by
        rw [hPk1]
        have hm := mul_le_mul_of_nonneg_left (hP_ge1 k)
          (mul_nonneg (mul_nonneg hB₁_pos.le hE_pos.le) hp_k1_pos.le)
        linarith [show (B₁ * E_fn k * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) * 1 =
            B₁ * E_fn k * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)) by ring,
          show (B₁ * E_fn k * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) * P_prod k =
            (E_fn k * P_prod k) * (B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) by ring]
      have hstep_3 : sliceCurvEnergy4 g4 1 (s_cut (k + 1)) ≤
          P_prod (k + 1) * (sliceCurvEnergy4 g4 1 (s_cut 0) +
            3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) := by
        rw [hPk1] at hm_P ⊢
        linarith [show E_fn k * (P_prod k * (sliceCurvEnergy4 g4 1 (s_cut 0) +
              2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)))) +
            (E_fn k * P_prod k) * (B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) =
          (E_fn k * P_prod k) * (sliceCurvEnergy4 g4 1 (s_cut 0) +
            3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) by ring]
      have hpow_step : 3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)) ≤
          2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 2 : ℕ) : ℝ)) := by
        have hexp_add : (1 + δ) * ((k + 2 : ℕ) : ℝ) =
            (1 + δ) + (1 + δ) * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + δ) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2_le (by positivity : 0 ≤ 2 * B₁)) hp_k1_pos.le
        linarith [show 3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)) ≤
            (2 * B₁ * 2) * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)) by nlinarith [hB₁_pos, hp_k1_pos],
          show 2 * B₁ * ((2 : ℝ) ^ (1 + δ) * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ))) =
            (2 * B₁ * (2 : ℝ) ^ (1 + δ)) * (2 : ℝ) ^ ((1 + δ) * ((k + 1 : ℕ) : ℝ)) by ring]
      exact le_trans hstep_3 (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hpow_step) (le_trans zero_le_one (hP_ge1 (k + 1))))
  -- Bound `P_prod (m + 1) ≤ exp C_exp * (2 : ℝ) ^ (δ * (m : ℝ))` via `hdyad m`.
  let C_exp : ℝ := (3 / 2 : ℝ) * δ * Real.log 2 + (800 * C_slab1 Λ * I₀) / η
  have hP_bound : ∀ m : ℕ,
      P_prod (m + 1) ≤ Real.exp C_exp * (2 : ℝ) ^ (δ * (m : ℝ)) := by
    intro m
    have hprod_eq : P_prod (m + 1) =
        Real.exp (2 * c * ∑ j ∈ Finset.range (m + 1), (N_fn j : ℝ)) := by
      dsimp [P_prod, E_fn]
      rw [← Real.exp_sum, Finset.mul_sum]
    rw [hprod_eq]
    have hNj_le : ∀ j : ℕ, (N_fn j : ℝ) ≤ 101 + (100 / η ^ 2) * dyadicDeformSq4 dev R Φ j := by
      intro j
      dsimp [N_fn]
      push_cast
      have hnn : 0 ≤ 100 * dyadicDeformSq4 dev R Φ j / η ^ 2 :=
        div_nonneg (mul_nonneg (by norm_num) (dyadicDeformSq4_nonneg dev hR W j)) (sq_nonneg η)
      have hceil : (Nat.ceil (100 * dyadicDeformSq4 dev R Φ j / η ^ 2) : ℝ) ≤
          100 * dyadicDeformSq4 dev R Φ j / η ^ 2 + 1 := (Nat.ceil_lt_add_one hnn).le
      linarith [show 100 * dyadicDeformSq4 dev R Φ j / η ^ 2 =
        (100 / η ^ 2) * dyadicDeformSq4 dev R Φ j by ring]
    have hsum_N : (∑ j ∈ Finset.range (m + 1), (N_fn j : ℝ)) ≤
        101 * ((m : ℝ) + 1) +
          (100 / η ^ 2) * (4 * I₀ + 4 * ε_low ^ 2 * ((m : ℝ) + 2) * Real.log 2) := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (m + 1)) => hNj_le j
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum] at h1
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left (hdyad m) (by positivity : 0 ≤ 100 / η ^ 2)
      linarith [show ((m : ℝ) + 1) * 101 = 101 * ((m : ℝ) + 1) by ring]
    have hm_2c := mul_le_mul_of_nonneg_left hsum_N (by positivity : 0 ≤ 2 * c)
    have hexp_alg :
        2 * c * (101 * ((m : ℝ) + 1) +
          (100 / η ^ 2) * (4 * I₀ + 4 * ε_low ^ 2 * ((m : ℝ) + 2) * Real.log 2)) ≤
        C_exp + (δ * (m : ℝ)) * Real.log 2 := by
      have ht1 : (202 * c) * ((m : ℝ) + 1) ≤ ((δ / 2) * Real.log 2) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h202c_le (by positivity)
      have ht2 : ((800 * C_slab1 Λ * ε_low ^ 2) / η) * (((m : ℝ) + 2) * Real.log 2) ≤
          (δ / 2) * (((m : ℝ) + 2) * Real.log 2) :=
        mul_le_mul_of_nonneg_right hε_sq_le (by positivity)
      have hrew : 2 * c * (101 * ((m : ℝ) + 1) +
            (100 / η ^ 2) * (4 * I₀ + 4 * ε_low ^ 2 * ((m : ℝ) + 2) * Real.log 2)) =
          (202 * c) * ((m : ℝ) + 1) + (800 * C_slab1 Λ * I₀) / η +
            ((800 * C_slab1 Λ * ε_low ^ 2) / η) * (((m : ℝ) + 2) * Real.log 2) := by
        dsimp [c]; field_simp [hη_pos.ne']; ring
      rw [hrew]
      dsimp [C_exp]
      linarith [show ((δ / 2) * Real.log 2) * ((m : ℝ) + 1) + (800 * C_slab1 Λ * I₀) / η +
            (δ / 2) * (((m : ℝ) + 2) * Real.log 2) =
          ((3 / 2 : ℝ) * δ * Real.log 2 + (800 * C_slab1 Λ * I₀) / η) +
            (δ * (m : ℝ)) * Real.log 2 by ring]
    have hexp_le := Real.exp_le_exp.mpr (le_trans hm_2c hexp_alg)
    rw [Real.exp_add] at hexp_le
    have hrpow2 : Real.exp ((δ * (m : ℝ)) * Real.log 2) = (2 : ℝ) ^ (δ * (m : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [hrpow2] at hexp_le
  -- Bound `w₁(t)` on the initial collar `[-R, -(R / 2)]` (which covers `t < s_cut 0`).
  have hw1_init_cont : ContinuousOn (sliceCurvEnergy4 g4 1) (Icc (-R) (-(R / 2))) :=
    continuousOn_sliceCurvEnergy4 dev hΛ W 1 (half_pos hR) (by linarith)
  have hw1_init_bdd : BddAbove (sliceCurvEnergy4 g4 1 '' Icc (-R) (-(R / 2))) :=
    (isCompact_Icc.image_of_continuousOn hw1_init_cont).bddAbove
  let M_init : ℝ := sSup (sliceCurvEnergy4 g4 1 '' Icc (-R) (-(R / 2)))
  have hM_init_nn : 0 ≤ M_init :=
    le_trans (Real.sqrt_nonneg _) (le_csSup hw1_init_bdd ⟨-R, ⟨le_rfl, by linarith⟩, rfl⟩)
  -- Master solution constant `C_sol ≥ 1`.
  let C_w1_dyad : ℝ :=
    Real.exp C_exp * (R * sliceCurvEnergy4 g4 1 (s_cut 0) + 32 * R * B₁)
  let C_sol : ℝ :=
    max 1 (max C_w0 (max (4 * I₀) (max (R * M_init) C_w1_dyad)))
  have hC_sol_ge1 : 1 ≤ C_sol := le_max_left _ _
  have hC_w0_le : C_w0 ≤ C_sol := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_int_le : C_int ≤ C_sol := by
    have h1 : C_int ≤ C_w0 := by
      dsimp [C_w0]
      have hw0R_nn : 0 ≤ sliceCurvEnergy4 g4 0 (-R) := Real.sqrt_nonneg _
      nlinarith [hC_int_pos]
    exact le_trans h1 hC_w0_le
  have h4I0_le : 4 * I₀ ≤ C_sol :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hI0_le : I₀ ≤ C_sol := by linarith [hI₀_nn]
  have hRM_le : R * M_init ≤ C_sol :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hCw1_le : C_w1_dyad ≤ C_sol :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C_sol, hC_sol_ge1, ?_, ?_, ?_, ?_, ?_, hanchor⟩
  · -- (1) `exp (K_amp * ∫ H) ≤ C_sol * (R / (-t₂)) ^ δ`.
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    obtain ⟨_, hH_nn, _⟩ := continuousOn_windowDeformationMax4 dev W (neg_pos.mpr ht₂) (by linarith)
    have hint_nn : 0 ≤ ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s :=
      intervalIntegral.integral_nonneg ht₁₂ fun s hs =>
        hH_nn s ⟨le_trans ht₁ hs.1, by simpa using hs.2⟩
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK_le_eff hint_nn)
    have h2 := hint_factor_eff t₁ t₂ ht₁ ht₁₂ ht₂
    have hrpow_nn : 0 ≤ (R / (-t₂)) ^ δ := Real.rpow_nonneg (div_nonneg hR.le (neg_pos.mpr ht₂).le) δ
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right hC_int_le hrpow_nn))
  · -- (2a) Global log moment `∫_r^R v H(-v)² dv ≤ C_sol + ε_low² log(R / r)`.
    intro r hr_pos hr_le
    linarith [hmom r hr_pos hr_le]
  · -- (2b) Dyadic second-moment sum `∑_{j ≤ m} M_j² ≤ C_sol + 4 ε_low² (m + 2) log 2`.
    intro m
    linarith [hdyad m]
  · -- (3) `w₀(t) ≤ C_sol * (R / (-t)) ^ δ`.
    intro t ht₁ ht₂
    have hrpow_nn : 0 ≤ (R / (-t)) ^ δ := Real.rpow_nonneg (div_nonneg hR.le (neg_pos.mpr ht₂).le) δ
    exact le_trans (hw0_global t ht₁ ht₂) (mul_le_mul_of_nonneg_right hC_w0_le hrpow_nn)
  · -- (4) `w₁(t) ≤ C_sol * (-t)⁻¹ * (R / (-t)) ^ (2 * δ)` for all `t ∈ [-R, 0)`.
    intro t ht₁ ht₂
    have htau_pos : 0 < -t := neg_pos.mpr ht₂
    have htau_le_R : -t ≤ R := by linarith
    have hratio_ge1 : 1 ≤ R / (-t) := (one_le_div htau_pos).mpr htau_le_R
    have hrpow2_ge1 : 1 ≤ (R / (-t)) ^ (2 * δ) := Real.one_le_rpow hratio_ge1 (by positivity)
    have hR_inv_tau : 1 ≤ R * (-t)⁻¹ := by
      rwa [← div_eq_mul_inv]
    by_cases hinit : t < s_cut 0
    · -- Initial collar `[-R, s_cut 0) ⊆ [-R, -(R / 2)]`.
      have hs0_le : s_cut 0 ≤ -(R / 2) := by
        have h := (hs_cut_mem 0).2
        unfold dyadicScale4 at h; norm_num at h
        linarith
      have ht_mem : t ∈ Icc (-R) (-(R / 2)) := ⟨ht₁, le_trans hinit.le hs0_le⟩
      have hw1_le_M : sliceCurvEnergy4 g4 1 t ≤ M_init := le_csSup hw1_init_bdd ⟨t, ht_mem, rfl⟩
      have hfac_ge1 : 1 ≤ (R * (-t)⁻¹) * (R / (-t)) ^ (2 * δ) :=
        one_le_mul_of_one_le_of_one_le hR_inv_tau hrpow2_ge1
      have hm := mul_le_mul_of_nonneg_left hfac_ge1 hM_init_nn
      have hrew : M_init * ((R * (-t)⁻¹) * (R / (-t)) ^ (2 * δ)) =
          (R * M_init) * (-t)⁻¹ * (R / (-t)) ^ (2 * δ) := by ring
      rw [mul_one] at hm
      rw [hrew] at hm
      exact le_trans hw1_le_M (le_trans hm
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hRM_le (inv_pos.mpr htau_pos).le)
          (le_trans zero_le_one hrpow2_ge1)))
    · -- Dyadic region `s_cut 0 ≤ t < 0`: pick `K = 1 + ⌈2 R / (-t)⌉₊` so `t ≤ s_cut K`.
      have hs0_le_t : s_cut 0 ≤ t := le_of_not_gt hinit
      let K : ℕ := 1 + Nat.ceil (2 * R / (-t))
      have hK_ge1 : 1 ≤ K := Nat.le_add_right 1 _
      have ht_le_sK : t ≤ s_cut K := by
        have hceil : 2 * R / (-t) ≤ (Nat.ceil (2 * R / (-t)) : ℝ) := Nat.le_ceil _
        have hK_ge_r : 2 * R / (-t) ≤ (K : ℝ) := by
          dsimp [K]; push_cast; linarith
        have hpow_ge : (K + 1 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
          simpa using nat_cast_le_two_pow (K + 1)
        have h54_le : (5 / 4 : ℝ) * R / (-t) ≤ (2 : ℝ) ^ (K + 1) := by
          have h1 : (5 / 4 : ℝ) * R / (-t) ≤ 2 * R / (-t) := by
            have : (5 / 4 : ℝ) * R ≤ 2 * R := by linarith
            exact div_le_div_of_nonneg_right this htau_pos.le
          linarith
        have hdK_le : (5 / 4 : ℝ) * dyadicScale4 R K ≤ -t := by
          unfold dyadicScale4
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
          have hm := (div_le_iff₀ htau_pos).mp h54_le
          rw [show (5 / 4 : ℝ) * (R / (2 : ℝ) ^ (K + 1)) = ((5 / 4 : ℝ) * R) / (2 : ℝ) ^ (K + 1) by ring]
          exact (div_le_iff₀ hpow_pos).mpr (by linarith)
        have hsK_ge := (hs_cut_mem K).1
        linarith
      obtain ⟨m, _, ht_in_m⟩ := exists_mem_Icc_of_monotone_chain (f := s_cut) hK_ge1
        (fun i _ => hs_cut_mono i) hs0_le_t ht_le_sK
      -- Apply `hslab_m` + `hw1_cut_ind` + `hP_bound` on `[s_cut m, s_cut (m + 1)]`.
      have h1 := hslab_m m t ht_in_m
      have h2 := hw1_cut_ind m
      have hEm_pos : 0 < E_fn m := Real.exp_pos _
      have hm1 := mul_le_mul_of_nonneg_left h2 hEm_pos.le
      have hPm1 : P_prod (m + 1) = E_fn m * P_prod m := by
        dsimp [P_prod]; rw [Finset.prod_range_succ]; ring
      have hp_m1_pos : 0 < (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hm_P : B₁ * E_fn m * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) ≤
          P_prod (m + 1) * (B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) := by
        rw [hPm1]
        have hm := mul_le_mul_of_nonneg_left (hP_ge1 m)
          (mul_nonneg (mul_nonneg hB₁_pos.le hEm_pos.le) hp_m1_pos.le)
        linarith [show (B₁ * E_fn m * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) * 1 =
            B₁ * E_fn m * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) by ring,
          show (B₁ * E_fn m * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) * P_prod m =
            (E_fn m * P_prod m) * (B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) by ring]
      have hpow_step : 3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) ≤
          2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ)) := by
        have hexp_add : (1 + δ) * ((m + 2 : ℕ) : ℝ) =
            (1 + δ) + (1 + δ) * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + δ) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2_le (by positivity : 0 ≤ 2 * B₁)) hp_m1_pos.le
        linarith [show 3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) ≤
            (2 * B₁ * 2) * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) by nlinarith [hB₁_pos, hp_m1_pos],
          show 2 * B₁ * ((2 : ℝ) ^ (1 + δ) * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) =
            (2 * B₁ * (2 : ℝ) ^ (1 + δ)) * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)) by ring]
      have hw1_t_raw : sliceCurvEnergy4 g4 1 t ≤
          P_prod (m + 1) * (sliceCurvEnergy4 g4 1 (s_cut 0) +
            2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ))) := by
        have h3 : sliceCurvEnergy4 g4 1 t ≤
            P_prod (m + 1) * (sliceCurvEnergy4 g4 1 (s_cut 0) +
              3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) := by
          rw [hPm1] at hm_P ⊢
          linarith [show E_fn m * (P_prod m * (sliceCurvEnergy4 g4 1 (s_cut 0) +
                2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ)))) +
              (E_fn m * P_prod m) * (B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) =
            (E_fn m * P_prod m) * (sliceCurvEnergy4 g4 1 (s_cut 0) +
              3 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 1 : ℕ) : ℝ))) by ring]
        exact le_trans h3 (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hpow_step) (le_trans zero_le_one (hP_ge1 (m + 1))))
      have hbrack_nn : 0 ≤ sliceCurvEnergy4 g4 1 (s_cut 0) +
          2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ)) :=
        add_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).le)
      have hw1_t_exp := le_trans hw1_t_raw
        (mul_le_mul_of_nonneg_right (hP_bound m) hbrack_nn)
      -- Compare `2 ^ m` and `2 ^ (m + 2)` with `R / (-t)` using `-t ≤ -s_cut m ≤ (5/4) d_m ≤ R / 2^m`.
      have h2m_le : (2 : ℝ) ^ m ≤ R / (-t) := by
        have htau_le_dm : -t ≤ R / (2 : ℝ) ^ m := by
          have h1 : -t ≤ -s_cut m := neg_le_neg ht_in_m.1
          have h2 : -s_cut m ≤ (5 / 4 : ℝ) * dyadicScale4 R m := by linarith [(hs_cut_mem m).1]
          have h3 : (5 / 4 : ℝ) * dyadicScale4 R m ≤ R / (2 : ℝ) ^ m := by
            unfold dyadicScale4
            rw [pow_succ']
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
            have h58 : (5 / 4 : ℝ) * (R / (2 * (2 : ℝ) ^ m)) = (5 / 8 : ℝ) * (R / (2 : ℝ) ^ m) := by ring
            rw [h58]
            have hrat_pos : 0 ≤ R / (2 : ℝ) ^ m := div_nonneg hR.le hpow_pos.le
            linarith
          exact le_trans h1 (le_trans h2 h3)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hm := (le_div_iff₀ hpow_pos).mp htau_le_dm
        exact (le_div_iff₀ htau_pos).mpr (by linarith)
      have h2m_δ_le : (2 : ℝ) ^ (δ * (m : ℝ)) ≤ (R / (-t)) ^ δ := by
        have h1 : (2 : ℝ) ^ (δ * (m : ℝ)) = ((2 : ℝ) ^ m) ^ δ := by
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        rw [h1]
        exact Real.rpow_le_rpow (by positivity) h2m_le hδ0.le
      have h2m_δ_le_2δ : (2 : ℝ) ^ (δ * (m : ℝ)) ≤ (R / (-t)) ^ (2 * δ) :=
        le_trans h2m_δ_le (Real.rpow_le_rpow_of_exponent_le hratio_ge1 (by linarith))
      have h2m2_comb :
          (2 : ℝ) ^ (δ * (m : ℝ)) * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ)) ≤
            16 * (R * (-t)⁻¹) * (R / (-t)) ^ (2 * δ) := by
        have hsplit : (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ)) =
            (2 : ℝ) ^ (2 * (1 + δ)) * (2 : ℝ) ^ ((m : ℝ) + δ * (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        have h16 : (2 : ℝ) ^ (2 * (1 + δ)) ≤ 16 := by
          calc (2 : ℝ) ^ (2 * (1 + δ)) ≤ (2 : ℝ) ^ ((4 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            _ = (2 : ℝ) ^ (4 : ℕ) := Real.rpow_natCast 2 4
            _ = 16 := by norm_num
        have hsplit2 : (2 : ℝ) ^ (δ * (m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) + δ * (m : ℝ)) =
            (2 : ℝ) ^ m * ((2 : ℝ) ^ (δ * (m : ℝ)) * (2 : ℝ) ^ (δ * (m : ℝ))) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          ring
        have hprod_2m : (2 : ℝ) ^ m * ((2 : ℝ) ^ (δ * (m : ℝ)) * (2 : ℝ) ^ (δ * (m : ℝ))) ≤
            (R / (-t)) * ((R / (-t)) ^ δ * (R / (-t)) ^ δ) :=
          mul_le_mul h2m_le
            (mul_le_mul h2m_δ_le h2m_δ_le
              (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (div_nonneg hR.le htau_pos.le) _))
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
            (div_nonneg hR.le htau_pos.le)
        have hrpow_sq : (R / (-t)) ^ δ * (R / (-t)) ^ δ = (R / (-t)) ^ (2 * δ) := by
          rw [← Real.rpow_add (div_pos hR htau_pos)]
          congr 1; ring
        rw [hrpow_sq] at hprod_2m
        rw [hsplit]
        have hrearr : (2 : ℝ) ^ (δ * (m : ℝ)) *
              ((2 : ℝ) ^ (2 * (1 + δ)) * (2 : ℝ) ^ ((m : ℝ) + δ * (m : ℝ))) =
            (2 : ℝ) ^ (2 * (1 + δ)) *
              ((2 : ℝ) ^ (δ * (m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) + δ * (m : ℝ))) := by ring
        rw [hrearr, hsplit2]
        have hm := mul_le_mul h16 hprod_2m (by positivity) (by norm_num)
        have hrhs_eq : 16 * ((R / (-t)) * (R / (-t)) ^ (2 * δ)) =
            16 * (R * (-t)⁻¹) * (R / (-t)) ^ (2 * δ) := by
          nth_rw 1 [div_eq_mul_inv]
          ring
        rwa [hrhs_eq] at hm
      have ht1_le : (2 : ℝ) ^ (δ * (m : ℝ)) * sliceCurvEnergy4 g4 1 (s_cut 0) ≤
          (R * sliceCurvEnergy4 g4 1 (s_cut 0)) * (-t)⁻¹ * (R / (-t)) ^ (2 * δ) := by
        have hw10_nn : 0 ≤ sliceCurvEnergy4 g4 1 (s_cut 0) := Real.sqrt_nonneg _
        have hm_a := mul_le_mul hR_inv_tau h2m_δ_le_2δ (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg hR.le (inv_pos.mpr htau_pos).le)
        rw [one_mul] at hm_a
        have hm_b := mul_le_mul_of_nonneg_right hm_a hw10_nn
        linarith [show (R * (-t)⁻¹ * (R / (-t)) ^ (2 * δ)) * sliceCurvEnergy4 g4 1 (s_cut 0) =
            (R * sliceCurvEnergy4 g4 1 (s_cut 0)) * (-t)⁻¹ * (R / (-t)) ^ (2 * δ) by ring,
          show (2 : ℝ) ^ (δ * (m : ℝ)) * sliceCurvEnergy4 g4 1 (s_cut 0) =
            sliceCurvEnergy4 g4 1 (s_cut 0) * (2 : ℝ) ^ (δ * (m : ℝ)) by ring]
      have ht2_le : (2 : ℝ) ^ (δ * (m : ℝ)) *
            (2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ))) ≤
          (32 * R * B₁) * (-t)⁻¹ * (R / (-t)) ^ (2 * δ) := by
        have hm := mul_le_mul_of_nonneg_left h2m2_comb (by positivity : 0 ≤ 2 * B₁)
        linarith [show (2 : ℝ) ^ (δ * (m : ℝ)) *
              (2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ))) =
            (2 * B₁) * ((2 : ℝ) ^ (δ * (m : ℝ)) * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ))) by ring,
          show (2 * B₁) * (16 * (R * (-t)⁻¹) * (R / (-t)) ^ (2 * δ)) =
            (32 * R * B₁) * (-t)⁻¹ * (R / (-t)) ^ (2 * δ) by ring]
      have hcomb := mul_le_mul_of_nonneg_left (add_le_add ht1_le ht2_le) (Real.exp_pos C_exp).le
      have hdyad_t : sliceCurvEnergy4 g4 1 t ≤
          C_w1_dyad * (-t)⁻¹ * (R / (-t)) ^ (2 * δ) := by
        dsimp [C_w1_dyad]
        linarith [show Real.exp C_exp * ((2 : ℝ) ^ (δ * (m : ℝ)) *
              (sliceCurvEnergy4 g4 1 (s_cut 0) +
                2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ)))) =
            Real.exp C_exp * ((2 : ℝ) ^ (δ * (m : ℝ)) * sliceCurvEnergy4 g4 1 (s_cut 0) +
              (2 : ℝ) ^ (δ * (m : ℝ)) *
                (2 * B₁ * (2 : ℝ) ^ ((1 + δ) * ((m + 2 : ℕ) : ℝ)))) by ring,
          show Real.exp C_exp *
              ((R * sliceCurvEnergy4 g4 1 (s_cut 0)) * (-t)⁻¹ * (R / (-t)) ^ (2 * δ) +
                (32 * R * B₁) * (-t)⁻¹ * (R / (-t)) ^ (2 * δ)) =
            (Real.exp C_exp * (R * sliceCurvEnergy4 g4 1 (s_cut 0) + 32 * R * B₁)) *
              (-t)⁻¹ * (R / (-t)) ^ (2 * δ) by ring]
      exact le_trans hdyad_t
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCw1_le (inv_pos.mpr htau_pos).le)
          (le_trans zero_le_one hrpow2_ge1))

end TruthMines.VacuumShrinkingEndContinuation
end
