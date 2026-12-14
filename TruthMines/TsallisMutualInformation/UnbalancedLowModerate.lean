module

public import TruthMines.TsallisMutualInformation.LowCorrelation

/-!
# Positive-`W₁` Arbitrary-Bias, Extreme-Bias & Moderate-Correlation (`|ρ| ≤ 5/7`) Closure

Extends the low- and moderate-correlation theory of **Conjecture 3.11** of Javanmard, Mirrokni,
and Woodruff (`arXiv:2612.11578`) and its Unbalanced Courtade–Kumar Shannon mutual information
consequence to general arbitrary-bias Boolean functions with **nonzero linear Fourier weight
`W₁(f) > 0`**:

1. **Correlation-Sign Symmetry & Strict Origin-Dissipation Equality Characterization**:
   Proves `DDeficit_neg_corr` (`DDeficit (-ρ) f = DDeficit ρ f`),
   `DDeficit_lt_of_strict_origin_dissipation`, and `tsallisMI_conjecture_of_origin_dissipation`,
   establishing full two-way `↔ IsZeroOneDictator g` equality uniqueness on `0 < |ρ| < 1` for both
   order-1/2 Tsallis and Shannon mutual information from strict differential dissipation on any
   arbitrarily small origin neighborhood `(0, δ)`.
2. **Positive-`W₁` Arbitrary-Bias Dual-Bonami Closure on `0 < |ρ| ≤ √3 / 3`**:
   Decomposes `T_ρ (2g - 1) - E[2g - 1]` into its exact degree-1 Fourier contribution and
   hypercontractively damped degree-`≥ 2` tail (`DDeficit_le_of_W1_and_dual_bonami`), resolving
   Conjecture 3.11 with strict inequality across `0 < |ρ| ≤ √3 / 3` whenever
   `(W₁(f) / (4 min(p, 1 - p)^{3/2})) ρ² + 9 ρ⁴ < √2 - D(ρ)`
   (`tsallisMI_linear_fourier_cap_unbalanced`).
3. **Unconditional Uniform-in-`W₁` Extreme Tail-Bias Closure (`min(E g, 1 - E g) → 0⁺`)**:
   Combines `DDeficit_le_of_W1_and_dual_bonami` with the level-1 Talagrand–Chang inequality
   `W₁(f)³ ≤ 960 min(E g, 1 - E g)⁵` (`level_one_pow_le_of_isZeroOne` at `m = 3`) to cancel the
   `p^{-3/2}` curvature singularity **with zero assumption on `W₁(f)`**, proving strict inequality
   along the explicit `(ρ, p)` curve (`tsallisMI_extreme_bias_unbalanced`) and uniformly across all
   `0 < |ρ| ≤ 1/10` and `min(E g, 1 - E g) ≤ 1 / 671846400`
   (`tsallisMI_uniform_extreme_bias_tenth`).
4. **Moderate-Correlation Spectral Damping up to the High-Correlation Threshold `|ρ| ≤ 5/7`**:
   Proves the sharpened 3-tier spectral variance bound
   `E[(T_ρ f - E f)²] ≤ ρ² W₁(f) + ρ⁴ W₂(f) + ρ⁶ (4p(1 - p) - W₁(f) - W₂(f))` across all `|ρ| ≤ 1`,
   yielding `tsallisMI_moderate_spectral_cap_unbalanced` and the explicit degree-`≥ 3` closure
   `tsallisMI_degree_three_moderate_5_7_unbalanced` across **all `0 < |ρ| ≤ 5/7`** (bridging
   `1/√3 < |ρ| ≤ 5/7` directly to the `[5/7, 1]` high-correlation regime) for arbitrary biases
   `E g ∈ [63/200, 137/200]`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open scoped Nat
open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.LowCorrelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## 1. Correlation-Sign Symmetry & Strict Origin-Neighborhood Dissipation Bridge -/

omit [Fintype ι] [DecidableEq ι] in
private lemma chi_comp_not (S : Finset ι) (x : ι → Bool) :
    chi S (fun i => !x i) = (-1 : ℝ) ^ S.card * chi S x := by
  unfold chi
  have hsgn : ∀ i : ι, sgn (!x i) = (-1 : ℝ) * sgn (x i) := by
    intro i; cases x i <;> simp [sgn]
  simp_rw [hsgn]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem T_neg_corr (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T (-ρ) f x = T ρ f (fun i => !x i) := by
  rw [T_eq_sum_fc (-ρ) f x, T_eq_sum_fc ρ f (fun i => !x i)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [chi_comp_not]
  have hpow : (-ρ) ^ S.card = (-1 : ℝ) ^ S.card * ρ ^ S.card := by
    have : -ρ = (-1 : ℝ) * ρ := by ring
    rw [this, mul_pow]
  rw [hpow]; ring

theorem DDeficit_abs_corr (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    DDeficit |ρ| f = DDeficit ρ f := by
  rcases abs_choice ρ with h | h <;> rw [h]
  exact DDeficit_neg_corr ρ f

/-- **Strict Origin-Neighborhood Differential Dissipation Bridge (Signed Form)**:
if a non-constant Boolean function `f` satisfies nonstrict differential dissipation on `(0, ρ)`
(`0 < ρ ≤ 1`) and *strict* differential dissipation `derivD r < E[derivD(T_r f) * TDeriv r f]` on
some arbitrarily small origin neighborhood `(0, δ)` (`0 < δ ≤ ρ`), then the strict order-1/2
Tsallis deficit bound `DDeficit s f < √2 - D s` holds for all `s` with `0 < |s| ≤ ρ`. -/
theorem DDeficit_lt_of_strict_origin_dissipation {δ ρ : ℝ}
    (hδ0 : 0 < δ) (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hnc : ¬ IsConst f)
    (hstrict : ∀ r ∈ Set.Ioo 0 δ, derivD r < E (fun x => derivD (T r f x) * TDeriv r f x))
    (hdiss : ∀ r ∈ Set.Ioo 0 ρ, derivD r ≤ E (fun x => derivD (T r f x) * TDeriv r f x))
    {s : ℝ} (hs0 : 0 < |s|) (hsρ : |s| ≤ ρ) :
    DDeficit s f < Real.sqrt 2 - D s := by
  rw [← DDeficit_abs_corr s f, ← D_abs s]
  set u := |s|
  set r₀ := min δ u
  have hr₀_pos : 0 < r₀ := lt_min hδ0 hs0
  have hr₀_le_δ : r₀ ≤ δ := min_le_left δ u
  have hr₀_le_u : r₀ ≤ u := min_le_right δ u
  have hr₀_le_ρ : r₀ ≤ ρ := hr₀_le_δ.trans hδρ
  let G : ℝ → ℝ := fun z => E (fun x => D (T z f x)) - D z
  have hcontE : Continuous (fun z : ℝ => E (fun x => D (T z f x))) := by
    unfold E
    exact (continuous_finsetSum _ fun x _ =>
      continuous_D.comp (continuous_T_corr f x)).div_const _
  have hG_cont0 : ContinuousOn G (Set.Icc 0 r₀) := (hcontE.sub continuous_D).continuousOn
  have hG_deriv0 : ∀ r ∈ interior (Set.Icc 0 r₀),
      HasDerivWithinAt G
        (E (fun x => derivD (T r f x) * TDeriv r f x) - derivD r)
        (interior (Set.Icc 0 r₀)) r := by
    rw [interior_Icc]
    intro r hr
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], lt_of_lt_of_le hr.2 (hr₀_le_ρ.trans hρ1)⟩
    exact ((hasDerivAt_E_D_T hr_abs hf hnc).sub (hasDerivAt_D hr_abs)).hasDerivWithinAt
  have hG_pos0 : ∀ r ∈ interior (Set.Icc 0 r₀),
      0 < E (fun x => derivD (T r f x) * TDeriv r f x) - derivD r := by
    rw [interior_Icc]
    intro r hr
    linarith [hstrict r ⟨hr.1, lt_of_lt_of_le hr.2 hr₀_le_δ⟩]
  have hsmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 r₀) hG_cont0 hG_deriv0 hG_pos0
  have hlt0 : G 0 < G r₀ := hsmono ⟨le_rfl, hr₀_pos.le⟩ ⟨hr₀_pos.le, le_rfl⟩ hr₀_pos
  have hG0 : (E fun x => D (T 0 f x)) - D 0 = D (E f) - Real.sqrt 2 := by
    simp only [T_zero, E_const, D_zero]
  have hanchor : DDeficit r₀ f < Real.sqrt 2 - D r₀ := by
    dsimp [G] at hlt0; rw [hG0] at hlt0; unfold DDeficit; linarith
  exact DDeficit_lt_of_anchor_and_dissipation hr₀_pos hr₀_le_ρ hρ1 hf hnc hanchor
    (fun r hr => hdiss r ⟨lt_trans hr₀_pos hr.1, hr.2⟩) ⟨hr₀_le_u, hsρ⟩

/-- **Complete Two-Way Equality Characterization via Strict Origin-Neighborhood Dissipation**:
if a `{0, 1}` Boolean function `g` is neither constant nor a coordinate dictator/anti-dictator, and
`f = 2g - 1` satisfies nonstrict differential dissipation on `(0, ρ)` (`0 < ρ ≤ 1`) together with
strict differential dissipation on some `(0, δ)` (`0 < δ ≤ ρ`), then `g` satisfies **strict**
inequality in both Conjecture 3.11 and the Unbalanced Courtade–Kumar Theorem across all
`0 < |s| ≤ ρ` (`|s| < 1`); conversely, coordinate dictators and anti-dictators attain exact
equality in both across all `|s| ≤ 1`. -/
theorem tsallisMI_conjecture_of_origin_dissipation {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hdiss_nonDict : ¬ IsConst (signedOfZeroOne g) → ¬ IsZeroOneDictator g →
      ∃ δ > 0, δ ≤ ρ ∧
        (∀ r ∈ Set.Ioo 0 δ,
          derivD r < E (fun x => derivD (T r (signedOfZeroOne g) x) *
            TDeriv r (signedOfZeroOne g) x)) ∧
        (∀ r ∈ Set.Ioo 0 ρ,
          derivD r ≤ E (fun x => derivD (T r (signedOfZeroOne g) x) *
            TDeriv r (signedOfZeroOne g) x)))
    {s : ℝ} (hsρ : |s| ≤ ρ) :
    tsallisMI s g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover s) ∧
    (0 < |s| → |s| < 1 →
      (tsallisMI s g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover s) ↔ IsZeroOneDictator g)) ∧
    shannonMI s g ≤ Real.log 2 - binEntropy (bscCrossover s) ∧
    (0 < |s| → |s| < 1 →
      (shannonMI s g = Real.log 2 - binEntropy (bscCrossover s) ↔ IsZeroOneDictator g)) := by
  have hs1 : |s| ≤ 1 := hsρ.trans hρ1
  have hgU := isUnitBounded_of_isZeroOne hg
  let f := signedOfZeroOne g
  have hfB : IsBoolean f := isBoolean_signedOfZeroOne_iff.mpr hg
  by_cases hdict : IsZeroOneDictator g
  · have hts_eq := tsallisMI_of_isZeroOneDictator hs1 hdict
    have hfd : IsDictator f := isDictator_signedOfZeroOne_iff.mpr hdict
    obtain ⟨_, hf_bal⟩ := hfd.isBoolean_and_balanced
    have hEg : E g = 1 / 2 := by
      have h := E_signedOfZeroOne g
      change E f = 2 * E g - 1 at h; linarith
    have hsh_eq : shannonMI s g = Real.log 2 - binEntropy (bscCrossover s) := by
      unfold shannonMI
      rw [hEg, binEntropy_half]
      have hconst : ∀ x, binEntropy (T s g x) = binEntropy (bscCrossover s) := by
        intro x
        obtain ⟨hTx0, hTx1⟩ := T_mem_Icc_of_isUnitBounded hs1 hgU x
        rw [binEntropy_eq_Gamma_D hTx0 hTx1, ← T_signedOfZeroOne]
        have hDT : D (T s f x) = D s := by
          obtain ⟨i, hi | hi⟩ := hfd
          · have hfe : f = fun y => sgn (y i) := funext hi
            rw [hfe, T_sgn]; unfold sgn; split_ifs <;> simp [D_neg]
          · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
            rw [hfe, T_smul, T_sgn]; unfold sgn; split_ifs <;> simp [D_neg]
        rw [hDT, Gamma_D_eq_binEntropy_bscCrossover hs1]
      simp_rw [hconst, E_const]
    exact ⟨hts_eq.le, fun _ _ => ⟨fun _ => hdict, fun _ => hts_eq⟩,
           hsh_eq.le, fun _ _ => ⟨fun _ => hdict, fun _ => hsh_eq⟩⟩
  · by_cases hfc : IsConst f
    · have hDef0 : DDeficit s f = 0 := DDeficit_of_isConst s hfc
      have hD_le : D s ≤ Real.sqrt 2 := D_le_sqrt_two s
      have hts_le : tsallisMI s g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover s) := by
        rw [tsallisMI_eq_two_mul_DDeficit hs1 hgU, tsallisHalf_half_sub_bscCrossover hs1, hDef0]
        linarith
      obtain ⟨hsh_le, hsh_imp⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hs1 hg hts_le
      refine ⟨hts_le, fun hs0 hs_lt1 => ⟨fun hts_eq => ?_, fun hd => absurd hd hdict⟩,
              hsh_le, fun hs0 hs_lt1 => ⟨fun hsh_eq => hsh_imp hs0 hs_lt1 hsh_eq,
                fun hd => absurd hd hdict⟩⟩
      exfalso
      rw [tsallisMI_eq_two_mul_DDeficit hs1 hgU, tsallisHalf_half_sub_bscCrossover hs1, hDef0] at hts_eq
      have hD_lt : D s < Real.sqrt 2 := D_lt_sqrt_two hs0 hs_lt1.le
      linarith
    · obtain ⟨δ, hδ0, hδρ, hstr, hdiss⟩ := hdiss_nonDict hfc hdict
      rcases (abs_nonneg s).eq_or_lt with hs_zero | hs0
      · have hs_eq0 : s = 0 := abs_eq_zero.mp hs_zero.symm
        subst hs_eq0
        have hDef0 : DDeficit 0 f = 0 := by unfold DDeficit; simp [T_zero, E_const]
        have hts_le : tsallisMI 0 g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover 0) := by
          rw [tsallisMI_eq_two_mul_DDeficit (by norm_num) hgU,
              tsallisHalf_half_sub_bscCrossover (by norm_num), hDef0, D_zero]; norm_num
        obtain ⟨hsh_le, _⟩ := shannonMI_le_and_dictator_of_tsallisMI_le (by norm_num) hg hts_le
        exact ⟨hts_le, fun h => absurd (by norm_num : |(0 : ℝ)| = 0) h.ne',
               hsh_le, fun h => absurd (by norm_num : |(0 : ℝ)| = 0) h.ne'⟩
      · have hDef_lt := DDeficit_lt_of_strict_origin_dissipation hδ0 hδρ hρ1 hfB hfc hstr hdiss hs0 hsρ
        have hts_lt : tsallisMI s g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover s) := by
          rw [tsallisMI_eq_two_mul_DDeficit hs1 hgU, tsallisHalf_half_sub_bscCrossover hs1]
          linarith
        obtain ⟨hsh_le, hsh_imp⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hs1 hg hts_lt.le
        exact ⟨hts_lt.le,
               fun _ _ => ⟨fun heq => absurd heq hts_lt.ne, fun hd => absurd hd hdict⟩,
               hsh_le,
               fun _ hs_lt1 => ⟨fun hsh_eq => hsh_imp hs0 hs_lt1 hsh_eq,
                 fun hd => absurd hd hdict⟩⟩

/-! ## 2. Positive-`W₁` Arbitrary-Bias Dual-Bonami Closure Across `0 < |ρ| ≤ √3 / 3` -/

private lemma strict_tsallis_and_shannon_of_DDeficit_lt
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hDef_lt : DDeficit ρ (signedOfZeroOne g) < Real.sqrt 2 - D ρ) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  have hgU := isUnitBounded_of_isZeroOne hg
  have hts_lt : tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
    rw [tsallisMI_eq_two_mul_DDeficit hρ1.le hgU, tsallisHalf_half_sub_bscCrossover hρ1.le]
    linarith
  obtain ⟨hsh_le, hsh_dict⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hρ1.le hg hts_lt.le
  refine ⟨hts_lt, lt_of_le_of_ne hsh_le fun hsh_eq => ?_⟩
  have hd := hsh_dict hρ0 hρ1 hsh_eq
  have heq_ts := tsallisMI_of_isZeroOneDictator hρ1.le hd
  linarith

private lemma sum_card_eq_one_fc_sq (u : (ι → Bool) → ℝ) :
    (∑ S : Finset ι, if S.card = 1 then fc u S ^ 2 else 0) =
      ∑ i : ι, fc u {i} ^ 2 := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) => ({i} : Finset ι))
    (fun i _ => by simp)
    (fun a _ b _ h => Finset.singleton_injective h)
    (fun S hS => ?_)
    (fun _ _ => rfl)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
  exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma fc_signed_eq_two_fc_centered {g : (ι → Bool) → ℝ} {S : Finset ι} (hS : S ≠ ∅) :
    fc (signedOfZeroOne g) S = 2 * fc (fun y => g y - E g) S := by
  unfold fc
  have hpt : (fun x => signedOfZeroOne g x * chi S x) =
      fun x => 2 * ((g x - E g) * chi S x) + (2 * E g - 1) * chi S x := by
    funext x; unfold signedOfZeroOne; ring
  rw [hpt, E_add, E_smul, E_smul]
  have hchi0 : E (chi S) = 0 := by
    have := E_chi_mul_chi S ∅
    simpa only [chi_empty, mul_one, hS, ↓reduceIte] using this
  rw [hchi0]; ring

private lemma DDeficit_le_of_W1_and_dual_bonami_le_half
    {ρ : ℝ} (hρ : |ρ| ≤ Real.sqrt 3 / 3)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) (hp_pos : 0 < E g) (hp_le : E g ≤ 1 / 2) :
    DDeficit ρ (signedOfZeroOne g) ≤
      (W1 (signedOfZeroOne g) / (4 * Real.sqrt (E g) ^ 3)) * ρ ^ 2 + 9 * ρ ^ 4 := by
  set f := signedOfZeroOne g
  set p := E g
  have hs3_le : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hρ1 : |ρ| ≤ 1 := by linarith
  have hf_bd : IsBounded f := isBounded_signedOfZeroOne_iff.mpr (isUnitBounded_of_isZeroOne hg)
  have hEf : E f = 2 * p - 1 := E_signedOfZeroOne g
  have hm_abs : |E f| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq_eq : (1 + E f) / 2 = p := by rw [hEf]; ring
  have hp_eq : (1 - E f) / 2 = 1 - p := by rw [hEf]; ring
  have hquad := DDeficit_le_quadratic_variance_of_bias hρ1 hf_bd hm_abs
  rw [hq_eq, hp_eq] at hquad
  have hsqrt_le : Real.sqrt p ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt (by linarith)
  have hcube_le : Real.sqrt p ^ 3 ≤ Real.sqrt (1 - p) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg p) hsqrt_le 3
  have hsp_pos : 0 < Real.sqrt p ^ 3 := pow_pos (Real.sqrt_pos.mpr hp_pos) 3
  have hcoef_le : 1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt (1 - p) ^ 3) ≤
      1 / (4 * Real.sqrt p ^ 3) := by
    have h1 : 1 / (8 * Real.sqrt (1 - p) ^ 3) ≤ 1 / (8 * Real.sqrt p ^ 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt p ^ 3) =
        1 / (4 * Real.sqrt p ^ 3) := by ring
    linarith
  have hvar_nn : 0 ≤ E (fun x => (T ρ f x - E f) ^ 2) := HC.E_nonneg_of fun _ => sq_nonneg _
  have hDef_le1 : DDeficit ρ f ≤
      (1 / (4 * Real.sqrt p ^ 3)) * E (fun x => (T ρ f x - E f) ^ 2) :=
    hquad.trans (mul_le_mul_of_nonneg_right hcoef_le hvar_nn)
  set σ := Real.sqrt 3 / 3
  set τ := Real.sqrt 3 * ρ
  set h := T σ (fun y => g y - p)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hστ : τ * σ = ρ := by
    dsimp only [τ, σ]
    calc (Real.sqrt 3 * ρ) * (Real.sqrt 3 / 3) = Real.sqrt 3 ^ 2 / 3 * ρ := by ring
      _ = ρ := by rw [hs3_sq]; ring
  have hτ2_eq : τ ^ 2 = 3 * ρ ^ 2 := by
    dsimp only [τ]; rw [mul_pow, hs3_sq]
  have hτ2_nn : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hτ2_le1 : τ ^ 2 ≤ 1 := by
    rw [hτ2_eq, ← sq_abs ρ]
    have hρ_sq : |ρ| ^ 2 ≤ (Real.sqrt 3 / 3) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
    rw [div_pow, hs3_sq] at hρ_sq
    linarith
  have hfc_h0 : fc h ∅ = 0 := by
    dsimp only [h]
    rw [fc_T, fc_empty]
    have : (fun y => g y - p) = fun y => g y + (-p) := funext fun _ => sub_eq_add_neg _ _
    rw [this, E_add, E_const]; dsimp only [p]; ring
  have hvar_eq : E (fun x => (T ρ f x - E f) ^ 2) = 4 * E (fun x => T τ h x ^ 2) := by
    have hpt : (fun x => (T ρ f x - E f) ^ 2) = fun x => 4 * T τ h x ^ 2 := by
      funext x; dsimp only [h]; rw [HC.T_T, hστ]
      have hfg : f = fun y => 2 * (g y - p) + E f := by
        funext y; rw [hEf]; dsimp only [f]; unfold signedOfZeroOne; ring
      have hTf : T ρ f x = 2 * T ρ (fun y => g y - p) x + E f := by
        conv_lhs => rw [hfg]
        rw [T_add, T_smul, T_const]
      rw [hTf]; ring
    rw [hpt, E_smul]
  -- Spectral split of `E[(T_τ h)²]` into `|S| = 1` and `|S| ≥ 2`:
  have hTh_le : E (fun x => T τ h x ^ 2) ≤
      τ ^ 2 * (∑ i : ι, fc h {i} ^ 2) + (τ ^ 2) ^ 2 * E (fun x => h x ^ 2) := by
    have hpl1 := plancherel (T τ h) (T τ h)
    have hpl2 := plancherel h h
    have hsq1 : (fun x => T τ h x * T τ h x) = fun x => T τ h x ^ 2 := funext fun _ => (sq _).symm
    have hsq2 : (fun x => h x * h x) = fun x => h x ^ 2 := funext fun _ => (sq _).symm
    rw [hsq1] at hpl1; rw [hsq2] at hpl2
    simp_rw [← sq] at hpl2
    rw [hpl1, hpl2, ← sum_card_eq_one_fc_sq h, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [fc_T]
    have hterm : (τ ^ S.card * fc h S) * (τ ^ S.card * fc h S) =
        (τ ^ 2) ^ S.card * fc h S ^ 2 := by rw [← pow_mul]; ring
    rw [hterm]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
      simp [hfc_h0]
    · by_cases h1 : S.card = 1
      · simp only [h1, ↓reduceIte, pow_one]
        nlinarith [sq_nonneg (τ ^ 2 * fc h S)]
      · have hge2 : 2 ≤ S.card := by omega
        simp only [h1, ↓reduceIte, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ2_nn hτ2_le1 hge2) (sq_nonneg _)
  have hsum_h1 : (∑ i : ι, fc h {i} ^ 2) = W1 f / 12 := by
    unfold W1
    have hterm : ∀ i : ι, fc h {i} ^ 2 = fc f {i} ^ 2 / 12 := by
      intro i
      dsimp only [h]
      rw [fc_T, Finset.card_singleton, pow_one]
      have hrel := fc_signed_eq_two_fc_centered (g := g) (Finset.singleton_ne_empty i)
      dsimp only [f] at hrel ⊢
      have hfc_g : fc (fun y => g y - p) {i} = fc f {i} / 2 := by linarith
      rw [hfc_g]
      dsimp only [σ]
      calc (Real.sqrt 3 / 3 * (fc f {i} / 2)) ^ 2
          = (Real.sqrt 3 ^ 2 / 36) * fc f {i} ^ 2 := by ring
        _ = fc f {i} ^ 2 / 12 := by rw [hs3_sq]; ring
    simp_rw [hterm, ← Finset.sum_div]
  have hvar_le : E (fun x => (T ρ f x - E f) ^ 2) ≤
      ρ ^ 2 * W1 f + 36 * ρ ^ 4 * E (fun x => h x ^ 2) := by
    rw [hvar_eq]
    rw [hsum_h1, hτ2_eq] at hTh_le
    linarith
  -- Apply `dual_bonami_sq_le_cube_of_isZeroOne`: `E[h²] ≤ √p³`!
  have hbon := dual_bonami_sq_le_cube_of_isZeroOne hg
  change E (fun x => h x ^ 2) ^ 2 ≤ p ^ 3 at hbon
  have hEh_nn : 0 ≤ E (fun x => h x ^ 2) := HC.E_nonneg_of fun _ => sq_nonneg _
  have hsp6 : (Real.sqrt p ^ 3) ^ 2 = p ^ 3 := by
    calc (Real.sqrt p ^ 3) ^ 2 = (Real.sqrt p ^ 2) ^ 3 := by ring
      _ = p ^ 3 := by rw [Real.sq_sqrt hp_pos.le]
  have hEh_le : E (fun x => h x ^ 2) ≤ Real.sqrt p ^ 3 := by
    rw [← hsp6] at hbon
    nlinarith [hsp_pos]
  calc DDeficit ρ f
      ≤ (1 / (4 * Real.sqrt p ^ 3)) * (ρ ^ 2 * W1 f + 36 * ρ ^ 4 * E (fun x => h x ^ 2)) :=
        hDef_le1.trans (mul_le_mul_of_nonneg_left hvar_le (by positivity))
    _ ≤ (1 / (4 * Real.sqrt p ^ 3)) * (ρ ^ 2 * W1 f + 36 * ρ ^ 4 * Real.sqrt p ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add_right (mul_le_mul_of_nonneg_left hEh_le (by positivity)) _
    _ = (W1 f / (4 * Real.sqrt p ^ 3)) * ρ ^ 2 + 9 * ρ ^ 4 := by
        field_simp [hsp_pos.ne']; ring

/-- **Master Positive-`W₁` Dual-Bonami Upper Bound (`|ρ| ≤ √3 / 3`)**:
for every `{0, 1}` Boolean function `g` with `0 < E g < 1` and every `|ρ| ≤ √3 / 3`,
`DDeficit ρ (2g - 1) ≤ (W₁(2g - 1) / (4 min(E g, 1 - E g)^{3/2})) ρ² + 9 ρ⁴`. -/
theorem DDeficit_le_of_W1_and_dual_bonami
    {ρ : ℝ} (hρ : |ρ| ≤ Real.sqrt 3 / 3)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) (hp0 : 0 < E g) (hp1 : E g < 1) :
    DDeficit ρ (signedOfZeroOne g) ≤
      (W1 (signedOfZeroOne g) / (4 * Real.sqrt (min (E g) (1 - E g)) ^ 3)) * ρ ^ 2 +
        9 * ρ ^ 4 := by
  rcases le_or_gt (E g) (1 / 2) with hle | hgt
  · have hmin : min (E g) (1 - E g) = E g := min_eq_left (by linarith)
    rw [hmin]
    exact DDeficit_le_of_W1_and_dual_bonami_le_half hρ hg hp0 hle
  · let g' : (ι → Bool) → ℝ := fun x => 1 - g x
    have hg' : IsZeroOne g' := fun x => by
      rcases hg x with h0 | h1
      · exact Or.inr (by dsimp [g']; linarith)
      · exact Or.inl (by dsimp [g']; linarith)
    have hEg' : E g' = 1 - E g := by
      have : g' = fun x => 1 + (-1 : ℝ) * g x := funext fun _ => by dsimp [g']; ring
      rw [this, E_add, E_const, E_smul]; ring
    have hfsym : signedOfZeroOne g' = fun x => -signedOfZeroOne g x := by
      funext x; unfold signedOfZeroOne; dsimp [g']; ring
    have hW1' : W1 (signedOfZeroOne g') = W1 (signedOfZeroOne g) := by
      unfold W1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfsym]; unfold fc
      have hneg : (fun x => -signedOfZeroOne g x * chi {i} x) =
          fun x => (-1 : ℝ) * (signedOfZeroOne g x * chi {i} x) := funext fun _ => by ring
      rw [hneg, E_smul]; ring
    have h' := DDeficit_le_of_W1_and_dual_bonami_le_half hρ hg'
      (by rw [hEg']; linarith) (by rw [hEg']; linarith)
    have hmin : min (E g) (1 - E g) = 1 - E g := min_eq_right (by linarith)
    rw [hW1', hfsym, DDeficit_neg_fun, hEg', ← hmin] at h'
    exact h'

/-- **Positive-`W₁` Arbitrary-Bias Closure Across `0 < |ρ| ≤ √3 / 3`**:
resolves Conjecture 3.11 and the Unbalanced Courtade–Kumar inequality **with strict inequality**
for any `{0, 1}` Boolean function `g` (`0 < E g < 1`) with nonzero linear Fourier weight
`W₁(2g - 1) > 0` satisfying
`(W₁(2g - 1) / (4 min(E g, 1 - E g)^{3/2})) ρ² + 9 ρ⁴ < √2 - D ρ`. -/
theorem tsallisMI_linear_fourier_cap_unbalanced
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ Real.sqrt 3 / 3)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) (hp0 : 0 < E g) (hp1 : E g < 1)
    (hcap : (W1 (signedOfZeroOne g) / (4 * Real.sqrt (min (E g) (1 - E g)) ^ 3)) * ρ ^ 2 +
      9 * ρ ^ 4 < Real.sqrt 2 - D ρ) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  have hs3_lt : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hρ1 : |ρ| < 1 := lt_of_le_of_lt hρ (by linarith)
  exact strict_tsallis_and_shannon_of_DDeficit_lt hρ0 hρ1 hg
    ((DDeficit_le_of_W1_and_dual_bonami hρ hg hp0 hp1).trans_lt hcap)

/-! ## 3. Uniform-in-`W₁` Extreme Tail-Bias Closure (`min(E g, 1 - E g) → 0⁺`) -/

private lemma sqrt_two_div_eight_mul_sq_le_gap {ρ : ℝ} (hρ1 : |ρ| ≤ 1) :
    (Real.sqrt 2 / 8) * ρ ^ 2 ≤ Real.sqrt 2 - D ρ := by
  have hphi_lb := phi_ge_partial hρ1
  have hphi_def : Real.sqrt 2 - D ρ = Real.sqrt 2 * phi ρ := by
    unfold phi
    have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hs2.ne']
  rw [hphi_def]
  have hc1 : (c1 : ℝ) = 1 / 8 := by norm_num [c1]
  rw [hc1] at hphi_lb
  have hc2 : (0 : ℝ) ≤ (c2 : ℝ) * ρ ^ 4 := by norm_num [c2]; positivity
  have hc3 : (0 : ℝ) ≤ (c3 : ℝ) * ρ ^ 6 := by norm_num [c3]; positivity
  have h1 : (1 / 8 : ℝ) * ρ ^ 2 ≤ phi ρ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)]

/-- **Unconditional Extreme Tail-Bias Closure (Zero `W₁` Assumption)**:
for *every* `{0, 1}` Boolean function `g` (with arbitrary linear Fourier weight `W₁(2g - 1) ≥ 0`)
and every `0 < |ρ| ≤ 7/50` whose tail bias `q = min(E g, 1 - E g)` satisfies
`15 * √q < (√2 / 8 - 9 * ρ²)³`, both Conjecture 3.11 and the Unbalanced Courtade–Kumar inequality
hold **with strict inequality**. -/
theorem tsallisMI_extreme_bias_unbalanced
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 7 / 50)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (htail : 15 * Real.sqrt (min (E g) (1 - E g)) < (Real.sqrt 2 / 8 - 9 * ρ ^ 2) ^ 3) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  have hρ1 : |ρ| < 1 := by linarith
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hρ_s3 : |ρ| ≤ Real.sqrt 3 / 3 := by linarith
  have hgU := isUnitBounded_of_isZeroOne hg
  obtain ⟨hp0, hp1⟩ := E_mem_Icc_of_isUnitBounded hgU
  rcases hp0.eq_or_lt with hp_zero | hp_pos
  · have hg0 : ∀ x, g x = 0 :=
      HC.eq_zero_of_E_nonpos (fun x => (hgU x).1) hp_zero.symm.le
    have hfc : IsConst (signedOfZeroOne g) := fun x y => by
      simp [signedOfZeroOne, hg0 x, hg0 y]
    have hDef0 : DDeficit ρ (signedOfZeroOne g) = 0 := DDeficit_of_isConst ρ hfc
    have hD_lt : D ρ < Real.sqrt 2 := D_lt_sqrt_two hρ0 hρ1.le
    exact strict_tsallis_and_shannon_of_DDeficit_lt hρ0 hρ1 hg (by rw [hDef0]; linarith)
  · rcases hp1.eq_or_lt with hp_one | hp_lt1
    · have hg1 : ∀ x, 1 - g x = 0 :=
        HC.eq_zero_of_E_nonpos (fun x => by linarith [(hgU x).2])
          (by rw [E_sub, E_const, hp_one]; norm_num)
      have hfc : IsConst (signedOfZeroOne g) := fun x y => by
        have hx : g x = 1 := by linarith [hg1 x]
        have hy : g y = 1 := by linarith [hg1 y]
        simp [signedOfZeroOne, hx, hy]
      have hDef0 : DDeficit ρ (signedOfZeroOne g) = 0 := DDeficit_of_isConst ρ hfc
      have hD_lt : D ρ < Real.sqrt 2 := D_lt_sqrt_two hρ0 hρ1.le
      exact strict_tsallis_and_shannon_of_DDeficit_lt hρ0 hρ1 hg (by rw [hDef0]; linarith)
    · set q := min (E g) (1 - E g)
      have hq_pos : 0 < q := lt_min hp_pos (by linarith)
      have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
      have hdf5 : (2 * 3 - 1)‼ = 15 := by decide
      obtain ⟨hWl, hWr⟩ := level_one_pow_le_of_isZeroOne hg (m := 3) (by decide)
      have hW3 : W1 (signedOfZeroOne g) ^ 3 ≤ 960 * q ^ 5 := by
        dsimp only [q]
        rcases min_cases (E g) (1 - E g) with ⟨hq_eq, _⟩ | ⟨hq_eq, _⟩
        · rw [hq_eq]; rw [hdf5] at hWl; push_cast at hWl; linarith
        · rw [hq_eq]; rw [hdf5] at hWr; push_cast at hWr; linarith
      set A := W1 (signedOfZeroOne g) / (4 * Real.sqrt q ^ 3)
      have hA_nn : 0 ≤ A := by
        dsimp [A]; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have hA3 : A ^ 3 ≤ 15 * Real.sqrt q := by
        have hden : (4 * Real.sqrt q ^ 3) ^ 3 = 64 * q ^ 4 * Real.sqrt q := by
          have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
          calc (4 * Real.sqrt q ^ 3) ^ 3
              = 64 * (Real.sqrt q ^ 2) ^ 4 * Real.sqrt q := by ring
            _ = 64 * q ^ 4 * Real.sqrt q := by rw [hsq2]
        have hq5 : 960 * q ^ 5 = (15 * Real.sqrt q) * (64 * q ^ 4 * Real.sqrt q) := by
          have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
          calc 960 * q ^ 5 = 960 * q ^ 4 * (Real.sqrt q ^ 2) := by rw [hsq2]; ring
            _ = (15 * Real.sqrt q) * (64 * q ^ 4 * Real.sqrt q) := by ring
        dsimp [A]
        rw [div_pow, hden, div_le_iff₀ (by positivity)]
        linarith
      set B := Real.sqrt 2 / 8 - 9 * ρ ^ 2
      have hB_pos : 0 < B := by
        have h3 : 0 < 15 * Real.sqrt q := by positivity
        have hB3 : 0 < B ^ 3 := lt_trans h3 htail
        refine lt_of_not_ge fun hle => ?_
        have : B ^ 3 ≤ 0 := by nlinarith [sq_nonneg B]
        linarith
      have hA_lt_B : A < B := by
        have hlt3 : A ^ 3 < B ^ 3 := lt_of_le_of_lt hA3 htail
        refine lt_of_not_ge fun hge => ?_
        have : B ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hB_pos.le hge 3
        linarith
      have hρ2_pos : 0 < ρ ^ 2 := by rw [← sq_abs]; positivity
      have hcap : A * ρ ^ 2 + 9 * ρ ^ 4 < Real.sqrt 2 - D ρ := by
        have h1 : (A + 9 * ρ ^ 2) * ρ ^ 2 < (Real.sqrt 2 / 8) * ρ ^ 2 := by
          refine mul_lt_mul_of_pos_right ?_ hρ2_pos
          dsimp [B] at hA_lt_B; linarith
        have h2 := sqrt_two_div_eight_mul_sq_le_gap hρ1.le
        linarith
      exact tsallisMI_linear_fourier_cap_unbalanced hρ0 hρ_s3 hg hp_pos hp_lt1 hcap

/-- **Uniform-in-`ρ` Extreme Tail-Bias Closure on `0 < |ρ| ≤ 1/10`**:
every `{0, 1}` Boolean function `g` on any finite hypercube `(ι → Bool)` with tail probability
`min(E g, 1 - E g) ≤ 1 / 671846400` (`= 1 / 25920²`) unconditionally satisfies both Conjecture 3.11
and the Unbalanced Courtade–Kumar inequality **with strict inequality** across all `0 < |ρ| ≤ 1/10`
(with no restriction whatsoever on `W₁(2g - 1)`). -/
theorem tsallisMI_uniform_extreme_bias_tenth
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 1 / 10)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hq : min (E g) (1 - E g) ≤ 1 / 671846400) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  refine tsallisMI_extreme_bias_unbalanced hρ0 (by linarith) hg ?_
  have hsqrt_q : Real.sqrt (min (E g) (1 - E g)) ≤ 1 / 25920 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith [show (1 / 25920 : ℝ) ^ 2 = 1 / 671846400 by norm_num]
  have h15 : 15 * Real.sqrt (min (E g) (1 - E g)) ≤ (1 / 12 : ℝ) ^ 3 := by
    linarith [show (15 : ℝ) * (1 / 25920) = (1 / 12 : ℝ) ^ 3 by norm_num]
  have hρ2_le : ρ ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
    linarith
  have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdiff_gt : (1 / 12 : ℝ) < Real.sqrt 2 / 8 - 9 * ρ ^ 2 := by linarith
  have hcube_lt : (1 / 12 : ℝ) ^ 3 < (Real.sqrt 2 / 8 - 9 * ρ ^ 2) ^ 3 :=
    pow_lt_pow_left₀ hdiff_gt (by norm_num) (by decide)
  exact lt_of_le_of_lt h15 hcube_lt

/-! ## 4. Moderate-Correlation Spectral Damping Across `0 < |ρ| ≤ 5/7` -/

/-- Level-2 Fourier weight `W₂(f) = Σ_{|S| = 2} f̂(S)²`. -/
noncomputable def W2 (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 2), fc f S ^ 2

theorem W2_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ W2 f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Sharpened 3-Tier Spectral Damping Bound (`|ρ| ≤ 1`)**:
for any `{0, 1}` Boolean function `g` of bias `p = E g` (`f = 2g - 1`) and any `|ρ| ≤ 1`,
`E[(T_ρ f - E f)²] ≤ ρ² W₁(f) + ρ⁴ W₂(f) + ρ⁶ (4p(1 - p) - W₁(f) - W₂(f))`. -/
theorem E_T_sub_E_sq_le_spectral_damping {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    let f := signedOfZeroOne g
    let p := E g
    E (fun x => (T ρ f x - E f) ^ 2) ≤
      ρ ^ 2 * W1 f + ρ ^ 4 * W2 f + ρ ^ 6 * (4 * p * (1 - p) - W1 f - W2 f) := by
  dsimp only
  set f := signedOfZeroOne g
  set p := E g
  set u : (ι → Bool) → ℝ := fun x => f x - E f
  have hfB : IsBoolean f := isBoolean_signedOfZeroOne_iff.mpr hg
  have hEf : E f = 2 * p - 1 := E_signedOfZeroOne g
  have hEu0 : fc u ∅ = 0 := by
    rw [fc_empty]
    have : u = fun x => f x + (-E f) := funext fun _ => sub_eq_add_neg _ _
    rw [this, E_add, E_const]; ring
  have hfc_u : ∀ {S : Finset ι}, S ≠ ∅ → fc u S = fc f S := by
    intro S hS
    unfold fc
    have hpt : (fun x => u x * chi S x) = fun x => f x * chi S x + (-E f) * chi S x := by
      funext x; dsimp [u]; ring
    rw [hpt, E_add, E_smul]
    have hchi0 : E (chi S) = 0 := by
      have := E_chi_mul_chi S ∅
      simpa only [chi_empty, mul_one, hS, ↓reduceIte] using this
    rw [hchi0]; ring
  have hTu : (fun x => (T ρ f x - E f) ^ 2) = fun x => T ρ u x ^ 2 := by
    funext x
    have hu : f = fun y => u y + E f := funext fun y => by dsimp [u]; ring
    have hTf : T ρ f x = T ρ u x + E f := by
      conv_lhs => rw [hu]
      rw [T_add, T_const]
    rw [hTf]; ring
  rw [hTu]
  have hpl_Tu := plancherel (T ρ u) (T ρ u)
  have hpl_u := plancherel u u
  have hsq1 : (fun x => T ρ u x * T ρ u x) = fun x => T ρ u x ^ 2 := funext fun _ => (sq _).symm
  have hsq2 : (fun x => u x * u x) = fun x => u x ^ 2 := funext fun _ => (sq _).symm
  rw [hsq1] at hpl_Tu; rw [hsq2] at hpl_u
  simp_rw [← sq] at hpl_u
  have hEu2 : E (fun x => u x ^ 2) = 4 * p * (1 - p) := by
    dsimp [u]
    rw [E_centered_sq_of_isBoolean hfB, hEf]; ring
  have hr2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hr2_le1 : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
    linarith
  have hW1_sum : W1 f = ∑ S : Finset ι, if S.card = 1 then fc f S ^ 2 else 0 :=
    (sum_card_eq_one_fc_sq f).symm
  have hW2_sum : W2 f = ∑ S : Finset ι, if S.card = 2 then fc f S ^ 2 else 0 := by
    unfold W2; rw [Finset.sum_filter]
  have hrew_rhs :
      ρ ^ 2 * W1 f + ρ ^ 4 * W2 f + ρ ^ 6 * (4 * p * (1 - p) - W1 f - W2 f) =
      (ρ ^ 2 - (ρ ^ 2) ^ 3) * W1 f + ((ρ ^ 2) ^ 2 - (ρ ^ 2) ^ 3) * W2 f +
        (ρ ^ 2) ^ 3 * E (fun x => u x ^ 2) := by
    rw [hEu2]; ring
  rw [hrew_rhs, hpl_Tu, hpl_u, hW1_sum, hW2_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fc_T]
  have hterm : (ρ ^ S.card * fc u S) * (ρ ^ S.card * fc u S) =
      (ρ ^ 2) ^ S.card * fc u S ^ 2 := by rw [← pow_mul]; ring
  rw [hterm]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
    simp [hEu0]
  · have hne : S ≠ ∅ := by rintro rfl; simp at hpos
    by_cases h1 : S.card = 1
    · rw [hfc_u hne]; simp only [h1]; norm_num; linarith
    · by_cases h2 : S.card = 2
      · rw [hfc_u hne]; simp only [h2]; norm_num; linarith
      · have hge3 : 3 ≤ S.card := by omega
        simp only [h1, h2, ↓reduceIte, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr2_nn hr2_le1 hge3) (sq_nonneg _)

/-- **Moderate-Correlation Spectral Cap Closure (`0 < |ρ| < 1`, Arbitrary `W₁, W₂ ≥ 0`)**:
resolves Conjecture 3.11 and the Unbalanced Courtade–Kumar inequality **with strict inequality**
for any `{0, 1}` Boolean function `g` (`0 < E g < 1`) satisfying the 3-tier spectral variance cap. -/
theorem tsallisMI_moderate_spectral_cap_unbalanced
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) (hp0 : 0 < E g) (hp1 : E g < 1)
    (hcap :
      (1 / (8 * Real.sqrt (E g) ^ 3) + 1 / (8 * Real.sqrt (1 - E g) ^ 3)) *
        (ρ ^ 2 * W1 (signedOfZeroOne g) + ρ ^ 4 * W2 (signedOfZeroOne g) +
          ρ ^ 6 * (4 * E g * (1 - E g) - W1 (signedOfZeroOne g) - W2 (signedOfZeroOne g))) <
      Real.sqrt 2 - D ρ) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  set f := signedOfZeroOne g
  set p := E g
  have hf_bd : IsBounded f := isBounded_signedOfZeroOne_iff.mpr (isUnitBounded_of_isZeroOne hg)
  have hEf : E f = 2 * p - 1 := E_signedOfZeroOne g
  have hm_abs : |E f| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq_eq : (1 + E f) / 2 = p := by rw [hEf]; ring
  have hp_eq : (1 - E f) / 2 = 1 - p := by rw [hEf]; ring
  have hquad := DDeficit_le_quadratic_variance_of_bias hρ1.le hf_bd hm_abs
  rw [hq_eq, hp_eq] at hquad
  have hdamp := E_T_sub_E_sq_le_spectral_damping hρ1.le hg
  have hDef_lt : DDeficit ρ f < Real.sqrt 2 - D ρ :=
    (hquad.trans (mul_le_mul_of_nonneg_left hdamp (by positivity))).trans_lt hcap
  exact strict_tsallis_and_shannon_of_DDeficit_lt hρ0 hρ1 hg hDef_lt

/-- **Moderate-Correlation Closure Across `0 < |ρ| ≤ 5/7` for Degree-`≥ 3` Unbalanced Functions**:
bridges the gap `1/√3 < |ρ| ≤ 5/7` directly up to the `[5/7, 1]` high-correlation boundary,
proving **strict** order-1/2 Tsallis and Unbalanced Courtade–Kumar inequalities across **all
`0 < |ρ| ≤ 5/7`** for every `{0, 1}` Boolean function `g` with bias `E g ∈ [63/200, 137/200]`
(`[0.315, 0.685]`) and vanishing degree-1 and degree-2 Fourier weights (`W₁ = W₂ = 0`). -/
theorem tsallisMI_degree_three_moderate_5_7_unbalanced
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 5 / 7)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hp_lo : 63 / 200 ≤ E g) (hp_hi : E g ≤ 137 / 200)
    (hW1 : W1 (signedOfZeroOne g) = 0) (hW2 : W2 (signedOfZeroOne g) = 0) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  have hρ1 : |ρ| < 1 := by linarith
  set p := E g
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  refine tsallisMI_moderate_spectral_cap_unbalanced hρ0 hρ1 hg hp0 hp1 ?_
  rw [hW1, hW2]
  set u := p * (1 - p)
  have hu_ge : 8631 / 40000 ≤ u := by dsimp [u]; nlinarith
  have hu_pos : 0 < u := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hsq2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  -- Exact simplification `(1/(8 √p³) + 1/(8 √(1-p)³)) * (4 p (1-p)) = (1-p)/(2 √p) + p/(2 √(1-p))`:
  set K := (1 - p) / (2 * Real.sqrt p) + p / (2 * Real.sqrt (1 - p))
  have hK_eq :
      (1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt (1 - p) ^ 3)) * (4 * p * (1 - p)) = K := by
    dsimp [K]
    have hp_rew : 4 * p * (1 - p) = 4 * Real.sqrt p ^ 2 * Real.sqrt (1 - p) ^ 2 := by
      rw [hsp2, hsq2]
    rw [hp_rew]
    field_simp [hsp.ne', hsq.ne']
    have hp3 : Real.sqrt p ^ 3 = p * Real.sqrt p := by
      calc Real.sqrt p ^ 3 = Real.sqrt p ^ 2 * Real.sqrt p := by ring
        _ = p * Real.sqrt p := by rw [hsp2]
    have hq3 : Real.sqrt (1 - p) ^ 3 = (1 - p) * Real.sqrt (1 - p) := by
      calc Real.sqrt (1 - p) ^ 3 = Real.sqrt (1 - p) ^ 2 * Real.sqrt (1 - p) := by ring
        _ = (1 - p) * Real.sqrt (1 - p) := by rw [hsq2]
    rw [hp3, hq3]
    ring
  -- Two-term Cauchy–Schwarz bound `K² ≤ (1 - 2u) / (4u) < (408 / 500)²`:
  have hK_sq : K ^ 2 ≤ (1 - 2 * u) / (4 * u) := by
    have hnum_eq : K = ((1 - p) * Real.sqrt (1 - p) + p * Real.sqrt p) /
        (2 * Real.sqrt p * Real.sqrt (1 - p)) := by
      dsimp [K]; field_simp [hsp.ne', hsq.ne']
    rw [hnum_eq, div_pow]
    have hden_sq : (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ 2 = 4 * u := by
      calc (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ 2
          = 4 * Real.sqrt p ^ 2 * Real.sqrt (1 - p) ^ 2 := by ring
        _ = 4 * u := by rw [hsp2, hsq2]; dsimp [u]; ring
    rw [hden_sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcs_id :
        (1 - 2 * u) - ((1 - p) * Real.sqrt (1 - p) + p * Real.sqrt p) ^ 2 =
          (Real.sqrt p * (1 - p) - Real.sqrt (1 - p) * p) ^ 2 := by
      dsimp [u]
      calc (1 - 2 * (p * (1 - p))) - ((1 - p) * Real.sqrt (1 - p) + p * Real.sqrt p) ^ 2
          = ((1 - p) + p) * ((1 - p) ^ 2 + p ^ 2) -
              ((1 - p) ^ 2 * Real.sqrt (1 - p) ^ 2 +
                2 * p * (1 - p) * (Real.sqrt p * Real.sqrt (1 - p)) +
                p ^ 2 * Real.sqrt p ^ 2) := by ring
        _ = ((1 - p) + p) * ((1 - p) ^ 2 + p ^ 2) -
              ((1 - p) ^ 3 + 2 * p * (1 - p) * (Real.sqrt p * Real.sqrt (1 - p)) + p ^ 3) := by
              rw [hsp2, hsq2]; ring
        _ = p * (1 - p) ^ 2 + (1 - p) * p ^ 2 -
              2 * p * (1 - p) * (Real.sqrt p * Real.sqrt (1 - p)) := by ring
        _ = Real.sqrt p ^ 2 * (1 - p) ^ 2 + Real.sqrt (1 - p) ^ 2 * p ^ 2 -
              2 * (Real.sqrt p * (1 - p)) * (Real.sqrt (1 - p) * p) := by
              rw [hsp2, hsq2]; ring
        _ = (Real.sqrt p * (1 - p) - Real.sqrt (1 - p) * p) ^ 2 := by ring
    nlinarith [sq_nonneg (Real.sqrt p * (1 - p) - Real.sqrt (1 - p) * p)]
  have hK_lt : K < 408 / 500 := by
    have hrat_le : (1 - 2 * u) / (4 * u) ≤ (1 - 2 * (8631 / 40000 : ℝ)) / (4 * (8631 / 40000)) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hrat_lt : (1 - 2 * (8631 / 40000 : ℝ)) / (4 * (8631 / 40000)) < (408 / 500 : ℝ) ^ 2 := by
      norm_num
    have hsq_lt : K ^ 2 < (408 / 500 : ℝ) ^ 2 := lt_of_le_of_lt (hK_sq.trans hrat_le) hrat_lt
    nlinarith [show 0 < K by dsimp [K]; positivity]
  -- Lower bound `√2 - D ρ ≥ (408 / 500) * ρ⁶` across `0 < |ρ| ≤ 5/7` from `phi_ge_partial`:
  have hρ2_pos : 0 < ρ ^ 2 := by rw [← sq_abs]; positivity
  have hρ6_pos : 0 < ρ ^ 6 := pow_pos (by positivity : 0 < |ρ|) 6 |>.trans_eq (by
    calc |ρ| ^ 6 = (|ρ| ^ 2) ^ 3 := by ring
      _ = (ρ ^ 2) ^ 3 := by rw [sq_abs]
      _ = ρ ^ 6 := by ring)
  have hρ2_le : ρ ^ 2 ≤ 25 / 49 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
    linarith
  have hr6_le_r4 : (49 / 25 : ℝ) * ρ ^ 6 ≤ ρ ^ 4 := by
    have h1 : ρ ^ 4 * ρ ^ 2 ≤ ρ ^ 4 * (25 / 49) :=
      mul_le_mul_of_nonneg_left hρ2_le (by positivity)
    linarith
  have hr6_le_r2 : (2401 / 625 : ℝ) * ρ ^ 6 ≤ ρ ^ 2 := by
    have h1 : ρ ^ 2 * (ρ ^ 2) ^ 2 ≤ ρ ^ 2 * (25 / 49) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ2_pos.le hρ2_le 2) hρ2_pos.le
    linarith
  have hphi_lb := phi_ge_partial hρ1.le
  have hc1 : (c1 : ℝ) = 1 / 8 := by norm_num [c1]
  have hc2 : (c2 : ℝ) = 5 / 128 := by norm_num [c2]
  have hc3 : (c3 : ℝ) = 21 / 1024 := by norm_num [c3]
  rw [hc1, hc2, hc3] at hphi_lb
  have hphi_r6 : (369453 / 640000 : ℝ) * ρ ^ 6 ≤ phi ρ := by linarith
  have hs2_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hgap_ge : (408 / 500 : ℝ) * ρ ^ 6 < Real.sqrt 2 - D ρ := by
    have hphi_def : Real.sqrt 2 - D ρ = Real.sqrt 2 * phi ρ := by
      unfold phi
      have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hs2.ne']
    rw [hphi_def]
    have hphi_pos : 0 < phi ρ := lt_of_lt_of_le (by positivity) hphi_r6
    have hrat_c : (408 / 500 : ℝ) < (14142 / 10000) * (369453 / 640000) := by norm_num
    have h1 : (408 / 500 : ℝ) * ρ ^ 6 < (14142 / 10000 : ℝ) * ((369453 / 640000 : ℝ) * ρ ^ 6) := by
      nlinarith
    have h2 : (14142 / 10000 : ℝ) * ((369453 / 640000 : ℝ) * ρ ^ 6) ≤
        (14142 / 10000 : ℝ) * phi ρ := by nlinarith
    have h3 : (14142 / 10000 : ℝ) * phi ρ < Real.sqrt 2 * phi ρ :=
      mul_lt_mul_of_pos_right hs2_gt hphi_pos
    linarith
  have hlhs_eq :
      (1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt (1 - p) ^ 3)) *
        (ρ ^ 2 * 0 + ρ ^ 4 * 0 + ρ ^ 6 * (4 * p * (1 - p) - 0 - 0)) =
      K * ρ ^ 6 := by
    calc (1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt (1 - p) ^ 3)) *
          (ρ ^ 2 * 0 + ρ ^ 4 * 0 + ρ ^ 6 * (4 * p * (1 - p) - 0 - 0))
        = ((1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt (1 - p) ^ 3)) *
            (4 * p * (1 - p))) * ρ ^ 6 := by ring
      _ = K * ρ ^ 6 := by rw [hK_eq]
  rw [hlhs_eq]
  exact lt_trans (mul_lt_mul_of_pos_right hK_lt hρ6_pos) hgap_ge

end TruthMines.TsallisMutualInformation
end
