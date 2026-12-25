module

public import TruthMines.Results.ApproxUnionClosed.FiniteEntropy

@[expose] public section

/-!
# Universal Positive Frequency Bounds for `c`-Approximate (`k`-)Union-Closed Set Systems

This module combines the Sharp Mean-Constrained Multivariate Boppana–Chase–Lovett–Yuster
Entropy Theorem (`MeanConstrainedEntropy.lean`) with the collision-aware finite Shannon
entropy inequalities (`FiniteEntropy.lean`) to establish strictly positive universal
element-frequency constants for `c`-approximate `k`-union-closed set systems across
**all** `k ≥ 2` and **all** `c ∈ (0, 1]`.

## Main Results

1. `exists_unique_approxKUnionClosed_root` and `approxKUnionClosedConst k c`:
   For every `k ≥ 2` and `c ∈ (0, 1]`, there exists a unique constant `μ_k^*(c) ∈ (0, 1/2)`
   with `1 ≤ (1 - μ_k^*(c))^k + (1 - μ_k^*(c))` solving
   `h((1 - μ)^k) / h(1 - μ) = k - (k - 1) c`.
2. `approxUnionClosedConst_one`: At `c = 1, k = 2`, `μ_2^*(1) = (3 - √5) / 2` exactly.
3. `strictMonoOn_approxKUnionClosedConst`: `c ↦ μ_k^*(c)` is strictly increasing on `(0, 1]`.
4. `exists_freq_ge_of_kUnionClosed` & `exists_freq_ge_of_unionClosed`:
   Exact `c = 1` recovery for all finite families with `2 ≤ |ℱ|`.
5. `exists_card_threshold_approxKUnionClosed` & `approxKUnionClosed_closed_form_bound`:
   For every `k ≥ 2`, `c ∈ (0, 1]`, and `ε > 0`, every sufficiently large `c`-approximate
   `k`-union-closed family has an element of frequency `> μ_k^*(c) - ε`, and in particular
   exceeding the explicit closed-form positive constant
   `exp(-k (k + ln k + 1) / ((k - 1) c)) > 0`.
6. Rational benchmarks for `k = 2` (`approxUnionClosedConst`):
   - `c = 9/10`: `μ_2^*(9/10) > 8/25 = 0.32` (vs. Chase–Lovett `(3 - √5)/2 - 0.2 < 0.182`),
   - `c = 4/5`:  `μ_2^*(4/5)  > 13/50 = 0.26` (vs. Chase–Lovett `< 0`),
   - `c = 1/2`:  `μ_2^*(1/2)  > 97/1000 = 0.097` (vs. Chase–Lovett `< 0`),
   - `c = 1/4`:  `μ_2^*(1/4)  > 11/1250 = 0.0088` (vs. Chase–Lovett `< 0`).
-/

set_option autoImplicit false

namespace TruthMines.Results.ApproxUnionClosed

open Real Set

/-! ### Section 1: Exact sharp constant `approxKUnionClosedConst k c` -/

lemma continuousOn_entropyPowerRatio {k : ℕ} :
    ContinuousOn (entropyPowerRatio k) (Ioo 0 1) := by
  unfold entropyPowerRatio
  refine ContinuousOn.div ?_ (continuous_binEntropy.continuousOn) ?_
  · exact (continuous_binEntropy.comp (continuous_pow k)).continuousOn
  · intro x hx
    exact ne_of_gt (binEntropy_pos hx.1 hx.2)

/-- Existence and uniqueness of the sharp threshold `μ_k^*(c) ∈ (0, 1/2)` solving
`entropyPowerRatio k (1 - μ) = k - (k - 1) c` for every `k ≥ 2` and `c ∈ (0, 1]`. -/
theorem exists_unique_approxKUnionClosed_root {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ μ : ℝ,
      (0 < μ ∧ μ < 1 / 2 ∧
        1 ≤ (1 - μ) ^ k + (1 - μ) ∧
        entropyPowerRatio k (1 - μ) = (k : ℝ) - ((k : ℝ) - 1) * c ∧
        Real.exp (-((k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c))) < μ) ∧
      ∀ μ' : ℝ, 0 < μ' → μ' < 1 →
        entropyPowerRatio k (1 - μ') = (k : ℝ) - ((k : ℝ) - 1) * c → μ' = μ := by
  rcases exists_crit_root k hk with ⟨x_star, hx_half, hx_lt1, hx_eq, hx_below, hx_above⟩
  have hcf := entropyPowerRatio_closed_form_gt hk hc0 hc1
  let δ : ℝ := Real.exp (-((k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c)))
  have hδ0 : 0 < δ := hcf.1
  have hδ1 : δ < 1 := hcf.2.1
  have hδ_sup : 1 ≤ (1 - δ) ^ k + (1 - δ) := hcf.2.2.1
  have hδ_gt : (k : ℝ) - ((k : ℝ) - 1) * c < entropyPowerRatio k (1 - δ) := hcf.2.2.2
  have hx_star_le : x_star ≤ 1 - δ := by
    by_contra hlt
    have hlt' : 1 - δ < x_star := lt_of_not_ge hlt
    have := hx_below (1 - δ) (by linarith) hlt'
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let R : ℝ := (k : ℝ) - ((k : ℝ) - 1) * c
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]
    have : ((k : ℝ) - 1) * c ≤ ((k : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left hc1 (le_of_lt hk1_pos)
    linarith
  have hr_star : entropyPowerRatio k x_star = 1 :=
    entropyPowerRatio_eq_one_of_pow_add_eq_one (by linarith) hx_lt1 hx_eq
  have hcont_Icc : ContinuousOn (entropyPowerRatio k) (Icc x_star (1 - δ)) :=
    continuousOn_entropyPowerRatio.mono
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hR_mem : R ∈ Icc (entropyPowerRatio k x_star) (entropyPowerRatio k (1 - δ)) := by
    rw [hr_star]
    exact ⟨hR_ge1, le_of_lt hδ_gt⟩
  rcases intermediate_value_Icc hx_star_le hcont_Icc hR_mem with ⟨x₀, hx₀_mem, hx₀_eq⟩
  have hx₀_lt_1d : x₀ < 1 - δ := by
    rcases eq_or_lt_of_le hx₀_mem.2 with hEq | hLt
    · exfalso; rw [hEq] at hx₀_eq; linarith
    · exact hLt
  have hx₀_lt1 : x₀ < 1 := by linarith
  have hx₀_gt_half : (1 : ℝ) / 2 < x₀ := lt_of_lt_of_le hx_half hx₀_mem.1
  let μ : ℝ := 1 - x₀
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hμ_half : μ < 1 / 2 := by dsimp [μ]; linarith
  have h1μ : 1 - μ = x₀ := by dsimp [μ]; ring
  have hμ_sup : 1 ≤ (1 - μ) ^ k + (1 - μ) := by
    rw [h1μ]; exact hx_above x₀ hx₀_mem.1
  have hμ_eq : entropyPowerRatio k (1 - μ) = R := by rwa [h1μ]
  have hδ_lt_μ : δ < μ := by dsimp [μ]; linarith
  have hmono := strictMonoOn_entropyPowerRatio_of_supercrit hk
    (show 0 < x_star by linarith) (by linarith [hx_eq] : 1 ≤ x_star ^ k + x_star)
  refine ⟨μ, ⟨hμ_pos, hμ_half, hμ_sup, hμ_eq, hδ_lt_μ⟩, ?_⟩
  intro μ' hμ'0 hμ'1 hμ'_eq
  have hy_pos : 0 < 1 - μ' := by linarith
  have hy_lt1 : 1 - μ' < 1 := by linarith
  have hy_ge_star : x_star ≤ 1 - μ' := by
    by_contra hlt
    have hsub := hx_below (1 - μ') hy_pos (lt_of_not_ge hlt)
    have hr_lt1 := entropyPowerRatio_lt_one_of_pow_add_lt_one hk hy_pos hy_lt1 hsub
    linarith
  have hinj := hmono.injOn ⟨hy_ge_star, hy_lt1⟩ ⟨hx₀_mem.1, hx₀_lt1⟩ (by rw [hμ'_eq, hx₀_eq])
  dsimp [μ]
  linarith

theorem approxKUnionClosedConst_spec {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    let μ := approxKUnionClosedConst k c
    0 < μ ∧ μ < 1 / 2 ∧
      1 ≤ (1 - μ) ^ k + (1 - μ) ∧
      entropyPowerRatio k (1 - μ) = (k : ℝ) - ((k : ℝ) - 1) * c ∧
      Real.exp (-((k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c))) < μ := by
  rcases exists_unique_approxKUnionClosed_root hk hc0 hc1 with ⟨μ₀, hspec, huniq⟩
  have hex : ∃ μ : ℝ, 0 < μ ∧ μ < 1 / 2 ∧
      binEntropy ((1 - μ) ^ k) / binEntropy (1 - μ) = (k : ℝ) - ((k : ℝ) - 1) * c :=
    ⟨μ₀, hspec.1, hspec.2.1, hspec.2.2.2.1⟩
  have hcond : 2 ≤ k ∧ 0 < c ∧ c ≤ 1 ∧
      ∃ μ : ℝ, 0 < μ ∧ μ < 1 / 2 ∧
        binEntropy ((1 - μ) ^ k) / binEntropy (1 - μ) = (k : ℝ) - ((k : ℝ) - 1) * c :=
    ⟨hk, hc0, hc1, hex⟩
  have hval : approxKUnionClosedConst k c = Classical.choose hcond.2.2.2 := by
    unfold approxKUnionClosedConst
    rw [dite_eq_left hcond]
  have hch := Classical.choose_spec hcond.2.2.2
  have heq : Classical.choose hcond.2.2.2 = μ₀ :=
    huniq _ hch.1 (by linarith [hch.2.1]) hch.2.2
  change 0 < approxKUnionClosedConst k c ∧ _
  rw [hval, heq]
  exact hspec

theorem approxKUnionClosedConst_unique {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {μ' : ℝ}
    (hμ'0 : 0 < μ') (hμ'1 : μ' < 1)
    (heq : entropyPowerRatio k (1 - μ') = (k : ℝ) - ((k : ℝ) - 1) * c) :
    μ' = approxKUnionClosedConst k c := by
  rcases exists_unique_approxKUnionClosed_root hk hc0 hc1 with ⟨μ₀, hspec, huniq⟩
  have h1 : μ' = μ₀ := huniq μ' hμ'0 hμ'1 heq
  have hspec2 := approxKUnionClosedConst_spec hk hc0 hc1
  have h2 : approxKUnionClosedConst k c = μ₀ :=
    huniq _ hspec2.1 (by linarith [hspec2.2.1]) hspec2.2.2.2.1
  exact h1.trans h2.symm

/-- If `entropyPowerRatio k (1 - μ') < k - (k - 1) c`? Wait: since `x ↦ entropyPowerRatio k x` is
strictly increasing on `[x_k^*, 1)`, `μ ↦ entropyPowerRatio k (1 - μ)` is strictly decreasing!
So `k - (k - 1) c < entropyPowerRatio k (1 - μ₀)` implies `μ₀ < approxKUnionClosedConst k c`! -/
theorem lt_approxKUnionClosedConst_of_entropyPowerRatio_gt {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {μ₀ : ℝ}
    (hμ₀0 : 0 < μ₀) (hμ₀1 : μ₀ < 1)
    (hgt : (k : ℝ) - ((k : ℝ) - 1) * c < entropyPowerRatio k (1 - μ₀)) :
    μ₀ < approxKUnionClosedConst k c := by
  have hspec := approxKUnionClosedConst_spec hk hc0 hc1
  let μ := approxKUnionClosedConst k c
  have hμ0 : 0 < μ := hspec.1
  have hμ_half : μ < 1 / 2 := hspec.2.1
  have hμ_sup : 1 ≤ (1 - μ) ^ k + (1 - μ) := hspec.2.2.1
  have hμ_eq : entropyPowerRatio k (1 - μ) = (k : ℝ) - ((k : ℝ) - 1) * c := hspec.2.2.2.1
  by_contra hge
  have hμ_le : μ ≤ μ₀ := le_of_not_gt hge
  have hx_le : 1 - μ₀ ≤ 1 - μ := by linarith
  rcases eq_or_lt_of_le hx_le with hEq | hLt
  · rw [hEq, hμ_eq] at hgt; linarith
  · by_cases hsub : (1 - μ₀) ^ k + (1 - μ₀) < 1
    · have hr_lt1 := entropyPowerRatio_lt_one_of_pow_add_lt_one hk (by linarith) (by linarith) hsub
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h1_le : 1 ≤ (k : ℝ) - ((k : ℝ) - 1) * c := by
        have : ((k : ℝ) - 1) * c ≤ ((k : ℝ) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hc1 (le_of_lt hk1_pos)
        linarith
      linarith
    · have hsup0 : 1 ≤ (1 - μ₀) ^ k + (1 - μ₀) := le_of_not_gt hsub
      have hmono := strictMonoOn_entropyPowerRatio_of_supercrit hk (by linarith) hsup0
      have hr_lt := hmono ⟨le_refl _, by linarith⟩ ⟨le_of_lt hLt, by linarith⟩ hLt
      rw [hμ_eq] at hr_lt
      linarith

/-- At `c = 1` and `k = 2`, `approxUnionClosedConst 1 = (3 - √5) / 2` exactly, recovering the
Alweiss–Huang–Sellke / Chase–Lovett / Sawin / Pebody Boppana constant. -/
theorem approxUnionClosedConst_one :
    approxUnionClosedConst 1 = (3 - Real.sqrt 5) / 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let μ₀ : ℝ := (3 - Real.sqrt 5) / 2
  have hμ₀0 : 0 < μ₀ := by dsimp [μ₀]; linarith
  have hμ₀1 : μ₀ < 1 := by dsimp [μ₀]; linarith
  have h1μ₀ : 1 - μ₀ = (Real.sqrt 5 - 1) / 2 := by dsimp [μ₀]; ring
  have hquad : (1 - μ₀) ^ 2 + (1 - μ₀) = 1 := by
    rw [h1μ₀]
    nlinarith [hsq5]
  have hratio : entropyPowerRatio 2 (1 - μ₀) = (2 : ℝ) - ((2 : ℝ) - 1) * 1 := by
    rw [entropyPowerRatio_eq_one_of_pow_add_eq_one (by linarith) (by linarith) hquad]
    norm_num
  exact (approxKUnionClosedConst_unique (by decide) zero_lt_one (le_refl 1) hμ₀0 hμ₀1 hratio).symm

/-- `c ↦ approxKUnionClosedConst k c` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_approxKUnionClosedConst {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (approxKUnionClosedConst k) (Ioc 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hs₁ := approxKUnionClosedConst_spec hk hc₁.1 hc₁.2
  have hs₂ := approxKUnionClosedConst_spec hk hc₂.1 hc₂.2
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hR_lt : (k : ℝ) - ((k : ℝ) - 1) * c₂ < (k : ℝ) - ((k : ℝ) - 1) * c₁ := by
    nlinarith [mul_lt_mul_of_pos_left hlt hk1_pos]
  rw [← hs₁.2.2.2.1] at hR_lt
  exact lt_approxKUnionClosedConst_of_entropyPowerRatio_gt hk hc₂.1 hc₂.2
    hs₁.1 (by linarith [hs₁.2.1]) hR_lt

/-! ### Section 2: Master finite and asymptotic frequency theorems -/

lemma biUnion_nonempty_of_two_le_card {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hcard : 2 ≤ ℱ.card) :
    (ℱ.biUnion id).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsub : ℱ ⊆ {∅} := by
    intro A hA
    rw [Finset.mem_singleton]
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    have hmem : a ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, ha⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty a hmem
  have hle1 : ℱ.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
  omega

/-- Exact `c = 1` recovery for `k`-union-closed families: for every `k ≥ 2` and every finite
`k`-union-closed family `ℱ` with `2 ≤ |ℱ|`, there exists an element `a ∈ ℱ.biUnion id`
with `elemFreq ℱ a ≥ approxKUnionClosedConst k 1` (with zero finite-size penalty). -/
theorem exists_freq_ge_of_kUnionClosed {α : Type*} [DecidableEq α]
    {k : ℕ} (hk : 2 ≤ k) {ℱ : Finset (Finset α)}
    (hcard : 2 ≤ ℱ.card) (huc : IsKUnionClosed k ℱ) :
    ∃ a ∈ ℱ.biUnion id, approxKUnionClosedConst k 1 ≤ elemFreq ℱ a := by
  have hne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  have hU_ne : (ℱ.biUnion id).Nonempty := biUnion_nonempty_of_two_le_card hcard
  have hlog_pos : 0 < Real.log (ℱ.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ℱ.card by omega))
  let μ := approxKUnionClosedConst k 1
  have hspec := approxKUnionClosedConst_spec hk zero_lt_one (le_refl 1)
  have hμ0 : 0 < μ := hspec.1
  have hμ_half : μ < 1 / 2 := hspec.2.1
  by_contra hnone
  push Not at hnone
  -- Since `ℱ.biUnion id` is finite and nonempty, pick a maximum-frequency element `a_max`:
  rcases Finset.exists_max_image (ℱ.biUnion id) (elemFreq ℱ) hU_ne with ⟨a_max, ha_mem, ha_max⟩
  have hlt_μ : elemFreq ℱ a_max < μ := hnone a_max ha_mem
  let μ₁ : ℝ := (max 0 (elemFreq ℱ a_max) + μ) / 2
  have hμ₁_lt_μ : μ₁ < μ := by
    dsimp [μ₁]
    have : max 0 (elemFreq ℱ a_max) < μ := max_lt hμ0 hlt_μ
    linarith
  have hμ₁_pos : 0 < μ₁ := by
    dsimp [μ₁]
    have : 0 ≤ max 0 (elemFreq ℱ a_max) := le_max_left _ _
    linarith
  let x₀ : ℝ := 1 - μ₁
  have hx₀_gt : 1 - μ < x₀ := by dsimp [x₀]; linarith
  have hx₀1 : x₀ < 1 := by dsimp [x₀]; linarith
  have hx₀0 : 0 < x₀ := by linarith
  have hsup_μ : 1 ≤ (1 - μ) ^ k + (1 - μ) := hspec.2.2.1
  have hsup_x₀ : 1 ≤ x₀ ^ k + x₀ := by
    have : (1 - μ) ^ k ≤ x₀ ^ k := pow_le_pow_left₀ (by linarith) (le_of_lt hx₀_gt) k
    linarith
  have hmono := strictMonoOn_entropyPowerRatio_of_supercrit hk (by linarith : 0 < 1 - μ) hsup_μ
  have hr_gt1 : 1 < entropyPowerRatio k x₀ := by
    have hr_μ : entropyPowerRatio k (1 - μ) = 1 := by
      have := hspec.2.2.2.1
      linarith
    rw [← hr_μ]
    exact hmono ⟨le_refl _, by linarith⟩ ⟨le_of_lt hx₀_gt, hx₀1⟩ hx₀_gt
  have hfreq_le : ∀ a ∈ ℱ.biUnion id, elemFreq ℱ a ≤ 1 - x₀ := by
    intro a ha
    have h1 : elemFreq ℱ a ≤ max 0 (elemFreq ℱ a_max) :=
      le_trans (ha_max a ha) (le_max_right _ _)
    have h2 : max 0 (elemFreq ℱ a_max) < μ := max_lt hμ0 hlt_μ
    dsimp [x₀, μ₁]
    linarith
  have hlb := entropyPowerRatio_mul_log_le_unifMapEntropy_tupleUnion hk hx₀0 hx₀1 hsup_x₀ hne hfreq_le
  have hub := (unifMapEntropy_tupleUnion_le_of_approxKUnionClosed hk (le_refl 1) hne
    huc.isApproxKUnionClosed_one).2 rfl
  nlinarith

/-- Exact `c = 1, k = 2` corollary: every finite union-closed family `ℱ` with `2 ≤ |ℱ|`
contains an element of frequency `≥ (3 - √5) / 2`. -/
theorem exists_freq_ge_of_unionClosed {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hcard : 2 ≤ ℱ.card) (huc : IsUnionClosed ℱ) :
    ∃ a ∈ ℱ.biUnion id, (3 - Real.sqrt 5) / 2 ≤ elemFreq ℱ a := by
  rw [← approxUnionClosedConst_one]
  exact exists_freq_ge_of_kUnionClosed (by decide) hcard huc.isKUnionClosed_two

/-- Master explicit finite-size frequency theorem for `c`-approximate `k`-union-closed families:
whenever `x₀ ∈ (0, 1)` satisfies `1 ≤ x₀^k + x₀` and `Δ = entropyPowerRatio k x₀ - (k - (k-1)c) > 0`,
every `c`-approximate `k`-union-closed family `ℱ` with `exp(e⁻¹ / Δ) < |ℱ|` contains an element
of frequency strictly greater than `1 - x₀`. -/
theorem exists_freq_gt_of_entropyPowerRatio_gt {α : Type*} [DecidableEq α]
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc1 : c ≤ 1) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hge : 1 ≤ x₀ ^ k + x₀)
    (hgt : (k : ℝ) - ((k : ℝ) - 1) * c < entropyPowerRatio k x₀)
    {ℱ : Finset (Finset α)} (happrox : IsApproxKUnionClosed k c ℱ)
    (hcard : Real.exp (Real.exp (-1) /
      (entropyPowerRatio k x₀ - ((k : ℝ) - ((k : ℝ) - 1) * c))) < (ℱ.card : ℝ)) :
    ∃ a ∈ ℱ.biUnion id, 1 - x₀ < elemFreq ℱ a := by
  let Δ : ℝ := entropyPowerRatio k x₀ - ((k : ℝ) - ((k : ℝ) - 1) * c)
  have hΔ_pos : 0 < Δ := sub_pos.mpr hgt
  have hquot_pos : 0 < Real.exp (-1) / Δ := div_pos (Real.exp_pos (-1)) hΔ_pos
  have hexp_gt1 : (1 : ℝ) < Real.exp (Real.exp (-1) / Δ) :=
    Real.one_lt_exp_iff.mpr hquot_pos
  have hcard_gt1 : (1 : ℝ) < (ℱ.card : ℝ) := lt_trans hexp_gt1 hcard
  have hcard_ge2 : 2 ≤ ℱ.card := by
    have : 1 < ℱ.card := by exact_mod_cast hcard_gt1
    omega
  have hne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hnone
  push Not at hnone
  have hlb := entropyPowerRatio_mul_log_le_unifMapEntropy_tupleUnion hk hx₀0 hx₀1 hge hne hnone
  have hub := (unifMapEntropy_tupleUnion_le_of_approxKUnionClosed hk hc1 hne happrox).1
  have hdiff : Δ * Real.log (ℱ.card : ℝ) ≤ Real.exp (-1) := by
    dsimp [Δ]; linarith
  have hlog_le : Real.log (ℱ.card : ℝ) ≤ Real.exp (-1) / Δ := by
    rw [le_div_iff₀ hΔ_pos]; linarith
  have hF_pos : (0 : ℝ) < (ℱ.card : ℝ) := by linarith
  have hlog_gt : Real.exp (-1) / Δ < Real.log (ℱ.card : ℝ) :=
    (Real.lt_log_iff_exp_lt hF_pos).mpr hcard
  linarith

/-- Refined finite-size frequency theorem for `k = 2` (`IsApproxUnionClosed c ℱ`), using the
sharper symmetric collision constant `2 e⁻¹ - ln 2 < 0.0427` in place of `e⁻¹ ≈ 0.3679`. -/
theorem exists_freq_gt_of_approxUnionClosed_refined {α : Type*} [DecidableEq α]
    {c x₀ : ℝ} (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hge : 1 ≤ x₀ ^ 2 + x₀)
    (hgt : 2 - c < entropyPowerRatio 2 x₀)
    {ℱ : Finset (Finset α)} (happrox : IsApproxUnionClosed c ℱ)
    (hcard : Real.exp ((2 * Real.exp (-1) - Real.log 2) /
      (entropyPowerRatio 2 x₀ - (2 - c))) < (ℱ.card : ℝ)) :
    ∃ a ∈ ℱ.biUnion id, 1 - x₀ < elemFreq ℱ a := by
  let Δ : ℝ := entropyPowerRatio 2 x₀ - (2 - c)
  have hΔ_pos : 0 < Δ := sub_pos.mpr hgt
  have hnum_pos : 0 < 2 * Real.exp (-1) - Real.log 2 := by
    -- `ln 2 < 0.70` and `e⁻¹ > 1 / 2.75 = 4 / 11 > 0.36`, or directly `2 e⁻¹ - ln 2 = 2 * negMulLog (1 / (2 e))`?
    -- Direct elementary proof: `ln (2 * exp (-1)) < 2 * exp (-1) - 1`, i.e. `ln 2 - 1 < 2 e⁻¹ - 1`!
    have h2e_pos : 0 < 2 * Real.exp (-1) := by positivity
    have h2e_ne1 : 2 * Real.exp (-1) ≠ 1 := by
      intro heq
      have hexp1 : Real.exp 1 = 2 := by
        have h1 : 2 * Real.exp (-1) * Real.exp 1 = 1 * Real.exp 1 := congrArg (· * Real.exp 1) heq
        rw [mul_assoc, ← Real.exp_add] at h1
        norm_num at h1
        linarith
      have hgt2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero)
        linarith
      linarith
    have hlt := Real.log_lt_sub_one_of_pos h2e_pos h2e_ne1
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos (-1))), Real.log_exp] at hlt
    linarith
  have hquot_pos : 0 < (2 * Real.exp (-1) - Real.log 2) / Δ := div_pos hnum_pos hΔ_pos
  have hexp_gt1 : (1 : ℝ) < Real.exp ((2 * Real.exp (-1) - Real.log 2) / Δ) :=
    Real.one_lt_exp_iff.mpr hquot_pos
  have hcard_gt1 : (1 : ℝ) < (ℱ.card : ℝ) := lt_trans hexp_gt1 hcard
  have hcard_ge2 : 2 ≤ ℱ.card := by
    have : 1 < ℱ.card := by exact_mod_cast hcard_gt1
    omega
  have hne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hnone
  push Not at hnone
  have hlb := entropyPowerRatio_mul_log_le_unifMapEntropy_tupleUnion (by decide : 2 ≤ 2)
    hx₀0 hx₀1 hge hne hnone
  have hub := unifMapEntropy_tupleUnion_two_le_refined hne happrox
  have hdiff : Δ * Real.log (ℱ.card : ℝ) ≤ 2 * Real.exp (-1) - Real.log 2 := by
    dsimp [Δ]; linarith
  have hlog_le : Real.log (ℱ.card : ℝ) ≤ (2 * Real.exp (-1) - Real.log 2) / Δ := by
    rw [le_div_iff₀ hΔ_pos]; linarith
  have hlog_gt : (2 * Real.exp (-1) - Real.log 2) / Δ < Real.log (ℱ.card : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr hcard
  linarith

/-- Sharp asymptotic universal frequency theorem for **all** `k ≥ 2` and **all** `c ∈ (0, 1]`:
for every `ε > 0`, there exists `N₀ : ℕ` (depending only on `k, c, ε`, independent of the ground
set `α`) such that every `c`-approximate `k`-union-closed family `ℱ` with `N₀ ≤ |ℱ|` contains
an element of frequency `> approxKUnionClosedConst k c - ε`. -/
theorem exists_card_threshold_approxKUnionClosed {k : ℕ} (hk : 2 ≤ k)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {α : Type} [DecidableEq α] (ℱ : Finset (Finset α)),
      IsApproxKUnionClosed k c ℱ → N₀ ≤ ℱ.card →
        ∃ a ∈ ℱ.biUnion id, approxKUnionClosedConst k c - ε < elemFreq ℱ a := by
  let μ := approxKUnionClosedConst k c
  have hspec := approxKUnionClosedConst_spec hk hc0 hc1
  have hμ0 : 0 < μ := hspec.1
  have hμ_half : μ < 1 / 2 := hspec.2.1
  have hμ_sup : 1 ≤ (1 - μ) ^ k + (1 - μ) := hspec.2.2.1
  have hμ_eq : entropyPowerRatio k (1 - μ) = (k : ℝ) - ((k : ℝ) - 1) * c := hspec.2.2.2.1
  by_cases hε_ge : μ ≤ ε
  · refine ⟨2, ?_⟩
    intro α _ ℱ _ hcard
    rcases biUnion_nonempty_of_two_le_card hcard with ⟨a, ha⟩
    refine ⟨a, ha, ?_⟩
    rcases Finset.mem_biUnion.mp ha with ⟨A, hA, haA⟩
    have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast (show 0 < ℱ.card by omega)
    have hfilt_pos : (0 : ℝ) < ((ℱ.filter (fun B => a ∈ B)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, haA⟩⟩
    have hfreq_pos : 0 < elemFreq ℱ a := div_pos hfilt_pos hcard_pos
    dsimp [μ] at hε_ge
    linarith
  · have hε_lt : ε < μ := lt_of_not_ge hε_ge
    let x₀ : ℝ := 1 - (μ - ε)
    have hx₀_gt : 1 - μ < x₀ := by dsimp [x₀]; linarith
    have hx₀1 : x₀ < 1 := by dsimp [x₀]; linarith
    have hx₀0 : 0 < x₀ := by linarith
    have hsup_x₀ : 1 ≤ x₀ ^ k + x₀ := by
      have : (1 - μ) ^ k ≤ x₀ ^ k := pow_le_pow_left₀ (by linarith) (le_of_lt hx₀_gt) k
      linarith
    have hmono := strictMonoOn_entropyPowerRatio_of_supercrit hk (by linarith : 0 < 1 - μ) hμ_sup
    have hgt : (k : ℝ) - ((k : ℝ) - 1) * c < entropyPowerRatio k x₀ := by
      rw [← hμ_eq]
      exact hmono ⟨le_refl _, by linarith⟩ ⟨le_of_lt hx₀_gt, hx₀1⟩ hx₀_gt
    let B : ℝ := Real.exp (Real.exp (-1) /
      (entropyPowerRatio k x₀ - ((k : ℝ) - ((k : ℝ) - 1) * c)))
    let N₀ : ℕ := Nat.floor B + 1
    refine ⟨N₀, ?_⟩
    intro α _ ℱ happrox hcard
    have hB_lt : B < (ℱ.card : ℝ) := by
      have h1 : B < (N₀ : ℝ) := by
        dsimp [N₀]; push_cast; exact Nat.lt_floor_add_one B
      have h2 : (N₀ : ℝ) ≤ (ℱ.card : ℝ) := by exact_mod_cast hcard
      exact lt_of_lt_of_le h1 h2
    rcases exists_freq_gt_of_entropyPowerRatio_gt hk hc1 hx₀0 hx₀1 hsup_x₀ hgt happrox hB_lt with
      ⟨a, ha, hfreq⟩
    refine ⟨a, ha, ?_⟩
    have : 1 - x₀ = μ - ε := by dsimp [x₀]; ring
    rwa [this] at hfreq

/-- Specialization of `exists_card_threshold_approxKUnionClosed` to `k = 2` (`IsApproxUnionClosed`). -/
theorem exists_card_threshold_approxUnionClosed
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {α : Type} [DecidableEq α] (ℱ : Finset (Finset α)),
      IsApproxUnionClosed c ℱ → N₀ ≤ ℱ.card →
        ∃ a ∈ ℱ.biUnion id, approxUnionClosedConst c - ε < elemFreq ℱ a := by
  rcases exists_card_threshold_approxKUnionClosed (by decide : 2 ≤ 2) hc0 hc1 hε with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun ℱ happrox hcard => hN₀ ℱ ((isApproxKUnionClosed_two_iff c ℱ).mpr happrox) hcard⟩

/-- Explicit closed-form universal positive frequency theorem for **all** `k ≥ 2` and **all**
`c ∈ (0, 1]`: every sufficiently large `c`-approximate `k`-union-closed family contains an
element of frequency exceeding `exp(-k (k + ln k + 1) / ((k - 1) c)) > 0`. -/
theorem approxKUnionClosed_closed_form_bound {k : ℕ} (hk : 2 ≤ k)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    let δ := Real.exp (-((k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c)))
    0 < δ ∧ ∃ N₀ : ℕ, ∀ {α : Type} [DecidableEq α] (ℱ : Finset (Finset α)),
      IsApproxKUnionClosed k c ℱ → N₀ ≤ ℱ.card →
        ∃ a ∈ ℱ.biUnion id, δ < elemFreq ℱ a := by
  intro δ
  have hcf := entropyPowerRatio_closed_form_gt hk hc0 hc1
  have hδ0 : 0 < δ := hcf.1
  have hδ1 : δ < 1 := hcf.2.1
  have hsup : 1 ≤ (1 - δ) ^ k + (1 - δ) := hcf.2.2.1
  have hgt : (k : ℝ) - ((k : ℝ) - 1) * c < entropyPowerRatio k (1 - δ) := hcf.2.2.2
  let B : ℝ := Real.exp (Real.exp (-1) /
    (entropyPowerRatio k (1 - δ) - ((k : ℝ) - ((k : ℝ) - 1) * c)))
  refine ⟨hδ0, Nat.floor B + 1, ?_⟩
  intro α _ ℱ happrox hcard
  have hB_lt : B < (ℱ.card : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one B) (by exact_mod_cast hcard)
  rcases exists_freq_gt_of_entropyPowerRatio_gt hk hc1 (by linarith) (by linarith) hsup hgt happrox hB_lt with
    ⟨a, ha, hfreq⟩
  exact ⟨a, ha, by simpa using hfreq⟩

/-! ### Section 3: Dyadic-Artanh rational logarithm bounds and explicit numerical benchmarks -/

/-- Degree-9 polynomial Artanh lower approximant `2 (z + z^3/3 + z^5/5 + z^7/7 + z^9/9)`. -/
noncomputable def artanhPoly5 (z : ℝ) : ℝ :=
  2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / 9)

/-- Companion rational Artanh upper approximant on `[0, 1)`. -/
noncomputable def artanhUpper5 (z : ℝ) : ℝ :=
  artanhPoly5 z + 2 * z ^ 11 / (11 * (1 - z ^ 2))

lemma artanhPoly5_le_neg_log_le_artanhUpper5 {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    let z := (1 - y) / (1 + y)
    artanhPoly5 z ≤ -Real.log y ∧ -Real.log y ≤ artanhUpper5 z := by
  intro z
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by dsimp [z]; rw [div_lt_one (by linarith)]; linarith
  have hy_eq : y = (1 - z) / (1 + z) := by
    dsimp [z]
    have h1 : 1 + y ≠ 0 := by linarith
    have h2 : 1 + (1 - y) / (1 + y) ≠ 0 := by
      have : 1 + (1 - y) / (1 + y) = 2 / (1 + y) := by field_simp [h1]; ring
      rw [this]; positivity
    field_simp [h1, h2]; ring
  have hlog_eq : -Real.log y = Real.log (1 + z) - Real.log (1 - z) := by
    rw [hy_eq, Real.log_div (by linarith) (by linarith)]
    ring
  rw [hlog_eq]
  have hd_artanh : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt (fun s => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
    intro t ht0 ht1
    have d1 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)
        change HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t at h
        simpa using h
      have hc := hadd.log (by linarith)
      convert hc using 1; ring
    have d2 : HasDerivAt (fun s => Real.log (1 - s)) (-(1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
        have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
        convert this using 1; ring
      have hc := hsub.log (by linarith)
      convert hc using 1; ring
    have ds := d1.sub d2
    convert ds using 1
    have hp : 1 + t ≠ 0 := by linarith
    have hm : 1 - t ≠ 0 := by linarith
    have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hsq]
    field_simp [hp, hm]; ring
  have hd_poly : ∀ t : ℝ,
      HasDerivAt artanhPoly5 (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t := by
    intro t
    unfold artanhPoly5
    have d1 := hasDerivAt_id' t
    have d3 := (hasDerivAt_pow 3 t).div_const 3
    have d5 := (hasDerivAt_pow 5 t).div_const 5
    have d7 := (hasDerivAt_pow 7 t).div_const 7
    have d9 := (hasDerivAt_pow 9 t).div_const 9
    have dtot := ((((d1.add d3).add d5).add d7).add d9).const_mul 2
    convert dtot using 1; ring
  constructor
  · -- Lower bound `artanhPoly5 z ≤ ln(1 + z) - ln(1 - z)`:
    let f1 : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - artanhPoly5 t
    have hf1_0 : f1 0 = 0 := by simp [f1, artanhPoly5]
    have hcont1 : ContinuousOn f1 (Icc 0 z) := by
      intro t ht
      exact ((hd_artanh t ht.1 (lt_of_le_of_lt ht.2 hz1)).sub (hd_poly t)).continuousAt.continuousWithinAt
    have hmono1 : MonotoneOn f1 (Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hcont1 ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hd_artanh t (le_of_lt ht.1) (lt_trans ht.2 hz1)).sub (hd_poly t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd1 := (hd_artanh t (le_of_lt ht.1) (lt_trans ht.2 hz1)).sub (hd_poly t)
        change HasDerivAt f1 _ t at hd1
        rw [hd1.deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_trans ht.2 hz1]
        have h1t_ne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1t
        have hid : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) =
            2 * t ^ 10 / (1 - t ^ 2) := by
          field_simp [h1t_ne]; ring
        rw [hid]
        exact div_nonneg (by positivity) (le_of_lt h1t)
    have h0z : f1 0 ≤ f1 z := hmono1 ⟨le_refl 0, hz0⟩ ⟨hz0, le_refl z⟩ hz0
    dsimp [f1] at hf1_0 h0z
    linarith
  · -- Upper bound `ln(1 + z) - ln(1 - z) ≤ artanhUpper5 z`:
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz0, hz1]
    let c_rem : ℝ := 2 / (11 * (1 - z ^ 2))
    let f2 : ℝ → ℝ := fun t =>
      (artanhPoly5 t + c_rem * t ^ 11) - (Real.log (1 + t) - Real.log (1 - t))
    have hf2_0 : f2 0 = 0 := by simp [f2, artanhPoly5]
    have hd_rem : ∀ t : ℝ, HasDerivAt (fun s => c_rem * s ^ 11) (2 * t ^ 10 / (1 - z ^ 2)) t := by
      intro t
      have hc := (hasDerivAt_pow 11 t).const_mul c_rem
      convert hc using 1
      dsimp [c_rem]
      have hne : 1 - z ^ 2 ≠ 0 := ne_of_gt h1z2
      field_simp [hne]
    have hcont2 : ContinuousOn f2 (Icc 0 z) := by
      intro t ht
      exact (((hd_poly t).add (hd_rem t)).sub
        (hd_artanh t ht.1 (lt_of_le_of_lt ht.2 hz1))).continuousAt.continuousWithinAt
    have hmono2 : MonotoneOn f2 (Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hcont2 ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (((hd_poly t).add (hd_rem t)).sub
          (hd_artanh t (le_of_lt ht.1) (lt_trans ht.2 hz1))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_lt1 : t < 1 := lt_trans ht.2 hz1
        have hd2 := ((hd_poly t).add (hd_rem t)).sub (hd_artanh t (le_of_lt ht.1) ht_lt1)
        change HasDerivAt f2 _ t at hd2
        rw [hd2.deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt1]
        have h1t_ne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1t2
        have hid : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) + 2 * t ^ 10 / (1 - z ^ 2) -
              2 / (1 - t ^ 2) =
            2 * t ^ 10 / (1 - z ^ 2) - 2 * t ^ 10 / (1 - t ^ 2) := by
          field_simp [h1t_ne]; ring
        rw [hid, sub_nonneg]
        have hle_den : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact div_le_div_of_nonneg_left (by positivity) h1z2 hle_den
    have h0z : f2 0 ≤ f2 z := hmono2 ⟨le_refl 0, hz0⟩ ⟨hz0, le_refl z⟩ hz0
    have hrew : artanhPoly5 z + c_rem * z ^ 11 = artanhUpper5 z := by
      unfold artanhUpper5; dsimp [c_rem]; ring
    dsimp [f2] at hf2_0 h0z
    linarith

/-- Dyadic-scaled two-sided logarithm bound `-ln y = m ln 2 - ln (2^m y)`. -/
lemma dyadic_neg_log_bounds (m : ℕ) {y : ℝ} (hy0 : 0 < y) (hym1 : 2 ^ m * y ≤ 1) :
    let ym := (2 : ℝ) ^ m * y
    let zm := (1 - ym) / (1 + ym)
    (m : ℝ) * artanhPoly5 (1 / 3) + artanhPoly5 zm ≤ -Real.log y ∧
      -Real.log y ≤ (m : ℝ) * artanhUpper5 (1 / 3) + artanhUpper5 zm := by
  intro ym zm
  have hym0 : 0 < ym := mul_pos (by positivity) hy0
  have hb_ym := artanhPoly5_le_neg_log_le_artanhUpper5 hym0 hym1
  have hb_half := artanhPoly5_le_neg_log_le_artanhUpper5 (y := 1 / 2) (by norm_num) (by norm_num)
  have h13 : (1 - (1 : ℝ) / 2) / (1 + (1 : ℝ) / 2) = 1 / 3 := by norm_num
  dsimp only at hb_half hb_ym
  rw [h13] at hb_half
  have hlog_half : -Real.log ((1 : ℝ) / 2) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog_half] at hb_half
  have hlog_ym : -Real.log y = (m : ℝ) * Real.log 2 + (-Real.log ym) := by
    dsimp [ym]
    rw [Real.log_mul (by positivity) (ne_of_gt hy0), Real.log_pow]
    ring
  rw [hlog_ym]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hb_half.1 hm_nn) hb_ym.1,
    add_le_add (mul_le_mul_of_nonneg_left hb_half.2 hm_nn) hb_ym.2⟩

/-- Helper certifying `(2 - c) < entropyPowerRatio 2 x` via dyadic exponents `(m₁, m₂)` for `(x^2, 1 - x^2)`
and `(n₁, n₂)` for `(x, 1 - x)`. -/
private lemma entropyPowerRatio_2_gt_of_dyadic (c x : ℝ) (m₁ m₂ n₁ n₂ : ℕ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hx0 : 0 < x) (hx1 : x < 1)
    (hm₁ : (2 : ℝ) ^ m₁ * x ^ 2 ≤ 1) (hm₂ : (2 : ℝ) ^ m₂ * (1 - x ^ 2) ≤ 1)
    (hn₁ : (2 : ℝ) ^ n₁ * x ≤ 1) (hn₂ : (2 : ℝ) ^ n₂ * (1 - x) ≤ 1)
    (hcert :
      (2 - c) *
        (x * ((n₁ : ℝ) * artanhUpper5 (1 / 3) +
            artanhUpper5 ((1 - (2 : ℝ) ^ n₁ * x) / (1 + (2 : ℝ) ^ n₁ * x))) +
          (1 - x) * ((n₂ : ℝ) * artanhUpper5 (1 / 3) +
            artanhUpper5 ((1 - (2 : ℝ) ^ n₂ * (1 - x)) / (1 + (2 : ℝ) ^ n₂ * (1 - x))))) <
      x ^ 2 * ((m₁ : ℝ) * artanhPoly5 (1 / 3) +
          artanhPoly5 ((1 - (2 : ℝ) ^ m₁ * x ^ 2) / (1 + (2 : ℝ) ^ m₁ * x ^ 2))) +
        (1 - x ^ 2) * ((m₂ : ℝ) * artanhPoly5 (1 / 3) +
          artanhPoly5 ((1 - (2 : ℝ) ^ m₂ * (1 - x ^ 2)) / (1 + (2 : ℝ) ^ m₂ * (1 - x ^ 2))))) :
    1 - x < approxUnionClosedConst c := by
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith
  have bm1 := (dyadic_neg_log_bounds m₁ hx2_pos hm₁).1
  have bm2 := (dyadic_neg_log_bounds m₂ (sub_pos.mpr hx2_lt1) hm₂).1
  have bn1 := (dyadic_neg_log_bounds n₁ hx0 hn₁).2
  have bn2 := (dyadic_neg_log_bounds n₂ (sub_pos.mpr hx1) hn₂).2
  have hnum_lb :
      x ^ 2 * ((m₁ : ℝ) * artanhPoly5 (1 / 3) +
          artanhPoly5 ((1 - (2 : ℝ) ^ m₁ * x ^ 2) / (1 + (2 : ℝ) ^ m₁ * x ^ 2))) +
        (1 - x ^ 2) * ((m₂ : ℝ) * artanhPoly5 (1 / 3) +
          artanhPoly5 ((1 - (2 : ℝ) ^ m₂ * (1 - x ^ 2)) / (1 + (2 : ℝ) ^ m₂ * (1 - x ^ 2)))) ≤
      binEntropy (x ^ 2) := by
    unfold binEntropy
    have h1 := mul_le_mul_of_nonneg_left bm1 (le_of_lt hx2_pos)
    have h2 := mul_le_mul_of_nonneg_left bm2 (le_of_lt (sub_pos.mpr hx2_lt1))
    linarith
  have hden_ub :
      binEntropy x ≤
        x * ((n₁ : ℝ) * artanhUpper5 (1 / 3) +
            artanhUpper5 ((1 - (2 : ℝ) ^ n₁ * x) / (1 + (2 : ℝ) ^ n₁ * x))) +
          (1 - x) * ((n₂ : ℝ) * artanhUpper5 (1 / 3) +
            artanhUpper5 ((1 - (2 : ℝ) ^ n₂ * (1 - x)) / (1 + (2 : ℝ) ^ n₂ * (1 - x)))) := by
    unfold binEntropy
    have h1 := mul_le_mul_of_nonneg_left bn1 (le_of_lt hx0)
    have h2 := mul_le_mul_of_nonneg_left bn2 (le_of_lt (sub_pos.mpr hx1))
    linarith
  have h2c_pos : 0 < 2 - c := by linarith
  have hmul_den := mul_le_mul_of_nonneg_left hden_ub (le_of_lt h2c_pos)
  have hstrict : (2 - c) * binEntropy x < binEntropy (x ^ 2) := by linarith
  have hratio : (2 : ℝ) - ((2 : ℝ) - 1) * c < entropyPowerRatio 2 x := by
    unfold entropyPowerRatio
    rw [lt_div_iff₀ (binEntropy_pos hx0 hx1)]
    linarith
  have hrew : x = 1 - (1 - x) := by ring
  rw [hrew] at hratio
  exact lt_approxKUnionClosedConst_of_entropyPowerRatio_gt (by decide) hc0 hc1
    (by linarith) (by linarith) hratio

/-- Benchmark at `c = 9/10` (`0.9`): `approxUnionClosedConst (9/10) > 8/25 = 0.32`, strictly
improving Chase–Lovett's `(3 - √5)/2 - 0.2 ≈ 0.18197` by more than `0.138`. -/
theorem approxUnionClosedConst_9_div_10_gt :
    (8 : ℝ) / 25 < approxUnionClosedConst (9 / 10) := by
  have h := entropyPowerRatio_2_gt_of_dyadic (9 / 10) (17 / 25) 1 0 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold artanhUpper5 artanhPoly5; norm_num)
  norm_num at h
  exact h

/-- Benchmark at `c = 4/5` (`0.8`): `approxUnionClosedConst (4/5) > 13/50 = 0.26`
(where Chase–Lovett Theorem 1.3 gives `(3 - √5)/2 - 0.4 ≈ -0.018 ≤ 0`). -/
theorem approxUnionClosedConst_4_div_5_gt :
    (13 : ℝ) / 50 < approxUnionClosedConst (4 / 5) := by
  have h := entropyPowerRatio_2_gt_of_dyadic (4 / 5) (37 / 50) 0 1 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold artanhUpper5 artanhPoly5; norm_num)
  norm_num at h
  exact h

/-- Benchmark at `c = 1/2` (`0.5`): `approxUnionClosedConst (1/2) > 97/1000 = 0.097`
(where both Chase–Lovett and Boppana's unconstrained entropy bound give `≤ 0`). -/
theorem approxUnionClosedConst_1_div_2_gt :
    (97 : ℝ) / 1000 < approxUnionClosedConst (1 / 2) := by
  have h := entropyPowerRatio_2_gt_of_dyadic (1 / 2) (903 / 1000) 0 2 0 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold artanhUpper5 artanhPoly5; norm_num)
  norm_num at h
  exact h

/-- Benchmark at `c = 1/4` (`0.25`): `approxUnionClosedConst (1/4) > 11/1250 = 0.0088`. -/
theorem approxUnionClosedConst_1_div_4_gt :
    (11 : ℝ) / 1250 < approxUnionClosedConst (1 / 4) := by
  have h := entropyPowerRatio_2_gt_of_dyadic (1 / 4) (1239 / 1250) 0 5 0 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold artanhUpper5 artanhPoly5; norm_num)
  norm_num at h
  exact h

/-- Strict dominance over Chase–Lovett's formula `(3 - √5) / 2 - 2 (1 - c)` at `c = 9/10`,
`c = 4/5`, `c = 1/2`, and across the entire breakdown regime `c ∈ (0, 1 - (3 - √5)/4]`. -/
theorem approxUnionClosedConst_strictly_beats_chase_lovett :
    ((3 - Real.sqrt 5) / 2 - 2 * (1 - 9 / 10) < approxUnionClosedConst (9 / 10)) ∧
      (∀ c : ℝ, 0 < c → c ≤ 1 - (3 - Real.sqrt 5) / 4 →
        (3 - Real.sqrt 5) / 2 - 2 * (1 - c) ≤ 0 ∧ 0 < approxUnionClosedConst c) := by
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · have hb := approxUnionClosedConst_9_div_10_gt
    linarith
  · intro c hc0 hc_le
    have hlt3 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hc1 : c ≤ 1 := by linarith
    refine ⟨by linarith, (approxKUnionClosedConst_spec (by decide) hc0 hc1).1⟩

end TruthMines.Results.ApproxUnionClosed
