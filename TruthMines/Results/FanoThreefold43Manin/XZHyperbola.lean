module

public import TruthMines.Results.FanoThreefold43Manin.XZSublattice

/-!
# Step 4b: Divisor-Moment Square-`u` Bounds, Dirichlet Hyperbola & 2D Sublattice Counting

This module establishes:

1. **Fourth-moment divisor bound & unified `∑ τ(|sQuad u x|)` shell estimate**:
   Bounds `∑_{n = 1}^U τ(n)⁴ ≤ U · (4 (log₂ U + 1))¹⁵` by elementary multiplicative induction,
   proves `∑_{x ~ X₀, u ~ U₀, IsSquare(u₁ u₂), sQuad u x ≠ 0} τ(|sQuad u x|) ≪ (log B)¹⁷ X₀² U₀`
   via `sQuad (g a², g b²) x = g (b x₁ - a x₂)(b x₁ + a x₂)` and 4-term AM-GM, and combines with
   `sum_tau3_sQuad_dyadic_le` to cover **all** nonzero integer vectors `u ~ U₀` with `sQuad u x ≠ 0`.
2. **Exact dyadic `(X, Z)` tiling & Dirichlet hyperbola decomposition**:
   Drops the redundant upper cap `e ≤ ⌊B⌋₊`, expands `ySieveTruncFactor B (e * k)` via `Nat.totient`,
   and splits `e₁ * q₁ = |sQuad z x| / M₀` into Branch 1 (`M₀ e₁² ≤ |sQuad z x|`) and Branch 2
   (`M₀ q₁ (q₁ + 1) ≤ |sQuad z x|`).
3. **2D Gauss–Lagrange sublattice-to-integral comparison**:
   Replaces the discrete 2D sublattice sums in both `z'` (for `X_lo ≤ Z_lo`) and `x'`
   (for `Z_lo < X_lo`) by their normalized 2D Lebesgue integrals up to coarse/boundary errors of
   order `O(L²⁶ W_lo / ‖u‖_∞)` and interior perturbation errors of order `O(L⁻¹⁰)`.
-/

open scoped BigOperators Classical ENNReal Pointwise Topology
open MeasureTheory

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

/-! ### Section 1: Divisor Fourth Moment & Unified `∑ τ(|sQuad u x|)` Bound -/

/-- Dyadic harmonic bound `∑_{d = 1}^V f(d) / d ≤ 2 (log₂ V + 1) M` whenever `0 ≤ f` and
`∑_{d = 1}^W f(d) ≤ W * M` for all `1 ≤ W ≤ V`. -/
private lemma sum_div_le_two_log_of_prefix_le {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    {V : ℕ} (_hV : 1 ≤ V) {M : ℝ} (hM_nn : 0 ≤ M)
    (hpref : ∀ W : ℕ, 1 ≤ W → W ≤ V → (∑ n ∈ Finset.Icc 1 W, f n) ≤ (W : ℝ) * M) :
    (∑ d ∈ Finset.Icc 1 V, f d / (d : ℝ)) ≤
      2 * ((Nat.log 2 V + 1 : ℕ) : ℝ) * M := by
  let K := Nat.log 2 V + 1
  let sh (j : ℕ) : Finset ℕ := Finset.Icc (2 ^ j) (min V (2 ^ (j + 1) - 1))
  have hcov : Finset.Icc 1 V ⊆ (Finset.range K).biUnion sh := by
    intro d hd
    obtain ⟨hd1, hdV⟩ := Finset.mem_Icc.mp hd
    let j := Nat.log 2 d
    have hj_lt : j < K := Nat.lt_succ_of_le (Nat.log_mono_right hdV)
    have hlo : 2 ^ j ≤ d := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_Icc.mpr ⟨hlo, le_min hdV (by omega)⟩⟩
  have hsh_le : ∀ j ∈ Finset.range K,
      (∑ d ∈ sh j, f d / (d : ℝ)) ≤ 2 * M := by
    intro j _
    by_cases hne : (sh j).Nonempty
    · obtain ⟨d₀, hd₀⟩ := hne
      obtain ⟨h2j_d0, hd0_hi⟩ := Finset.mem_Icc.mp hd₀
      let W := min V (2 ^ (j + 1) - 1)
      have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have h2j_r : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h2j_pos
      have hW1 : 1 ≤ W := le_trans h2j_pos (le_trans h2j_d0 hd0_hi)
      have hWV : W ≤ V := min_le_left _ _
      have hW_le_2 : (W : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
        have h1 : W ≤ 2 * 2 ^ j := by
          have : W ≤ 2 ^ (j + 1) - 1 := min_le_right _ _
          rw [pow_succ'] at this
          omega
        exact_mod_cast h1
      calc (∑ d ∈ sh j, f d / (d : ℝ))
          ≤ ∑ d ∈ sh j, f d / ((2 ^ j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have h2d : ((2 ^ j : ℕ) : ℝ) ≤ (d : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.mp hd).1
            exact div_le_div_of_nonneg_left (hf_nn d) h2j_r h2d
        _ = (∑ d ∈ sh j, f d) / ((2 ^ j : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
        _ ≤ (∑ d ∈ Finset.Icc 1 W, f d) / ((2 ^ j : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ h2j_r.le
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun d hd => Finset.mem_Icc.mpr
                ⟨le_trans h2j_pos (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2⟩)
              (fun d _ _ => hf_nn d)
        _ ≤ ((W : ℝ) * M) / ((2 ^ j : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hpref W hW1 hWV) h2j_r.le
        _ ≤ ((2 * ((2 ^ j : ℕ) : ℝ)) * M) / ((2 ^ j : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW_le_2 hM_nn) h2j_r.le
        _ = 2 * M := by field_simp [h2j_r.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  calc (∑ d ∈ Finset.Icc 1 V, f d / (d : ℝ))
      ≤ ∑ d ∈ (Finset.range K).biUnion sh, f d / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          (fun d _ _ => div_nonneg (hf_nn d) (Nat.cast_nonneg d))
    _ ≤ ∑ j ∈ Finset.range K, ∑ d ∈ sh j, f d / (d : ℝ) :=
        sum_biUnion_nonneg_le _ _ _ fun d => div_nonneg (hf_nn d) (Nat.cast_nonneg d)
    _ ≤ ∑ _j ∈ Finset.range K, 2 * M := Finset.sum_le_sum hsh_le
    _ = 2 * ((K : ℕ) : ℝ) * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Multiplicative step for divisor moments:
if `∑_{n = 1}^W τ(n)^k ≤ W * M` for all `1 ≤ W ≤ U`, then
`∑_{n = 1}^W τ(n)^(k + 1) ≤ W * (2 (log₂ U + 1) M²)` for all `1 ≤ W ≤ U`. -/
private lemma sum_divisors_pow_succ_le {k U : ℕ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hpref : ∀ W : ℕ, 1 ≤ W → W ≤ U →
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ k) ≤ (W : ℝ) * M) :
    ∀ W : ℕ, 1 ≤ W → W ≤ U →
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ (k + 1)) ≤
        (W : ℝ) * (2 * ((Nat.log 2 U + 1 : ℕ) : ℝ) * M ^ 2) := by
  intro W hW1 hWU
  let Pairs := (Finset.Icc 1 W ×ˢ Finset.Icc 1 W).filter (fun p => p.1 * p.2 ≤ W)
  have hlhs :
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ (k + 1)) =
        ∑ p ∈ Pairs, (((p.1 * p.2).divisors.card : ℕ) : ℝ) ^ k := by
    have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈ Finset.Icc 1 W := by
      intro p hp
      obtain ⟨hprod, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_Icc.mpr
        ⟨Nat.mul_pos (Finset.mem_Icc.mp hp1).1 (Finset.mem_Icc.mp hp2).1, hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hn
    have hbij :
        (∑ p ∈ Pairs with p.1 * p.2 = n, (((p.1 * p.2).divisors.card : ℕ) : ℝ) ^ k) =
          ∑ _d ∈ n.divisors, ((n.divisors.card : ℕ) : ℝ) ^ k := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hmul⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hm₁ := (Finset.mem_filter.mp hp₁).2
        have hm₂ := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 1 ≤ p₁.1 :=
          (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
        have h2eq : p₁.2 = p₂.2 := by
          apply Nat.eq_of_mul_eq_mul_left hp1_pos
          rw [hm₁, heq, hm₂]
        exact Prod.ext heq h2eq
      · intro d hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn1
        have hd_le : d ≤ W := (Nat.le_of_dvd hn1 hd_dvd).trans hnW
        have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd_pos
        have hq_le : n / d ≤ W := (Nat.div_le_self n d).trans hnW
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        refine ⟨(d, n / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
            Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩, hmul.symm ▸ hnW⟩, hmul⟩, rfl⟩
      · intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    rw [hbij, Finset.sum_const, nsmul_eq_mul, pow_succ']
  rw [hlhs]
  have hmaps_d : ∀ p ∈ Pairs, p.1 ∈ Finset.Icc 1 W := fun p hp =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_d]
  have hd_step : ∀ d ∈ Finset.Icc 1 W,
      (∑ p ∈ Pairs with p.1 = d, (((p.1 * p.2).divisors.card : ℕ) : ℝ) ^ k) ≤
        ((d.divisors.card : ℕ) : ℝ) ^ k * (((W / d : ℕ) : ℝ) * M) := by
    intro d hd
    obtain ⟨hd1, hdW⟩ := Finset.mem_Icc.mp hd
    have hbij_q :
        (∑ p ∈ Pairs with p.1 = d, (((p.1 * p.2).divisors.card : ℕ) : ℝ) ^ k) =
          ∑ q ∈ Finset.Icc 1 (W / d), (((d * q).divisors.card : ℕ) : ℝ) ^ k := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hle⟩ := Finset.mem_filter.mp hpP
        have hq1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
        exact Finset.mem_Icc.mpr ⟨hq1, (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm])⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (h1.trans h2.symm) heq
      · intro q hq
        obtain ⟨hq1, hq_hi⟩ := Finset.mem_Icc.mp hq
        have hmul_le : d * q ≤ W := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hq_hi
        have hqW : q ≤ W := (Nat.le_mul_of_pos_left q hd1).trans hmul_le
        exact ⟨(d, q), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hd, Finset.mem_Icc.mpr ⟨hq1, hqW⟩⟩, hmul_le⟩, rfl⟩, rfl⟩
      · intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    rw [hbij_q]
    have hWd1 : 1 ≤ W / d := Nat.div_pos hdW hd1
    have hWdU : W / d ≤ U := (Nat.div_le_self W d).trans hWU
    calc (∑ q ∈ Finset.Icc 1 (W / d), (((d * q).divisors.card : ℕ) : ℝ) ^ k)
        ≤ ∑ q ∈ Finset.Icc 1 (W / d),
            (((d.divisors.card : ℕ) : ℝ) ^ k * ((q.divisors.card : ℕ) : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [← mul_pow]
          have hmul_c : ((d * q).divisors.card : ℝ) ≤
              (d.divisors.card : ℝ) * (q.divisors.card : ℝ) := by
            exact_mod_cast card_divisors_mul_le d q
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmul_c k
      _ = ((d.divisors.card : ℕ) : ℝ) ^ k *
            (∑ q ∈ Finset.Icc 1 (W / d), ((q.divisors.card : ℕ) : ℝ) ^ k) := by
          rw [← Finset.mul_sum]
      _ ≤ ((d.divisors.card : ℕ) : ℝ) ^ k * (((W / d : ℕ) : ℝ) * M) :=
          mul_le_mul_of_nonneg_left (hpref (W / d) hWd1 hWdU) (by positivity)
  have hhar := sum_div_le_two_log_of_prefix_le
    (f := fun d => ((d.divisors.card : ℕ) : ℝ) ^ k) (fun _ => by positivity) hW1 hM_nn
    (fun V hV1 hVW => hpref V hV1 (hVW.trans hWU))
  have hlog_mono : ((Nat.log 2 W + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 U + 1 : ℕ) : ℝ) :=
    by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hWU) 1
  calc (∑ d ∈ Finset.Icc 1 W, ∑ p ∈ Pairs with p.1 = d,
          (((p.1 * p.2).divisors.card : ℕ) : ℝ) ^ k)
      ≤ ∑ d ∈ Finset.Icc 1 W, ((d.divisors.card : ℕ) : ℝ) ^ k * (((W / d : ℕ) : ℝ) * M) :=
        Finset.sum_le_sum hd_step
    _ ≤ ∑ d ∈ Finset.Icc 1 W, ((d.divisors.card : ℕ) : ℝ) ^ k * (((W : ℝ) / (d : ℝ)) * M) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have hdiv_le : ((W / d : ℕ) : ℝ) ≤ (W : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self W d
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdiv_le hM_nn) (by positivity)
    _ = (W : ℝ) * M * (∑ d ∈ Finset.Icc 1 W, ((d.divisors.card : ℕ) : ℝ) ^ k / (d : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (W : ℝ) * M * (2 * ((Nat.log 2 W + 1 : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hhar (mul_nonneg (Nat.cast_nonneg W) hM_nn)
    _ ≤ (W : ℝ) * M * (2 * ((Nat.log 2 U + 1 : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_mono (by norm_num)) hM_nn)
          (mul_nonneg (Nat.cast_nonneg W) hM_nn)
    _ = (W : ℝ) * (2 * ((Nat.log 2 U + 1 : ℕ) : ℝ) * M ^ 2) := by ring

/-- Fourth-moment divisor sum bound:
for every `U ≥ 1`, `∑_{n = 1}^U τ(n)⁴ ≤ U · (2 (log₂ U + 1))¹⁵`. -/
lemma sum_divisors_pow4_Icc_le {U : ℕ} (hU : 1 ≤ U) :
    (∑ n ∈ Finset.Icc 1 U, ((n.divisors.card : ℕ) : ℝ) ^ 4) ≤
      (U : ℝ) * (2 * ((Nat.log 2 U + 1 : ℕ) : ℝ)) ^ 15 := by
  let L₂ : ℝ := 2 * ((Nat.log 2 U + 1 : ℕ) : ℝ)
  have hL₂_nn : 0 ≤ L₂ := by dsimp [L₂]; positivity
  have h0 : ∀ W : ℕ, 1 ≤ W → W ≤ U →
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ 0) ≤ (W : ℝ) * 1 := by
    intro W _ _
    simp [Nat.card_Icc]
  have h1 : ∀ W : ℕ, 1 ≤ W → W ≤ U →
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ 1) ≤ (W : ℝ) * L₂ := by
    intro W hW1 hWU
    have hs := sum_divisors_pow_succ_le zero_le_one h0 W hW1 hWU
    simpa [L₂] using hs
  have h2 : ∀ W : ℕ, 1 ≤ W → W ≤ U →
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ 2) ≤ (W : ℝ) * L₂ ^ 3 := by
    intro W hW1 hWU
    have hs := sum_divisors_pow_succ_le hL₂_nn h1 W hW1 hWU
    calc (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ 2)
        ≤ (W : ℝ) * (L₂ * L₂ ^ 2) := hs
      _ = (W : ℝ) * L₂ ^ 3 := by ring
  have h3 : ∀ W : ℕ, 1 ≤ W → W ≤ U →
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ 3) ≤ (W : ℝ) * L₂ ^ 7 := by
    intro W hW1 hWU
    have hs := sum_divisors_pow_succ_le (pow_nonneg hL₂_nn 3) h2 W hW1 hWU
    calc (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ 3)
        ≤ (W : ℝ) * (L₂ * (L₂ ^ 3) ^ 2) := hs
      _ = (W : ℝ) * L₂ ^ 7 := by ring
  have h4 := sum_divisors_pow_succ_le (pow_nonneg hL₂_nn 7) h3 U hU le_rfl
  calc (∑ n ∈ Finset.Icc 1 U, ((n.divisors.card : ℕ) : ℝ) ^ 4)
      ≤ (U : ℝ) * (L₂ * (L₂ ^ 7) ^ 2) := h4
    _ = (U : ℝ) * L₂ ^ 15 := by ring

private lemma isSquare_nat_of_coprime_mul {a b : ℕ} (hcop : Nat.Coprime a b)
    (hsq : IsSquare (a * b)) : IsSquare a ∧ IsSquare b := by
  have haux : ∀ {x y : ℕ}, Nat.Coprime x y → IsSquare (x * y) → IsSquare x := by
    intro x y hxy ⟨r, hr⟩
    set g := Nat.gcd x r
    rcases eq_zero_or_pos g with hg0 | hg_pos
    · have hx0 : x = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
      exact ⟨0, by simp [hx0]⟩
    · have hcop_gb : Nat.Coprime g y := hxy.coprime_dvd_left (Nat.gcd_dvd_left x r)
      have hgg_dvd_rr : g * g ∣ x * y := by
        rw [hr]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_right x r) (Nat.gcd_dvd_right x r)
      have hgg_dvd_x : g * g ∣ x :=
        (hcop_gb.mul_left hcop_gb).dvd_of_dvd_mul_right hgg_dvd_rr
      let x' := x / g
      let r' := r / g
      have hx_eq : g * x' = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x r)
      have hr_eq : g * r' = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right x r)
      have hcop_xr : Nat.Coprime x' r' := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        rw [← Nat.gcd_mul_left, hx_eq, hr_eq, mul_one]
      have hgcd_sq : Nat.gcd (x * x) (r * r) = g * g := by
        have hx2 : x * x = (g * g) * (x' * x') := by rw [← hx_eq]; ring
        have hr2 : r * r = (g * g) * (r' * r') := by rw [← hr_eq]; ring
        rw [hx2, hr2, Nat.gcd_mul_left]
        have h1 : Nat.Coprime (x' * x') (r' * r') :=
          (hcop_xr.mul_left hcop_xr).mul_right (hcop_xr.mul_left hcop_xr)
        rw [h1.gcd_eq_one, mul_one]
      have hx_dvd_gg : x ∣ g * g := by
        rw [← hgcd_sq]
        exact Nat.dvd_gcd (dvd_mul_right x x) (hr ▸ dvd_mul_right x y)
      exact ⟨g, Nat.dvd_antisymm hx_dvd_gg hgg_dvd_x⟩
  exact ⟨haux hcop hsq, haux hcop.symm (by rwa [mul_comm] at hsq)⟩

private lemma am_gm_four_nonneg {a b c d : ℝ} :
    a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have h1 : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
  have h2 : 2 * (c * d) ≤ c ^ 2 + d ^ 2 := by nlinarith only [sq_nonneg (c - d)]
  -- Note: if a, b, c, d ≥ 0, `(a*b) * (c*d) ≤ ((a^2 + b^2)/2) * ((c^2 + d^2)/2)`.
  have h3 : 2 * ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) ≤
      (a ^ 2 + b ^ 2) ^ 2 + (c ^ 2 + d ^ 2) ^ 2 := by
    nlinarith only [sq_nonneg ((a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2))]
  have h4 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]
  have h5 : (c ^ 2 + d ^ 2) ^ 2 ≤ 2 * (c ^ 4 + d ^ 4) := by
    nlinarith only [sq_nonneg (c ^ 2 - d ^ 2)]
  -- Works even for signed reals via `a*b*c*d ≤ |a*b|*|c*d|`, or directly:
  have hab : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_le]
    exact ⟨by nlinarith only [sq_nonneg (a + b)], by linarith only [h1]⟩
  have hcd : |c * d| ≤ (c ^ 2 + d ^ 2) / 2 := by
    rw [abs_le]
    exact ⟨by nlinarith only [sq_nonneg (c + d)], by linarith only [h2]⟩
  have hmul : |a * b| * |c * d| ≤ ((a ^ 2 + b ^ 2) / 2) * ((c ^ 2 + d ^ 2) / 2) :=
    mul_le_mul hab hcd (abs_nonneg _) (by positivity)
  have hle_abs : a * b * c * d ≤ |a * b| * |c * d| := by
    have : a * b * c * d = (a * b) * (c * d) := by ring
    rw [this, ← abs_mul]
    exact le_abs_self _
  linarith only [hle_abs, hmul, h3, h4, h5]

private lemma sum_prod_tau_diff_sum_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 ≠ p.2),
        ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) *
          ((if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1).divisors.card : ℝ) *
          ((p.1 + p.2).divisors.card : ℝ))) ≤
      4 * (M : ℝ) ^ 2 * (2 * ((Nat.log 2 (2 * M) + 1 : ℕ) : ℝ)) ^ 15 := by
  let S := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 ≠ p.2)
  let L₂ : ℝ := 2 * ((Nat.log 2 (2 * M) + 1 : ℕ) : ℝ)
  let dDiff (p : ℕ × ℕ) : ℕ := if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1
  have h2M : 1 ≤ 2 * M := by omega
  have hmom2M : (∑ n ∈ Finset.Icc 1 (2 * M), ((n.divisors.card : ℕ) : ℝ) ^ 4) ≤
      (2 * (M : ℝ)) * L₂ ^ 15 := by
    have := sum_divisors_pow4_Icc_le h2M
    simpa [L₂, Nat.cast_mul] using this
  have hmomM : (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ 4) ≤
      (M : ℝ) * L₂ ^ 15 := by
    have hlog : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (2 * M) + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega : M ≤ 2 * M)) 1
    calc (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ 4)
        ≤ (M : ℝ) * (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ)) ^ 15 := sum_divisors_pow4_Icc_le hM
      _ ≤ (M : ℝ) * L₂ ^ 15 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by dsimp [L₂]; linarith) 15)
            (Nat.cast_nonneg M)
  -- Bound each of the four fourth-moment sums over `S`:
  have hs1 : (∑ p ∈ S, ((p.1.divisors.card : ℕ) : ℝ) ^ 4) ≤ (M : ℝ) ^ 2 * L₂ ^ 15 := by
    calc (∑ p ∈ S, ((p.1.divisors.card : ℕ) : ℝ) ^ 4)
        ≤ ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, ((p.1.divisors.card : ℕ) : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ 4) * (M : ℝ) := by
          rw [Finset.sum_product]
          simp [Finset.sum_const, Finset.mul_sum, mul_comm]
      _ ≤ ((M : ℝ) * L₂ ^ 15) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hmomM (Nat.cast_nonneg M)
      _ = (M : ℝ) ^ 2 * L₂ ^ 15 := by ring
  have hs2 : (∑ p ∈ S, ((p.2.divisors.card : ℕ) : ℝ) ^ 4) ≤ (M : ℝ) ^ 2 * L₂ ^ 15 := by
    calc (∑ p ∈ S, ((p.2.divisors.card : ℕ) : ℝ) ^ 4)
        ≤ ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, ((p.2.divisors.card : ℕ) : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (M : ℝ) * (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ 4) := by
          rw [Finset.sum_product]
          simp [Finset.sum_const]
      _ ≤ (M : ℝ) * ((M : ℝ) * L₂ ^ 15) :=
          mul_le_mul_of_nonneg_left hmomM (Nat.cast_nonneg M)
      _ = (M : ℝ) ^ 2 * L₂ ^ 15 := by ring
  have hs3 : (∑ p ∈ S, (((dDiff p).divisors.card : ℕ) : ℝ) ^ 4) ≤ 2 * (M : ℝ) ^ 2 * L₂ ^ 15 := by
    have hmaps : ∀ p ∈ S, dDiff p ∈ Finset.Icc 1 M := by
      intro p hp
      obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hp1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hp2
      dsimp [dDiff]
      split_ifs with hle
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ u ∈ Finset.Icc 1 M, (S.filter (fun p => dDiff p = u)).card ≤ 2 * M := by
      intro u _
      let S_gt := (S.filter (fun p => dDiff p = u)).filter (fun p => p.2 ≤ p.1)
      let S_lt := (S.filter (fun p => dDiff p = u)).filter (fun p => ¬ p.2 ≤ p.1)
      have hcard_split :
          (S.filter (fun p => dDiff p = u)).card = S_gt.card + S_lt.card :=
        (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.2 ≤ p.1)).symm
      have hgt_le : S_gt.card ≤ (Finset.Icc 1 M).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1).1).2
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hSd₁, hle₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp hSd₁
          obtain ⟨hSd₂, hle₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
          obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hSd₂
          dsimp [dDiff] at hd₁ hd₂
          simp only [hle₁, ↓reduceIte] at hd₁
          simp only [hle₂, ↓reduceIte] at hd₂
          exact Prod.ext (by omega) heq
      have hlt_le : S_lt.card ≤ (Finset.Icc 1 M).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1).1).1
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hSd₁, hle₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp hSd₁
          obtain ⟨hSd₂, hle₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
          obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hSd₂
          dsimp [dDiff] at hd₁ hd₂
          simp only [hle₁, ↓reduceIte] at hd₁
          simp only [hle₂, ↓reduceIte] at hd₂
          exact Prod.ext heq (by omega)
      have hIcc : (Finset.Icc 1 M).card = M := by simp
      omega
    calc (∑ u ∈ Finset.Icc 1 M, ∑ p ∈ S with dDiff p = u,
            (((dDiff p).divisors.card : ℕ) : ℝ) ^ 4)
        = ∑ u ∈ Finset.Icc 1 M,
            (((S.filter (fun p => dDiff p = u)).card : ℕ) : ℝ) *
              ((u.divisors.card : ℕ) : ℝ) ^ 4 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hcongr :
              (∑ p ∈ S with dDiff p = u, (((dDiff p).divisors.card : ℕ) : ℝ) ^ 4) =
                ∑ _p ∈ S.filter (fun p => dDiff p = u), ((u.divisors.card : ℕ) : ℝ) ^ 4 :=
            Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.Icc 1 M, (2 * (M : ℝ)) * ((u.divisors.card : ℕ) : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hc : (((S.filter (fun p => dDiff p = u)).card : ℕ) : ℝ) ≤ 2 * (M : ℝ) :=
            by exact_mod_cast hfib u hu
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2 * (M : ℝ)) * (∑ u ∈ Finset.Icc 1 M, ((u.divisors.card : ℕ) : ℝ) ^ 4) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (M : ℝ)) * ((M : ℝ) * L₂ ^ 15) :=
          mul_le_mul_of_nonneg_left hmomM (by positivity)
      _ = 2 * (M : ℝ) ^ 2 * L₂ ^ 15 := by ring
  have hs4 : (∑ p ∈ S, (((p.1 + p.2).divisors.card : ℕ) : ℝ) ^ 4) ≤
      2 * (M : ℝ) ^ 2 * L₂ ^ 15 := by
    have hmaps : ∀ p ∈ S, p.1 + p.2 ∈ Finset.Icc 1 (2 * M) := by
      intro p hp
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hp1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hp2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ u ∈ Finset.Icc 1 (2 * M), (S.filter (fun p => p.1 + p.2 = u)).card ≤ M := by
      intro u _
      have hle : (S.filter (fun p => p.1 + p.2 = u)).card ≤ (Finset.Icc 1 M).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1).1
        · intro p₁ hp₁ p₂ hp₂ heq
          have hs₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have hs₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          exact Prod.ext heq (by omega)
      have hIcc : (Finset.Icc 1 M).card = M := by simp
      omega
    calc (∑ u ∈ Finset.Icc 1 (2 * M), ∑ p ∈ S with p.1 + p.2 = u,
            (((p.1 + p.2).divisors.card : ℕ) : ℝ) ^ 4)
        = ∑ u ∈ Finset.Icc 1 (2 * M),
            (((S.filter (fun p => p.1 + p.2 = u)).card : ℕ) : ℝ) *
              ((u.divisors.card : ℕ) : ℝ) ^ 4 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hcongr :
              (∑ p ∈ S with p.1 + p.2 = u, (((p.1 + p.2).divisors.card : ℕ) : ℝ) ^ 4) =
                ∑ _p ∈ S.filter (fun p => p.1 + p.2 = u), ((u.divisors.card : ℕ) : ℝ) ^ 4 :=
            Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.Icc 1 (2 * M), (M : ℝ) * ((u.divisors.card : ℕ) : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hc : (((S.filter (fun p => p.1 + p.2 = u)).card : ℕ) : ℝ) ≤ (M : ℝ) :=
            by exact_mod_cast hfib u hu
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (M : ℝ) * (∑ u ∈ Finset.Icc 1 (2 * M), ((u.divisors.card : ℕ) : ℝ) ^ 4) := by
          rw [← Finset.mul_sum]
      _ ≤ (M : ℝ) * ((2 * (M : ℝ)) * L₂ ^ 15) :=
          mul_le_mul_of_nonneg_left hmom2M (Nat.cast_nonneg M)
      _ = 2 * (M : ℝ) ^ 2 * L₂ ^ 15 := by ring
  calc (∑ p ∈ S,
          ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) *
            (((dDiff p).divisors.card : ℕ) : ℝ) *
            (((p.1 + p.2).divisors.card : ℕ) : ℝ)))
      ≤ ∑ p ∈ S,
          ((((p.1.divisors.card : ℕ) : ℝ) ^ 4 + ((p.2.divisors.card : ℕ) : ℝ) ^ 4 +
            (((dDiff p).divisors.card : ℕ) : ℝ) ^ 4 +
            (((p.1 + p.2).divisors.card : ℕ) : ℝ) ^ 4) / 4) :=
        Finset.sum_le_sum fun _ _ => am_gm_four_nonneg
    _ = ((∑ p ∈ S, ((p.1.divisors.card : ℕ) : ℝ) ^ 4) +
          (∑ p ∈ S, ((p.2.divisors.card : ℕ) : ℝ) ^ 4) +
          (∑ p ∈ S, (((dDiff p).divisors.card : ℕ) : ℝ) ^ 4) +
          (∑ p ∈ S, (((p.1 + p.2).divisors.card : ℕ) : ℝ) ^ 4)) / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ ((M : ℝ) ^ 2 * L₂ ^ 15 + (M : ℝ) ^ 2 * L₂ ^ 15 +
          2 * (M : ℝ) ^ 2 * L₂ ^ 15 + 2 * (M : ℝ) ^ 2 * L₂ ^ 15) / 4 := by
        linarith only [hs1, hs2, hs3, hs4]
    _ ≤ 4 * (M : ℝ) ^ 2 * L₂ ^ 15 := by
        have : 0 ≤ (M : ℝ) ^ 2 * L₂ ^ 15 := by positivity
        linarith only [this]

private lemma nat_log2_add_one_le_eight_log_hyp {B : ℝ} (hB : Real.exp 32 ≤ B)
    {M : ℕ} (hM : (M : ℝ) ≤ 64 * B ^ 2) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 8 * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  rcases eq_zero_or_pos M with rfl | hM_pos
  · push_cast; simp; linarith
  · let k := Nat.log 2 M
    have hk_pow : ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) :=
      by exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have ha : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
        have hp := Real.exp_pos (1 / 2 : ℝ)
        have hm := mul_le_mul_of_nonneg_left ha hp.le
        rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have h64B : 64 * B ^ 2 ≤ B ^ 3 := by
      have hB64 : (64 : ℝ) ≤ B := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
        rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
      nlinarith only [hB64, hB_pos]
    have hlog_le : (k : ℝ) * (1 / 2 : ℝ) ≤ 3 * Real.log B := by
      calc (k : ℝ) * (1 / 2 : ℝ)
          ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
        _ = Real.log (((2 ^ k : ℕ) : ℝ)) := by push_cast; rw [Real.log_pow]
        _ ≤ Real.log (B ^ 3) :=
            Real.log_le_log (by positivity) (hk_pow.trans (hM.trans h64B))
        _ = 3 * Real.log B := by rw [Real.log_pow]; norm_num
    push_cast
    linarith only [hlog_le, hL]


private lemma sum_triple_prod_first_third {A B C : Finset ℕ} (f g : ℕ → ℝ) :
    (∑ t ∈ A ×ˢ B ×ˢ C, 4 * f t.1 * g t.2.2) =
      4 * (∑ a ∈ A, f a) * (B.card : ℝ) * (∑ c ∈ C, g c) := by
  rw [Finset.sum_product]
  have hmid : ∀ a ∈ A, (∑ bc ∈ B ×ˢ C, 4 * f a * g bc.2) =
      f a * (4 * (B.card : ℝ) * (∑ c ∈ C, g c)) := by
    intro a _
    rw [Finset.sum_product]
    have hc : ∀ b ∈ B, (∑ c ∈ C, 4 * f a * g c) = (4 * f a) * (∑ c ∈ C, g c) :=
      fun _ _ => (Finset.mul_sum C g (4 * f a)).symm
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hmid, ← Finset.sum_mul]
  ring

private lemma sum_triple_prod_second_third {A B C : Finset ℕ} (f g : ℕ → ℝ) :
    (∑ t ∈ A ×ˢ B ×ˢ C, 4 * f t.2.1 * g t.2.2) =
      (A.card : ℝ) * 4 * (∑ b ∈ B, f b) * (∑ c ∈ C, g c) := by
  rw [Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_product]
  have hc : ∀ b ∈ B, (∑ c ∈ C, 4 * f b * g c) = f b * (4 * (∑ c ∈ C, g c)) := by
    intro b _
    have h1 : (∑ c ∈ C, 4 * f b * g c) = (4 * f b) * (∑ c ∈ C, g c) :=
      (Finset.mul_sum C g (4 * f b)).symm
    rw [h1]; ring
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
  ring

private def canonXShellHyp (X₀ : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 (2 * X₀)).filter fun x =>
    IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀

private def sqUShellHyp (U₀ : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 (2 * U₀)).filter fun u =>
    U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ IsSquare (u.1 * u.2)

private def sqAllPairsHyp (X₀ U₀ : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (canonXShellHyp X₀ ×ˢ sqUShellHyp U₀).filter fun xu => sQuad xu.2 xu.1 ≠ 0

private lemma coords_of_mem_canonXShellHyp {X₀ : ℕ} (hX₀ : 2 ≤ X₀) {x : ℤ × ℤ}
    (hx : x ∈ canonXShellHyp X₀) :
    1 ≤ x.1.natAbs ∧ x.1.natAbs < 2 * X₀ ∧ 0 < x.2 ∧
    1 ≤ x.2.natAbs ∧ x.2.natAbs < 2 * X₀ := by
  obtain ⟨_, hcan, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx
  have hx2_pos : 0 < x.2 := by
    rcases hcan.2 with hp | ⟨h0, h1⟩
    · exact hp
    · exfalso
      have : MaxNorm2 x = 1 := by unfold MaxNorm2; rw [h0, h1]; simp
      omega
  have hx1_ne0 : x.1 ≠ 0 := by
    intro h0
    have hgcd := hcan.1
    rw [h0] at hgcd
    simp [Int.gcd] at hgcd
    have : MaxNorm2 x = 1 := by unfold MaxNorm2; rw [h0, hgcd]; simp
    omega
  exact ⟨Int.natAbs_pos.mpr hx1_ne0, (le_max_left _ _).trans_lt hx_hi, hx2_pos,
    Int.natAbs_pos.mpr hx2_pos.ne', (le_max_right _ _).trans_lt hx_hi⟩

private lemma tau_le_tau_pow4 (n : ℕ) :
    ((n.divisors.card : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) ^ 4 := by
  rcases eq_zero_or_pos n.divisors.card with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by exact_mod_cast hpos
    calc ((n.divisors.card : ℕ) : ℝ) = ((n.divisors.card : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((n.divisors.card : ℕ) : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by omega)

private lemma tau_sq_le_tau_pow4 (n : ℕ) :
    ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ ((n.divisors.card : ℕ) : ℝ) ^ 4 := by
  rcases eq_zero_or_pos n.divisors.card with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by exact_mod_cast hpos
    exact pow_le_pow_right₀ h1 (by omega)

private lemma two_log2_two_mul_le_sixteen_log {B : ℝ} (hB : Real.exp 32 ≤ B)
    {M : ℕ} (hM_hi : M ≤ Nat.floor B) :
    2 * ((Nat.log 2 (2 * M) + 1 : ℕ) : ℝ) ≤ 16 * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB1 : (1 : ℝ) ≤ B :=
    (by norm_num : (1 : ℝ) ≤ 32 + 1).trans ((Real.add_one_le_exp 32).trans hB)
  have hM_B : (M : ℝ) ≤ B :=
    (by exact_mod_cast hM_hi : (M : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le hB_pos.le)
  have hle : ((2 * M : ℕ) : ℝ) ≤ 64 * B ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hM_B, hB1]
  have h := nat_log2_add_one_le_eight_log_hyp hB hle
  linarith only [h]

private lemma sum_tau_sQuad_u10_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ U₀ : ℕ} (hX₀ : 2 ≤ X₀) (hU₀ : 1 ≤ U₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B) :
    (∑ xu ∈ (sqAllPairsHyp X₀ U₀).filter (fun xu => xu.2.1 = 0),
        (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
      (16 : ℝ) ^ 32 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have h2X_log := two_log2_two_mul_le_sixteen_log hB hX_hi
  have h2U_log := two_log2_two_mul_le_sixteen_log hB hU_hi
  let S_u10 := (sqAllPairsHyp X₀ U₀).filter fun xu => xu.2.1 = 0
  let T_idx := Finset.Icc 1 (2 * X₀) ×ˢ Finset.Icc 1 (2 * X₀) ×ˢ Finset.Icc 1 (2 * U₀)
  have hmaps : ∀ xu ∈ S_u10, (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.2.natAbs) ∈ T_idx := by
    intro xu hxu
    obtain ⟨hAll, hu10⟩ := Finset.mem_filter.mp hxu
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hAll
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hprod
    obtain ⟨hx1_lo, hx1_hi, _, hx2_lo, hx2_hi⟩ := coords_of_mem_canonXShellHyp hX₀ hx
    obtain ⟨_, hu_lo, hu_hi, _⟩ := Finset.mem_filter.mp hu
    have hu2_lo : 1 ≤ xu.2.2.natAbs := by
      unfold MaxNorm2 at hu_lo; rw [hu10] at hu_lo; simp at hu_lo; omega
    have hu2_hi : xu.2.2.natAbs < 2 * U₀ := (le_max_right _ _).trans_lt hu_hi
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1_lo, hx1_hi.le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx2_lo, hx2_hi.le⟩,
        Finset.mem_Icc.mpr ⟨hu2_lo, hu2_hi.le⟩⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_le : ∀ t ∈ T_idx,
      (∑ xu ∈ S_u10 with (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.2.natAbs) = t,
          (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
        4 * ((t.1.divisors.card : ℕ) : ℝ) ^ 4 * ((t.2.2.divisors.card : ℕ) : ℝ) ^ 4 := by
    intro ⟨a₁, a₂, b₂⟩ _
    have hcard4 : (S_u10.filter (fun xu =>
        (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.2.natAbs) = (a₁, a₂, b₂))).card ≤ 4 := by
      let signs : Finset (ℤ × ℤ) := ({(1 : ℤ), -1} : Finset ℤ) ×ˢ ({(1 : ℤ), -1} : Finset ℤ)
      have hs_card : signs.card ≤ 4 := by
        dsimp [signs]; rw [Finset.card_product]
        exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
      refine le_trans (Finset.card_le_card_of_injOn
        (fun xu => (if 0 ≤ xu.1.1 then (1 : ℤ) else -1, if 0 ≤ xu.2.2 then (1 : ℤ) else -1))
        ?_ ?_) hs_card
      · intro xu _
        dsimp [signs]
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩) <;>
          (split_ifs <;> simp)
      · intro xu₁ h₁ xu₂ h₂ heq
        obtain ⟨hS₁, ht₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        obtain ⟨hAll₁, hu10₁⟩ := Finset.mem_filter.mp hS₁
        obtain ⟨hp₁, _⟩ := Finset.mem_filter.mp hAll₁
        obtain ⟨hS₂, ht₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        obtain ⟨hAll₂, hu10₂⟩ := Finset.mem_filter.mp hS₂
        obtain ⟨hp₂, _⟩ := Finset.mem_filter.mp hAll₂
        have hx2_pos₁ := (coords_of_mem_canonXShellHyp hX₀ (Finset.mem_product.mp hp₁).1).2.2.1
        have hx2_pos₂ := (coords_of_mem_canonXShellHyp hX₀ (Finset.mem_product.mp hp₂).1).2.2.1
        rcases Prod.mk.inj ht₁ with ⟨ha1₁, hrest₁⟩
        rcases Prod.mk.inj hrest₁ with ⟨ha2₁, hb2₁⟩
        rcases Prod.mk.inj ht₂ with ⟨ha1₂, hrest₂⟩
        rcases Prod.mk.inj hrest₂ with ⟨ha2₂, hb2₂⟩
        rcases Prod.mk.inj heq with ⟨hs1, hs2⟩
        have hx1_eq : xu₁.1.1 = xu₂.1.1 := by
          by_cases h01 : 0 ≤ xu₁.1.1 <;> by_cases h02 : 0 ≤ xu₂.1.1
          · omega
          · simp [h01, h02] at hs1
          · simp [h01, h02] at hs1
          · omega
        have hx2_eq : xu₁.1.2 = xu₂.1.2 := by omega
        have hu2_eq : xu₁.2.2 = xu₂.2.2 := by
          by_cases h01 : 0 ≤ xu₁.2.2 <;> by_cases h02 : 0 ≤ xu₂.2.2
          · omega
          · simp [h01, h02] at hs2
          · simp [h01, h02] at hs2
          · omega
        exact Prod.ext (Prod.ext hx1_eq hx2_eq) (Prod.ext (hu10₁.trans hu10₂.symm) hu2_eq)
    calc (∑ xu ∈ S_u10 with (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.2.natAbs) = (a₁, a₂, b₂),
            (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
        ≤ ∑ _xu ∈ S_u10.filter (fun xu =>
            (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.2.natAbs) = (a₁, a₂, b₂)),
            (((a₁.divisors.card : ℕ) : ℝ) ^ 4 * ((b₂.divisors.card : ℕ) : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun xu hxu => ?_
          obtain ⟨hS, ht⟩ := Finset.mem_filter.mp hxu
          have hu10 := (Finset.mem_filter.mp hS).2
          rcases Prod.mk.inj ht with ⟨ha1, hrest⟩
          rcases Prod.mk.inj hrest with ⟨_, hb2⟩
          have hsq_eq : (sQuad xu.2 xu.1).natAbs = b₂ * (a₁ * a₁) := by
            unfold sQuad; rw [hu10]; simp [Int.natAbs_mul, sq, ha1, hb2]
          rw [hsq_eq]
          have hmul1 : ((b₂ * (a₁ * a₁)).divisors.card : ℝ) ≤
              (b₂.divisors.card : ℝ) * ((a₁.divisors.card : ℝ) ^ 2) := by
            have hc1 : ((b₂ * (a₁ * a₁)).divisors.card : ℝ) ≤
                (b₂.divisors.card : ℝ) * ((a₁ * a₁).divisors.card : ℝ) :=
              by exact_mod_cast card_divisors_mul_le b₂ (a₁ * a₁)
            have hc2 : ((a₁ * a₁).divisors.card : ℝ) ≤ (a₁.divisors.card : ℝ) ^ 2 := by
              rw [sq]; exact_mod_cast card_divisors_mul_le a₁ a₁
            exact hc1.trans (mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg _))
          calc (((b₂ * (a₁ * a₁)).divisors.card : ℕ) : ℝ)
              ≤ (b₂.divisors.card : ℝ) * ((a₁.divisors.card : ℝ) ^ 2) := hmul1
            _ ≤ ((b₂.divisors.card : ℕ) : ℝ) ^ 4 * ((a₁.divisors.card : ℕ) : ℝ) ^ 4 :=
                mul_le_mul (tau_le_tau_pow4 b₂) (tau_sq_le_tau_pow4 a₁) (by positivity) (by positivity)
            _ = ((a₁.divisors.card : ℕ) : ℝ) ^ 4 * ((b₂.divisors.card : ℕ) : ℝ) ^ 4 := mul_comm _ _
      _ ≤ 4 * ((a₁.divisors.card : ℕ) : ℝ) ^ 4 * ((b₂.divisors.card : ℕ) : ℝ) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
  have hmX : (∑ a₁ ∈ Finset.Icc 1 (2 * X₀), ((a₁.divisors.card : ℕ) : ℝ) ^ 4) ≤
      ((2 * X₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15 :=
    (sum_divisors_pow4_Icc_le (by omega : 1 ≤ 2 * X₀)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2X_log 15)
        (Nat.cast_nonneg _))
  have hmU : (∑ b₂ ∈ Finset.Icc 1 (2 * U₀), ((b₂.divisors.card : ℕ) : ℝ) ^ 4) ≤
      ((2 * U₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15 :=
    (sum_divisors_pow4_Icc_le (by omega : 1 ≤ 2 * U₀)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2U_log 15)
        (Nat.cast_nonneg _))
  calc (∑ t ∈ T_idx, ∑ xu ∈ S_u10 with (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.2.natAbs) = t,
          (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
      ≤ ∑ t ∈ T_idx,
          4 * ((t.1.divisors.card : ℕ) : ℝ) ^ 4 * ((t.2.2.divisors.card : ℕ) : ℝ) ^ 4 :=
        Finset.sum_le_sum hfib_le
    _ = 4 * (∑ a₁ ∈ Finset.Icc 1 (2 * X₀), ((a₁.divisors.card : ℕ) : ℝ) ^ 4) *
          ((2 * X₀ : ℕ) : ℝ) *
          (∑ b₂ ∈ Finset.Icc 1 (2 * U₀), ((b₂.divisors.card : ℕ) : ℝ) ^ 4) := by
        dsimp [T_idx]
        rw [sum_triple_prod_first_third (fun n => ((n.divisors.card : ℕ) : ℝ) ^ 4)
          (fun n => ((n.divisors.card : ℕ) : ℝ) ^ 4)]
        have hcard : (Finset.Icc 1 (2 * X₀)).card = 2 * X₀ := by simp
        rw [hcard]
    _ ≤ 4 * (((2 * X₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15) * ((2 * X₀ : ℕ) : ℝ) *
          (((2 * U₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmX (by norm_num))
            (Nat.cast_nonneg _))
          hmU (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ (16 : ℝ) ^ 32 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        have hpos : 0 ≤ (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by positivity
        have hc : (32 : ℝ) * (16 : ℝ) ^ 30 ≤ (16 : ℝ) ^ 32 := by norm_num
        calc 4 * (2 * (X₀ : ℝ) * (16 * Real.log B) ^ 15) * (2 * (X₀ : ℝ)) *
                (2 * (U₀ : ℝ) * (16 * Real.log B) ^ 15)
            = (32 * (16 : ℝ) ^ 30) * ((Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) := by ring
          _ ≤ (16 : ℝ) ^ 32 * ((Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hc hpos
          _ = (16 : ℝ) ^ 32 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by ring

private lemma sum_tau_sQuad_u20_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ U₀ : ℕ} (hX₀ : 2 ≤ X₀) (hU₀ : 1 ≤ U₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B) :
    (∑ xu ∈ (sqAllPairsHyp X₀ U₀).filter (fun xu => xu.2.2 = 0),
        (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
      (16 : ℝ) ^ 32 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have h2X_log := two_log2_two_mul_le_sixteen_log hB hX_hi
  have h2U_log := two_log2_two_mul_le_sixteen_log hB hU_hi
  let S_u20 := (sqAllPairsHyp X₀ U₀).filter fun xu => xu.2.2 = 0
  let T_idx := Finset.Icc 1 (2 * X₀) ×ˢ Finset.Icc 1 (2 * X₀) ×ˢ Finset.Icc 1 (2 * U₀)
  have hmaps : ∀ xu ∈ S_u20, (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.1.natAbs) ∈ T_idx := by
    intro xu hxu
    obtain ⟨hAll, hu20⟩ := Finset.mem_filter.mp hxu
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hAll
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hprod
    obtain ⟨hx1_lo, hx1_hi, _, hx2_lo, hx2_hi⟩ := coords_of_mem_canonXShellHyp hX₀ hx
    obtain ⟨_, hu_lo, hu_hi, _⟩ := Finset.mem_filter.mp hu
    have hu1_lo : 1 ≤ xu.2.1.natAbs := by
      unfold MaxNorm2 at hu_lo; rw [hu20] at hu_lo; simp at hu_lo; omega
    have hu1_hi : xu.2.1.natAbs < 2 * U₀ := (le_max_left _ _).trans_lt hu_hi
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1_lo, hx1_hi.le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx2_lo, hx2_hi.le⟩,
        Finset.mem_Icc.mpr ⟨hu1_lo, hu1_hi.le⟩⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_le : ∀ t ∈ T_idx,
      (∑ xu ∈ S_u20 with (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.1.natAbs) = t,
          (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
        4 * ((t.2.1.divisors.card : ℕ) : ℝ) ^ 4 * ((t.2.2.divisors.card : ℕ) : ℝ) ^ 4 := by
    intro ⟨a₁, a₂, b₁⟩ _
    have hcard4 : (S_u20.filter (fun xu =>
        (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.1.natAbs) = (a₁, a₂, b₁))).card ≤ 4 := by
      let signs : Finset (ℤ × ℤ) := ({(1 : ℤ), -1} : Finset ℤ) ×ˢ ({(1 : ℤ), -1} : Finset ℤ)
      have hs_card : signs.card ≤ 4 := by
        dsimp [signs]; rw [Finset.card_product]
        exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
      refine le_trans (Finset.card_le_card_of_injOn
        (fun xu => (if 0 ≤ xu.1.1 then (1 : ℤ) else -1, if 0 ≤ xu.2.1 then (1 : ℤ) else -1))
        ?_ ?_) hs_card
      · intro xu _
        dsimp [signs]
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩) <;>
          (split_ifs <;> simp)
      · intro xu₁ h₁ xu₂ h₂ heq
        obtain ⟨hS₁, ht₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        obtain ⟨hAll₁, hu20₁⟩ := Finset.mem_filter.mp hS₁
        obtain ⟨hp₁, _⟩ := Finset.mem_filter.mp hAll₁
        obtain ⟨hS₂, ht₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        obtain ⟨hAll₂, hu20₂⟩ := Finset.mem_filter.mp hS₂
        obtain ⟨hp₂, _⟩ := Finset.mem_filter.mp hAll₂
        have hx2_pos₁ := (coords_of_mem_canonXShellHyp hX₀ (Finset.mem_product.mp hp₁).1).2.2.1
        have hx2_pos₂ := (coords_of_mem_canonXShellHyp hX₀ (Finset.mem_product.mp hp₂).1).2.2.1
        rcases Prod.mk.inj ht₁ with ⟨ha1₁, hrest₁⟩
        rcases Prod.mk.inj hrest₁ with ⟨ha2₁, hb1₁⟩
        rcases Prod.mk.inj ht₂ with ⟨ha1₂, hrest₂⟩
        rcases Prod.mk.inj hrest₂ with ⟨ha2₂, hb1₂⟩
        rcases Prod.mk.inj heq with ⟨hs1, hs2⟩
        have hx1_eq : xu₁.1.1 = xu₂.1.1 := by
          by_cases h01 : 0 ≤ xu₁.1.1 <;> by_cases h02 : 0 ≤ xu₂.1.1
          · omega
          · simp [h01, h02] at hs1
          · simp [h01, h02] at hs1
          · omega
        have hx2_eq : xu₁.1.2 = xu₂.1.2 := by omega
        have hu1_eq : xu₁.2.1 = xu₂.2.1 := by
          by_cases h01 : 0 ≤ xu₁.2.1 <;> by_cases h02 : 0 ≤ xu₂.2.1
          · omega
          · simp [h01, h02] at hs2
          · simp [h01, h02] at hs2
          · omega
        exact Prod.ext (Prod.ext hx1_eq hx2_eq) (Prod.ext hu1_eq (hu20₁.trans hu20₂.symm))
    calc (∑ xu ∈ S_u20 with (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.1.natAbs) = (a₁, a₂, b₁),
            (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
        ≤ ∑ _xu ∈ S_u20.filter (fun xu =>
            (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.1.natAbs) = (a₁, a₂, b₁)),
            (((a₂.divisors.card : ℕ) : ℝ) ^ 4 * ((b₁.divisors.card : ℕ) : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun xu hxu => ?_
          obtain ⟨hS, ht⟩ := Finset.mem_filter.mp hxu
          have hu20 := (Finset.mem_filter.mp hS).2
          rcases Prod.mk.inj ht with ⟨_, hrest⟩
          rcases Prod.mk.inj hrest with ⟨ha2, hb1⟩
          have hsq_eq : (sQuad xu.2 xu.1).natAbs = b₁ * (a₂ * a₂) := by
            unfold sQuad; rw [hu20]; simp [Int.natAbs_mul, sq, ha2, hb1]
          rw [hsq_eq]
          have hmul1 : ((b₁ * (a₂ * a₂)).divisors.card : ℝ) ≤
              (b₁.divisors.card : ℝ) * ((a₂.divisors.card : ℝ) ^ 2) := by
            have hc1 : ((b₁ * (a₂ * a₂)).divisors.card : ℝ) ≤
                (b₁.divisors.card : ℝ) * ((a₂ * a₂).divisors.card : ℝ) :=
              by exact_mod_cast card_divisors_mul_le b₁ (a₂ * a₂)
            have hc2 : ((a₂ * a₂).divisors.card : ℝ) ≤ (a₂.divisors.card : ℝ) ^ 2 := by
              rw [sq]; exact_mod_cast card_divisors_mul_le a₂ a₂
            exact hc1.trans (mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg _))
          calc (((b₁ * (a₂ * a₂)).divisors.card : ℕ) : ℝ)
              ≤ (b₁.divisors.card : ℝ) * ((a₂.divisors.card : ℝ) ^ 2) := hmul1
            _ ≤ ((b₁.divisors.card : ℕ) : ℝ) ^ 4 * ((a₂.divisors.card : ℕ) : ℝ) ^ 4 :=
                mul_le_mul (tau_le_tau_pow4 b₁) (tau_sq_le_tau_pow4 a₂) (by positivity) (by positivity)
            _ = ((a₂.divisors.card : ℕ) : ℝ) ^ 4 * ((b₁.divisors.card : ℕ) : ℝ) ^ 4 := mul_comm _ _
      _ ≤ 4 * ((a₂.divisors.card : ℕ) : ℝ) ^ 4 * ((b₁.divisors.card : ℕ) : ℝ) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) (by positivity)
  have hmX : (∑ a₂ ∈ Finset.Icc 1 (2 * X₀), ((a₂.divisors.card : ℕ) : ℝ) ^ 4) ≤
      ((2 * X₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15 :=
    (sum_divisors_pow4_Icc_le (by omega : 1 ≤ 2 * X₀)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2X_log 15)
        (Nat.cast_nonneg _))
  have hmU : (∑ b₁ ∈ Finset.Icc 1 (2 * U₀), ((b₁.divisors.card : ℕ) : ℝ) ^ 4) ≤
      ((2 * U₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15 :=
    (sum_divisors_pow4_Icc_le (by omega : 1 ≤ 2 * U₀)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2U_log 15)
        (Nat.cast_nonneg _))
  calc (∑ t ∈ T_idx, ∑ xu ∈ S_u20 with (xu.1.1.natAbs, xu.1.2.natAbs, xu.2.1.natAbs) = t,
          (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
      ≤ ∑ t ∈ T_idx,
          4 * ((t.2.1.divisors.card : ℕ) : ℝ) ^ 4 * ((t.2.2.divisors.card : ℕ) : ℝ) ^ 4 :=
        Finset.sum_le_sum hfib_le
    _ = ((2 * X₀ : ℕ) : ℝ) * 4 *
          (∑ a₂ ∈ Finset.Icc 1 (2 * X₀), ((a₂.divisors.card : ℕ) : ℝ) ^ 4) *
          (∑ b₁ ∈ Finset.Icc 1 (2 * U₀), ((b₁.divisors.card : ℕ) : ℝ) ^ 4) := by
        dsimp [T_idx]
        rw [sum_triple_prod_second_third (fun n => ((n.divisors.card : ℕ) : ℝ) ^ 4)
          (fun n => ((n.divisors.card : ℕ) : ℝ) ^ 4)]
        have hcard : (Finset.Icc 1 (2 * X₀)).card = 2 * X₀ := by simp
        rw [hcard]
    _ ≤ ((2 * X₀ : ℕ) : ℝ) * 4 * (((2 * X₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15) *
          (((2 * U₀ : ℕ) : ℝ) * (16 * Real.log B) ^ 15) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hmX (by positivity))
          hmU (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ (16 : ℝ) ^ 32 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        have hpos : 0 ≤ (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by positivity
        have hc : (32 : ℝ) * (16 : ℝ) ^ 30 ≤ (16 : ℝ) ^ 32 := by norm_num
        calc (2 * (X₀ : ℝ)) * 4 * (2 * (X₀ : ℝ) * (16 * Real.log B) ^ 15) *
                (2 * (U₀ : ℝ) * (16 * Real.log B) ^ 15)
            = (32 * (16 : ℝ) ^ 30) * ((Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) := by ring
          _ ≤ (16 : ℝ) ^ 32 * ((Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hc hpos
          _ = (16 : ℝ) ^ 32 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by ring

private lemma sum_tau_sQuad_nz_g_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ U₀ g : ℕ} (hX₀ : 2 ≤ X₀) (_hU₀ : 1 ≤ U₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B)
    (hg1 : 1 ≤ g) (hg_hi : g ≤ 2 * U₀) :
    (∑ xu ∈ ((sqAllPairsHyp X₀ U₀).filter (fun xu => xu.2.1 ≠ 0 ∧ xu.2.2 ≠ 0)).filter
        (fun xu => Nat.gcd xu.2.1.natAbs xu.2.2.natAbs = g),
        (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
      2048 * (16 : ℝ) ^ 15 * (Real.log B) ^ 15 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) *
        (((g.divisors.card : ℕ) : ℝ) / (g : ℝ)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_B : (X₀ : ℝ) ≤ B :=
    (by exact_mod_cast hX_hi : (X₀ : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le hB_pos.le)
  have hU_B : (U₀ : ℝ) ≤ B :=
    (by exact_mod_cast hU_hi : (U₀ : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le hB_pos.le)
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  let S_g := ((sqAllPairsHyp X₀ U₀).filter (fun xu => xu.2.1 ≠ 0 ∧ xu.2.2 ≠ 0)).filter
    fun xu => Nat.gcd xu.2.1.natAbs xu.2.2.natAbs = g
  let A_g : ℕ := Nat.sqrt ((2 * U₀) / g) + 1
  let M_g : ℕ := 2 * X₀ * A_g
  have hMg1 : 1 ≤ M_g := Nat.mul_pos (by omega) (by omega)
  let P_g := (Finset.Icc 1 M_g ×ˢ Finset.Icc 1 M_g).filter (fun p => p.1 ≠ p.2)
  let nPair (xu : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ × ℕ :=
    (Nat.sqrt (xu.2.2.natAbs / g) * xu.1.1.natAbs,
     Nat.sqrt (xu.2.1.natAbs / g) * xu.1.2.natAbs)
  have hchar : ∀ xu ∈ S_g,
      let a := Nat.sqrt (xu.2.1.natAbs / g)
      let b := Nat.sqrt (xu.2.2.natAbs / g)
      xu.2.1.natAbs = g * (a * a) ∧ xu.2.2.natAbs = g * (b * b) ∧
      1 ≤ a ∧ a ≤ A_g ∧ 1 ≤ b ∧ b ≤ A_g ∧
      0 < xu.2.1 * xu.2.2 ∧
      nPair xu ∈ P_g ∧
      (sQuad xu.2 xu.1).natAbs =
        g * (if (nPair xu).2 ≤ (nPair xu).1 then (nPair xu).1 - (nPair xu).2
             else (nPair xu).2 - (nPair xu).1) *
          ((nPair xu).1 + (nPair xu).2) := by
    intro xu hxu
    obtain ⟨hS, hg_eq⟩ := Finset.mem_filter.mp hxu
    obtain ⟨hAll, hu1_ne, hu2_ne⟩ := Finset.mem_filter.mp hS
    obtain ⟨hprod, hs_ne0⟩ := Finset.mem_filter.mp hAll
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hprod
    obtain ⟨hx1_lo, hx1_hi, _, hx2_lo, hx2_hi⟩ := coords_of_mem_canonXShellHyp hX₀ hx
    obtain ⟨_, _, hu_hi, hsq⟩ := Finset.mem_filter.mp hu
    have hprod_pos : 0 < xu.2.1 * xu.2.2 := by
      rcases hsq with ⟨r, hr⟩
      have hne : xu.2.1 * xu.2.2 ≠ 0 := mul_ne_zero hu1_ne hu2_ne
      have hnn : 0 ≤ xu.2.1 * xu.2.2 := by rw [hr]; exact mul_self_nonneg r
      exact lt_of_le_of_ne hnn hne.symm
    let q₁ := xu.2.1.natAbs / g
    let q₂ := xu.2.2.natAbs / g
    have hq1_mul : g * q₁ = xu.2.1.natAbs :=
      Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_left _ _)
    have hq2_mul : g * q₂ = xu.2.2.natAbs :=
      Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_right _ _)
    have hcop_q : Nat.Coprime q₁ q₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_of_mul_eq_mul_left hg1
      rw [← Nat.gcd_mul_left, hq1_mul, hq2_mul, mul_one]
      exact hg_eq
    have hsq_q : IsSquare (q₁ * q₂) := by
      rcases hsq with ⟨r, hr⟩
      have hnat_sq : xu.2.1.natAbs * xu.2.2.natAbs = r.natAbs * r.natAbs := by
        rw [← Int.natAbs_mul, hr, Int.natAbs_mul]
      have hg2_dvd : (g * g) ∣ r.natAbs * r.natAbs := by
        rw [← hnat_sq, ← hq1_mul, ← hq2_mul]
        exact ⟨q₁ * q₂, by ring⟩
      have hg_dvd_r : g ∣ r.natAbs := by
        let d := Nat.gcd g r.natAbs
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hg1
        let g' := g / d
        let r' := r.natAbs / d
        have hg'_eq : d * g' = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hr'_eq : d * r' = r.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hcop_gr : Nat.Coprime g' r' := by
          rw [Nat.coprime_iff_gcd_eq_one]
          apply Nat.eq_of_mul_eq_mul_left hd_pos
          rw [← Nat.gcd_mul_left, hg'_eq, hr'_eq, mul_one]
        have hg'2_dvd : (g' * g') ∣ (r' * r') := by
          rcases hg2_dvd with ⟨k, hk⟩
          have hmul : (d * d) * (r' * r') = (d * d) * ((g' * g') * k) := by
            calc (d * d) * (r' * r') = (d * r') * (d * r') := by ring
              _ = r.natAbs * r.natAbs := by rw [hr'_eq]
              _ = (g * g) * k := hk
              _ = (d * d) * ((g' * g') * k) := by rw [← hg'_eq]; ring
          exact ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd_pos) hmul⟩
        have hg'1 : g' = 1 := by
          have hcop2 : Nat.Coprime (g' * g') (r' * r') :=
            (hcop_gr.mul_left hcop_gr).mul_right (hcop_gr.mul_left hcop_gr)
          have hd1 : g' * g' ∣ 1 := hcop2.dvd_of_dvd_mul_left (by simpa using hg'2_dvd)
          exact Nat.eq_one_of_dvd_one (dvd_trans (dvd_mul_right g' g') hd1)
        rw [← hg'_eq, hg'1, mul_one]
        exact Nat.gcd_dvd_right g r.natAbs
      refine ⟨r.natAbs / g, ?_⟩
      have hrm : g * (r.natAbs / g) = r.natAbs := Nat.mul_div_cancel' hg_dvd_r
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg1 hg1)
      calc (g * g) * (q₁ * q₂) = (g * q₁) * (g * q₂) := by ring
        _ = r.natAbs * r.natAbs := by rw [hq1_mul, hq2_mul, hnat_sq]
        _ = (g * (r.natAbs / g)) * (g * (r.natAbs / g)) := by rw [hrm]
        _ = (g * g) * ((r.natAbs / g) * (r.natAbs / g)) := by ring
    obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := isSquare_nat_of_coprime_mul hcop_q hsq_q
    let a := Nat.sqrt q₁
    let b := Nat.sqrt q₂
    have ha_eq : a = a₀ := by rw [show a = Nat.sqrt (a₀ * a₀) by dsimp [a]; rw [ha₀], Nat.sqrt_eq]
    have hb_eq : b = b₀ := by rw [show b = Nat.sqrt (b₀ * b₀) by dsimp [b]; rw [hb₀], Nat.sqrt_eq]
    have hq1_sq : q₁ = a * a := by rw [ha₀, ha_eq]
    have hq2_sq : q₂ = b * b := by rw [hb₀, hb_eq]
    have hu1_rep : xu.2.1.natAbs = g * (a * a) := by rw [← hq1_mul, hq1_sq]
    have hu2_rep : xu.2.2.natAbs = g * (b * b) := by rw [← hq2_mul, hq2_sq]
    have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      rw [ha0] at hu1_rep; simp at hu1_rep; exact hu1_ne hu1_rep
    have hb1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      rw [hb0] at hu2_rep; simp at hu2_rep; exact hu2_ne hu2_rep
    have ha_hi : a ≤ A_g := by
      have hq1_le : q₁ ≤ (2 * U₀) / g :=
        (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, hq1_mul]; exact ((le_max_left _ _).trans_lt hu_hi).le)
      exact (Nat.sqrt_le_sqrt hq1_le).trans (Nat.le_succ _)
    have hb_hi : b ≤ A_g := by
      have hq2_le : q₂ ≤ (2 * U₀) / g :=
        (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, hq2_mul]; exact ((le_max_right _ _).trans_lt hu_hi).le)
      exact (Nat.sqrt_le_sqrt hq2_le).trans (Nat.le_succ _)
    let N₁ := b * xu.1.1.natAbs
    let N₂ := a * xu.1.2.natAbs
    have hs_abs :
        (sQuad xu.2 xu.1).natAbs =
          g * (if N₂ ≤ N₁ then N₁ - N₂ else N₂ - N₁) * (N₁ + N₂) := by
      have hsame_sign :
          (xu.2.1 = (xu.2.1.natAbs : ℤ) ∧ xu.2.2 = (xu.2.2.natAbs : ℤ)) ∨
          (xu.2.1 = -(xu.2.1.natAbs : ℤ) ∧ xu.2.2 = -(xu.2.2.natAbs : ℤ)) := by
        rcases Int.natAbs_eq xu.2.1 with h1p | h1n <;>
          rcases Int.natAbs_eq xu.2.2 with h2p | h2n
        · exact Or.inl ⟨h1p, h2p⟩
        · exfalso
          rw [h1p, h2n] at hprod_pos
          have hnn : (0 : ℤ) ≤ (xu.2.1.natAbs : ℤ) * (xu.2.2.natAbs : ℤ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          linarith
        · exfalso
          rw [h1n, h2p] at hprod_pos
          have hnn : (0 : ℤ) ≤ (xu.2.1.natAbs : ℤ) * (xu.2.2.natAbs : ℤ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          linarith
        · exact Or.inr ⟨h1n, h2n⟩
      have hx1_sq : xu.1.1 ^ 2 = ((xu.1.1.natAbs : ℤ)) ^ 2 := (Int.natAbs_sq _).symm
      have hx2_sq : xu.1.2 ^ 2 = ((xu.1.2.natAbs : ℤ)) ^ 2 := (Int.natAbs_sq _).symm
      have hsq_abs : (sQuad xu.2 xu.1).natAbs =
          ((g : ℤ) * ((N₁ : ℤ) ^ 2 - (N₂ : ℤ) ^ 2)).natAbs := by
        rcases hsame_sign with ⟨h1p, h2p⟩ | ⟨h1n, h2n⟩
        · congr 1
          unfold sQuad
          rw [h1p, h2p, hu1_rep, hu2_rep, hx1_sq, hx2_sq]
          dsimp [N₁, N₂]; push_cast; ring
        · rw [← Int.natAbs_neg (sQuad xu.2 xu.1)]
          congr 1
          unfold sQuad
          rw [h1n, h2n, hu1_rep, hu2_rep, hx1_sq, hx2_sq]
          dsimp [N₁, N₂]; push_cast; ring
      rw [hsq_abs, Int.natAbs_mul, Int.natAbs_natCast]
      have hdiff : ((N₁ : ℤ) ^ 2 - (N₂ : ℤ) ^ 2).natAbs =
          (if N₂ ≤ N₁ then N₁ - N₂ else N₂ - N₁) * (N₁ + N₂) := by
        have haux : ∀ n₁ n₂ : ℕ, ((n₁ : ℤ) ^ 2 - (n₂ : ℤ) ^ 2).natAbs =
            (if n₂ ≤ n₁ then n₁ - n₂ else n₂ - n₁) * (n₁ + n₂) := by
          intro n₁ n₂
          split_ifs with hle
          · have heq : (n₁ : ℤ) ^ 2 - (n₂ : ℤ) ^ 2 = (((n₁ - n₂) * (n₁ + n₂) : ℕ) : ℤ) := by
              zify [hle]; ring
            rw [heq, Int.natAbs_natCast]
          · have hle' : n₁ ≤ n₂ := by omega
            have heq : (n₁ : ℤ) ^ 2 - (n₂ : ℤ) ^ 2 = -((((n₂ - n₁) * (n₁ + n₂) : ℕ) : ℤ)) := by
              zify [hle']; ring
            rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
        exact haux N₁ N₂
      rw [hdiff, mul_assoc]
    have hN_ne : N₁ ≠ N₂ := by
      intro heq
      apply hs_ne0
      apply Int.natAbs_eq_zero.mp
      rw [hs_abs, heq]; simp
    have hN1_mem : N₁ ∈ Finset.Icc 1 M_g := Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hb1 hx1_lo, by
        dsimp [N₁, M_g]; rw [mul_comm (2 * X₀) A_g]
        exact Nat.mul_le_mul hb_hi hx1_hi.le⟩
    have hN2_mem : N₂ ∈ Finset.Icc 1 M_g := Finset.mem_Icc.mpr
      ⟨Nat.mul_pos ha1 hx2_lo, by
        dsimp [N₂, M_g]; rw [mul_comm (2 * X₀) A_g]
        exact Nat.mul_le_mul ha_hi hx2_hi.le⟩
    exact ⟨hu1_rep, hu2_rep, ha1, ha_hi, hb1, hb_hi, hprod_pos,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hN1_mem, hN2_mem⟩, hN_ne⟩,
      hs_abs⟩
  have hmaps_P : ∀ xu ∈ S_g, nPair xu ∈ P_g :=
    fun xu hxu => (hchar xu hxu).2.2.2.2.2.2.2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_P]
  have hfib_P : ∀ p ∈ P_g,
      (∑ xu ∈ S_g with nPair xu = p,
          (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
        4 * ((g.divisors.card : ℕ) : ℝ) *
          ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) *
            (((if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1).divisors.card : ℕ) : ℝ) *
            (((p.1 + p.2).divisors.card : ℕ) : ℝ)) := by
    intro ⟨N₁, N₂⟩ hp_mem
    let Fib := S_g.filter fun xu => nPair xu = (N₁, N₂)
    have hFib_card : Fib.card ≤ 4 * N₁.divisors.card * N₂.divisors.card := by
      let Tgt : Finset ((ℤ × ℤ) × ℕ × ℕ) :=
        (({(1 : ℤ), -1} : Finset ℤ) ×ˢ ({(1 : ℤ), -1} : Finset ℤ)) ×ˢ
          (N₁.divisors ×ˢ N₂.divisors)
      have hTgt_card : Tgt.card ≤ 4 * N₁.divisors.card * N₂.divisors.card := by
        dsimp [Tgt]
        rw [Finset.card_product, Finset.card_product, Finset.card_product, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul Finset.card_le_two Finset.card_le_two))
      refine le_trans (Finset.card_le_card_of_injOn
        (fun xu => ((if 0 ≤ xu.1.1 then (1 : ℤ) else -1,
                     if 0 ≤ xu.2.1 then (1 : ℤ) else -1),
                    (Nat.sqrt (xu.2.2.natAbs / g), Nat.sqrt (xu.2.1.natAbs / g))))
        ?_ ?_) hTgt_card
      · intro xu hxu
        obtain ⟨_, hnp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hxu)
        rcases Prod.mk.inj hnp with ⟨hN1_eq, hN2_eq⟩
        have hp_prod := (Finset.mem_filter.mp hp_mem).1
        obtain ⟨hN1_icc, hN2_icc⟩ := Finset.mem_product.mp hp_prod
        have hN1_ne0 : N₁ ≠ 0 := by have := (Finset.mem_Icc.mp hN1_icc).1; omega
        have hN2_ne0 : N₂ ≠ 0 := by have := (Finset.mem_Icc.mp hN2_icc).1; omega
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
          Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨xu.1.1.natAbs, hN1_eq.symm⟩, hN1_ne0⟩,
            Nat.mem_divisors.mpr ⟨⟨xu.1.2.natAbs, hN2_eq.symm⟩, hN2_ne0⟩⟩⟩) <;>
          (dsimp only; split_ifs <;> simp)
      · intro xu₁ h₁ xu₂ h₂ heq
        obtain ⟨hSg₁, hnp₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        obtain ⟨hSg₂, hnp₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        obtain ⟨hu1_rep₁, hu2_rep₁, ha1₁, _, hb1₁, _, hprod₁, _, _⟩ := hchar xu₁ hSg₁
        obtain ⟨hu1_rep₂, hu2_rep₂, ha1₂, _, hb1₂, _, hprod₂, _, _⟩ := hchar xu₂ hSg₂
        have hx2_pos₁ := (coords_of_mem_canonXShellHyp hX₀
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSg₁).1).1).1).1).2.2.1
        have hx2_pos₂ := (coords_of_mem_canonXShellHyp hX₀
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSg₂).1).1).1).1).2.2.1
        rcases Prod.mk.inj heq with ⟨hsigns, hab_eq⟩
        rcases Prod.mk.inj hsigns with ⟨hsx, hsu⟩
        rcases Prod.mk.inj hab_eq with ⟨hb_eq, ha_eq⟩
        have hnp_eq : nPair xu₁ = nPair xu₂ := hnp₁.trans hnp₂.symm
        rcases Prod.mk.inj hnp_eq with ⟨hN1e, hN2e⟩
        rw [hb_eq] at hN1e
        rw [ha_eq] at hN2e
        have hx1_abs : xu₁.1.1.natAbs = xu₂.1.1.natAbs :=
          Nat.eq_of_mul_eq_mul_left hb1₂ hN1e
        have hx2_abs : xu₁.1.2.natAbs = xu₂.1.2.natAbs :=
          Nat.eq_of_mul_eq_mul_left ha1₂ hN2e
        have hu1_abs : xu₁.2.1.natAbs = xu₂.2.1.natAbs := by
          rw [hu1_rep₁, hu1_rep₂, ha_eq]
        have hu2_abs : xu₁.2.2.natAbs = xu₂.2.2.natAbs := by
          rw [hu2_rep₁, hu2_rep₂, hb_eq]
        have hx1_eq : xu₁.1.1 = xu₂.1.1 := by
          by_cases h01 : 0 ≤ xu₁.1.1 <;> by_cases h02 : 0 ≤ xu₂.1.1
          · omega
          · simp [h01, h02] at hsx
          · simp [h01, h02] at hsx
          · omega
        have hx2_eq : xu₁.1.2 = xu₂.1.2 := by omega
        have hu1_eq : xu₁.2.1 = xu₂.2.1 := by
          by_cases h01 : 0 ≤ xu₁.2.1 <;> by_cases h02 : 0 ≤ xu₂.2.1
          · omega
          · simp [h01, h02] at hsu
          · simp [h01, h02] at hsu
          · omega
        have hu2_eq : xu₁.2.2 = xu₂.2.2 := by
          by_cases h01 : 0 ≤ xu₁.2.1
          · have h02 : 0 ≤ xu₂.2.1 := by rw [← hu1_eq]; exact h01
            have hp1 : 0 < xu₁.2.2 := by
              have hpos1 : 0 < xu₁.2.1 := lt_of_le_of_ne h01
                (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hSg₁).1).2.1)
              nlinarith only [hprod₁, hpos1]
            have hp2 : 0 < xu₂.2.2 := by
              have hpos2 : 0 < xu₂.2.1 := lt_of_le_of_ne h02
                (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hSg₂).1).2.1)
              nlinarith only [hprod₂, hpos2]
            omega
          · have hneg1 : xu₁.2.1 < 0 := lt_of_not_ge h01
            have hneg2 : xu₂.2.1 < 0 := by rw [← hu1_eq]; exact hneg1
            have hn1 : xu₁.2.2 < 0 := by nlinarith only [hprod₁, hneg1]
            have hn2 : xu₂.2.2 < 0 := by nlinarith only [hprod₂, hneg2]
            omega
        exact Prod.ext (Prod.ext hx1_eq hx2_eq) (Prod.ext hu1_eq hu2_eq)
    calc (∑ xu ∈ Fib, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
        ≤ ∑ _xu ∈ Fib,
            (((g.divisors.card : ℕ) : ℝ) *
              (((if N₂ ≤ N₁ then N₁ - N₂ else N₂ - N₁).divisors.card : ℕ) : ℝ) *
              (((N₁ + N₂).divisors.card : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun xu hxu => ?_
          obtain ⟨hSg, hnp⟩ := Finset.mem_filter.mp hxu
          have hs_abs := (hchar xu hSg).2.2.2.2.2.2.2.2
          rw [hnp] at hs_abs
          dsimp only at hs_abs
          rw [hs_abs]
          let d₁ := if N₂ ≤ N₁ then N₁ - N₂ else N₂ - N₁
          let d₂ := N₁ + N₂
          have hc1 : (((g * d₁ * d₂).divisors.card : ℕ) : ℝ) ≤
              ((g * d₁).divisors.card : ℝ) * (d₂.divisors.card : ℝ) :=
            by exact_mod_cast card_divisors_mul_le (g * d₁) d₂
          have hc2 : (((g * d₁).divisors.card : ℕ) : ℝ) ≤
              (g.divisors.card : ℝ) * (d₁.divisors.card : ℝ) :=
            by exact_mod_cast card_divisors_mul_le g d₁
          exact hc1.trans (mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _))
      _ ≤ (4 * (N₁.divisors.card : ℝ) * (N₂.divisors.card : ℝ)) *
            (((g.divisors.card : ℕ) : ℝ) *
              (((if N₂ ≤ N₁ then N₁ - N₂ else N₂ - N₁).divisors.card : ℕ) : ℝ) *
              (((N₁ + N₂).divisors.card : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : (Fib.card : ℝ) ≤ 4 * (N₁.divisors.card : ℝ) * (N₂.divisors.card : ℝ) :=
            by exact_mod_cast hFib_card
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 4 * ((g.divisors.card : ℕ) : ℝ) *
            ((N₁.divisors.card : ℝ) * (N₂.divisors.card : ℝ) *
              (((if N₂ ≤ N₁ then N₁ - N₂ else N₂ - N₁).divisors.card : ℕ) : ℝ) *
              (((N₁ + N₂).divisors.card : ℕ) : ℝ)) := by ring
  have h2Mg_log : 2 * ((Nat.log 2 (2 * M_g) + 1 : ℕ) : ℝ) ≤ 16 * Real.log B := by
    have hAg_le : (A_g : ℝ) ≤ 3 * (U₀ : ℝ) := by
      have h1 : A_g ≤ (2 * U₀) / g + 1 :=
        Nat.add_le_add_right (Nat.sqrt_le_self _) 1
      have h2 : (2 * U₀) / g ≤ 2 * U₀ := Nat.div_le_self _ _
      have h3 : A_g ≤ 3 * U₀ := by omega
      exact_mod_cast h3
    have hle : ((2 * M_g : ℕ) : ℝ) ≤ 64 * B ^ 2 := by
      dsimp [M_g]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : 2 * (2 * (X₀ : ℝ) * (A_g : ℝ)) ≤ 12 * (X₀ : ℝ) * (U₀ : ℝ) := by
        nlinarith only [hAg_le, (Nat.cast_nonneg X₀ : (0 : ℝ) ≤ (X₀ : ℝ))]
      have h2 : 12 * (X₀ : ℝ) * (U₀ : ℝ) ≤ 64 * B ^ 2 := by
        nlinarith only [hX_B, hU_B, hB_pos]
      linarith only [h1, h2]
    have := nat_log2_add_one_le_eight_log_hyp hB hle
    linarith only [this]
  have hMg_sq : (M_g : ℝ) ^ 2 ≤ (128 * (X₀ : ℝ) ^ 2 * (U₀ : ℝ)) / (g : ℝ) := by
    have hAg_r : (A_g : ℝ) ≤ 4 * Real.sqrt (((2 * U₀ : ℕ) : ℝ) / (g : ℝ)) := by
      have hs1 : ((Nat.sqrt ((2 * U₀) / g) : ℕ) : ℝ) ≤
          Real.sqrt (((2 * U₀ : ℕ) : ℝ) / (g : ℝ)) := by
        have h1 : ((Nat.sqrt ((2 * U₀) / g) : ℕ) : ℝ) ^ 2 ≤
            (((2 * U₀ : ℕ) : ℝ) / (g : ℝ)) := by
          have hnat : (Nat.sqrt ((2 * U₀) / g)) ^ 2 ≤ (2 * U₀) / g := by
            rw [sq]; exact Nat.sqrt_le _
          have hr1 : (((Nat.sqrt ((2 * U₀) / g)) ^ 2 : ℕ) : ℝ) ≤
              (((2 * U₀) / g : ℕ) : ℝ) := by exact_mod_cast hnat
          have hr2 : (((2 * U₀) / g : ℕ) : ℝ) ≤ ((2 * U₀ : ℕ) : ℝ) / (g : ℝ) := by
            rw [le_div_iff₀ hg_pos_r]
            exact_mod_cast Nat.div_mul_le_self (2 * U₀) g
          rw [Nat.cast_pow] at hr1
          exact hr1.trans hr2
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt h1
      have hrat_ge1 : (1 : ℝ) ≤ Real.sqrt (((2 * U₀ : ℕ) : ℝ) / (g : ℝ)) := by
        rw [← Real.sqrt_one]
        refine Real.sqrt_le_sqrt ((one_le_div hg_pos_r).mpr ?_)
        exact_mod_cast hg_hi
      dsimp [A_g]; rw [Nat.cast_add, Nat.cast_one]; linarith only [hs1, hrat_ge1]
    have hAg2 : (A_g : ℝ) ^ 2 ≤ (32 * (U₀ : ℝ)) / (g : ℝ) := by
      have h1 : (A_g : ℝ) ^ 2 ≤ (4 * Real.sqrt (((2 * U₀ : ℕ) : ℝ) / (g : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hAg_r 2
      calc (A_g : ℝ) ^ 2
          ≤ 16 * (Real.sqrt (((2 * U₀ : ℕ) : ℝ) / (g : ℝ))) ^ 2 := by linarith only [h1]
        _ = 16 * (((2 * U₀ : ℕ) : ℝ) / (g : ℝ)) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = (32 * (U₀ : ℝ)) / (g : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; ring
    dsimp [M_g]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc (2 * (X₀ : ℝ) * (A_g : ℝ)) ^ 2
        = 4 * (X₀ : ℝ) ^ 2 * (A_g : ℝ) ^ 2 := by ring
      _ ≤ 4 * (X₀ : ℝ) ^ 2 * ((32 * (U₀ : ℝ)) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_left hAg2 (by positivity)
      _ = (128 * (X₀ : ℝ) ^ 2 * (U₀ : ℝ)) / (g : ℝ) := by ring
  have hP_sum := sum_prod_tau_diff_sum_le hMg1
  have h1 :
      (∑ p ∈ P_g, ∑ xu ∈ S_g with nPair xu = p,
          (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
        4 * ((g.divisors.card : ℕ) : ℝ) *
          (4 * (M_g : ℝ) ^ 2 * (16 * Real.log B) ^ 15) := by
    calc (∑ p ∈ P_g, ∑ xu ∈ S_g with nPair xu = p,
            (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
        ≤ ∑ p ∈ P_g, 4 * ((g.divisors.card : ℕ) : ℝ) *
            ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) *
              (((if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1).divisors.card : ℕ) : ℝ) *
              (((p.1 + p.2).divisors.card : ℕ) : ℝ)) :=
          Finset.sum_le_sum hfib_P
      _ = 4 * ((g.divisors.card : ℕ) : ℝ) *
            (∑ p ∈ P_g,
              ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) *
                (((if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1).divisors.card : ℕ) : ℝ) *
                (((p.1 + p.2).divisors.card : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * ((g.divisors.card : ℕ) : ℝ) *
            (4 * (M_g : ℝ) ^ 2 * (2 * ((Nat.log 2 (2 * M_g) + 1 : ℕ) : ℝ)) ^ 15) :=
          mul_le_mul_of_nonneg_left hP_sum (by positivity)
      _ ≤ 4 * ((g.divisors.card : ℕ) : ℝ) * (4 * (M_g : ℝ) ^ 2 * (16 * Real.log B) ^ 15) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h2Mg_log 15) (by positivity))
            (by positivity)
  calc (∑ p ∈ P_g, ∑ xu ∈ S_g with nPair xu = p,
          (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
      ≤ 4 * ((g.divisors.card : ℕ) : ℝ) *
          (4 * ((128 * (X₀ : ℝ) ^ 2 * (U₀ : ℝ)) / (g : ℝ)) * (16 * Real.log B) ^ 15) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMg_sq (by norm_num)) (by positivity))
          (by positivity))
    _ = 2048 * (16 : ℝ) ^ 15 * (Real.log B) ^ 15 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) *
          (((g.divisors.card : ℕ) : ℝ) / (g : ℝ)) := by ring

private lemma sum_tau_sQuad_nz_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ U₀ : ℕ} (hX₀ : 2 ≤ X₀) (hU₀ : 1 ≤ U₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B) :
    (∑ xu ∈ (sqAllPairsHyp X₀ U₀).filter (fun xu => xu.2.1 ≠ 0 ∧ xu.2.2 ≠ 0),
        (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
      (16 : ℝ) ^ 22 * (Real.log B) ^ 17 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have h2U_log := two_log2_two_mul_le_sixteen_log hB hU_hi
  let S_nz := (sqAllPairsHyp X₀ U₀).filter fun xu => xu.2.1 ≠ 0 ∧ xu.2.2 ≠ 0
  let gFn (xu : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ := Nat.gcd xu.2.1.natAbs xu.2.2.natAbs
  have hg_maps : ∀ xu ∈ S_nz, gFn xu ∈ Finset.Icc 1 (2 * U₀) := by
    intro xu hxu
    obtain ⟨hAll, hu1_ne, _⟩ := Finset.mem_filter.mp hxu
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hAll
    obtain ⟨_, _, hu_hi, _⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hprod).2
    have hg_pos : 1 ≤ gFn xu :=
      Nat.pos_of_ne_zero fun h0 => hu1_ne (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1)
    have hg_le : gFn xu ≤ 2 * U₀ :=
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hu1_ne) (Nat.gcd_dvd_left _ _)).trans
        ((le_max_left _ _).trans_lt hu_hi).le
    exact Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg_maps]
  have hg_har :
      (∑ g ∈ Finset.Icc 1 (2 * U₀), ((g.divisors.card : ℕ) : ℝ) / (g : ℝ)) ≤
        (16 * Real.log B) ^ 2 := by
    have h1_pref : ∀ W : ℕ, 1 ≤ W → W ≤ 2 * U₀ →
        (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ)) ≤ (W : ℝ) * (16 * Real.log B) := by
      intro W hW1 hWU
      have h0 : ∀ V : ℕ, 1 ≤ V → V ≤ 2 * U₀ →
          (∑ n ∈ Finset.Icc 1 V, ((n.divisors.card : ℕ) : ℝ) ^ 0) ≤ (V : ℝ) * 1 := by
        intro V _ _; simp [Nat.card_Icc]
      have hs := sum_divisors_pow_succ_le zero_le_one h0 W hW1 hWU
      have hs' : (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ)) ≤
          (W : ℝ) * (2 * ((Nat.log 2 (2 * U₀) + 1 : ℕ) : ℝ)) := by
        simpa using hs
      exact hs'.trans (mul_le_mul_of_nonneg_left h2U_log (Nat.cast_nonneg W))
    have hh := sum_div_le_two_log_of_prefix_le
      (f := fun g => ((g.divisors.card : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by omega : 1 ≤ 2 * U₀) (by positivity : 0 ≤ 16 * Real.log B) h1_pref
    exact hh.trans (by
      calc 2 * ((Nat.log 2 (2 * U₀) + 1 : ℕ) : ℝ) * (16 * Real.log B)
          ≤ (16 * Real.log B) * (16 * Real.log B) :=
            mul_le_mul_of_nonneg_right h2U_log (by positivity)
        _ = (16 * Real.log B) ^ 2 := by ring)
  calc (∑ g ∈ Finset.Icc 1 (2 * U₀),
          ∑ xu ∈ S_nz with gFn xu = g, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
      ≤ ∑ g ∈ Finset.Icc 1 (2 * U₀),
          2048 * (16 : ℝ) ^ 15 * (Real.log B) ^ 15 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) *
            (((g.divisors.card : ℕ) : ℝ) / (g : ℝ)) :=
        Finset.sum_le_sum fun g hg =>
          sum_tau_sQuad_nz_g_le hB hX₀ hU₀ hX_hi hU_hi
            (Finset.mem_Icc.mp hg).1 (Finset.mem_Icc.mp hg).2
    _ = 2048 * (16 : ℝ) ^ 15 * (Real.log B) ^ 15 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) *
          (∑ g ∈ Finset.Icc 1 (2 * U₀), ((g.divisors.card : ℕ) : ℝ) / (g : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2048 * (16 : ℝ) ^ 15 * (Real.log B) ^ 15 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) *
          (16 * Real.log B) ^ 2 :=
        mul_le_mul_of_nonneg_left hg_har (by positivity)
    _ ≤ (16 : ℝ) ^ 22 * (Real.log B) ^ 17 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
        have hpos : 0 ≤ (Real.log B) ^ 17 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by positivity
        have hc : (2048 : ℝ) * (16 : ℝ) ^ 17 ≤ (16 : ℝ) ^ 22 := by norm_num
        calc 2048 * (16 : ℝ) ^ 15 * (Real.log B) ^ 15 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) *
                (16 * Real.log B) ^ 2
            = (2048 * (16 : ℝ) ^ 17) * ((Real.log B) ^ 17 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) := by ring
          _ ≤ (16 : ℝ) ^ 22 * ((Real.log B) ^ 17 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hc hpos
          _ = (16 : ℝ) ^ 22 * (Real.log B) ^ 17 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by ring

/-- **Square-`u` Nonzero-`sQuad` Divisor Sum Bound**:
For `B ≥ exp 32`, `2 ≤ X₀ ≤ ⌊B⌋₊`, and `1 ≤ U₀ ≤ ⌊B⌋₊`, summing `τ(|sQuad u x|)` over canonical
`x` (`X₀ ≤ ‖x‖_∞ < 2 X₀`) and square-product `u` (`U₀ ≤ ‖u‖_∞ < 2 U₀`, `IsSquare (u₁ u₂)`,
`sQuad u x ≠ 0`) saves a full linear factor of `U₀`:
`∑_{x, u} τ(|sQuad u x|) ≤ (10 : ℝ)^42 * (log B)^30 * X₀² * U₀`. -/
lemma sum_tau_sQuad_isSquare_ne_zero_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ U₀ : ℕ} (hX₀ : 2 ≤ X₀) (hU₀ : 1 ≤ U₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B) :
    let X_set := (intBox2 (2 * X₀)).filter (fun x =>
      IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀)
    let U_sq := (intBox2 (2 * U₀)).filter (fun u =>
      U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ IsSquare (u.1 * u.2))
    (∑ xu ∈ (X_set ×ˢ U_sq).filter (fun xu => sQuad xu.2 xu.1 ≠ 0),
        (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
      (10 : ℝ) ^ 42 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
  change (∑ xu ∈ sqAllPairsHyp X₀ U₀,
      (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤ _
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let S_u10 := (sqAllPairsHyp X₀ U₀).filter fun xu => xu.2.1 = 0
  let S_u20 := (sqAllPairsHyp X₀ U₀).filter fun xu => xu.2.2 = 0
  let S_nz := (sqAllPairsHyp X₀ U₀).filter fun xu => xu.2.1 ≠ 0 ∧ xu.2.2 ≠ 0
  have hcov : sqAllPairsHyp X₀ U₀ ⊆ S_u10 ∪ (S_u20 ∪ S_nz) := by
    intro xu hxu
    by_cases h1 : xu.2.1 = 0
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hxu, h1⟩))
    · by_cases h2 : xu.2.2 = 0
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hxu, h2⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hxu, h1, h2⟩))))
  have hu10 := sum_tau_sQuad_u10_le hB hX₀ hU₀ hX_hi hU_hi
  have hu20 := sum_tau_sQuad_u20_le hB hX₀ hU₀ hX_hi hU_hi
  have hnz := sum_tau_sQuad_nz_le hB hX₀ hU₀ hX_hi hU_hi
  have hsum_all :
      (∑ xu ∈ sqAllPairsHyp X₀ U₀, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) ≤
        (∑ xu ∈ S_u10, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) +
        (∑ xu ∈ S_u20, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) +
        (∑ xu ∈ S_nz, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) := by
    calc (∑ xu ∈ sqAllPairsHyp X₀ U₀, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
        ≤ ∑ xu ∈ S_u10 ∪ (S_u20 ∪ S_nz), (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (∑ xu ∈ S_u10, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) +
            (∑ xu ∈ S_u20 ∪ S_nz, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) :=
          sum_union_nonneg_le _ _ _ (fun _ => Nat.cast_nonneg _)
      _ ≤ (∑ xu ∈ S_u10, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) +
            ((∑ xu ∈ S_u20, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ)) +
              (∑ xu ∈ S_nz, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))) :=
          add_le_add le_rfl (sum_union_nonneg_le _ _ _ (fun _ => Nat.cast_nonneg _))
      _ = _ := by ring
  have hpow_L : (Real.log B) ^ 17 ≤ (Real.log B) ^ 30 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hnz_30 :
      (16 : ℝ) ^ 22 * (Real.log B) ^ 17 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) ≤
        (16 : ℝ) ^ 32 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by
    have hc : (16 : ℝ) ^ 22 ≤ (16 : ℝ) ^ 32 := by norm_num
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hc hpow_L (by positivity) (by norm_num)) (by positivity)
  have h3_10 : 3 * (16 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 42 := by norm_num
  have hpos30 : 0 ≤ (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by positivity
  calc (∑ xu ∈ sqAllPairsHyp X₀ U₀, (((sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ))
      ≤ (3 * (16 : ℝ) ^ 32) * ((Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) := by
        linarith only [hsum_all, hu10, hu20, hnz, hnz_30]
    _ ≤ (10 : ℝ) ^ 42 * ((Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ))) :=
        mul_le_mul_of_nonneg_right h3_10 hpos30
    _ = (10 : ℝ) ^ 42 * (Real.log B) ^ 30 * ((X₀ : ℝ) ^ 2 * (U₀ : ℝ)) := by ring


/-- Submultiplicativity of `τ₂(n) = ∑_{m ∣ n} τ(m)`:
for all `a b : ℕ`, `τ₂(a * b) ≤ τ(a)² * τ₂(b)`. -/
lemma sum_divisors_card_mul_le (a b : ℕ) :
    (∑ m ∈ (a * b).divisors, m.divisors.card) ≤
      (a.divisors.card ^ 2) * (∑ m' ∈ b.divisors, m'.divisors.card) := by
  rcases eq_zero_or_pos a with rfl | ha_pos
  · simp
  rcases eq_zero_or_pos b with rfl | hb_pos
  · simp
  let φ (m : ℕ) : ℕ × ℕ := (Nat.gcd m a, m / Nat.gcd m a)
  have hmaps : ∀ m ∈ (a * b).divisors, φ m ∈ a.divisors ×ˢ b.divisors := by
    intro m hm
    have hm_dvd : m ∣ a * b := (Nat.mem_divisors.mp hm).1
    let d₁ := Nat.gcd m a
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right m a) ha_pos
    let d₂ := m / d₁
    let a' := a / d₁
    have hm_eq : d₁ * d₂ = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)
    have ha_eq : d₁ * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right m a)
    have hcop : Nat.Coprime d₂ a' := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_of_mul_eq_mul_left hd₁_pos
      rw [← Nat.gcd_mul_left, hm_eq, ha_eq, mul_one]
    have hd₂_dvd_ab : d₂ ∣ a' * b := by
      rcases hm_dvd with ⟨k, hk⟩
      have hmul : d₁ * (a' * b) = d₁ * (d₂ * k) := by
        calc d₁ * (a' * b) = (d₁ * a') * b := by ring
          _ = a * b := by rw [ha_eq]
          _ = m * k := hk
          _ = (d₁ * d₂) * k := by rw [← hm_eq]
          _ = d₁ * (d₂ * k) := by ring
      exact ⟨k, Nat.eq_of_mul_eq_mul_left hd₁_pos hmul⟩
    have hd₂_dvd_b : d₂ ∣ b := hcop.dvd_of_dvd_mul_left hd₂_dvd_ab
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m a, by omega⟩,
       Nat.mem_divisors.mpr ⟨hd₂_dvd_b, by omega⟩⟩
  have hinj : Set.InjOn φ ((a * b).divisors : Set ℕ) := by
    intro m₁ _ m₂ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    have hm1 : Nat.gcd m₁ a * (m₁ / Nat.gcd m₁ a) = m₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ a)
    have hm2 : Nat.gcd m₂ a * (m₂ / Nat.gcd m₂ a) = m₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left m₂ a)
    rw [← hm1, ← hm2, h2, h1]
  have hterm : ∀ m ∈ (a * b).divisors,
      m.divisors.card ≤ a.divisors.card * (φ m).2.divisors.card := by
    intro m _
    have hd₁_sub : (φ m).1.divisors ⊆ a.divisors :=
      Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_right m a)
    have hm_eq : (φ m).1 * (φ m).2 = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)
    calc m.divisors.card
        = ((φ m).1 * (φ m).2).divisors.card := by rw [hm_eq]
      _ ≤ (φ m).1.divisors.card * (φ m).2.divisors.card := card_divisors_mul_le _ _
      _ ≤ a.divisors.card * (φ m).2.divisors.card :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hd₁_sub)
  calc (∑ m ∈ (a * b).divisors, m.divisors.card)
      ≤ ∑ m ∈ (a * b).divisors, a.divisors.card * (φ m).2.divisors.card :=
        Finset.sum_le_sum hterm
    _ = ∑ p ∈ ((a * b).divisors).image φ, a.divisors.card * p.2.divisors.card :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => a.divisors.card * p.2.divisors.card)
          (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, a.divisors.card * p.2.divisors.card :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
    _ = (a.divisors.card ^ 2) * (∑ m' ∈ b.divisors, m'.divisors.card) := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, sq, mul_assoc]

lemma divisors_card_le_sum_divisors_card (n : ℕ) :
    n.divisors.card ≤ ∑ m ∈ n.divisors, m.divisors.card := by
  calc n.divisors.card
      = ∑ _m ∈ n.divisors, 1 := by simp
    _ ≤ ∑ m ∈ n.divisors, m.divisors.card := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_ne : m ≠ 0 := fun h0 => by
          subst h0
          have hne := (Nat.mem_divisors.mp hm).2
          have hd := (Nat.mem_divisors.mp hm).1
          exact hne (zero_dvd_iff.mp hd)
        exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm_ne⟩⟩

private lemma mem_intBox2_of_maxNorm2_le {v : ℤ × ℤ} {R : ℕ} (h : MaxNorm2 v ≤ R) :
    v ∈ intBox2 R := by
  have h1 : v.1.natAbs ≤ R := (le_max_left _ _).trans h
  have h2 : v.2.natAbs ≤ R := (le_max_right _ _).trans h
  unfold intBox2
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;>
    omega

def canonSign2 (u : ℤ × ℤ) : ℤ :=
  if 0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1) then 1 else -1

def canonVec2 (u : ℤ × ℤ) : ℤ × ℤ :=
  (canonSign2 u * (u.1 / (Int.gcd u.1 u.2 : ℤ)),
   canonSign2 u * (u.2 / (Int.gcd u.1 u.2 : ℤ)))

private lemma canonVec2_spec {u : ℤ × ℤ} (hu : u ≠ (0, 0)) :
    1 ≤ Int.gcd u.1 u.2 ∧
    (canonSign2 u = 1 ∨ canonSign2 u = -1) ∧
    canonSign2 u * canonSign2 u = 1 ∧
    u = ((canonSign2 u * (Int.gcd u.1 u.2 : ℤ)) * (canonVec2 u).1,
         (canonSign2 u * (Int.gcd u.1 u.2 : ℤ)) * (canonVec2 u).2) ∧
    IsCanon2 (canonVec2 u) ∧
    MaxNorm2 u = Int.gcd u.1 u.2 * MaxNorm2 (canonVec2 u) ∧
    (¬ IsSquare (u.1 * u.2) → ¬ IsSquare ((canonVec2 u).1 * (canonVec2 u).2)) := by
  set d := Int.gcd u.1 u.2 with hd_def
  set ε := canonSign2 u with hε_def
  have hd_pos : 1 ≤ d := by
    apply Nat.pos_of_ne_zero
    intro h0
    have h10 : u.1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1
    have h20 : u.2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).2
    exact hu (Prod.ext h10 h20)
  have hε_cases : ε = 1 ∨ ε = -1 := by
    rw [hε_def]; unfold canonSign2; split_ifs <;> simp
  have hε_sq : ε * ε = 1 := by
    rcases hε_cases with h | h <;> rw [h] <;> norm_num
  have hd1 : (d : ℤ) ∣ u.1 := Int.gcd_dvd_left u.1 u.2
  have hd2 : (d : ℤ) ∣ u.2 := Int.gcd_dvd_right u.1 u.2
  have hm1 : (d : ℤ) * (u.1 / (d : ℤ)) = u.1 := Int.mul_ediv_cancel' hd1
  have hm2 : (d : ℤ) * (u.2 / (d : ℤ)) = u.2 := Int.mul_ediv_cancel' hd2
  have hv_fst : (canonVec2 u).1 = ε * (u.1 / (d : ℤ)) := rfl
  have hv_snd : (canonVec2 u).2 = ε * (u.2 / (d : ℤ)) := rfl
  have hu_eq : u = ((ε * (d : ℤ)) * (canonVec2 u).1, (ε * (d : ℤ)) * (canonVec2 u).2) := by
    rw [hv_fst, hv_snd]
    have h1 : (ε * (d : ℤ)) * (ε * (u.1 / (d : ℤ))) = (ε * ε) * ((d : ℤ) * (u.1 / (d : ℤ))) := by ring
    have h2 : (ε * (d : ℤ)) * (ε * (u.2 / (d : ℤ))) = (ε * ε) * ((d : ℤ) * (u.2 / (d : ℤ))) := by ring
    ext
    · dsimp; rw [h1, hε_sq, one_mul, hm1]
    · dsimp; rw [h2, hε_sq, one_mul, hm2]
  have hgcd_q : Int.gcd (u.1 / (d : ℤ)) (u.2 / (d : ℤ)) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    have hmul : d * Int.gcd (u.1 / (d : ℤ)) (u.2 / (d : ℤ)) =
        Int.gcd ((d : ℤ) * (u.1 / (d : ℤ))) ((d : ℤ) * (u.2 / (d : ℤ))) := by
      unfold Int.gcd
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    rw [hmul, hm1, hm2, mul_one]
  have hε_abs : ε.natAbs = 1 := by rcases hε_cases with h | h <;> simp [h]
  have hgcd_v : Int.gcd (canonVec2 u).1 (canonVec2 u).2 = 1 := by
    rw [hv_fst, hv_snd]
    unfold Int.gcd at hgcd_q ⊢
    rw [Int.natAbs_mul, Int.natAbs_mul, hε_abs, one_mul, one_mul]
    exact hgcd_q
  have hcan_v : IsCanon2 (canonVec2 u) := by
    refine ⟨hgcd_v, ?_⟩
    have hd_z : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
    by_cases hu2_pos : 0 < u.2
    · left
      have hcond : 0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1) := Or.inl hu2_pos
      have hε1 : ε = 1 := by rw [hε_def]; unfold canonSign2; simp only [hcond, ↓reduceIte]
      rw [hv_snd, hε1, one_mul]
      nlinarith only [hm2, hu2_pos, hd_z]
    · by_cases hu2_zero : u.2 = 0
      · right
        have hq20 : u.2 / (d : ℤ) = 0 := by rw [hu2_zero, Int.zero_ediv]
        have hv20 : (canonVec2 u).2 = 0 := by rw [hv_snd, hq20, mul_zero]
        have hq1_abs : (u.1 / (d : ℤ)).natAbs = 1 := by
          have := hgcd_q; rw [hq20] at this; simpa [Int.gcd] using this
        have hu1_ne0 : u.1 ≠ 0 := fun h10 => hu (Prod.ext h10 hu2_zero)
        by_cases hu1_pos : 0 < u.1
        · have hcond : 0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1) := Or.inr ⟨hu2_zero, hu1_pos⟩
          have hε1 : ε = 1 := by rw [hε_def]; unfold canonSign2; simp only [hcond, ↓reduceIte]
          have hq1_pos : 0 < u.1 / (d : ℤ) := by nlinarith only [hm1, hu1_pos, hd_z]
          have hq1_one : u.1 / (d : ℤ) = 1 := by omega
          exact ⟨hv20, by rw [hv_fst, hε1, hq1_one]; ring⟩
        · have hu1_neg : u.1 < 0 := lt_of_le_of_ne (le_of_not_gt hu1_pos) hu1_ne0
          have hcond : ¬ (0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1)) := by
            rintro (hp | ⟨_, hp⟩); exact hu2_pos hp; exact hu1_pos hp
          have hε1 : ε = -1 := by rw [hε_def]; unfold canonSign2; simp only [hcond, ↓reduceIte]
          have hq1_neg : u.1 / (d : ℤ) < 0 := by nlinarith only [hm1, hu1_neg, hd_z]
          have hq1_neg1 : u.1 / (d : ℤ) = -1 := by omega
          exact ⟨hv20, by rw [hv_fst, hε1, hq1_neg1]; ring⟩
      · left
        have hu2_neg : u.2 < 0 := lt_of_le_of_ne (le_of_not_gt hu2_pos) hu2_zero
        have hcond : ¬ (0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1)) := by
          rintro (hp | ⟨h0, _⟩); exact hu2_pos hp; exact hu2_zero h0
        have hε1 : ε = -1 := by rw [hε_def]; unfold canonSign2; simp only [hcond, ↓reduceIte]
        have hq2_neg : u.2 / (d : ℤ) < 0 := by nlinarith only [hm2, hu2_neg, hd_z]
        rw [hv_snd, hε1]; linarith
  have hnorm : MaxNorm2 u = d * MaxNorm2 (canonVec2 u) := by
    conv_lhs => rw [hu_eq]
    unfold MaxNorm2
    simp [Int.natAbs_mul, hε_abs, Nat.mul_max_mul_left]
  have hnsq : ¬ IsSquare (u.1 * u.2) → ¬ IsSquare ((canonVec2 u).1 * (canonVec2 u).2) := by
    intro hnu ⟨r, hr⟩
    apply hnu
    refine ⟨(d : ℤ) * r, ?_⟩
    conv_lhs => rw [hu_eq]
    dsimp only
    calc ((ε * (d : ℤ)) * (canonVec2 u).1) * ((ε * (d : ℤ)) * (canonVec2 u).2)
        = (ε * ε) * ((d : ℤ) * (d : ℤ)) * ((canonVec2 u).1 * (canonVec2 u).2) := by ring
      _ = 1 * ((d : ℤ) * (d : ℤ)) * (r * r) := by rw [hε_sq, hr]
      _ = ((d : ℤ) * r) * ((d : ℤ) * r) := by ring
  exact ⟨hd_pos, hε_cases, hε_sq, hu_eq, hcan_v, hnorm, hnsq⟩

private lemma canonVec2_dyadic_range {U₀ : ℕ} (hU₀ : 1 ≤ U₀) {u : ℤ × ℤ}
    (hu_lo : U₀ ≤ MaxNorm2 u) (hu_hi : MaxNorm2 u < 2 * U₀) :
    u ≠ (0, 0) ∧
    Int.gcd u.1 u.2 ∈ Finset.Icc 1 (2 * U₀) ∧
    max 1 (U₀ / Int.gcd u.1 u.2) ≤ MaxNorm2 (canonVec2 u) ∧
    (MaxNorm2 (canonVec2 u) < 2 * max 1 (U₀ / Int.gcd u.1 u.2) ∨
      (2 * max 1 (U₀ / Int.gcd u.1 u.2) ≤ MaxNorm2 (canonVec2 u) ∧
       MaxNorm2 (canonVec2 u) < 2 * (2 * max 1 (U₀ / Int.gcd u.1 u.2)) ∧
       2 * max 1 (U₀ / Int.gcd u.1 u.2) ≤ U₀)) := by
  have hu_ne : u ≠ (0, 0) := fun h0 => by
    rw [h0] at hu_lo; simp [MaxNorm2] at hu_lo; omega
  obtain ⟨hd1, _, _, _, _, hnorm, _⟩ := canonVec2_spec hu_ne
  set d := Int.gcd u.1 u.2
  set nv := MaxNorm2 (canonVec2 u)
  have hnv_pos : 1 ≤ nv := by
    by_contra h0; have hv0 : nv = 0 := by omega
    rw [hv0, mul_zero] at hnorm; omega
  have hd_hi : d ≤ 2 * U₀ := by
    have h1 : d * 1 ≤ d * nv := Nat.mul_le_mul_left d hnv_pos
    omega
  set W₀ := max 1 (U₀ / d)
  have hv_lo : W₀ ≤ nv := by
    refine max_le hnv_pos ?_
    exact (Nat.div_le_iff_le_mul_add_pred hd1).mpr (by omega)
  refine ⟨hu_ne, Finset.mem_Icc.mpr ⟨hd1, hd_hi⟩, hv_lo, ?_⟩
  by_cases hlt : nv < 2 * W₀
  · exact Or.inl hlt
  · right
    have hge : 2 * W₀ ≤ nv := by omega
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt2
      have hd_eq1 : d = 1 := by omega
      have hW_eq : W₀ = U₀ := by dsimp [W₀]; rw [hd_eq1]; simp [hU₀]
      have hnorm1 : MaxNorm2 u = nv := by rw [hnorm, hd_eq1, one_mul]
      omega
    have hd_le_U : d ≤ U₀ := by
      by_contra hgt
      have hgt' : U₀ < d := by omega
      have hW1 : W₀ = 1 := by
        dsimp [W₀]; rw [Nat.div_eq_of_lt hgt']; simp
      have hge2 : 2 ≤ nv := by rw [hW1] at hge; omega
      have hmul2 : d * 2 ≤ d * nv := Nat.mul_le_mul_left d hge2
      omega
    have hW_eq : W₀ = U₀ / d := max_eq_right (Nat.div_pos hd_le_U hd1)
    have hlt4 : nv < 2 * (2 * W₀) := by
      have hdiv_lt : U₀ < U₀ / d * d + d := Nat.lt_div_mul_add hd1
      have hW1 : 1 ≤ W₀ := le_max_left _ _
      rw [← hW_eq] at hdiv_lt
      nlinarith only [hu_hi, hnorm, hdiv_lt, hW1]
    have h2W_le : 2 * W₀ ≤ U₀ := by
      rw [hW_eq]
      calc 2 * (U₀ / d) ≤ d * (U₀ / d) := Nat.mul_le_mul_right _ hd_ge2
        _ ≤ U₀ := Nat.mul_div_le U₀ d
    exact ⟨hge, hlt4, h2W_le⟩

private lemma max_one_div_sq_le_two_sq_div {U₀ d : ℕ} (hU₀ : 1 ≤ U₀)
    (hd1 : 1 ≤ d) (hd_hi : d ≤ 2 * U₀) :
    ((max 1 (U₀ / d) : ℕ) : ℝ) ^ 2 ≤ (2 * (U₀ : ℝ) ^ 2) / (d : ℝ) := by
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  by_cases hdU : d ≤ U₀
  · have hmax : max 1 (U₀ / d) = U₀ / d := max_eq_right (Nat.div_pos hdU hd1)
    rw [hmax]
    have hdiv : ((U₀ / d : ℕ) : ℝ) ≤ (U₀ : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos_r]; exact_mod_cast Nat.div_mul_le_self U₀ d
    have hsq : ((U₀ / d : ℕ) : ℝ) ^ 2 ≤ ((U₀ : ℝ) / (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
    rw [div_pow] at hsq
    have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith only [h1]
    calc ((U₀ / d : ℕ) : ℝ) ^ 2 ≤ (U₀ : ℝ) ^ 2 / (d : ℝ) ^ 2 := hsq
      _ ≤ (U₀ : ℝ) ^ 2 / (d : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hd_pos_r hd_le_d2
      _ ≤ (2 * (U₀ : ℝ) ^ 2) / (d : ℝ) :=
          div_le_div_of_nonneg_right
            (by nlinarith only [(Nat.cast_nonneg U₀ : (0 : ℝ) ≤ (U₀ : ℝ))]) hd_pos_r.le
  · have hmax : max 1 (U₀ / d) = 1 := by
      rw [Nat.div_eq_of_lt (by omega)]; simp
    rw [hmax, Nat.cast_one, one_pow, le_div_iff₀ hd_pos_r, one_mul]
    have hd_r : (d : ℝ) ≤ 2 * (U₀ : ℝ) := by exact_mod_cast hd_hi
    have hU_r : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
    nlinarith only [hd_r, hU_r]

private lemma sum_tau4_div_two_mul_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {U₀ : ℕ} (_hU₀ : 1 ≤ U₀) (hU_hi : U₀ ≤ Nat.floor B) :
    (∑ d ∈ Finset.Icc 1 (2 * U₀), ((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) ≤
      (16 * Real.log B) ^ 16 := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have h2U_log := two_log2_two_mul_le_sixteen_log hB hU_hi
  have hpref : ∀ W : ℕ, 1 ≤ W → W ≤ 2 * U₀ →
      (∑ n ∈ Finset.Icc 1 W, ((n.divisors.card : ℕ) : ℝ) ^ 4) ≤
        (W : ℝ) * (16 * Real.log B) ^ 15 := by
    intro W hW1 hWU
    have hlogW : 2 * ((Nat.log 2 W + 1 : ℕ) : ℝ) ≤ 16 * Real.log B := by
      have hm : ((Nat.log 2 W + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (2 * U₀) + 1 : ℕ) : ℝ) :=
        by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hWU) 1
      linarith only [hm, h2U_log]
    exact (sum_divisors_pow4_Icc_le hW1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogW 15) (Nat.cast_nonneg W))
  have hh := sum_div_le_two_log_of_prefix_le
    (f := fun d => ((d.divisors.card : ℕ) : ℝ) ^ 4) (fun _ => by positivity)
    (by omega : 1 ≤ 2 * U₀) (by positivity : 0 ≤ (16 * Real.log B) ^ 15) hpref
  exact hh.trans (by
    calc 2 * ((Nat.log 2 (2 * U₀) + 1 : ℕ) : ℝ) * (16 * Real.log B) ^ 15
        ≤ (16 * Real.log B) * (16 * Real.log B) ^ 15 :=
          mul_le_mul_of_nonneg_right h2U_log (by positivity)
      _ = (16 * Real.log B) ^ 16 := by ring)

private def nonSqUShellHyp (U₀ : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 (2 * U₀)).filter fun u =>
    U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ ¬ IsSquare (u.1 * u.2)

private def anyUShellHyp (U₀ : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 (2 * U₀)).filter fun u =>
    U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀

private def canonNonSqZShellHyp (Z₀ : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 (2 * Z₀)).filter fun z =>
    IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀

private lemma sum_tau2_sQuad_nonSquare_fiber_d_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ U₀ d : ℕ} (hX₀ : 1 ≤ X₀) (hU₀ : 1 ≤ U₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B)
    (hd1 : 1 ≤ d) (hd_hi : d ≤ 2 * U₀) :
    (∑ xu ∈ (canonXShellHyp X₀ ×ˢ nonSqUShellHyp U₀).filter
        (fun xu => Int.gcd xu.2.1 xu.2.2 = d),
        ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
      20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
        ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) *
        (((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let Z₀ : ℕ := max 1 (U₀ / d)
  have hZ₀_pos : 1 ≤ Z₀ := le_max_left _ _
  have hZ₀_hi : Z₀ ≤ Nat.floor B := max_le (hU₀.trans hU_hi) ((Nat.div_le_self U₀ d).trans hU_hi)
  let Sh₁ := dyadicXZShell X₀ Z₀
  let Sh₂ := if 2 * Z₀ ≤ Nat.floor B then dyadicXZShell X₀ (2 * Z₀) else ∅
  have hSh_sum :
      (∑ xz ∈ Sh₁ ∪ Sh₂,
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
        5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
    have hs1 := sum_tau3_sQuad_dyadic_le hB hX₀ hZ₀_pos hX_hi hZ₀_hi
    have hs2 :
        (∑ xz ∈ Sh₂,
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
          4 * ((10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) := by
      dsimp [Sh₂]
      split_ifs with h2hi
      · have h := sum_tau3_sQuad_dyadic_le hB hX₀ (by omega : 1 ≤ 2 * Z₀) hX_hi h2hi
        rw [Nat.cast_mul, Nat.cast_ofNat] at h
        linarith only [h]
      · rw [Finset.sum_empty]
        have := divisorsPow16Const_ge_one
        positivity
    calc (∑ xz ∈ Sh₁ ∪ Sh₂,
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
        ≤ (∑ xz ∈ Sh₁, ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) +
            (∑ xz ∈ Sh₂, ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) :=
          sum_union_nonneg_le _ _ _ (fun _ => Nat.cast_nonneg _)
      _ ≤ 5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
          linarith only [hs1, hs2]
  let S_d := (canonXShellHyp X₀ ×ˢ nonSqUShellHyp U₀).filter fun xu => Int.gcd xu.2.1 xu.2.2 = d
  let mapXZ (xu : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := (xu.1, canonVec2 xu.2)
  have hmap_in : ∀ xu ∈ S_d, mapXZ xu ∈ Sh₁ ∪ Sh₂ := by
    intro xu hxu
    obtain ⟨hAll, hd_eq⟩ := Finset.mem_filter.mp hxu
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hAll
    obtain ⟨_, hu_lo, hu_hi, hnsq⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu_ne, _, hv_lo, hv_cases⟩ := canonVec2_dyadic_range hU₀ hu_lo hu_hi
    obtain ⟨_, _, _, _, hcan_v, _, hnsq_v⟩ := canonVec2_spec hu_ne
    have hv_nsq : ¬ IsSquare ((canonVec2 xu.2).1 * (canonVec2 xu.2).2) := hnsq_v hnsq
    rw [hd_eq] at hv_lo hv_cases
    rcases hv_cases with hv_lt2 | ⟨hv_ge2, hv_lt4, h2Z_U⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr ⟨hx,
        Finset.mem_filter.mpr ⟨mem_intBox2_of_maxNorm2_le hv_lt2.le, hcan_v, hv_nsq, hv_lo, hv_lt2⟩⟩))
    · have h2Z_hi : 2 * Z₀ ≤ Nat.floor B := h2Z_U.trans hU_hi
      refine Finset.mem_union.mpr (Or.inr ?_)
      dsimp [Sh₂]; simp only [h2Z_hi, ↓reduceIte]
      exact Finset.mem_product.mpr ⟨hx,
        Finset.mem_filter.mpr ⟨mem_intBox2_of_maxNorm2_le hv_lt4.le, hcan_v, hv_nsq, hv_ge2, hv_lt4⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap_in]
  have hfib_le : ∀ xz ∈ Sh₁ ∪ Sh₂,
      (∑ xu ∈ S_d with mapXZ xu = xz,
          ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
        2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) := by
    intro xz _
    let Fib := S_d.filter fun xu => mapXZ xu = xz
    have hcard2 : Fib.card ≤ 2 := by
      refine le_trans (Finset.card_le_card_of_injOn (fun xu => canonSign2 xu.2)
        (s := Fib) (t := ({(1 : ℤ), -1} : Finset ℤ)) ?_ ?_) Finset.card_le_two
      · intro xu _; dsimp [canonSign2]; split_ifs <;> simp
      · intro xu₁ h₁ xu₂ h₂ heq
        change canonSign2 xu₁.2 = canonSign2 xu₂.2 at heq
        obtain ⟨hAd₁, hm₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        obtain ⟨hA₁, hd₁_eq⟩ := Finset.mem_filter.mp hAd₁
        obtain ⟨hAd₂, hm₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        obtain ⟨hA₂, hd₂_eq⟩ := Finset.mem_filter.mp hAd₂
        have hu₁_ne := (canonVec2_dyadic_range hU₀
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₁).2).2.1
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₁).2).2.2.1).1
        have hu₂_ne := (canonVec2_dyadic_range hU₀
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₂).2).2.1
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₂).2).2.2.1).1
        have hrep₁ := (canonVec2_spec hu₁_ne).2.2.2.1
        have hrep₂ := (canonVec2_spec hu₂_ne).2.2.2.1
        rcases Prod.mk.inj (hm₁.trans hm₂.symm) with ⟨hx_eq, hv_eq⟩
        have hu_eq : xu₁.2 = xu₂.2 := by
          rw [hrep₁, hrep₂, hd₁_eq, hd₂_eq, heq, hv_eq]
        exact Prod.ext hx_eq hu_eq
    calc (∑ xu ∈ Fib,
            ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
        ≤ ∑ _xu ∈ Fib,
            (((d.divisors.card : ℕ) : ℝ) ^ 4 *
              ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun xu hxu => ?_
          obtain ⟨hAd, hm_eq⟩ := Finset.mem_filter.mp hxu
          obtain ⟨hA, hd_eq⟩ := Finset.mem_filter.mp hAd
          have hu_ne := (canonVec2_dyadic_range hU₀
            (Finset.mem_filter.mp (Finset.mem_product.mp hA).2).2.1
            (Finset.mem_filter.mp (Finset.mem_product.mp hA).2).2.2.1).1
          obtain ⟨_, hε_c, _, hu_rep, _, _, _⟩ := canonVec2_spec hu_ne
          rcases Prod.mk.inj hm_eq with ⟨hx_eq, hv_eq⟩
          change xu.1 = xz.1 at hx_eq
          change canonVec2 xu.2 = xz.2 at hv_eq
          have hs_abs : (sQuad xu.2 xu.1).natAbs = d * (sQuad xz.2 xz.1).natAbs := by
            have hs_z : sQuad xu.2 xu.1 =
                (canonSign2 xu.2 * (d : ℤ)) * sQuad xz.2 xz.1 := by
              conv_lhs => rw [hu_rep]
              rw [hx_eq, hv_eq, hd_eq]
              unfold sQuad; dsimp; ring
            rw [hs_z, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
            have hε_a : (canonSign2 xu.2).natAbs = 1 := by
              rcases hε_c with h | h <;> simp [h]
            rw [hε_a, one_mul]
          rw [hs_abs]
          have hm1 : ((∑ m ∈ (d * (sQuad xz.2 xz.1).natAbs).divisors, m.divisors.card : ℕ) : ℝ) ≤
              ((d.divisors.card : ℕ) : ℝ) ^ 2 *
                ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) :=
            by exact_mod_cast sum_divisors_card_mul_le d (sQuad xz.2 xz.1).natAbs
          exact hm1.trans (mul_le_mul_of_nonneg_right (tau_sq_le_tau_pow4 d) (Nat.cast_nonneg _))
      _ ≤ 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) := by
          have hc : (Fib.card : ℝ) ≤ 2 := by
            have h1 : (Fib.card : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_le.mpr hcard2
            rwa [Nat.cast_ofNat] at h1
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg _) 4))
            (Nat.cast_nonneg _)
  have hZ0_sq_le : (Z₀ : ℝ) ^ 2 ≤ (2 * (U₀ : ℝ) ^ 2) / (d : ℝ) :=
    max_one_div_sq_le_two_sq_div hU₀ hd1 hd_hi
  have := divisorsPow16Const_ge_one
  calc (∑ xz ∈ Sh₁ ∪ Sh₂, ∑ xu ∈ S_d with mapXZ xu = xz,
          ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
      ≤ ∑ xz ∈ Sh₁ ∪ Sh₂,
          2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) :=
        Finset.sum_le_sum hfib_le
    _ = 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          (∑ xz ∈ Sh₁ ∪ Sh₂,
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          (5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hSh_sum (by positivity)
    _ ≤ 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          (5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * ((2 * (U₀ : ℝ) ^ 2) / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hZ0_sq_le (by positivity)) (by positivity))
          (by positivity)
    _ = 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) *
          (((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) := by ring

/-- **Unified Non-Square `u` Second-Order Divisor Bound (`sQuad u x`)**:
Summing `∑_{m ∣ |sQuad u x|} τ(m)` over canonical `x` (`X₀ ≤ ‖x‖_∞ < 2 X₀`) and **all**
(not necessarily primitive) non-square `u` (`U₀ ≤ ‖u‖_∞ < 2 U₀`, `¬ IsSquare (u₁ u₂)`) is bounded
by `(10 : ℝ)^38 * divisorsPow16Const * (log B)^24 * X₀² * U₀²`. -/
lemma sum_tau2_sQuad_any_nonSquare_u_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ U₀ : ℕ} (hX₀ : 1 ≤ X₀) (hU₀ : 1 ≤ U₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B) :
    let X_set := (intBox2 (2 * X₀)).filter fun x =>
      IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀
    let U_nsq := (intBox2 (2 * U₀)).filter fun u =>
      U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ ¬ IsSquare (u.1 * u.2)
    (∑ xu ∈ X_set ×ˢ U_nsq,
        ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
      (10 : ℝ) ^ 38 * divisorsPow16Const * (Real.log B) ^ 24 *
        ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) := by
  change (∑ xu ∈ canonXShellHyp X₀ ×ˢ nonSqUShellHyp U₀,
      ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤ _
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hd_maps : ∀ xu ∈ canonXShellHyp X₀ ×ˢ nonSqUShellHyp U₀,
      Int.gcd xu.2.1 xu.2.2 ∈ Finset.Icc 1 (2 * U₀) := fun xu hxu =>
    (canonVec2_dyadic_range hU₀
      (Finset.mem_filter.mp (Finset.mem_product.mp hxu).2).2.1
      (Finset.mem_filter.mp (Finset.mem_product.mp hxu).2).2.2.1).2.1
  rw [← Finset.sum_fiberwise_of_maps_to hd_maps]
  have hhar := sum_tau4_div_two_mul_le hB hU₀ hU_hi
  have := divisorsPow16Const_ge_one
  calc (∑ d ∈ Finset.Icc 1 (2 * U₀),
          ∑ xu ∈ canonXShellHyp X₀ ×ˢ nonSqUShellHyp U₀ with Int.gcd xu.2.1 xu.2.2 = d,
            ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 (2 * U₀),
          20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) *
            (((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) :=
        Finset.sum_le_sum fun d hd =>
          sum_tau2_sQuad_nonSquare_fiber_d_le hB hX₀ hU₀ hX_hi hU_hi
            (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
    _ = 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) *
          (∑ d ∈ Finset.Icc 1 (2 * U₀), ((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) * (16 * Real.log B) ^ 16 :=
        mul_le_mul_of_nonneg_left hhar (by positivity)
    _ ≤ (10 : ℝ) ^ 38 * divisorsPow16Const * (Real.log B) ^ 24 *
          ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) := by
        have hpos : 0 ≤ divisorsPow16Const * (Real.log B) ^ 24 *
            ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) := by positivity
        have hc : 20 * (10 : ℝ) ^ 15 * (16 : ℝ) ^ 16 ≤ (10 : ℝ) ^ 38 := by norm_num
        calc 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
                ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) * (16 * Real.log B) ^ 16
            = (20 * (10 : ℝ) ^ 15 * (16 : ℝ) ^ 16) *
                (divisorsPow16Const * (Real.log B) ^ 24 *
                  ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2)) := by ring
          _ ≤ (10 : ℝ) ^ 38 *
                (divisorsPow16Const * (Real.log B) ^ 24 *
                  ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hc hpos
          _ = (10 : ℝ) ^ 38 * divisorsPow16Const * (Real.log B) ^ 24 *
                ((X₀ : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) := by ring

private lemma sum_tau2_sQuad_right_fiber_d_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {Z₀ U₀ d : ℕ} (hZ₀ : 1 ≤ Z₀) (hU₀ : 1 ≤ U₀)
    (hZ_hi : Z₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B)
    (hd1 : 1 ≤ d) (hd_hi : d ≤ 2 * U₀) :
    (∑ zu ∈ (canonNonSqZShellHyp Z₀ ×ˢ anyUShellHyp U₀).filter
        (fun zu => Int.gcd zu.2.1 zu.2.2 = d),
        ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
      20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
        ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) *
        (((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let X₀ : ℕ := max 1 (U₀ / d)
  have hX₀_pos : 1 ≤ X₀ := le_max_left _ _
  have hX₀_hi : X₀ ≤ Nat.floor B := max_le (hU₀.trans hU_hi) ((Nat.div_le_self U₀ d).trans hU_hi)
  let Sh₁ := dyadicXZShell X₀ Z₀
  let Sh₂ := if 2 * X₀ ≤ Nat.floor B then dyadicXZShell (2 * X₀) Z₀ else ∅
  have hSh_sum :
      (∑ xz ∈ Sh₁ ∪ Sh₂,
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
        5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
    have hs1 := sum_tau3_sQuad_dyadic_le hB hX₀_pos hZ₀ hX₀_hi hZ_hi
    have hs2 :
        (∑ xz ∈ Sh₂,
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
          4 * ((10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) := by
      dsimp [Sh₂]
      split_ifs with h2hi
      · have h := sum_tau3_sQuad_dyadic_le hB (by omega : 1 ≤ 2 * X₀) hZ₀ h2hi hZ_hi
        rw [Nat.cast_mul, Nat.cast_ofNat] at h
        linarith only [h]
      · rw [Finset.sum_empty]
        have := divisorsPow16Const_ge_one
        positivity
    calc (∑ xz ∈ Sh₁ ∪ Sh₂,
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
        ≤ (∑ xz ∈ Sh₁, ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) +
            (∑ xz ∈ Sh₂, ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) :=
          sum_union_nonneg_le _ _ _ (fun _ => Nat.cast_nonneg _)
      _ ≤ 5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
          linarith only [hs1, hs2]
  let S_d := (canonNonSqZShellHyp Z₀ ×ˢ anyUShellHyp U₀).filter fun zu => Int.gcd zu.2.1 zu.2.2 = d
  let mapXZ (zu : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := (canonVec2 zu.2, zu.1)
  have hmap_in : ∀ zu ∈ S_d, mapXZ zu ∈ Sh₁ ∪ Sh₂ := by
    intro zu hzu
    obtain ⟨hAll, hd_eq⟩ := Finset.mem_filter.mp hzu
    obtain ⟨hz, hu⟩ := Finset.mem_product.mp hAll
    obtain ⟨_, hu_lo, hu_hi⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu_ne, _, hv_lo, hv_cases⟩ := canonVec2_dyadic_range hU₀ hu_lo hu_hi
    obtain ⟨_, _, _, _, hcan_v, _, _⟩ := canonVec2_spec hu_ne
    rw [hd_eq] at hv_lo hv_cases
    rcases hv_cases with hv_lt2 | ⟨hv_ge2, hv_lt4, h2X_U⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_intBox2_of_maxNorm2_le hv_lt2.le, hcan_v, hv_lo, hv_lt2⟩, hz⟩))
    · have h2X_hi : 2 * X₀ ≤ Nat.floor B := h2X_U.trans hU_hi
      refine Finset.mem_union.mpr (Or.inr ?_)
      dsimp [Sh₂]; simp only [h2X_hi, ↓reduceIte]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_intBox2_of_maxNorm2_le hv_lt4.le, hcan_v, hv_ge2, hv_lt4⟩, hz⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap_in]
  have hfib_le : ∀ xz ∈ Sh₁ ∪ Sh₂,
      (∑ zu ∈ S_d with mapXZ zu = xz,
          ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
        2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) := by
    intro xz _
    let Fib := S_d.filter fun zu => mapXZ zu = xz
    have hcard2 : Fib.card ≤ 2 := by
      refine le_trans (Finset.card_le_card_of_injOn (fun zu => canonSign2 zu.2)
        (s := Fib) (t := ({(1 : ℤ), -1} : Finset ℤ)) ?_ ?_) Finset.card_le_two
      · intro zu _; dsimp [canonSign2]; split_ifs <;> simp
      · intro zu₁ h₁ zu₂ h₂ heq
        change canonSign2 zu₁.2 = canonSign2 zu₂.2 at heq
        obtain ⟨hAd₁, hm₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        obtain ⟨hA₁, hd₁_eq⟩ := Finset.mem_filter.mp hAd₁
        obtain ⟨hAd₂, hm₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        obtain ⟨hA₂, hd₂_eq⟩ := Finset.mem_filter.mp hAd₂
        have hu₁_ne := (canonVec2_dyadic_range hU₀
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₁).2).2.1
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₁).2).2.2).1
        have hu₂_ne := (canonVec2_dyadic_range hU₀
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₂).2).2.1
          (Finset.mem_filter.mp (Finset.mem_product.mp hA₂).2).2.2).1
        have hrep₁ := (canonVec2_spec hu₁_ne).2.2.2.1
        have hrep₂ := (canonVec2_spec hu₂_ne).2.2.2.1
        rcases Prod.mk.inj (hm₁.trans hm₂.symm) with ⟨hv_eq, hz_eq⟩
        have hu_eq : zu₁.2 = zu₂.2 := by
          rw [hrep₁, hrep₂, hd₁_eq, hd₂_eq, heq, hv_eq]
        exact Prod.ext hz_eq hu_eq
    calc (∑ zu ∈ Fib,
            ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
        ≤ ∑ _zu ∈ Fib,
            (((d.divisors.card : ℕ) : ℝ) ^ 4 *
              ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun zu hzu => ?_
          obtain ⟨hAd, hm_eq⟩ := Finset.mem_filter.mp hzu
          obtain ⟨hA, hd_eq⟩ := Finset.mem_filter.mp hAd
          have hu_ne := (canonVec2_dyadic_range hU₀
            (Finset.mem_filter.mp (Finset.mem_product.mp hA).2).2.1
            (Finset.mem_filter.mp (Finset.mem_product.mp hA).2).2.2).1
          obtain ⟨_, _, hε_sq, hu_rep, _, _, _⟩ := canonVec2_spec hu_ne
          rcases Prod.mk.inj hm_eq with ⟨hv_eq, hz_eq⟩
          change canonVec2 zu.2 = xz.1 at hv_eq
          change zu.1 = xz.2 at hz_eq
          have hs_abs : (sQuad zu.1 zu.2).natAbs = d * (d * (sQuad xz.2 xz.1).natAbs) := by
            have hs_z : sQuad zu.1 zu.2 = ((d : ℤ) * (d : ℤ)) * sQuad xz.2 xz.1 := by
              conv_lhs => rw [hu_rep]
              rw [hv_eq, hz_eq, hd_eq]
              unfold sQuad; dsimp
              calc xz.2.2 * ((canonSign2 zu.2 * (d : ℤ)) * xz.1.1) ^ 2 -
                      xz.2.1 * ((canonSign2 zu.2 * (d : ℤ)) * xz.1.2) ^ 2
                  = (canonSign2 zu.2 * canonSign2 zu.2) * ((d : ℤ) * (d : ℤ)) *
                      (xz.2.2 * xz.1.1 ^ 2 - xz.2.1 * xz.1.2 ^ 2) := by ring
                _ = ((d : ℤ) * (d : ℤ)) * (xz.2.2 * xz.1.1 ^ 2 - xz.2.1 * xz.1.2 ^ 2) := by
                    rw [hε_sq, one_mul]
            rw [hs_z, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
          rw [hs_abs]
          have hm1 := sum_divisors_card_mul_le d (d * (sQuad xz.2 xz.1).natAbs)
          have hm2 := sum_divisors_card_mul_le d (sQuad xz.2 xz.1).natAbs
          have hnat : (∑ m ∈ (d * (d * (sQuad xz.2 xz.1).natAbs)).divisors, m.divisors.card) ≤
              d.divisors.card ^ 4 *
                (∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card) := by
            calc (∑ m ∈ (d * (d * (sQuad xz.2 xz.1).natAbs)).divisors, m.divisors.card)
                ≤ d.divisors.card ^ 2 *
                    (∑ m ∈ (d * (sQuad xz.2 xz.1).natAbs).divisors, m.divisors.card) := hm1
              _ ≤ d.divisors.card ^ 2 *
                    (d.divisors.card ^ 2 *
                      (∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card)) :=
                  Nat.mul_le_mul_left _ hm2
              _ = d.divisors.card ^ 4 *
                    (∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card) := by ring
          exact_mod_cast hnat
      _ ≤ 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) := by
          have hc : (Fib.card : ℝ) ≤ 2 := by
            have h1 : (Fib.card : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_le.mpr hcard2
            rwa [Nat.cast_ofNat] at h1
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg _) 4))
            (Nat.cast_nonneg _)
  have hX0_sq_le : (X₀ : ℝ) ^ 2 ≤ (2 * (U₀ : ℝ) ^ 2) / (d : ℝ) :=
    max_one_div_sq_le_two_sq_div hU₀ hd1 hd_hi
  have := divisorsPow16Const_ge_one
  calc (∑ xz ∈ Sh₁ ∪ Sh₂, ∑ zu ∈ S_d with mapXZ zu = xz,
          ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
      ≤ ∑ xz ∈ Sh₁ ∪ Sh₂,
          2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) :=
        Finset.sum_le_sum hfib_le
    _ = 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          (∑ xz ∈ Sh₁ ∪ Sh₂,
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          (5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hSh_sum (by positivity)
    _ ≤ 2 * ((d.divisors.card : ℕ) : ℝ) ^ 4 *
          (5 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            (((2 * (U₀ : ℝ) ^ 2) / (d : ℝ)) * (Z₀ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hX0_sq_le (by positivity)) (by positivity))
          (by positivity)
    _ = 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) *
          (((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) := by ring

/-- **Unified Nonzero-`u` Second-Order Divisor Bound (`sQuad z u`)**:
Summing `∑_{m ∣ |sQuad z u|} τ(m)` over canonical non-square `z` (`Z₀ ≤ ‖z‖_∞ < 2 Z₀`) and
**all** nonzero `u` (`U₀ ≤ ‖u‖_∞ < 2 U₀`) is bounded by
`(10 : ℝ)^38 * divisorsPow16Const * (log B)^24 * U₀² * Z₀²`. -/
lemma sum_tau2_sQuad_any_u_right_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {Z₀ U₀ : ℕ} (hZ₀ : 1 ≤ Z₀) (hU₀ : 1 ≤ U₀)
    (hZ_hi : Z₀ ≤ Nat.floor B) (hU_hi : U₀ ≤ Nat.floor B) :
    let Z_set := (intBox2 (2 * Z₀)).filter fun z =>
      IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀
    let U_any := (intBox2 (2 * U₀)).filter fun u =>
      U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀
    (∑ zu ∈ Z_set ×ˢ U_any,
        ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
      (10 : ℝ) ^ 38 * divisorsPow16Const * (Real.log B) ^ 24 *
        ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
  change (∑ zu ∈ canonNonSqZShellHyp Z₀ ×ˢ anyUShellHyp U₀,
      ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤ _
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hd_maps : ∀ zu ∈ canonNonSqZShellHyp Z₀ ×ˢ anyUShellHyp U₀,
      Int.gcd zu.2.1 zu.2.2 ∈ Finset.Icc 1 (2 * U₀) := fun zu hzu =>
    (canonVec2_dyadic_range hU₀
      (Finset.mem_filter.mp (Finset.mem_product.mp hzu).2).2.1
      (Finset.mem_filter.mp (Finset.mem_product.mp hzu).2).2.2).2.1
  rw [← Finset.sum_fiberwise_of_maps_to hd_maps]
  have hhar := sum_tau4_div_two_mul_le hB hU₀ hU_hi
  have := divisorsPow16Const_ge_one
  calc (∑ d ∈ Finset.Icc 1 (2 * U₀),
          ∑ zu ∈ canonNonSqZShellHyp Z₀ ×ˢ anyUShellHyp U₀ with Int.gcd zu.2.1 zu.2.2 = d,
            ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 (2 * U₀),
          20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) *
            (((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) :=
        Finset.sum_le_sum fun d hd =>
          sum_tau2_sQuad_right_fiber_d_le hB hZ₀ hU₀ hZ_hi hU_hi
            (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
    _ = 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) *
          (∑ d ∈ Finset.Icc 1 (2 * U₀), ((d.divisors.card : ℕ) : ℝ) ^ 4 / (d : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) * (16 * Real.log B) ^ 16 :=
        mul_le_mul_of_nonneg_left hhar (by positivity)
    _ ≤ (10 : ℝ) ^ 38 * divisorsPow16Const * (Real.log B) ^ 24 *
          ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
        have hpos : 0 ≤ divisorsPow16Const * (Real.log B) ^ 24 *
            ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by positivity
        have hc : 20 * (10 : ℝ) ^ 15 * (16 : ℝ) ^ 16 ≤ (10 : ℝ) ^ 38 := by norm_num
        calc 20 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
                ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) * (16 * Real.log B) ^ 16
            = (20 * (10 : ℝ) ^ 15 * (16 : ℝ) ^ 16) *
                (divisorsPow16Const * (Real.log B) ^ 24 *
                  ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) := by ring
          _ ≤ (10 : ℝ) ^ 38 *
                (divisorsPow16Const * (Real.log B) ^ 24 *
                  ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hc hpos
          _ = (10 : ℝ) ^ 38 * divisorsPow16Const * (Real.log B) ^ 24 *
                ((U₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by ring

/-! ### Section 2: Exact Dyadic `(X, Z)` Tiling & Dirichlet Hyperbola Identity -/

/-- Elementary finite-sum bound `∑_{r = 1}^R 1 / r² ≤ 2`. -/
lemma sum_inv_sq_Icc_le_two (R : ℕ) :
    (∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤ 2 := by
  have haux : ∀ n : ℕ, 1 ≤ n →
      (∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_zero_or_pos m with rfl | hm_pos
      · simp; norm_num
      · have ihm := ih hm_pos
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hm_pos_r : (0 : ℝ) < (m : ℝ) := by linarith
        have hm1_pos_r : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have hstep : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          rw [div_sub_div _ _ hm_pos_r.ne' hm1_pos_r.ne', one_mul, mul_one]
          have hsub : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
          rw [hsub]
          refine one_div_le_one_div_of_le (mul_pos hm_pos_r hm1_pos_r) ?_
          nlinarith only [hm_r]
        push_cast
        linarith only [ihm, hstep]
  rcases eq_zero_or_pos R with rfl | hR_pos
  · simp
  · have h1 := haux R hR_pos
    have hnn : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    linarith only [h1, hnn]

/-- Divisor coefficient `β_B(g) = (φ(g) / g²) * ∑_{r = 1}^{L_y B / g} μ(g r) / r²`
expanding `m * ySieveTruncFactor B m = ∑_{g = 1}^{L_y B} 1_{g ∣ m} β_B(g)`. -/
def yTotientCoeff (B : ℝ) (g : ℕ) : ℝ :=
  if g = 0 then 0
  else ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) *
    ∑ r ∈ Finset.Icc 1 (L_y B / g),
      (ArithmeticFunction.moebius (g * r) : ℝ) / ((r : ℝ) ^ 2)

lemma mul_ySieveTruncFactor_eq_sum_yTotientCoeff (B : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ySieveTruncFactor B m =
      ∑ g ∈ Finset.Icc 1 (L_y B), if g ∣ m then yTotientCoeff B g else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  unfold ySieveTruncFactor
  rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul]
  let Pairs := (Finset.Icc 1 (L_y B) ×ˢ Finset.Icc 1 (L_y B)).filter
    fun gl => gl.1 ∣ m ∧ gl.1 ∣ gl.2
  have hlhs :
      (∑ ℓ ∈ Finset.Icc 1 (L_y B), ySieveSeriesTerm m ℓ) =
        ∑ gl ∈ Pairs,
          ((Nat.totient gl.1 : ℝ) * (ArithmeticFunction.moebius gl.2 : ℝ) /
            ((gl.2 : ℝ) ^ 2)) := by
    have hmaps : ∀ gl ∈ Pairs, gl.2 ∈ Finset.Icc 1 (L_y B) := fun gl hgl =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hgl).1).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨hℓ1, hℓ_hi⟩ := Finset.mem_Icc.mp hℓ
    unfold ySieveSeriesTerm
    have hℓ_ne : ℓ ≠ 0 := by omega
    simp only [hℓ_ne, ↓reduceIte]
    have hgcd_ne : Nat.gcd m ℓ ≠ 0 := by
      intro h0
      have := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    have htot : (Nat.gcd m ℓ : ℝ) = ∑ g ∈ (Nat.gcd m ℓ).divisors, (Nat.totient g : ℝ) := by
      have hn := Nat.sum_totient (Nat.gcd m ℓ)
      exact_mod_cast hn.symm
    rw [htot, mul_comm (ArithmeticFunction.moebius ℓ : ℝ), Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_bij (fun g _ => (g, ℓ)) ?_ ?_ ?_ ?_
    · intro g hg
      have hg_dvd : g ∣ Nat.gcd m ℓ := (Nat.mem_divisors.mp hg).1
      have hg_m : g ∣ m := dvd_trans hg_dvd (Nat.gcd_dvd_left m ℓ)
      have hg_l : g ∣ ℓ := dvd_trans hg_dvd (Nat.gcd_dvd_right m ℓ)
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_l hℓ1
      have hg_hi : g ≤ L_y B := (Nat.le_of_dvd hℓ1 hg_l).trans hℓ_hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hg_hi⟩, hℓ⟩, hg_m, hg_l⟩, rfl⟩
    · intro g₁ _ g₂ _ heq
      exact (Prod.mk.inj heq).1
    · intro gl hgl
      obtain ⟨hP, rfl⟩ := Finset.mem_filter.mp hgl
      obtain ⟨_, hg_m, hg_l⟩ := Finset.mem_filter.mp hP
      exact ⟨gl.1, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hg_m hg_l, hgcd_ne⟩, rfl⟩
    · intro _ _; rfl
  rw [hlhs]
  have hmaps_g : ∀ gl ∈ Pairs, gl.1 ∈ Finset.Icc 1 (L_y B) := fun gl hgl =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hgl).1).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_g]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨hg1, hg_hi⟩ := Finset.mem_Icc.mp hg
  have hg_ne : g ≠ 0 := by omega
  by_cases hgm : g ∣ m
  · simp only [hgm, ↓reduceIte]
    unfold yTotientCoeff
    simp only [hg_ne, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_bij (fun gl _ => gl.2 / g) ?_ ?_ ?_ ?_
    · intro gl hgl
      obtain ⟨hP, rfl⟩ := Finset.mem_filter.mp hgl
      obtain ⟨hprod, _, hg_l⟩ := Finset.mem_filter.mp hP
      obtain ⟨hl1, hl_hi⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hl1 hg_l) hg1, Nat.div_le_div_right hl_hi⟩
    · intro gl₁ h₁ gl₂ h₂ heq
      obtain ⟨hP₁, hg₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hP₂, hg₂⟩ := Finset.mem_filter.mp h₂
      have hd₁ := (Finset.mem_filter.mp hP₁).2.2
      have hd₂ := (Finset.mem_filter.mp hP₂).2.2
      rw [hg₁] at hd₁
      rw [hg₂] at hd₂
      have hl_eq : gl₁.2 = gl₂.2 := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
      exact Prod.ext (hg₁.trans hg₂.symm) hl_eq
    · intro r hr
      obtain ⟨hr1, hr_hi⟩ := Finset.mem_Icc.mp hr
      have hgr1 : 1 ≤ g * r := Nat.mul_pos hg1 hr1
      have hgr_hi : g * r ≤ L_y B := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg1).mp hr_hi
      refine ⟨(g, g * r), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hg, Finset.mem_Icc.mpr ⟨hgr1, hgr_hi⟩⟩,
            hgm, dvd_mul_right g r⟩, rfl⟩, ?_⟩
      exact Nat.mul_div_cancel_left r hg1
    · intro gl hgl
      obtain ⟨hP, hg_eq⟩ := Finset.mem_filter.mp hgl
      have hg_l := (Finset.mem_filter.mp hP).2.2
      rw [hg_eq] at hg_l ⊢
      have hmul : g * (gl.2 / g) = gl.2 := Nat.mul_div_cancel' hg_l
      have hg_r : (g : ℝ) ≠ 0 := by exact_mod_cast hg_ne
      conv_lhs => rw [← hmul]
      push_cast
      field_simp [hg_r]
  · simp only [hgm, ↓reduceIte]
    refine Finset.sum_eq_zero fun gl hgl => ?_
    obtain ⟨hP, rfl⟩ := Finset.mem_filter.mp hgl
    exact absurd (Finset.mem_filter.mp hP).2.1 hgm

lemma abs_yTotientCoeff_le (B : ℝ) {g : ℕ} (hg : 1 ≤ g) :
    |yTotientCoeff B g| ≤ 2 / (g : ℝ) := by
  have hg_ne : g ≠ 0 := by omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  unfold yTotientCoeff
  simp only [hg_ne, ↓reduceIte, abs_mul]
  have htot_le : (Nat.totient g : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.totient_le g
  have hfac_le : |((Nat.totient g : ℝ) / ((g : ℝ) ^ 2))| ≤ 1 / (g : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    calc (Nat.totient g : ℝ) / ((g : ℝ) ^ 2)
        ≤ (g : ℝ) / ((g : ℝ) ^ 2) := div_le_div_of_nonneg_right htot_le (by positivity)
      _ = 1 / (g : ℝ) := by field_simp [hg_pos.ne']
  have hsum_le :
      |∑ r ∈ Finset.Icc 1 (L_y B / g),
          (ArithmeticFunction.moebius (g * r) : ℝ) / ((r : ℝ) ^ 2)| ≤ 2 := by
    calc |∑ r ∈ Finset.Icc 1 (L_y B / g),
            (ArithmeticFunction.moebius (g * r) : ℝ) / ((r : ℝ) ^ 2)|
        ≤ ∑ r ∈ Finset.Icc 1 (L_y B / g),
            |(ArithmeticFunction.moebius (g * r) : ℝ) / ((r : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 (L_y B / g), (1 : ℝ) / ((r : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg (r : ℝ))]
          exact div_le_div_of_nonneg_right (abs_moebius_cast_le_one _) (sq_nonneg _)
      _ ≤ 2 := sum_inv_sq_Icc_le_two _
  calc |((Nat.totient g : ℝ) / ((g : ℝ) ^ 2))| *
          |∑ r ∈ Finset.Icc 1 (L_y B / g),
            (ArithmeticFunction.moebius (g * r) : ℝ) / ((r : ℝ) ^ 2)|
      ≤ (1 / (g : ℝ)) * 2 := mul_le_mul hfac_le hsum_le (abs_nonneg _) (by positivity)
    _ = 2 / (g : ℝ) := by ring

/-- Reduced `y`-sieve divisor `d'_y = g / gcd(g, k)`. -/
def dyPrime (k g : ℕ) : ℕ :=
  g / Nat.gcd g k

/-- Combined `y`-sieve and `k`-Möbius lcm modulus `M₀(k, g) = (g / gcd(g, k)) * k`. -/
def hypM0 (k g : ℕ) : ℕ :=
  dyPrime k g * k

lemma dyPrime_pos {k g : ℕ} (_hk : 1 ≤ k) (hg : 1 ≤ g) : 1 ≤ dyPrime k g :=
  Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left g k))
    (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g k) hg)

lemma hypM0_pos {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) : 1 ≤ hypM0 k g :=
  Nat.mul_pos (dyPrime_pos hk hg) hk

lemma dvd_mul_iff_dyPrime_dvd {k g e : ℕ} (_hk : 1 ≤ k) (hg : 1 ≤ g) :
    g ∣ e * k ↔ dyPrime k g ∣ e := by
  let d := Nat.gcd g k
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g k) hg
  let g' := dyPrime k g
  let k' := k / d
  have hg_eq : d * g' = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g k)
  have hk_eq : d * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right g k)
  have hcop : Nat.Coprime g' k' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [← Nat.gcd_mul_left, hg_eq, hk_eq, mul_one]
  constructor
  · rintro ⟨q, hq⟩
    have hmul : d * (e * k') = d * (g' * q) := by
      calc d * (e * k') = e * (d * k') := by ring
        _ = e * k := by rw [hk_eq]
        _ = g * q := hq
        _ = (d * g') * q := by rw [← hg_eq]
        _ = d * (g' * q) := by ring
    have hdvd_ek : g' ∣ e * k' := ⟨q, Nat.eq_of_mul_eq_mul_left hd_pos hmul⟩
    exact hcop.dvd_of_dvd_mul_right hdvd_ek
  · rintro ⟨e₁, rfl⟩
    refine ⟨e₁ * k', ?_⟩
    calc dyPrime k g * e₁ * k = (g' * e₁) * (d * k') := by rw [hk_eq]
      _ = (d * g') * (e₁ * k') := by ring
      _ = g * (e₁ * k') := by rw [hg_eq]

/-- Uniform convergent bound (`≤ 16`, with **zero** `log B` factor!) on the double `(k, g)`
coefficient series `∑_{k = 1}^{K_mob B} ∑_{g = 1}^{L_y B} |yTotientCoeff B g| / (k² * dyPrime k g)`. -/
lemma sum_abs_yTotientCoeff_div_sq_dyPrime_le (B : ℝ) :
    (∑ k ∈ Finset.Icc 1 (K_mob B),
      ∑ g ∈ Finset.Icc 1 (L_y B),
        |yTotientCoeff B g| / (((k : ℝ) ^ 2) * (dyPrime k g : ℝ))) ≤ 16 := by
  let M := max (K_mob B) (L_y B)
  let Src := Finset.Icc 1 (K_mob B) ×ˢ Finset.Icc 1 (L_y B)
  let Tgt := Finset.Icc 1 M ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
  let ψ (kg : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
    let d := Nat.gcd kg.2 kg.1
    (d, (kg.2 / d, kg.1 / d))
  have hmaps : ∀ kg ∈ Src, ψ kg ∈ Tgt := by
    intro ⟨k, g⟩ hkg
    obtain ⟨hk, hg⟩ := Finset.mem_product.mp hkg
    obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hg1, hg_hi⟩ := Finset.mem_Icc.mp hg
    let d := Nat.gcd g k
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g k) hg1
    have hd_M : d ≤ M := (Nat.le_of_dvd hk1 (Nat.gcd_dvd_right g k)).trans
      (hk_hi.trans (le_max_left _ _))
    have ha1 : 1 ≤ g / d := Nat.div_pos (Nat.le_of_dvd hg1 (Nat.gcd_dvd_left g k)) hd1
    have ha_M : g / d ≤ M := (Nat.div_le_self g d).trans (hg_hi.trans (le_max_right _ _))
    have hb1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk1 (Nat.gcd_dvd_right g k)) hd1
    have hb_M : k / d ≤ M := (Nat.div_le_self k d).trans (hk_hi.trans (le_max_left _ _))
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_M⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_M⟩,
        Finset.mem_Icc.mpr ⟨hb1, hb_M⟩⟩⟩
  have hinj : Set.InjOn ψ (Src : Set (ℕ × ℕ)) := by
    intro ⟨k₁, g₁⟩ _ ⟨k₂, g₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hd_eq, hab_eq⟩
    rcases Prod.mk.inj hab_eq with ⟨ha_eq, hb_eq⟩
    dsimp only at hd_eq ha_eq hb_eq
    have hg1_eq : Nat.gcd g₁ k₁ * (g₁ / Nat.gcd g₁ k₁) = g₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left g₁ k₁)
    have hg2_eq : Nat.gcd g₂ k₂ * (g₂ / Nat.gcd g₂ k₂) = g₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left g₂ k₂)
    have hk1_eq : Nat.gcd g₁ k₁ * (k₁ / Nat.gcd g₁ k₁) = k₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right g₁ k₁)
    have hk2_eq : Nat.gcd g₂ k₂ * (k₂ / Nat.gcd g₂ k₂) = k₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right g₂ k₂)
    refine Prod.ext ?_ ?_
    · rw [← hk1_eq, ← hk2_eq, hb_eq, hd_eq]
    · rw [← hg1_eq, ← hg2_eq, ha_eq, hd_eq]
  have hterm : ∀ kg ∈ Src,
      |yTotientCoeff B kg.2| / (((kg.1 : ℝ) ^ 2) * (dyPrime kg.1 kg.2 : ℝ)) ≤
        2 * ((1 / (((ψ kg).1 : ℝ) ^ 2)) *
          (1 / (((ψ kg).2.1 : ℝ) ^ 2)) * (1 / (((ψ kg).2.2 : ℝ) ^ 2))) := by
    intro ⟨k, g⟩ hkg
    obtain ⟨hk, hg⟩ := Finset.mem_product.mp hkg
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hg1 := (Finset.mem_Icc.mp hg).1
    let d := Nat.gcd g k
    let a := g / d
    let b := k / d
    have hg_eq : g = d * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left g k)).symm
    have hk_eq : k = d * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right g k)).symm
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g k) hg1
    have ha1 : 1 ≤ a := dyPrime_pos hk1 hg1
    have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd hk1 (Nat.gcd_dvd_right g k)) hd1
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hbt := abs_yTotientCoeff_le B hg1
    calc |yTotientCoeff B g| / (((k : ℝ) ^ 2) * (dyPrime k g : ℝ))
        ≤ (2 / (g : ℝ)) / (((k : ℝ) ^ 2) * (a : ℝ)) :=
          div_le_div_of_nonneg_right hbt (by positivity)
      _ = 2 / ((g : ℝ) * ((k : ℝ) ^ 2) * (a : ℝ)) := by rw [div_div, ← mul_assoc]
      _ ≤ 2 / (((d : ℝ) ^ 2) * ((a : ℝ) ^ 2) * ((b : ℝ) ^ 2)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have hgk : (g : ℝ) * ((k : ℝ) ^ 2) * (a : ℝ) =
              ((d : ℝ) ^ 3) * ((a : ℝ) ^ 2) * ((b : ℝ) ^ 2) := by
            rw [hg_eq, hk_eq]; push_cast; ring
          rw [hgk]
          have hd23 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith only [hd_r]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd23 (sq_nonneg _)) (sq_nonneg _)
      _ = 2 * ((1 / ((d : ℝ) ^ 2)) * (1 / ((a : ℝ) ^ 2)) * (1 / ((b : ℝ) ^ 2))) := by ring
  let f3 (t : ℕ × (ℕ × ℕ)) : ℝ :=
    2 * ((1 / ((t.1 : ℝ) ^ 2)) * (1 / ((t.2.1 : ℝ) ^ 2)) * (1 / ((t.2.2 : ℝ) ^ 2)))
  calc (∑ k ∈ Finset.Icc 1 (K_mob B),
          ∑ g ∈ Finset.Icc 1 (L_y B),
            |yTotientCoeff B g| / (((k : ℝ) ^ 2) * (dyPrime k g : ℝ)))
      = ∑ kg ∈ Src,
          |yTotientCoeff B kg.2| / (((kg.1 : ℝ) ^ 2) * (dyPrime kg.1 kg.2 : ℝ)) :=
        (Finset.sum_product (Finset.Icc 1 (K_mob B)) (Finset.Icc 1 (L_y B))
          (fun kg => |yTotientCoeff B kg.2| / (((kg.1 : ℝ) ^ 2) * (dyPrime kg.1 kg.2 : ℝ)))).symm
    _ ≤ ∑ kg ∈ Src, f3 (ψ kg) := Finset.sum_le_sum hterm
    _ = ∑ t ∈ Src.image ψ, f3 t :=
        (Finset.sum_image (f := f3) (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ t ∈ Tgt, f3 t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => by dsimp [f3]; positivity)
    _ ≤ 16 := by
        dsimp [Tgt, f3]
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product]
        let S₂ : ℝ := ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / ((n : ℝ) ^ 2)
        have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => by positivity
        have hS₂_le : S₂ ≤ 2 := sum_inv_sq_Icc_le_two M
        have hcollapse :
            (∑ d ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M,
              2 * ((1 / ((d : ℝ) ^ 2)) * (1 / ((a : ℝ) ^ 2)) * (1 / ((b : ℝ) ^ 2)))) =
              2 * S₂ * S₂ * S₂ := by
          have hb_step : ∀ d a : ℕ,
              (∑ b ∈ Finset.Icc 1 M,
                2 * ((1 / ((d : ℝ) ^ 2)) * (1 / ((a : ℝ) ^ 2)) * (1 / ((b : ℝ) ^ 2)))) =
              (2 * (1 / ((d : ℝ) ^ 2)) * S₂) * (1 / ((a : ℝ) ^ 2)) := by
            intro d a
            have h1 : ∀ b : ℕ,
                2 * ((1 / ((d : ℝ) ^ 2)) * (1 / ((a : ℝ) ^ 2)) * (1 / ((b : ℝ) ^ 2))) =
                (2 * (1 / ((d : ℝ) ^ 2)) * (1 / ((a : ℝ) ^ 2))) * (1 / ((b : ℝ) ^ 2)) :=
              fun _ => by ring
            simp_rw [h1, ← Finset.mul_sum]
            dsimp [S₂]; ring
          simp_rw [hb_step, ← Finset.mul_sum]
          change ∑ d ∈ Finset.Icc 1 M, (2 * (1 / ((d : ℝ) ^ 2)) * S₂) * S₂ = 2 * S₂ * S₂ * S₂
          have hd_step : ∀ d : ℕ,
              (2 * (1 / ((d : ℝ) ^ 2)) * S₂) * S₂ = (2 * S₂ * S₂) * (1 / ((d : ℝ) ^ 2)) :=
            fun _ => by ring
          simp_rw [hd_step, ← Finset.mul_sum]
          change (2 * S₂ * S₂) * S₂ = 2 * S₂ * S₂ * S₂
          ring
        rw [hcollapse]
        have hS₂_sq : S₂ * S₂ ≤ 4 := by nlinarith only [hS₂_nn, hS₂_le]
        nlinarith only [hS₂_nn, hS₂_le, hS₂_sq]

/-- Exact dyadic `X`-grid endpoint `min ⌊B⌋₊ (X_cut B * 2^j)`. -/
def xDyadPt (B : ℝ) (j : ℕ) : ℕ :=
  min (Nat.floor B) (X_cut B * 2 ^ j)

/-- Exact dyadic `Z`-grid endpoint `min ⌊B⌋₊ (Z_cut B * 2^k)`. -/
def zDyadPt (B : ℝ) (k : ℕ) : ℕ :=
  min (Nat.floor B) (Z_cut B * 2 ^ k)

/-- Number of dyadic halving/doubling steps `⌊log₂ ⌊B⌋₊⌋ + 1`. -/
def dyadSteps (B : ℝ) : ℕ :=
  Nat.log 2 (Nat.floor B) + 1

lemma dyadSteps_le_eight_log {B : ℝ} (hB : Real.exp 32 ≤ B) :
    (dyadSteps B : ℝ) ≤ 8 * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB1 : (1 : ℝ) ≤ B :=
    (by norm_num : (1 : ℝ) ≤ 32 + 1).trans ((Real.add_one_le_exp 32).trans hB)
  have hle : ((Nat.floor B : ℕ) : ℝ) ≤ 64 * B ^ 2 := by
    have hf : ((Nat.floor B : ℕ) : ℝ) ≤ B := Nat.floor_le hB_pos.le
    nlinarith only [hf, hB1]
  exact nat_log2_add_one_le_eight_log_hyp hB hle

/-- Discrete half-open dyadic `(x, z)` box at congruence modulus `m`. -/
def discDyadXZPairs (X_lo X_hi Z_lo Z_hi m : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((intBox2 X_hi) ×ˢ (intBox2 Z_hi)).filter fun xz =>
    IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ ¬ IsSquare (xz.2.1 * xz.2.2) ∧
    X_lo < MaxNorm2 xz.1 ∧ MaxNorm2 xz.1 ≤ X_hi ∧
    Z_lo < MaxNorm2 xz.2 ∧ MaxNorm2 xz.2 ≤ Z_hi ∧
    (m : ℤ) ∣ sQuad xz.2 xz.1

/-- Continuous half-open dyadic `(ξ, ζ)` box `(X_lo, X_hi] × (Z_lo, Z_hi]` with `ξ₂ > 0, ζ₂ > 0`. -/
def contDyadXZBox (X_lo X_hi Z_lo Z_hi : ℕ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  { p | 0 < p.1.2 ∧ 0 < p.2.2 ∧
    (X_lo : ℝ) < realNorm2 p.1 ∧ realNorm2 p.1 ≤ (X_hi : ℝ) ∧
    (Z_lo : ℝ) < realNorm2 p.2 ∧ realNorm2 p.2 ≤ (Z_hi : ℝ) }

private lemma dyadPt_mono (N C : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    min N (C * 2 ^ j₁) ≤ min N (C * 2 ^ j₂) :=
  min_le_min le_rfl (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by norm_num) hj))

private lemma dyadPt_step_props {N C j : ℕ} (hlt : min N (C * 2 ^ j) < min N (C * 2 ^ (j + 1))) :
    C ≤ min N (C * 2 ^ j) ∧
    min N (C * 2 ^ (j + 1)) ≤ 2 * min N (C * 2 ^ j) ∧
    min N (C * 2 ^ (j + 1)) ≤ N := by
  have hlt_N : C * 2 ^ j < N := by
    by_contra hge
    have h1 : min N (C * 2 ^ j) = N := min_eq_left (by omega)
    have h2 : min N (C * 2 ^ (j + 1)) ≤ N := min_le_left _ _
    omega
  have heq : min N (C * 2 ^ j) = C * 2 ^ j := min_eq_right hlt_N.le
  refine ⟨?_, ?_, min_le_left _ _⟩
  · rw [heq]
    exact Nat.le_mul_of_pos_right C (Nat.one_le_pow j 2 (by norm_num))
  · rw [heq]
    calc min N (C * 2 ^ (j + 1)) ≤ C * 2 ^ (j + 1) := min_le_right _ _
      _ = 2 * (C * 2 ^ j) := by rw [pow_succ']; ring

lemma xDyadPt_step_props (B : ℝ) {j : ℕ} (hlt : xDyadPt B j < xDyadPt B (j + 1)) :
    X_cut B ≤ xDyadPt B j ∧ xDyadPt B (j + 1) ≤ 2 * xDyadPt B j ∧
    xDyadPt B (j + 1) ≤ Nat.floor B :=
  dyadPt_step_props hlt

lemma zDyadPt_step_props (B : ℝ) {k : ℕ} (hlt : zDyadPt B k < zDyadPt B (k + 1)) :
    Z_cut B ≤ zDyadPt B k ∧ zDyadPt B (k + 1) ≤ 2 * zDyadPt B k ∧
    zDyadPt B (k + 1) ≤ Nat.floor B :=
  dyadPt_step_props hlt

private lemma dyadPt_Partition_real {N C : ℕ} (hC : 1 ≤ C) {r : ℝ} :
    ((C : ℝ) < r ∧ r ≤ (N : ℝ)) ↔
      ∃ j ∈ Finset.range (Nat.log 2 N + 1),
        ((min N (C * 2 ^ j) : ℕ) : ℝ) < r ∧ r ≤ ((min N (C * 2 ^ (j + 1)) : ℕ) : ℝ) := by
  let K := Nat.log 2 N + 1
  have htop : min N (C * 2 ^ K) = N := by
    refine min_eq_left ?_
    have hpow : N < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    calc N ≤ 2 ^ K := hpow.le
      _ = 1 * 2 ^ K := (one_mul _).symm
      _ ≤ C * 2 ^ K := Nat.mul_le_mul_right _ hC
  by_cases hCN : N ≤ C
  · have hall : ∀ j : ℕ, min N (C * 2 ^ j) = N := fun j =>
      min_eq_left (hCN.trans (Nat.le_mul_of_pos_right C (Nat.one_le_pow j 2 (by norm_num))))
    have hCN_r : (N : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCN
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · rintro ⟨j, _, h1, h2⟩
      rw [hall j] at h1; rw [hall (j + 1)] at h2; linarith
  · have hC_lt_N : C < N := by omega
    have h0 : min N (C * 2 ^ 0) = C := by simp [min_eq_right hC_lt_N.le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hex : ∃ m : ℕ, r ≤ ((min N (C * 2 ^ m) : ℕ) : ℝ) := ⟨K, by rwa [htop]⟩
      let m := Nat.find hex
      have hm_le : r ≤ ((min N (C * 2 ^ m) : ℕ) : ℝ) := Nat.find_spec hex
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        rw [this, h0] at hm_le
        linarith
      have hm_le_K : m ≤ K := Nat.find_min' hex (by rwa [htop])
      refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · by_contra hnot
        rw [not_lt] at hnot
        exact Nat.find_min hex (by omega : m - 1 < m) hnot
      · rwa [show m - 1 + 1 = m by omega]
    · rintro ⟨j, hj, h1, h2⟩
      have hj_le : j + 1 ≤ K := Finset.mem_range.mp hj
      have hlo0 : ((C : ℕ) : ℝ) ≤ ((min N (C * 2 ^ j) : ℕ) : ℝ) := by
        have hm0 := dyadPt_mono N C (Nat.zero_le j)
        rw [h0] at hm0
        exact_mod_cast hm0
      have hhiK : ((min N (C * 2 ^ (j + 1)) : ℕ) : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast min_le_left N (C * 2 ^ (j + 1))
      exact ⟨lt_of_le_of_lt hlo0 h1, h2.trans hhiK⟩

private lemma dyadPt_disjoint_real (N C : ℕ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) {r : ℝ}
    (h1 : ((min N (C * 2 ^ j₁) : ℕ) : ℝ) < r ∧ r ≤ ((min N (C * 2 ^ (j₁ + 1)) : ℕ) : ℝ))
    (h2 : ((min N (C * 2 ^ j₂) : ℕ) : ℝ) < r ∧ r ≤ ((min N (C * 2 ^ (j₂ + 1)) : ℕ) : ℝ)) :
    False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : ((min N (C * 2 ^ (j₁ + 1)) : ℕ) : ℝ) ≤ ((min N (C * 2 ^ j₂) : ℕ) : ℝ) :=
      by exact_mod_cast dyadPt_mono N C hlt
    linarith only [h1.2, h2.1, hm]
  · have hm : ((min N (C * 2 ^ (j₂ + 1)) : ℕ) : ℝ) ≤ ((min N (C * 2 ^ j₁) : ℕ) : ℝ) :=
      by exact_mod_cast dyadPt_mono N C hgt
    linarith only [h2.2, h1.1, hm]

private lemma X_cut_ge_one_hyp {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ X_cut B := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  unfold X_cut
  refine Nat.floor_pos.mpr ?_
  have : (1 : ℝ) ≤ (Real.log B) ^ 100 :=
    one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B)
  linarith

private lemma Z_cut_ge_one_hyp {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ Z_cut B := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  unfold Z_cut
  refine Nat.floor_pos.mpr ?_
  have : (1 : ℝ) ≤ (Real.log B) ^ 160 :=
    one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B)
  linarith

/-- Exact discrete dyadic partition of `shavedXZPairs B m`. -/
lemma sum_shavedXZPairs_eq_sum_dyad {B : ℝ} (hB : Real.exp 32 ≤ B) (m : ℕ)
    (f : (ℤ × ℤ) × (ℤ × ℤ) → ℝ) :
    (∑ xz ∈ shavedXZPairs B m, f xz) =
      ∑ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
        ∑ xz ∈ discDyadXZPairs
          (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
          (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) m, f xz := by
  let Grid := Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B)
  let Box (jk : ℕ × ℕ) :=
    discDyadXZPairs (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
      (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) m
  have hdisj : Set.PairwiseDisjoint (Grid : Set (ℕ × ℕ)) Box := by
    intro jk₁ _ jk₂ _ hne
    change Disjoint (Box jk₁) (Box jk₂)
    rw [Finset.disjoint_left]
    intro xz h1 h2
    obtain ⟨_, _, _, _, hx1_lo, hx1_hi, hz1_lo, hz1_hi, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, _, _, hx2_lo, hx2_hi, hz2_lo, hz2_hi, _⟩ := Finset.mem_filter.mp h2
    by_cases hjeq : jk₁.1 = jk₂.1
    · have hkne : jk₁.2 ≠ jk₂.2 := fun hk => hne (Prod.ext hjeq hk)
      exact dyadPt_disjoint_real (Nat.floor B) (Z_cut B) hkne
        (r := (MaxNorm2 xz.2 : ℝ))
        ⟨by exact_mod_cast hz1_lo, by exact_mod_cast hz1_hi⟩
        ⟨by exact_mod_cast hz2_lo, by exact_mod_cast hz2_hi⟩
    · exact dyadPt_disjoint_real (Nat.floor B) (X_cut B) hjeq
        (r := (MaxNorm2 xz.1 : ℝ))
        ⟨by exact_mod_cast hx1_lo, by exact_mod_cast hx1_hi⟩
        ⟨by exact_mod_cast hx2_lo, by exact_mod_cast hx2_hi⟩
  have hunion : shavedXZPairs B m = Grid.biUnion Box := by
    ext xz
    simp only [Finset.mem_biUnion]
    constructor
    · intro hmem
      obtain ⟨hprod, hcx, hcz, hnsq, hz_cut, hx_cut, hdvd⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hx_box, hz_box⟩ := Finset.mem_product.mp hprod
      have hx_hi : MaxNorm2 xz.1 ≤ Nat.floor B := by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx_box
        obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
        obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
        unfold MaxNorm2; omega
      have hz_hi : MaxNorm2 xz.2 ≤ Nat.floor B := by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz_box
        obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
        obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
        unfold MaxNorm2; omega
      obtain ⟨j, hj, hxj_lo, hxj_hi⟩ :=
        (dyadPt_Partition_real (X_cut_ge_one_hyp hB) (r := (MaxNorm2 xz.1 : ℝ))).mp
          ⟨by exact_mod_cast hx_cut, by exact_mod_cast hx_hi⟩
      obtain ⟨k, hk, hzk_lo, hzk_hi⟩ :=
        (dyadPt_Partition_real (Z_cut_ge_one_hyp hB) (r := (MaxNorm2 xz.2 : ℝ))).mp
          ⟨by exact_mod_cast hz_cut, by exact_mod_cast hz_hi⟩
      have hxj_hi_n : MaxNorm2 xz.1 ≤ xDyadPt B (j + 1) := by exact_mod_cast hxj_hi
      have hzk_hi_n : MaxNorm2 xz.2 ≤ zDyadPt B (k + 1) := by exact_mod_cast hzk_hi
      refine ⟨(j, k), Finset.mem_product.mpr ⟨hj, hk⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨mem_intBox2_of_maxNorm2_le hxj_hi_n,
          mem_intBox2_of_maxNorm2_le hzk_hi_n⟩,
          hcx, hcz, hnsq, by exact_mod_cast hxj_lo, hxj_hi_n,
          by exact_mod_cast hzk_lo, hzk_hi_n, hdvd⟩⟩
    · rintro ⟨⟨j, k⟩, hjk, hbox⟩
      obtain ⟨_, hcx, hcz, hnsq, hxj_lo, hxj_hi, hzk_lo, hzk_hi, hdvd⟩ :=
        Finset.mem_filter.mp hbox
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
      obtain ⟨hx_cut_r, hx_hi_r⟩ :=
        (dyadPt_Partition_real (X_cut_ge_one_hyp hB) (r := (MaxNorm2 xz.1 : ℝ))).mpr
          ⟨j, hj, by exact_mod_cast hxj_lo, by exact_mod_cast hxj_hi⟩
      obtain ⟨hz_cut_r, hz_hi_r⟩ :=
        (dyadPt_Partition_real (Z_cut_ge_one_hyp hB) (r := (MaxNorm2 xz.2 : ℝ))).mpr
          ⟨k, hk, by exact_mod_cast hzk_lo, by exact_mod_cast hzk_hi⟩
      have hx_hi_n : MaxNorm2 xz.1 ≤ Nat.floor B := by exact_mod_cast hx_hi_r
      have hz_hi_n : MaxNorm2 xz.2 ≤ Nat.floor B := by exact_mod_cast hz_hi_r
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨mem_intBox2_of_maxNorm2_le hx_hi_n,
          mem_intBox2_of_maxNorm2_le hz_hi_n⟩,
          hcx, hcz, hnsq, by exact_mod_cast hz_cut_r, by exact_mod_cast hx_cut_r, hdvd⟩
  rw [hunion, Finset.sum_biUnion hdisj]

lemma measurableSet_contDyadXZBox (X_lo X_hi Z_lo Z_hi : ℕ) :
    MeasurableSet (contDyadXZBox X_lo X_hi Z_lo Z_hi) := by
  have hcont_norm1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => realNorm2 p.1 :=
    ((continuous_fst.comp continuous_fst).abs.max (continuous_snd.comp continuous_fst).abs)
  have hcont_norm2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => realNorm2 p.2 :=
    ((continuous_fst.comp continuous_snd).abs.max (continuous_snd.comp continuous_snd).abs)
  unfold contDyadXZBox
  exact (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).measurableSet.inter
    ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).measurableSet.inter
      ((isOpen_lt continuous_const hcont_norm1).measurableSet.inter
        ((isClosed_le hcont_norm1 continuous_const).measurableSet.inter
          ((isOpen_lt continuous_const hcont_norm2).measurableSet.inter
            (isClosed_le hcont_norm2 continuous_const).measurableSet))))

lemma biUnion_contDyadXZBox_eq_shavedXZDomain {B : ℝ} (hB : Real.exp 32 ≤ B) :
    (⋃ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
      contDyadXZBox (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
        (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1))) = shavedXZDomain B := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_product]
  unfold contDyadXZBox shavedXZDomain
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨⟨j, k⟩, ⟨hj, hk⟩, hp12, hp22, hxj_lo, hxj_hi, hzk_lo, hzk_hi⟩
    obtain ⟨hx_lo, hx_hi⟩ := (dyadPt_Partition_real (X_cut_ge_one_hyp hB)).mpr
      ⟨j, hj, hxj_lo, hxj_hi⟩
    obtain ⟨hz_lo, hz_hi⟩ := (dyadPt_Partition_real (Z_cut_ge_one_hyp hB)).mpr
      ⟨k, hk, hzk_lo, hzk_hi⟩
    exact ⟨hp12, hp22, hx_lo, hx_hi, hz_lo, hz_hi⟩
  · rintro ⟨hp12, hp22, hx_lo, hx_hi, hz_lo, hz_hi⟩
    obtain ⟨j, hj, hxj_lo, hxj_hi⟩ :=
      (dyadPt_Partition_real (X_cut_ge_one_hyp hB)).mp ⟨hx_lo, hx_hi⟩
    obtain ⟨k, hk, hzk_lo, hzk_hi⟩ :=
      (dyadPt_Partition_real (Z_cut_ge_one_hyp hB)).mp ⟨hz_lo, hz_hi⟩
    exact ⟨(j, k), ⟨hj, hk⟩, hp12, hp22, hxj_lo, hxj_hi, hzk_lo, hzk_hi⟩

/-- Exact continuous dyadic partition of `shavedXZDomain B`. -/
lemma setIntegral_shavedXZDomain_eq_sum_dyad {B : ℝ} (hB : Real.exp 32 ≤ B)
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hInt : IntegrableOn F (shavedXZDomain B) volume) :
    (∫ p in shavedXZDomain B, F p) =
      ∑ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
        ∫ p in contDyadXZBox
          (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
          (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)), F p := by
  let Grid := Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B)
  let Box (jk : ℕ × ℕ) :=
    contDyadXZBox (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
      (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1))
  have hunion : (⋃ jk ∈ Grid, Box jk) = shavedXZDomain B :=
    biUnion_contDyadXZBox_eq_shavedXZDomain hB
  have hdisj : Set.PairwiseDisjoint (Grid : Set (ℕ × ℕ)) Box := by
    intro jk₁ _ jk₂ _ hne
    change Disjoint (Box jk₁) (Box jk₂)
    rw [Set.disjoint_left]
    intro p h1 h2
    by_cases hjeq : jk₁.1 = jk₂.1
    · have hkne : jk₁.2 ≠ jk₂.2 := fun hk => hne (Prod.ext hjeq hk)
      exact dyadPt_disjoint_real (Nat.floor B) (Z_cut B) hkne
        ⟨h1.2.2.2.2.1, h1.2.2.2.2.2⟩ ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩
    · exact dyadPt_disjoint_real (Nat.floor B) (X_cut B) hjeq
        ⟨h1.2.2.1, h1.2.2.2.1⟩ ⟨h2.2.2.1, h2.2.2.2.1⟩
  rw [← hunion] at hInt ⊢
  exact MeasureTheory.integral_biUnion_finset Grid
    (fun jk _ => measurableSet_contDyadXZBox _ _ _ _) hdisj
    (fun jk hjk => hInt.mono_set (Set.subset_biUnion_of_mem hjk))

/-- Upper summation cutoff `⌊√(2 X_hi² Z_hi / M₀)⌋` for both Dirichlet hyperbola branches. -/
def hypNMax (X_hi Z_hi M₀ : ℕ) : ℕ :=
  Nat.sqrt ((2 * X_hi ^ 2 * Z_hi) / M₀)

/-- Branch 1 (`M₀ e₁² ≤ |sQuad z x|`, scale `E = d'_y e₁`, modulus `m = M₀ e₁`) on a dyadic box. -/
def discHypBranch1 (B : ℝ) (X_lo X_hi Z_lo Z_hi k g : ℕ) : ℝ :=
  ∑ e₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
    (1 / (k : ℝ)) *
      ∑ xz ∈ (discDyadXZPairs X_lo X_hi Z_lo Z_hi (hypM0 k g * e₁)).filter
        (fun xz => hypM0 k g * e₁ ^ 2 ≤ (sQuad xz.2 xz.1).natAbs),
        normShavedYArea B (Nat.floor B : ℝ) ((dyPrime k g * e₁ : ℕ) : ℝ)
          (intCast2 xz.1) (intCast2 xz.2)

/-- Branch 2 (`M₀ q₁ (q₁ + 1) ≤ |sQuad z x|`, scale `E = |sQuad z x| / (k q₁)`, modulus `m = M₀ q₁`)
on a dyadic box. -/
def discHypBranch2 (B : ℝ) (X_lo X_hi Z_lo Z_hi k g : ℕ) : ℝ :=
  ∑ q₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
    (1 / (k : ℝ)) *
      ∑ xz ∈ (discDyadXZPairs X_lo X_hi Z_lo Z_hi (hypM0 k g * q₁)).filter
        (fun xz => hypM0 k g * q₁ * (q₁ + 1) ≤ (sQuad xz.2 xz.1).natAbs),
        normShavedYArea B (Nat.floor B : ℝ)
          (|sQuadReal (intCast2 xz.2) (intCast2 xz.1)| / ((k * q₁ : ℕ) : ℝ))
          (intCast2 xz.1) (intCast2 xz.2)

private lemma sQuad_pos_and_le_of_mem_discDyadXZPairs
    {X_lo X_hi Z_lo Z_hi m : ℕ} {xz : (ℤ × ℤ) × (ℤ × ℤ)}
    (h : xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi m) :
    1 ≤ (sQuad xz.2 xz.1).natAbs ∧ (sQuad xz.2 xz.1).natAbs ≤ 2 * X_hi ^ 2 * Z_hi := by
  obtain ⟨_, hcx, _, hnsq, _, hx_hi, _, hz_hi, _⟩ := Finset.mem_filter.mp h
  have hx_ne : xz.1 ≠ (0, 0) := fun h0 => by
    have h1 := hcx.1; rw [h0] at h1; simp [Int.gcd] at h1
  have hne0 : sQuad xz.2 xz.1 ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_ne hnsq
  refine ⟨Int.natAbs_pos.mpr hne0, ?_⟩
  unfold sQuad
  calc (xz.2.2 * xz.1.1 ^ 2 - xz.2.1 * xz.1.2 ^ 2).natAbs
      ≤ (xz.2.2 * xz.1.1 ^ 2).natAbs + (xz.2.1 * xz.1.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
    _ = xz.2.2.natAbs * xz.1.1.natAbs ^ 2 + xz.2.1.natAbs * xz.1.2.natAbs ^ 2 := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ MaxNorm2 xz.2 * (MaxNorm2 xz.1) ^ 2 + MaxNorm2 xz.2 * (MaxNorm2 xz.1) ^ 2 :=
        Nat.add_le_add
          (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (le_max_left _ _) 2))
          (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (le_max_right _ _) 2))
    _ ≤ Z_hi * X_hi ^ 2 + Z_hi * X_hi ^ 2 :=
        Nat.add_le_add
          (Nat.mul_le_mul hz_hi (Nat.pow_le_pow_left hx_hi 2))
          (Nat.mul_le_mul hz_hi (Nat.pow_le_pow_left hx_hi 2))
    _ = 2 * X_hi ^ 2 * Z_hi := by ring

private lemma pointwise_hyperbola_split {B : ℝ} {X_hi Z_hi k g : ℕ}
    (hk : 1 ≤ k) (hg : 1 ≤ g) {x z : ℤ × ℤ}
    (hS_pos : 1 ≤ (sQuad z x).natAbs) (hS_hi : (sQuad z x).natAbs ≤ 2 * X_hi ^ 2 * Z_hi)
    {E_cap : ℕ} (hcap : 2 * X_hi ^ 2 * Z_hi ≤ E_cap) :
    (∑ e ∈ Finset.Icc 1 E_cap,
      if g ∣ e * k ∧ ((e * k : ℕ) : ℤ) ∣ sQuad z x then
        shavedYArea B (Nat.floor B : ℝ) e x z / ((e * k : ℕ) : ℝ)
      else 0) =
    (∑ e₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
      if ((hypM0 k g * e₁ : ℕ) : ℤ) ∣ sQuad z x ∧
          hypM0 k g * e₁ ^ 2 ≤ (sQuad z x).natAbs then
        (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ) ((dyPrime k g * e₁ : ℕ) : ℝ)
          (intCast2 x) (intCast2 z)
      else 0) +
    (∑ q₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
      if ((hypM0 k g * q₁ : ℕ) : ℤ) ∣ sQuad z x ∧
          hypM0 k g * q₁ * (q₁ + 1) ≤ (sQuad z x).natAbs then
        (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ)
          (|sQuadReal (intCast2 z) (intCast2 x)| / ((k * q₁ : ℕ) : ℝ))
          (intCast2 x) (intCast2 z)
      else 0) := by
  let S := (sQuad z x).natAbs
  let d' := dyPrime k g
  let M₀ := hypM0 k g
  let N_max := hypNMax X_hi Z_hi M₀
  have hd'_pos : 1 ≤ d' := dyPrime_pos hk hg
  have hM₀_pos : 1 ≤ M₀ := hypM0_pos hk hg
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdvd_iff : ∀ m : ℕ, ((m : ℤ) ∣ sQuad z x) ↔ m ∣ S := fun m =>
    Int.natCast_dvd
  -- Rewrite LHS as a sum over `e₁ ∈ S.divisors` with `M₀ * e₁ ∣ S`:
  let AllE1 := S.divisors.filter fun e₁ => M₀ * e₁ ∣ S
  have hlhs_eq :
      (∑ e ∈ Finset.Icc 1 E_cap,
        if g ∣ e * k ∧ ((e * k : ℕ) : ℤ) ∣ sQuad z x then
          shavedYArea B (Nat.floor B : ℝ) e x z / ((e * k : ℕ) : ℝ)
        else 0) =
      ∑ e₁ ∈ AllE1,
        (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ) ((d' * e₁ : ℕ) : ℝ)
          (intCast2 x) (intCast2 z) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ => e / d') ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨_, hg_ek, hek_z⟩ := Finset.mem_filter.mp he
      have hd'_e : d' ∣ e := (dvd_mul_iff_dyPrime_dvd hk hg).mp hg_ek
      have hek_S : e * k ∣ S := (hdvd_iff (e * k)).mp hek_z
      have he_eq : d' * (e / d') = e := Nat.mul_div_cancel' hd'_e
      have hM_dvd : M₀ * (e / d') ∣ S := by
        have : M₀ * (e / d') = e * k := by
          dsimp [M₀, hypM0]; calc (d' * k) * (e / d') = (d' * (e / d')) * k := by ring
            _ = e * k := by rw [he_eq]
        rwa [this]
      have he1_dvd : e / d' ∣ S := dvd_trans (dvd_mul_left (e / d') M₀) hM_dvd
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he1_dvd, (Nat.pos_iff_ne_zero.mp hS_pos)⟩, hM_dvd⟩
    · intro a₁ h₁ a₂ h₂ heq
      have hd₁ : d' ∣ a₁ := (dvd_mul_iff_dyPrime_dvd hk hg).mp (Finset.mem_filter.mp h₁).2.1
      have hd₂ : d' ∣ a₂ := (dvd_mul_iff_dyPrime_dvd hk hg).mp (Finset.mem_filter.mp h₂).2.1
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
    · intro e₁ he₁
      obtain ⟨he₁_div, hM_dvd⟩ := Finset.mem_filter.mp he₁
      have he₁_pos : 1 ≤ e₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he₁_div).1 hS_pos
      let e := d' * e₁
      have he_pos : 1 ≤ e := Nat.mul_pos hd'_pos he₁_pos
      have hek_eq : e * k = M₀ * e₁ := by dsimp [e, M₀, hypM0]; ring
      have he_cap : e ≤ E_cap := by
        have h1 : e ≤ e * k := Nat.le_mul_of_pos_right e hk
        have h2 : e * k ≤ S := Nat.le_of_dvd hS_pos (hek_eq ▸ hM_dvd)
        exact h1.trans (h2.trans (hS_hi.trans hcap))
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_cap⟩,
        (dvd_mul_iff_dyPrime_dvd hk hg).mpr (dvd_mul_right d' e₁),
        (hdvd_iff (e * k)).mpr (hek_eq ▸ hM_dvd)⟩, Nat.mul_div_cancel_left e₁ hd'_pos⟩
    · intro e he
      obtain ⟨he_icc, hg_ek, _⟩ := Finset.mem_filter.mp he
      have hd'_e : d' ∣ e := (dvd_mul_iff_dyPrime_dvd hk hg).mp hg_ek
      have he_eq : d' * (e / d') = e := Nat.mul_div_cancel' hd'_e
      have he_pos_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp he_icc).1
      rw [he_eq]
      unfold normShavedYArea
      simp only [he_pos_r, ↓reduceIte, ← contShavedYArea_intCast2]
      push_cast
      field_simp [he_pos_r.ne', hk_r.ne']
  rw [hlhs_eq]
  -- Split `AllE1` into `M₀ * e₁^2 ≤ S` and `¬ (M₀ * e₁^2 ≤ S)`:
  let B1 := AllE1.filter fun e₁ => M₀ * e₁ ^ 2 ≤ S
  let B2 := AllE1.filter fun e₁ => ¬ (M₀ * e₁ ^ 2 ≤ S)
  have hsplit_sum :
      (∑ e₁ ∈ AllE1,
        (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ) ((d' * e₁ : ℕ) : ℝ)
          (intCast2 x) (intCast2 z)) =
      (∑ e₁ ∈ B1,
        (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ) ((d' * e₁ : ℕ) : ℝ)
          (intCast2 x) (intCast2 z)) +
      (∑ e₁ ∈ B2,
        (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ) ((d' * e₁ : ℕ) : ℝ)
          (intCast2 x) (intCast2 z)) :=
    (Finset.sum_filter_add_sum_filter_not AllE1 (fun e₁ => M₀ * e₁ ^ 2 ≤ S) _).symm
  rw [hsplit_sum]
  congr 1
  · -- Branch 1 identification:
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e₁
    simp only [B1, AllE1, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, hdvd_iff]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hM_dvd⟩, hsq⟩
      have he1_pos : 1 ≤ e₁ :=
        Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left e₁ M₀) hM_dvd) hS_pos
      have he1_max : e₁ ≤ N_max := by
        have h1 : e₁ * e₁ ≤ (2 * X_hi ^ 2 * Z_hi) / M₀ :=
          (Nat.le_div_iff_mul_le hM₀_pos).mpr (by rw [mul_comm, ← sq]; exact hsq.trans hS_hi)
        exact Nat.le_sqrt.mpr h1
      exact ⟨⟨he1_pos, he1_max⟩, hM_dvd, hsq⟩
    · rintro ⟨⟨_, _⟩, hM_dvd, hsq⟩
      exact ⟨⟨⟨dvd_trans (dvd_mul_left e₁ M₀) hM_dvd, (Nat.pos_iff_ne_zero.mp hS_pos)⟩, hM_dvd⟩, hsq⟩
  · -- Branch 2 bijection `e₁ ↦ q₁ = S / (M₀ * e₁)`:
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e₁ _ => S / (M₀ * e₁)) ?_ ?_ ?_ ?_
    · intro e₁ he₁
      obtain ⟨hAllE, hgt⟩ := Finset.mem_filter.mp he₁
      have hM_dvd := (Finset.mem_filter.mp hAllE).2
      rw [not_le] at hgt
      let q₁ := S / (M₀ * e₁)
      have hmul_eq : (M₀ * e₁) * q₁ = S := Nat.mul_div_cancel' hM_dvd
      have hMq_dvd : M₀ * q₁ ∣ S := ⟨e₁, by linarith only [hmul_eq]⟩
      have hq1_pos : 1 ≤ q₁ := Nat.pos_of_dvd_of_pos
        (dvd_trans (dvd_mul_left q₁ M₀) hMq_dvd) hS_pos
      have hq_lt_e : q₁ < e₁ := by
        by_contra hge
        have : M₀ * e₁ ^ 2 ≤ (M₀ * e₁) * q₁ := by
          rw [sq, mul_assoc]; exact Nat.mul_le_mul_left M₀ (Nat.mul_le_mul_left e₁ (by omega))
        omega
      have hqq1 : M₀ * q₁ * (q₁ + 1) ≤ S := by
        calc M₀ * q₁ * (q₁ + 1) ≤ M₀ * q₁ * e₁ := Nat.mul_le_mul_left _ (by omega)
          _ = (M₀ * e₁) * q₁ := by ring
          _ = S := hmul_eq
      have hq1_max : q₁ ≤ N_max := by
        have h1 : q₁ * q₁ ≤ (2 * X_hi ^ 2 * Z_hi) / M₀ := by
          refine (Nat.le_div_iff_mul_le hM₀_pos).mpr ?_
          have : q₁ * q₁ * M₀ ≤ M₀ * q₁ * (q₁ + 1) := by nlinarith
          exact this.trans (hqq1.trans hS_hi)
        exact Nat.le_sqrt.mpr h1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq1_pos, hq1_max⟩, (hdvd_iff _).mpr hMq_dvd, hqq1⟩
    · intro a₁ h₁ a₂ h₂ heq
      have hm₁ : (M₀ * a₁) * (S / (M₀ * a₁)) = S :=
        Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      have hM2_dvd := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
      have hm₂ : (M₀ * a₂) * (S / (M₀ * a₂)) = S := Nat.mul_div_cancel' hM2_dvd
      have hq_pos : 1 ≤ S / (M₀ * a₂) :=
        Nat.div_pos (Nat.le_of_dvd hS_pos hM2_dvd)
          (Nat.pos_of_dvd_of_pos hM2_dvd hS_pos)
      rw [heq] at hm₁
      have hMa : M₀ * a₁ = M₀ * a₂ := Nat.eq_of_mul_eq_mul_right hq_pos (hm₁.trans hm₂.symm)
      exact Nat.eq_of_mul_eq_mul_left hM₀_pos hMa
    · intro q₁ hq₁
      obtain ⟨hq_icc, hMq_z, hqq1⟩ := Finset.mem_filter.mp hq₁
      have hMq_dvd : M₀ * q₁ ∣ S := (hdvd_iff _).mp hMq_z
      let e₁ := S / (M₀ * q₁)
      have hmul_eq : (M₀ * q₁) * e₁ = S := Nat.mul_div_cancel' hMq_dvd
      have hMe_dvd : M₀ * e₁ ∣ S := ⟨q₁, by linarith only [hmul_eq]⟩
      have hq1_pos : 1 ≤ q₁ := (Finset.mem_Icc.mp hq_icc).1
      have he1_pos : 1 ≤ e₁ :=
        Nat.div_pos (Nat.le_of_dvd hS_pos hMq_dvd) (Nat.mul_pos hM₀_pos hq1_pos)
      have hgt : S < M₀ * e₁ ^ 2 := by
        have hqe : q₁ + 1 ≤ e₁ := by
          apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hM₀_pos hq1_pos)
          change M₀ * q₁ * (q₁ + 1) ≤ S at hqq1
          linarith only [hqq1, hmul_eq]
        calc S = (M₀ * q₁) * e₁ := hmul_eq.symm
          _ < (M₀ * e₁) * e₁ :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hM₀_pos) he1_pos
          _ = M₀ * e₁ ^ 2 := by ring
      refine ⟨e₁, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left e₁ M₀) hMe_dvd, (Nat.pos_iff_ne_zero.mp hS_pos)⟩, hMe_dvd⟩,
          not_le.mpr hgt⟩, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hM₀_pos he1_pos)
      calc (M₀ * e₁) * (S / (M₀ * e₁)) = S := Nat.mul_div_cancel' hMe_dvd
        _ = (M₀ * q₁) * e₁ := hmul_eq.symm
        _ = (M₀ * e₁) * q₁ := by ring
    · intro e₁ he₁
      have hM_dvd : M₀ * e₁ ∣ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
      let q₁ := S / (M₀ * e₁)
      have hmul_eq : (M₀ * e₁) * q₁ = S := Nat.mul_div_cancel' hM_dvd
      have hq1_pos : 1 ≤ q₁ :=
        Nat.div_pos (Nat.le_of_dvd hS_pos hM_dvd) (Nat.pos_of_dvd_of_pos hM_dvd hS_pos)
      have hs_abs_r : |sQuadReal (intCast2 z) (intCast2 x)| = (S : ℝ) := by
        rw [sQuadReal_intCast2]
        dsimp [S]
        rcases Int.natAbs_eq (sQuad z x) with hp | hn
        · conv_lhs => rw [hp]
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        · conv_lhs => rw [hn]
          rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have hE_eq : ((d' * e₁ : ℕ) : ℝ) =
          |sQuadReal (intCast2 z) (intCast2 x)| / ((k * q₁ : ℕ) : ℝ) := by
        rw [hs_abs_r]
        have hkq_pos : (0 : ℝ) < ((k * q₁ : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hk hq1_pos
        rw [eq_div_iff hkq_pos.ne']
        have hnat : (d' * e₁) * (k * q₁) = S := by
          calc (d' * e₁) * (k * q₁) = ((d' * k) * e₁) * q₁ := by ring
            _ = (M₀ * e₁) * q₁ := rfl
            _ = S := hmul_eq
        exact_mod_cast hnat
      rw [hE_eq]

/-- **Dirichlet Hyperbola Decomposition Identity on Every Discrete Dyadic Box**:
Drops the redundant cap `e ≤ ⌊B⌋₊`, expands `ySieveTruncFactor B (e * k)` via `yTotientCoeff`,
and splits the congruence divisor sum into `discHypBranch1` and `discHypBranch2` with **zero**
approximation error. -/
theorem dyad_yTruncArea_sum_eq_hyperbola {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ} (hX_lo : 1 ≤ X_lo) (hZ_lo : 1 ≤ Z_lo)
    (_hX_hi : X_hi ≤ Nat.floor B) (_hZ_hi : Z_hi ≤ Nat.floor B) :
    (∑ e ∈ Finset.Icc 1 (Nat.floor B),
      ∑ k ∈ Finset.Icc 1 (K_mob B),
        (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
          (∑ xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k),
            shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) =
    ∑ k ∈ Finset.Icc 1 (K_mob B),
      ∑ g ∈ Finset.Icc 1 (L_y B),
        (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
          (discHypBranch1 B X_lo X_hi Z_lo Z_hi k g +
           discHypBranch2 B X_lo X_hi Z_lo Z_hi k g) := by
  let Base := discDyadXZPairs X_lo X_hi Z_lo Z_hi 1
  let E_cap := max (Nat.floor B) (2 * X_hi ^ 2 * Z_hi)
  -- Step 1: Extend `e` from `⌊B⌋₊` to `E_cap` using `shavedYArea_eq_zero_of_gt_floor`:
  have hstep1 :
      (∑ e ∈ Finset.Icc 1 (Nat.floor B),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
            (∑ xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k),
              shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) =
      ∑ e ∈ Finset.Icc 1 E_cap,
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
            (∑ xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k),
              shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2) := by
    refine Finset.sum_subset
      (fun e he => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp he).1,
        (Finset.mem_Icc.mp he).2.trans (le_max_left _ _)⟩)
      (fun e he hnot => ?_)
    have he1 := (Finset.mem_Icc.mp he).1
    have he_gt : Nat.floor B < e := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨he1, by omega⟩)
    refine Finset.sum_eq_zero fun k _ => ?_
    have hz : (∑ xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k),
        shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2) = 0 := by
      refine Finset.sum_eq_zero fun xz hxz => ?_
      obtain ⟨_, _, _, _, hx_lo, hx_le, hz_lo, hz_le, _⟩ := Finset.mem_filter.mp hxz
      exact shavedYArea_eq_zero_of_gt_floor hB he_gt (by omega) (by omega)
    rw [hz, mul_zero]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  -- Step 2: Expand `ySieveTruncFactor B (e * k)` and pull `g ∈ Finset.Icc 1 (L_y B)` out:
  have hstep2 :
      (∑ e ∈ Finset.Icc 1 E_cap,
        (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
          (∑ xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k),
            shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) =
      ∑ g ∈ Finset.Icc 1 (L_y B),
        (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
          (∑ xz ∈ Base,
            ∑ e ∈ Finset.Icc 1 E_cap,
              if g ∣ e * k ∧ ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
                shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2 / ((e * k : ℕ) : ℝ)
              else 0) := by
    have he_expand : ∀ e ∈ Finset.Icc 1 E_cap,
        (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
          (∑ xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k),
            shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2) =
        ∑ g ∈ Finset.Icc 1 (L_y B),
          ∑ xz ∈ Base,
            (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              (if g ∣ e * k ∧ ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
                shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2 / ((e * k : ℕ) : ℝ)
              else 0) := by
      intro e he
      have he1 := (Finset.mem_Icc.mp he).1
      have hek1 : 1 ≤ e * k := Nat.mul_pos he1 hk1
      have hek_pos : (0 : ℝ) < ((e * k : ℕ) : ℝ) := by exact_mod_cast hek1
      have hyt : ySieveTruncFactor B (e * k) =
          (1 / ((e * k : ℕ) : ℝ)) *
            ∑ g ∈ Finset.Icc 1 (L_y B), if g ∣ e * k then yTotientCoeff B g else 0 := by
        rw [← mul_ySieveTruncFactor_eq_sum_yTotientCoeff B hek1]
        field_simp [hek_pos.ne']
      have hbase_filt :
          discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k) =
            Base.filter (fun xz => ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1) := by
        ext xz
        simp only [discDyadXZPairs, Base, Finset.mem_filter, Nat.cast_one, one_dvd]
        tauto
      rw [hyt, hbase_filt, Finset.sum_filter]
      have hdiv_ite :
          (∑ xz ∈ Base, if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
            shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2 / ((e * k : ℕ) : ℝ) else 0) =
          (∑ xz ∈ Base, if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
            shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2 else 0) / ((e * k : ℕ) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun xz _ => by split_ifs <;> simp
      rw [show (ArithmeticFunction.moebius k : ℝ) *
            ((1 / ((e * k : ℕ) : ℝ)) *
              ∑ g ∈ Finset.Icc 1 (L_y B), if g ∣ e * k then yTotientCoeff B g else 0) *
            (∑ xz ∈ Base, if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
              shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2 else 0) =
          (∑ g ∈ Finset.Icc 1 (L_y B),
            (ArithmeticFunction.moebius k : ℝ) * (if g ∣ e * k then yTotientCoeff B g else 0)) *
          (∑ xz ∈ Base, if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
            shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2 / ((e * k : ℕ) : ℝ) else 0) by
        rw [← Finset.mul_sum, hdiv_ite]
        ring]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xz _ => ?_
      by_cases hg_dvd : g ∣ e * k <;> simp [hg_dvd]
    rw [Finset.sum_congr rfl he_expand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xz _ => ?_
    rw [Finset.mul_sum]
  rw [hstep2]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg1 := (Finset.mem_Icc.mp hg).1
  congr 1
  -- Step 3: Apply `pointwise_hyperbola_split` at each `xz ∈ Base` and swap sums:
  have hpt : ∀ xz ∈ Base,
      (∑ e ∈ Finset.Icc 1 E_cap,
        if g ∣ e * k ∧ ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
          shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2 / ((e * k : ℕ) : ℝ)
        else 0) =
      (∑ e₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
        if ((hypM0 k g * e₁ : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 ∧
            hypM0 k g * e₁ ^ 2 ≤ (sQuad xz.2 xz.1).natAbs then
          (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ) ((dyPrime k g * e₁ : ℕ) : ℝ)
            (intCast2 xz.1) (intCast2 xz.2)
        else 0) +
      (∑ q₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
        if ((hypM0 k g * q₁ : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 ∧
            hypM0 k g * q₁ * (q₁ + 1) ≤ (sQuad xz.2 xz.1).natAbs then
          (1 / (k : ℝ)) * normShavedYArea B (Nat.floor B : ℝ)
            (|sQuadReal (intCast2 xz.2) (intCast2 xz.1)| / ((k * q₁ : ℕ) : ℝ))
            (intCast2 xz.1) (intCast2 xz.2)
        else 0) := by
    intro xz hxz
    obtain ⟨hS_pos, hS_hi⟩ := sQuad_pos_and_le_of_mem_discDyadXZPairs hxz
    exact pointwise_hyperbola_split hk1 hg1 hS_pos hS_hi (le_max_right _ _)
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    unfold discHypBranch1
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext xz
    simp only [discDyadXZPairs, Base, Finset.mem_filter, Nat.cast_one, one_dvd]
    tauto
  · rw [Finset.sum_comm]
    unfold discHypBranch2
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext xz
    simp only [discDyadXZPairs, Base, Finset.mem_filter, Nat.cast_one, one_dvd]
    tauto

/-! ### Section 3: 2D Gauss–Lagrange Sublattice-to-Integral Comparison -/

/-- Canonical-direction reduction of a Gauss–Lagrange shortest basis vector `u`:
since `F1Int u w = m'`, `d = gcd(u₁, u₂)` divides `m'`, and `u_prim = canonVec2 u` satisfies
`IsCanon2 u_prim`, `‖u‖_∞ = d * ‖u_prim‖_∞`, and `(m' / d) ∣ F1Int v u_prim`. -/
lemma gaussBasis_canonVec_dvd {v u w : ℤ × ℤ} {m' : ℕ} (hm' : 1 ≤ m')
    (hdet : F1Int u w = (m' : ℤ)) (hdvd : (m' : ℤ) ∣ F1Int v u)
    (hu_pos : 1 ≤ MaxNorm2 u) :
    1 ≤ Int.gcd u.1 u.2 ∧
    Int.gcd u.1 u.2 ∣ m' ∧
    1 ≤ m' / Int.gcd u.1 u.2 ∧
    IsCanon2 (canonVec2 u) ∧
    MaxNorm2 u = Int.gcd u.1 u.2 * MaxNorm2 (canonVec2 u) ∧
    (((m' / Int.gcd u.1 u.2 : ℕ) : ℤ) ∣ F1Int v (canonVec2 u)) := by
  have hu_ne : u ≠ (0, 0) := fun h0 => by
    rw [h0] at hu_pos; simp [MaxNorm2] at hu_pos
  obtain ⟨hd1, _, hε_sq, hu_rep, hcan, hnorm, _⟩ := canonVec2_spec hu_ne
  set d := Int.gcd u.1 u.2
  have hd_dvd_m : d ∣ m' := by
    have hd_z : (d : ℤ) ∣ (m' : ℤ) := by
      rw [← hdet]; unfold F1Int
      exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left u.1 u.2) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right u.1 u.2) _)
    exact Int.ofNat_dvd.mp hd_z
  have hq_pos : 1 ≤ m' / d := Nat.div_pos (Nat.le_of_dvd hm' hd_dvd_m) hd1
  have hm_eq : (d : ℤ) * ((m' / d : ℕ) : ℤ) = (m' : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd_dvd_m
  have hF_rep : F1Int v u = (d : ℤ) * (canonSign2 u * F1Int v (canonVec2 u)) := by
    conv_lhs => rw [hu_rep]
    unfold F1Int; dsimp; ring
  rw [← hm_eq, hF_rep] at hdvd
  have hd_ne0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdvd_eps : ((m' / d : ℕ) : ℤ) ∣ canonSign2 u * F1Int v (canonVec2 u) :=
    (mul_dvd_mul_iff_left hd_ne0).mp hdvd
  have hdvd_can : ((m' / d : ℕ) : ℤ) ∣ F1Int v (canonVec2 u) := by
    have hmul := dvd_mul_of_dvd_right hdvd_eps (canonSign2 u)
    have heq : canonSign2 u * (canonSign2 u * F1Int v (canonVec2 u)) =
        (canonSign2 u * canonSign2 u) * F1Int v (canonVec2 u) := by ring
    rw [heq, hε_sq, one_mul] at hmul
    exact hmul
  exact ⟨hd1, hd_dvd_m, hq_pos, hcan, hnorm, hdvd_can⟩

/-- Universal lattice-point count in `intBox2 R \ {(0, 0)}` for any Gauss–Lagrange reduced basis
`(u, w)` of `{ p ∈ ℤ × ℤ | (m' : ℤ) ∣ F1Int v p }`:
`# ≤ 96 R² / m' + 20 R / ‖u‖_∞`. -/
lemma card_sublattice_intBox2_le {v u w : ℤ × ℤ} {m' R : ℕ} (hm' : 1 ≤ m') (_hR : 1 ≤ R)
    (hbas : IsSublatticeBasis v m' u w)
    (hu_pos : 1 ≤ MaxNorm2 u)
    (hu_le_2w : (MaxNorm2 u : ℝ) ≤ 2 * (MaxNorm2 w : ℝ))
    (_hprod_ge : (1 / 2 : ℝ) * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) ≤ (m' : ℝ))
    (hcoerc : ∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 u : ℝ)) (|b| * (MaxNorm2 w : ℝ)) ≤
        realNorm2 (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (a, b))) :
    (((intBox2 R).filter (fun p => 1 ≤ MaxNorm2 p ∧ (m' : ℤ) ∣ F1Int v p)).card : ℝ) ≤
      (96 * (R : ℝ) ^ 2) / (m' : ℝ) + (20 * (R : ℝ)) / (MaxNorm2 u : ℝ) := by
  let S := (intBox2 R).filter fun p => 1 ≤ MaxNorm2 p ∧ (m' : ℤ) ∣ F1Int v p
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hu_pos_r : (0 : ℝ) < (MaxNorm2 u : ℝ) := by exact_mod_cast hu_pos
  have hw_pos : 1 ≤ MaxNorm2 w := by
    by_contra h0; have hw0 : MaxNorm2 w = 0 := by omega
    rw [hw0] at hu_le_2w; push_cast at hu_le_2w; linarith
  have hw_pos_r : (0 : ℝ) < (MaxNorm2 w : ℝ) := by exact_mod_cast hw_pos
  change (S.card : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · -- Nonempty `S` implies `‖u‖_∞ ≤ 4 R`:
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hp₀_box, hp₀_pos, hp₀_dvd⟩ := Finset.mem_filter.mp hp₀
    have hp₀_norm : MaxNorm2 p₀ ≤ R := by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp₀_box
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
      unfold MaxNorm2; omega
    obtain ⟨a₀, b₀, hp₀_eq⟩ := (hbas.1 p₀).mp hp₀_dvd
    have hab_ne : a₀ ≠ 0 ∨ b₀ ≠ 0 := by
      by_contra hboth
      rw [not_or, not_ne_iff, not_ne_iff] at hboth
      rcases hboth with ⟨rfl, rfl⟩
      rw [hp₀_eq] at hp₀_pos
      simp [MaxNorm2] at hp₀_pos
    have hsh_eq : ∀ a b : ℤ,
        realNorm2 (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (a, b)) =
          (MaxNorm2 (a * u.1 + b * w.1, a * u.2 + b * w.2) : ℝ) := by
      intro a b
      rw [← realNorm2_intCast2, shearLin_apply]
      unfold intCast2; dsimp; push_cast; congr 1; ext <;> dsimp <;> ring
    have hu_le_4R : (MaxNorm2 u : ℝ) ≤ 4 * (R : ℝ) := by
      have hc0 := hcoerc a₀ b₀
      rw [hsh_eq] at hc0
      rw [← hp₀_eq] at hc0
      have hp_r : (MaxNorm2 p₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hp₀_norm
      rcases hab_ne with ha0 | hb0
      · have ha1 : (1 : ℝ) ≤ |(a₀ : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
        have h1 : (MaxNorm2 u : ℝ) ≤ |(a₀ : ℝ)| * (MaxNorm2 u : ℝ) :=
          le_mul_of_one_le_left hu_pos_r.le ha1
        have h2 : (1 / 2 : ℝ) * (MaxNorm2 u : ℝ) ≤ (R : ℝ) :=
          (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (by norm_num)).trans
            (hc0.trans hp_r)
        linarith only [h2]
      · have hb1 : (1 : ℝ) ≤ |(b₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hb0
        have h1 : (MaxNorm2 w : ℝ) ≤ |(b₀ : ℝ)| * (MaxNorm2 w : ℝ) :=
          le_mul_of_one_le_left hw_pos_r.le hb1
        have h2 : (1 / 2 : ℝ) * (MaxNorm2 w : ℝ) ≤ (R : ℝ) :=
          (mul_le_mul_of_nonneg_left (h1.trans (le_max_right _ _)) (by norm_num)).trans
            (hc0.trans hp_r)
        linarith only [h2, hu_le_2w]
    -- Parameterize `S` by `(a, b) ∈ [-A_max, A_max] × [-B_max, B_max]`:
    let A_max : ℕ := (2 * R) / MaxNorm2 u
    let B_max : ℕ := (2 * R) / MaxNorm2 w
    let BoxAB : Finset (ℤ × ℤ) :=
      Finset.Icc (-(A_max : ℤ)) (A_max : ℤ) ×ˢ Finset.Icc (-(B_max : ℤ)) (B_max : ℤ)
    let Φ (ab : ℤ × ℤ) : ℤ × ℤ := (ab.1 * u.1 + ab.2 * w.1, ab.1 * u.2 + ab.2 * w.2)
    have hS_sub : S ⊆ BoxAB.image Φ := by
      intro p hp
      obtain ⟨hp_box, _, hp_dvd⟩ := Finset.mem_filter.mp hp
      have hp_norm : MaxNorm2 p ≤ R := by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp_box
        obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
        obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
        unfold MaxNorm2; omega
      obtain ⟨a, b, hp_eq⟩ := (hbas.1 p).mp hp_dvd
      have hcp := hcoerc a b
      rw [hsh_eq, ← hp_eq] at hcp
      have hp_r : (MaxNorm2 p : ℝ) ≤ (R : ℝ) := by exact_mod_cast hp_norm
      have ha_r : |(a : ℝ)| * (MaxNorm2 u : ℝ) ≤ 2 * (R : ℝ) := by
        have := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
          (hcp.trans hp_r)
        linarith
      have hb_r : |(b : ℝ)| * (MaxNorm2 w : ℝ) ≤ 2 * (R : ℝ) := by
        have := (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
          (hcp.trans hp_r)
        linarith
      have ha_nat : a.natAbs ≤ A_max := by
        refine (Nat.le_div_iff_mul_le hu_pos).mpr ?_
        have hr : ((a.natAbs * MaxNorm2 u : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by
          push_cast
          have habs : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
            rcases Int.natAbs_eq a with h | h
            · conv_rhs => rw [h]
              rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            · conv_rhs => rw [h]
              rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          rwa [habs]
        exact_mod_cast hr
      have hb_nat : b.natAbs ≤ B_max := by
        refine (Nat.le_div_iff_mul_le hw_pos).mpr ?_
        have hr : ((b.natAbs * MaxNorm2 w : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by
          push_cast
          have habs : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
            rcases Int.natAbs_eq b with h | h
            · conv_rhs => rw [h]
              rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            · conv_rhs => rw [h]
              rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          rwa [habs]
        exact_mod_cast hr
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
         Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hp_eq.symm⟩
    have hcard_nat : S.card ≤ (2 * A_max + 1) * (2 * B_max + 1) := by
      calc S.card ≤ (BoxAB.image Φ).card := Finset.card_le_card hS_sub
        _ ≤ BoxAB.card := Finset.card_image_le
        _ = (2 * A_max + 1) * (2 * B_max + 1) := by
            dsimp [BoxAB]
            rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
            have h1 : ((A_max : ℤ) + 1 - -(A_max : ℤ)).toNat = 2 * A_max + 1 := by omega
            have h2 : ((B_max : ℤ) + 1 - -(B_max : ℤ)).toNat = 2 * B_max + 1 := by omega
            rw [h1, h2]
    have hcard_r : (S.card : ℝ) ≤ (2 * (A_max : ℝ) + 1) * (2 * (B_max : ℝ) + 1) := by
      have h1 : (S.card : ℝ) ≤ (((2 * A_max + 1) * (2 * B_max + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_nat
      push_cast at h1; exact h1
    have hA_le : (A_max : ℝ) ≤ (2 * (R : ℝ)) / (MaxNorm2 u : ℝ) := by
      rw [le_div_iff₀ hu_pos_r]
      exact_mod_cast Nat.div_mul_le_self (2 * R) (MaxNorm2 u)
    have h2A1_le : 2 * (A_max : ℝ) + 1 ≤ (8 * (R : ℝ)) / (MaxNorm2 u : ℝ) := by
      have h1 : (1 : ℝ) ≤ (4 * (R : ℝ)) / (MaxNorm2 u : ℝ) :=
        (one_le_div hu_pos_r).mpr hu_le_4R
      have h2A : 2 * (A_max : ℝ) ≤ (4 * (R : ℝ)) / (MaxNorm2 u : ℝ) := by
        calc 2 * (A_max : ℝ) ≤ 2 * ((2 * (R : ℝ)) / (MaxNorm2 u : ℝ)) :=
              mul_le_mul_of_nonneg_left hA_le (by norm_num)
          _ = (4 * (R : ℝ)) / (MaxNorm2 u : ℝ) := by ring
      have hsum8 : (4 * (R : ℝ)) / (MaxNorm2 u : ℝ) + (4 * (R : ℝ)) / (MaxNorm2 u : ℝ) =
          (8 * (R : ℝ)) / (MaxNorm2 u : ℝ) := by ring
      linarith only [h2A, h1, hsum8]
    by_cases hB0 : B_max = 0
    · rw [hB0, Nat.cast_zero, mul_zero, zero_add, mul_one] at hcard_r
      have hnn1 : 0 ≤ (96 * (R : ℝ) ^ 2) / (m' : ℝ) := by positivity
      have h8_20 : (8 * (R : ℝ)) / (MaxNorm2 u : ℝ) ≤ (20 * (R : ℝ)) / (MaxNorm2 u : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [(Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ))])
          hu_pos_r.le
      linarith only [hcard_r, h2A1_le, hnn1, h8_20]
    · have hB1 : (1 : ℝ) ≤ (B_max : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hB0)
      have hB_le : (B_max : ℝ) ≤ (2 * (R : ℝ)) / (MaxNorm2 w : ℝ) := by
        rw [le_div_iff₀ hw_pos_r]
        exact_mod_cast Nat.div_mul_le_self (2 * R) (MaxNorm2 w)
      have h2B1_le : 2 * (B_max : ℝ) + 1 ≤ (6 * (R : ℝ)) / (MaxNorm2 w : ℝ) := by
        have h3 : 2 * (B_max : ℝ) + 1 ≤ 3 * (B_max : ℝ) := by linarith only [hB1]
        have h6 : 3 * ((2 * (R : ℝ)) / (MaxNorm2 w : ℝ)) = (6 * (R : ℝ)) / (MaxNorm2 w : ℝ) := by ring
        linarith only [h3, hB_le, h6]
      have hprod_le :
          ((8 * (R : ℝ)) / (MaxNorm2 u : ℝ)) * ((6 * (R : ℝ)) / (MaxNorm2 w : ℝ)) ≤
            (96 * (R : ℝ) ^ 2) / (m' : ℝ) := by
        have h1 : ((8 * (R : ℝ)) / (MaxNorm2 u : ℝ)) * ((6 * (R : ℝ)) / (MaxNorm2 w : ℝ)) =
            (96 * (R : ℝ) ^ 2) / (2 * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ)) := by
          field_simp [hu_pos_r.ne', hw_pos_r.ne']; ring
        rw [h1]
        have h2uw_ge : (m' : ℝ) ≤ 2 * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) := by
          have hnat : m' ≤ 2 * MaxNorm2 u * MaxNorm2 w := by
            rw [← hbas.2]; unfold F1Int
            calc (u.1 * w.2 - u.2 * w.1).natAbs
                ≤ (u.1 * w.2).natAbs + (u.2 * w.1).natAbs := Int.natAbs_sub_le _ _
              _ = u.1.natAbs * w.2.natAbs + u.2.natAbs * w.1.natAbs := by simp [Int.natAbs_mul]
              _ ≤ MaxNorm2 u * MaxNorm2 w + MaxNorm2 u * MaxNorm2 w :=
                  Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
                    (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
              _ = 2 * MaxNorm2 u * MaxNorm2 w := by ring
          exact_mod_cast hnat
        exact div_le_div_of_nonneg_left (by positivity) hm'_pos h2uw_ge
      have hmul := mul_le_mul h2A1_le h2B1_le (by positivity) (by positivity)
      have hnn2 : 0 ≤ (20 * (R : ℝ)) / (MaxNorm2 u : ℝ) := by positivity
      linarith only [hcard_r, hmul, hprod_le, hnn2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Uniform upper bound `normShavedYArea B H E ξ ζ ≤ 64 H log B / (‖ξ‖_∞² ‖ζ‖_∞²)`,
valid for **all** `E : ℝ`. -/
lemma normShavedYArea_le_div {B H : ℝ} (hB : Real.exp 32 ≤ B)
    (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B) (E : ℝ)
    {ξ ζ : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ) :
    normShavedYArea B H E ξ ζ ≤
      (64 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  unfold normShavedYArea
  by_cases hE : 0 < E
  · simp only [hE, ↓reduceIte]
    have hL : 32 ≤ Real.log B := by
      rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
    have hKw_ge1 : (1 : ℝ) ≤ (K_w B : ℝ) := by
      unfold K_w
      exact_mod_cast Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B))
    have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) := by
      unfold K_diag
      exact_mod_cast Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B))
    have hZ1 : 1 ≤ realNorm2 ζ := by linarith
    have hv := volume_real_contParamYSet_le hB hE hξ hZ1
      (le_mul_of_one_le_left (by positivity) hKd_ge1)
      (le_mul_of_one_le_left hE.le hKw_ge1)
      hH_pos (by linarith : H ≤ 16 * B)
    calc contShavedYArea B H E ξ ζ / E
        ≤ ((64 * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2)) / E :=
          div_le_div_of_nonneg_right hv hE.le
      _ = (64 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
          field_simp [hE.ne']
  · simp only [hE, ↓reduceIte]
    have hL : 32 ≤ Real.log B := by
      rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
    positivity

/-- Scale-normalized `(ζ, E)` perturbation bound for `normShavedYArea`. -/
lemma abs_normShavedYArea_sub_of_zeta_perturb {B H E E' δ_z S_min ε : ℝ}
    (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B)
    (hE : 1 ≤ E) (hS_pos : 0 < S_min)
    {ξ ζ ζ' : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ)
    (hs_ge : S_min ≤ |sQuadReal ζ ξ|)
    (hδ_nn : 0 ≤ δ_z) (hζ_diff : realNorm2 (ζ' - ζ) ≤ δ_z)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16)
    (hδ_z : δ_z ≤ (ε / 16) * realNorm2 ζ)
    (hδ_S : ((realNorm2 ξ) ^ 2 * δ_z) / S_min ≤ ε / 64)
    (hE_diff : |E' - E| ≤ (ε / 4) * E) :
    |normShavedYArea B H E' ξ ζ' - normShavedYArea B H E ξ ζ| ≤
      (8000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hE'_ge : (3 / 4 : ℝ) * E ≤ E' := by
    have := (abs_le.mp hE_diff).1; nlinarith only [this, hε_hi, hE_pos]
  have hE'_pos : 0 < E' := lt_of_lt_of_le (by positivity) hE'_ge
  have hcont := abs_contShavedYArea_sub_of_zeta_perturb hB hH_pos hH_hi hE hS_pos
    hξ hζ hs_ge hδ_nn hζ_diff hε_pos hε_hi hδ_z hδ_S hE_diff
  have hnorm_E := normShavedYArea_le_div hB hH_pos hH_hi E hξ hζ
  let A := contShavedYArea B H E ξ ζ
  let A' := contShavedYArea B H E' ξ ζ'
  have hA_div : A / E ≤ (64 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
    unfold normShavedYArea at hnorm_E
    simp only [hE_pos, ↓reduceIte] at hnorm_E
    exact hnorm_E
  have hA_nn : 0 ≤ A / E := div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE_pos.le
  unfold normShavedYArea
  simp only [hE_pos, hE'_pos, ↓reduceIte]
  have hdecomp : A' / E' - A / E = (A' - A) / E' + ((E - E') / E') * (A / E) := by
    field_simp [hE_pos.ne', hE'_pos.ne']; ring
  rw [hdecomp]
  have ht1 : |(A' - A) / E'| ≤
      (7000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
    rw [abs_div, abs_of_pos hE'_pos]
    calc |A' - A| / E'
        ≤ ((5000 * ε * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2)) /
            ((3 / 4 : ℝ) * E) :=
          div_le_div₀ (by positivity) hcont (by positivity) hE'_ge
      _ = ((20000 / 3 : ℝ) * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
          field_simp [hE_pos.ne']; ring
      _ ≤ (7000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ ε * H * Real.log B := by positivity
          linarith only [this]
  have ht2 : |((E - E') / E') * (A / E)| ≤
      (1000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos hE'_pos, abs_sub_comm, abs_of_nonneg hA_nn]
    have hrat : |E' - E| / E' ≤ ε / 3 := by
      calc |E' - E| / E' ≤ ((ε / 4) * E) / ((3 / 4 : ℝ) * E) :=
            div_le_div₀ (by positivity) hE_diff (by positivity) hE'_ge
        _ = ε / 3 := by field_simp [hE_pos.ne']
    calc (|E' - E| / E') * (A / E)
        ≤ (ε / 3) * ((64 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2)) :=
          mul_le_mul hrat hA_div hA_nn (by positivity)
      _ ≤ (1000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ ε * H * Real.log B := by positivity
          linarith only [this]
  calc |(A' - A) / E' + ((E - E') / E') * (A / E)|
      ≤ |(A' - A) / E'| + |((E - E') / E') * (A / E)| := abs_add_le _ _
    _ ≤ (7000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
          (1000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
        add_le_add ht1 ht2
    _ = (8000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by ring

/-- Scale-normalized `(ξ, E)` perturbation bound for `normShavedYArea`. -/
lemma abs_normShavedYArea_sub_of_xi_perturb {B H E E' δ_x W S_min ε : ℝ}
    (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B)
    (hE : 1 ≤ E) (hW_pos : 0 < W) (hS_pos : 0 < S_min)
    {ξ ξ' ζ : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ)
    (hW_le : W ≤ realNorm2 ξ) (hs_ge : S_min ≤ |sQuadReal ζ ξ|)
    (hξ_diff : realNorm2 (ξ' - ξ) ≤ δ_x)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16)
    (hδ_W : δ_x ≤ (ε / 16) * W)
    (hδ_S : (realNorm2 ξ * realNorm2 ζ * δ_x) / S_min ≤ ε / 64)
    (hE_diff : |E' - E| ≤ (ε / 8) * E) :
    |normShavedYArea B H E' ξ' ζ - normShavedYArea B H E ξ ζ| ≤
      (9000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
        (64 * W * H) / (realNorm2 ξ * realNorm2 ζ * S_min) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hE'_ge : (3 / 4 : ℝ) * E ≤ E' := by
    have := (abs_le.mp hE_diff).1; nlinarith only [this, hε_hi, hE_pos]
  have hE'_pos : 0 < E' := lt_of_lt_of_le (by positivity) hE'_ge
  have hcont := abs_contShavedYArea_sub_of_xi_perturb hB hH_pos hH_hi hE hW_pos hS_pos
    hξ hζ hW_le hs_ge hξ_diff hε_pos hε_hi hδ_W hδ_S hE_diff
  have hnorm_E := normShavedYArea_le_div hB hH_pos hH_hi E hξ hζ
  let A := contShavedYArea B H E ξ ζ
  let A' := contShavedYArea B H E' ξ' ζ
  have hA_div : A / E ≤ (64 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
    unfold normShavedYArea at hnorm_E
    simp only [hE_pos, ↓reduceIte] at hnorm_E
    exact hnorm_E
  have hA_nn : 0 ≤ A / E := div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE_pos.le
  unfold normShavedYArea
  simp only [hE_pos, hE'_pos, ↓reduceIte]
  have hdecomp : A' / E' - A / E = (A' - A) / E' + ((E - E') / E') * (A / E) := by
    field_simp [hE_pos.ne', hE'_pos.ne']; ring
  rw [hdecomp]
  have ht1 : |(A' - A) / E'| ≤
      (8000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
        (64 * W * H) / (realNorm2 ξ * realNorm2 ζ * S_min) := by
    rw [abs_div, abs_of_pos hE'_pos]
    calc |A' - A| / E'
        ≤ (((6000 * ε * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2)) +
            ((32 * W * E * H) / (realNorm2 ξ * realNorm2 ζ * S_min))) / ((3 / 4 : ℝ) * E) :=
          div_le_div₀ (by positivity) hcont (by positivity) hE'_ge
      _ = (8000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
            ((128 / 3 : ℝ) * W * H) / (realNorm2 ξ * realNorm2 ζ * S_min) := by
          field_simp [hE_pos.ne']; ring
      _ ≤ (8000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
            (64 * W * H) / (realNorm2 ξ * realNorm2 ζ * S_min) := by
          refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
          have : 0 ≤ W * H := by positivity
          linarith only [this]
  have ht2 : |((E - E') / E') * (A / E)| ≤
      (1000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos hE'_pos, abs_sub_comm, abs_of_nonneg hA_nn]
    have hrat : |E' - E| / E' ≤ ε / 6 := by
      calc |E' - E| / E' ≤ ((ε / 8) * E) / ((3 / 4 : ℝ) * E) :=
            div_le_div₀ (by positivity) hE_diff (by positivity) hE'_ge
        _ = ε / 6 := by field_simp [hE_pos.ne']; ring
    calc (|E' - E| / E') * (A / E)
        ≤ (ε / 6) * ((64 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2)) :=
          mul_le_mul hrat hA_div hA_nn (by positivity)
      _ ≤ (1000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ ε * H * Real.log B := by positivity
          linarith only [this]
  calc |(A' - A) / E' + ((E - E') / E') * (A / E)|
      ≤ |(A' - A) / E'| + |((E - E') / E') * (A / E)| := abs_add_le _ _
    _ ≤ ((8000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
          (64 * W * H) / (realNorm2 ξ * realNorm2 ζ * S_min)) +
          (1000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
        add_le_add ht1 ht2
    _ = (9000 * ε * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
          (64 * W * H) / (realNorm2 ξ * realNorm2 ζ * S_min) := by ring

/-- 2D Lebesgue area bound for a linear `sQuadReal ζ ξ ∈ [A - Δ, A + Δ]` strip in `ζ` at fixed `ξ`
(`realNorm2 ξ ≥ X_lo > 0`): area `≤ 4 * R_z * Δ / X_lo²`. -/
lemma volume_real_linear_sQuad_strip_le {X_lo R_z A Δ : ℝ}
    (hX : 0 < X_lo) (hR : 0 ≤ R_z) (hΔ : 0 ≤ Δ)
    {ξ : ℝ × ℝ} (hξ : X_lo ≤ realNorm2 ξ) :
    MeasureTheory.volume.real
      { ζ : ℝ × ℝ | realNorm2 ζ ≤ R_z ∧ |sQuadReal ζ ξ - A| ≤ Δ } ≤
      (4 * R_z * Δ) / (X_lo ^ 2) := by
  have hmax : X_lo ≤ |ξ.1| ∨ X_lo ≤ |ξ.2| := by
    rcases max_choice |ξ.1| |ξ.2| with h1 | h2
    · left; unfold realNorm2 at hξ; rwa [h1] at hξ
    · right; unfold realNorm2 at hξ; rwa [h2] at hξ
  rcases hmax with hξ1 | hξ2
  · have hsq : X_lo ^ 2 ≤ ξ.1 ^ 2 := by
      have := pow_le_pow_left₀ hX.le hξ1 2; rwa [sq_abs] at this
    have hdet_pos : 0 < 1 * (ξ.1 ^ 2) - (-(ξ.2 ^ 2)) * 0 := by nlinarith only [hsq, hX]
    let T := shearLin 1 (-(ξ.2 ^ 2)) 0 (ξ.1 ^ 2)
    let Box := Set.Icc (-R_z) R_z ×ˢ Set.Icc (A - Δ) (A + Δ)
    have hsub : { ζ : ℝ × ℝ | realNorm2 ζ ≤ R_z ∧ |sQuadReal ζ ξ - A| ≤ Δ } ⊆ T ⁻¹' Box := by
      rintro ζ ⟨hnorm, hs⟩
      dsimp [T, Box]
      rw [Set.mem_preimage, shearLin_apply]
      have h1 : |ζ.1| ≤ R_z := (le_max_left _ _).trans hnorm
      have hs_eq : -(ξ.2 ^ 2) * ζ.1 + ξ.1 ^ 2 * ζ.2 = sQuadReal ζ ξ := by unfold sQuadReal; ring
      rw [one_mul, zero_mul, add_zero, hs_eq]
      obtain ⟨hsa, hsb⟩ := abs_le.mp hs
      exact ⟨abs_le.mp h1, ⟨by linarith, by linarith⟩⟩
    have hfin : volume (T ⁻¹' Box) ≠ ⊤ := by
      rw [volume_preimage_shearLin hdet_pos.ne']
      have hb : volume Box ≠ ⊤ := by
        dsimp [Box]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
    have hvb : MeasureTheory.volume.real Box = (2 * R_z) * (2 * Δ) := by
      dsimp [Box]
      rw [MeasureTheory.measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
        ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
      ring
    calc MeasureTheory.volume.real
            { ζ : ℝ × ℝ | realNorm2 ζ ≤ R_z ∧ |sQuadReal ζ ξ - A| ≤ Δ }
        ≤ MeasureTheory.volume.real (T ⁻¹' Box) := MeasureTheory.measureReal_mono hsub hfin
      _ = (1 / (1 * (ξ.1 ^ 2) - (-(ξ.2 ^ 2)) * 0)) * MeasureTheory.volume.real Box :=
          volume_real_preimage_shearLin hdet_pos Box
      _ = (4 * R_z * Δ) / (ξ.1 ^ 2) := by rw [hvb]; ring
      _ ≤ (4 * R_z * Δ) / (X_lo ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hX 2) hsq
  · have hsq : X_lo ^ 2 ≤ ξ.2 ^ 2 := by
      have := pow_le_pow_left₀ hX.le hξ2 2; rwa [sq_abs] at this
    have hdet_pos : 0 < (ξ.2 ^ 2) * 1 - 0 * (-(ξ.1 ^ 2)) := by nlinarith only [hsq, hX]
    let T := shearLin (ξ.2 ^ 2) 0 (-(ξ.1 ^ 2)) 1
    let Box := Set.Icc (-A - Δ) (-A + Δ) ×ˢ Set.Icc (-R_z) R_z
    have hsub : { ζ : ℝ × ℝ | realNorm2 ζ ≤ R_z ∧ |sQuadReal ζ ξ - A| ≤ Δ } ⊆ T ⁻¹' Box := by
      rintro ζ ⟨hnorm, hs⟩
      dsimp [T, Box]
      rw [Set.mem_preimage, shearLin_apply]
      have h2 : |ζ.2| ≤ R_z := (le_max_right _ _).trans hnorm
      have hs_eq : (ξ.2 ^ 2) * ζ.1 + (-(ξ.1 ^ 2)) * ζ.2 = -sQuadReal ζ ξ := by
        unfold sQuadReal; ring
      rw [zero_mul, one_mul, zero_add, hs_eq]
      obtain ⟨hsa, hsb⟩ := abs_le.mp hs
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h2⟩
    have hfin : volume (T ⁻¹' Box) ≠ ⊤ := by
      rw [volume_preimage_shearLin hdet_pos.ne']
      have hb : volume Box ≠ ⊤ := by
        dsimp [Box]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
    have hvb : MeasureTheory.volume.real Box = (2 * Δ) * (2 * R_z) := by
      dsimp [Box]
      rw [MeasureTheory.measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
        ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
      ring
    calc MeasureTheory.volume.real
            { ζ : ℝ × ℝ | realNorm2 ζ ≤ R_z ∧ |sQuadReal ζ ξ - A| ≤ Δ }
        ≤ MeasureTheory.volume.real (T ⁻¹' Box) := MeasureTheory.measureReal_mono hsub hfin
      _ = (1 / ((ξ.2 ^ 2) * 1 - 0 * (-(ξ.1 ^ 2)))) * MeasureTheory.volume.real Box :=
          volume_real_preimage_shearLin hdet_pos Box
      _ = (4 * R_z * Δ) / (ξ.2 ^ 2) := by rw [hvb]; ring
      _ ≤ (4 * R_z * Δ) / (X_lo ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hX 2) hsq

private lemma one_dim_quad_fiber_volume_le {Z_lo X_min C Δ c : ℝ}
    (hZ : 0 < Z_lo) (hXm : 0 < X_min) (hΔ : 0 ≤ Δ) (hc : Z_lo ≤ |c|) :
    volume { u : ℝ | X_min ≤ |u| ∧ |c * u ^ 2 - C| ≤ Δ } ≤
      ENNReal.ofReal ((4 * Δ) / (Z_lo * X_min)) := by
  let r : ℝ := Δ / (Z_lo * X_min)
  have hr_nn : 0 ≤ r := div_nonneg hΔ (mul_pos hZ hXm).le
  let F_pos := { u : ℝ | X_min ≤ u ∧ |c * u ^ 2 - C| ≤ Δ }
  let F_neg := { u : ℝ | u ≤ -X_min ∧ |c * u ^ 2 - C| ≤ Δ }
  have hsub : { u : ℝ | X_min ≤ |u| ∧ |c * u ^ 2 - C| ≤ Δ } ⊆ F_pos ∪ F_neg := by
    rintro u ⟨hu_abs, hcu⟩
    rcases le_abs.mp hu_abs with hp | hn
    · exact Or.inl ⟨hp, hcu⟩
    · exact Or.inr ⟨by linarith, hcu⟩
  have hpos_le : volume F_pos ≤ ENNReal.ofReal (2 * r) := by
    by_cases hne : F_pos.Nonempty
    · obtain ⟨u₀, hu₀_ge, hu₀_c⟩ := hne
      have hinc : F_pos ⊆ Set.Icc (u₀ - r) (u₀ + r) := by
        rintro u ⟨hu_ge, hu_c⟩
        have hdiff : |c| * |u - u₀| * (2 * X_min) ≤ 2 * Δ := by
          have h1 : |c * u ^ 2 - c * u₀ ^ 2| ≤ 2 * Δ := by
            calc |c * u ^ 2 - c * u₀ ^ 2|
                = |(c * u ^ 2 - C) - (c * u₀ ^ 2 - C)| := by ring_nf
              _ ≤ |c * u ^ 2 - C| + |c * u₀ ^ 2 - C| := abs_sub _ _
              _ ≤ Δ + Δ := add_le_add hu_c hu₀_c
              _ = 2 * Δ := by ring
          have h2 : |c * u ^ 2 - c * u₀ ^ 2| = |c| * |u - u₀| * |u + u₀| := by
            calc |c * u ^ 2 - c * u₀ ^ 2| = |c * ((u - u₀) * (u + u₀))| := by ring_nf
              _ = |c| * |(u - u₀) * (u + u₀)| := abs_mul _ _
              _ = |c| * |u - u₀| * |u + u₀| := by rw [abs_mul, mul_assoc]
          have hsum_ge : 2 * X_min ≤ |u + u₀| := by
            rw [abs_of_pos (by linarith)]
            linarith
          exact (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans (h2 ▸ h1)
        have hZdiff : (Z_lo * X_min) * |u - u₀| ≤ Δ := by
          have h1 : Z_lo * |u - u₀| * (2 * X_min) ≤ |c| * |u - u₀| * (2 * X_min) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (by positivity)
          linarith only [h1, hdiff]
        have habs_r : |u - u₀| ≤ r := (le_div_iff₀ (mul_pos hZ hXm)).mpr (by linarith)
        obtain ⟨ha, hb⟩ := abs_le.mp habs_r
        exact ⟨by linarith, by linarith⟩
      calc volume F_pos ≤ volume (Set.Icc (u₀ - r) (u₀ + r)) := measure_mono hinc
        _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; ring_nf
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; simp
  have hneg_le : volume F_neg ≤ ENNReal.ofReal (2 * r) := by
    by_cases hne : F_neg.Nonempty
    · obtain ⟨u₀, hu₀_le, hu₀_c⟩ := hne
      have hinc : F_neg ⊆ Set.Icc (u₀ - r) (u₀ + r) := by
        rintro u ⟨hu_le, hu_c⟩
        have hdiff : |c| * |u - u₀| * (2 * X_min) ≤ 2 * Δ := by
          have h1 : |c * u ^ 2 - c * u₀ ^ 2| ≤ 2 * Δ := by
            calc |c * u ^ 2 - c * u₀ ^ 2|
                = |(c * u ^ 2 - C) - (c * u₀ ^ 2 - C)| := by ring_nf
              _ ≤ |c * u ^ 2 - C| + |c * u₀ ^ 2 - C| := abs_sub _ _
              _ ≤ Δ + Δ := add_le_add hu_c hu₀_c
              _ = 2 * Δ := by ring
          have h2 : |c * u ^ 2 - c * u₀ ^ 2| = |c| * |u - u₀| * |u + u₀| := by
            calc |c * u ^ 2 - c * u₀ ^ 2| = |c * ((u - u₀) * (u + u₀))| := by ring_nf
              _ = |c| * |(u - u₀) * (u + u₀)| := abs_mul _ _
              _ = |c| * |u - u₀| * |u + u₀| := by rw [abs_mul, mul_assoc]
          have hsum_ge : 2 * X_min ≤ |u + u₀| := by
            rw [abs_of_neg (by linarith)]
            linarith
          exact (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans (h2 ▸ h1)
        have hZdiff : (Z_lo * X_min) * |u - u₀| ≤ Δ := by
          have h1 : Z_lo * |u - u₀| * (2 * X_min) ≤ |c| * |u - u₀| * (2 * X_min) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (by positivity)
          linarith only [h1, hdiff]
        have habs_r : |u - u₀| ≤ r := (le_div_iff₀ (mul_pos hZ hXm)).mpr (by linarith)
        obtain ⟨ha, hb⟩ := abs_le.mp habs_r
        exact ⟨by linarith, by linarith⟩
      calc volume F_neg ≤ volume (Set.Icc (u₀ - r) (u₀ + r)) := measure_mono hinc
        _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; ring_nf
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; simp
  calc volume { u : ℝ | X_min ≤ |u| ∧ |c * u ^ 2 - C| ≤ Δ }
      ≤ volume (F_pos ∪ F_neg) := measure_mono hsub
    _ ≤ volume F_pos + volume F_neg := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r) := add_le_add hpos_le hneg_le
    _ = ENNReal.ofReal ((4 * Δ) / (Z_lo * X_min)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        dsimp [r]; ring_nf

/-- 2D Lebesgue area bound for a quadratic `sQuadReal ζ ξ ∈ [A - Δ, A + Δ]` strip in `ξ` at fixed
`ζ` (`realNorm2 ζ ≥ Z_lo > 0`) outside the coordinate axes (`|ξ₁| ≥ X_min > 0`, `|ξ₂| ≥ X_min > 0`):
area `≤ 8 * R_x * Δ / (Z_lo * X_min)`. -/
lemma volume_real_quad_sQuad_strip_le {Z_lo X_min R_x A Δ : ℝ}
    (hZ : 0 < Z_lo) (hXm : 0 < X_min) (hR : 0 ≤ R_x) (hΔ : 0 ≤ Δ)
    {ζ : ℝ × ℝ} (hζ : Z_lo ≤ realNorm2 ζ) :
    MeasureTheory.volume.real
      { ξ : ℝ × ℝ | realNorm2 ξ ≤ R_x ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
        |sQuadReal ζ ξ - A| ≤ Δ } ≤
      (8 * R_x * Δ) / (Z_lo * X_min) := by
  let S := { ξ : ℝ × ℝ | realNorm2 ξ ≤ R_x ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
    |sQuadReal ζ ξ - A| ≤ Δ }
  have hcont_norm : Continuous (realNorm2 : ℝ × ℝ → ℝ) :=
    continuous_fst.abs.max continuous_snd.abs
  have hcont_sq : Continuous fun ξ : ℝ × ℝ => |sQuadReal ζ ξ - A| := by
    unfold sQuadReal
    exact ((continuous_const.mul (continuous_fst.pow 2)).sub
      (continuous_const.mul (continuous_snd.pow 2)) |>.sub continuous_const).abs
  have hmeas : MeasurableSet S :=
    (isClosed_le hcont_norm continuous_const).measurableSet.inter
      ((isClosed_le continuous_const continuous_fst.abs).measurableSet.inter
        ((isClosed_le continuous_const continuous_snd.abs).measurableSet.inter
          (isClosed_le hcont_sq continuous_const).measurableSet))
  have hmax : Z_lo ≤ |ζ.1| ∨ Z_lo ≤ |ζ.2| := by
    rcases max_choice |ζ.1| |ζ.2| with h1 | h2
    · left; unfold realNorm2 at hζ; rwa [h1] at hζ
    · right; unfold realNorm2 at hζ; rwa [h2] at hζ
  have hvol_le : volume S ≤ ENNReal.ofReal ((8 * R_x * Δ) / (Z_lo * X_min)) := by
    rcases hmax with hζ1 | hζ2
    · rw [Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hmeas]
      let g : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-R_x) R_x)
        (fun _ => ENNReal.ofReal ((4 * Δ) / (Z_lo * X_min)))
      have hpt : ∀ x₁ : ℝ, volume (Prod.mk x₁ ⁻¹' S) ≤ g x₁ := by
        intro x₁
        by_cases hx₁ : x₁ ∈ Set.Icc (-R_x) R_x
        · dsimp [g]; rw [Set.indicator_of_mem hx₁]
          have hsub : Prod.mk x₁ ⁻¹' S ⊆
              { x₂ : ℝ | X_min ≤ |x₂| ∧ |(-ζ.1) * x₂ ^ 2 - (A - ζ.2 * x₁ ^ 2)| ≤ Δ } := by
            intro x₂ ⟨_, _, hx₂_m, hs⟩
            refine ⟨hx₂_m, ?_⟩
            have heq : (-ζ.1) * x₂ ^ 2 - (A - ζ.2 * x₁ ^ 2) = sQuadReal ζ (x₁, x₂) - A := by
              unfold sQuadReal; ring
            rwa [heq]
          exact (measure_mono hsub).trans
            (one_dim_quad_fiber_volume_le hZ hXm hΔ (by rwa [abs_neg]))
        · dsimp [g]; rw [Set.indicator_of_notMem hx₁]
          have hemp : Prod.mk x₁ ⁻¹' S = ∅ := by
            ext x₂; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hn, _, _, _⟩
            exact hx₁ (abs_le.mp ((le_max_left _ _).trans hn))
          rw [hemp, measure_empty]
      calc (∫⁻ x₁, volume (Prod.mk x₁ ⁻¹' S))
          ≤ ∫⁻ x₁, g x₁ := lintegral_mono hpt
        _ = ENNReal.ofReal ((4 * Δ) / (Z_lo * X_min)) * volume (Set.Icc (-R_x) R_x) :=
            lintegral_indicator_const measurableSet_Icc _
        _ = ENNReal.ofReal ((8 * R_x * Δ) / (Z_lo * X_min)) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    · rw [Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply_symm hmeas]
      let g : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-R_x) R_x)
        (fun _ => ENNReal.ofReal ((4 * Δ) / (Z_lo * X_min)))
      have hpt : ∀ x₂ : ℝ, volume ((fun x₁ => (x₁, x₂)) ⁻¹' S) ≤ g x₂ := by
        intro x₂
        by_cases hx₂ : x₂ ∈ Set.Icc (-R_x) R_x
        · dsimp [g]; rw [Set.indicator_of_mem hx₂]
          have hsub : (fun x₁ => (x₁, x₂)) ⁻¹' S ⊆
              { x₁ : ℝ | X_min ≤ |x₁| ∧ |ζ.2 * x₁ ^ 2 - (A + ζ.1 * x₂ ^ 2)| ≤ Δ } := by
            intro x₁ ⟨_, hx₁_m, _, hs⟩
            refine ⟨hx₁_m, ?_⟩
            have heq : ζ.2 * x₁ ^ 2 - (A + ζ.1 * x₂ ^ 2) = sQuadReal ζ (x₁, x₂) - A := by
              unfold sQuadReal; ring
            rwa [heq]
          exact (measure_mono hsub).trans
            (one_dim_quad_fiber_volume_le hZ hXm hΔ hζ2)
        · dsimp [g]; rw [Set.indicator_of_notMem hx₂]
          have hemp : (fun x₁ => (x₁, x₂)) ⁻¹' S = ∅ := by
            ext x₁; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hn, _, _, _⟩
            exact hx₂ (abs_le.mp ((le_max_right _ _).trans hn))
          rw [hemp, measure_empty]
      calc (∫⁻ x₂, volume ((fun x₁ => (x₁, x₂)) ⁻¹' S))
          ≤ ∫⁻ x₂, g x₂ := lintegral_mono hpt
        _ = ENNReal.ofReal ((4 * Δ) / (Z_lo * X_min)) * volume (Set.Icc (-R_x) R_x) :=
            lintegral_indicator_const measurableSet_Icc _
        _ = ENNReal.ofReal ((8 * R_x * Δ) / (Z_lo * X_min)) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- Unified torsor scale parameter `E(ξ, ζ) = E₀ + c_inv * |sQuadReal ζ ξ|`,
specializing to Branch 1 (`c_inv = 0`) and Branch 2 (`E₀ = 0, c_inv = 1 / (k q₁)`). -/
def hypScaleE (E₀ c_inv : ℝ) (ξ ζ : ℝ × ℝ) : ℝ :=
  E₀ + c_inv * |sQuadReal ζ ξ|

/-- Continuous half-open `ζ`-slice `{ ζ | 0 < ζ₂ ∧ Z_lo < ‖ζ‖_∞ ≤ Z_hi ∧ S_cut ≤ |sQuadReal ζ ξ| }`. -/
def contZSliceSet (Z_lo Z_hi : ℕ) (S_cut : ℝ) (ξ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { ζ | 0 < ζ.2 ∧ (Z_lo : ℝ) < realNorm2 ζ ∧ realNorm2 ζ ≤ (Z_hi : ℝ) ∧
    S_cut ≤ |sQuadReal ζ ξ| }

/-- Continuous half-open `ξ`-slice `{ ξ | 0 < ξ₂ ∧ X_lo < ‖ξ‖_∞ ≤ X_hi ∧ S_cut ≤ |sQuadReal ζ ξ| }`. -/
def contXSliceSet (X_lo X_hi : ℕ) (S_cut : ℝ) (ζ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { ξ | 0 < ξ.2 ∧ (X_lo : ℝ) < realNorm2 ξ ∧ realNorm2 ξ ≤ (X_hi : ℝ) ∧
    S_cut ≤ |sQuadReal ζ ξ| }

/-- Joint measurability of `(E, ξ, ζ) ↦ contShavedYArea B H E ξ ζ`. -/
lemma measurable_contShavedYArea (B H : ℝ) :
    Measurable fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => contShavedYArea B H p.1 p.2.1 p.2.2 := by
  let S_joint : Set ((ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    { q | (K_diag B : ℝ) * realNorm2 q.1.2.1 < realNorm2 q.2 ∧
      (K_w B : ℝ) * q.1.1 < |F1RealVec q.1.2.1 q.2| ∧
      realNorm2 q.1.2.1 * realNorm2 q.2 * realNorm2 q.1.2.2 *
        max (|F1RealVec q.1.2.1 q.2| * realNorm2 q.1.2.2)
          |F2RealVec q.1.2.1 q.1.2.2 q.2| ≤ q.1.1 * H }
  have hc_E : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.1 :=
    continuous_fst.comp continuous_fst
  have hc_ξ1 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hc_ξ2 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hc_ζ1 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hc_ζ2 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hc_η1 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.2.1 :=
    continuous_fst.comp continuous_snd
  have hc_η2 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.2.2 :=
    continuous_snd.comp continuous_snd
  have hc_nξ : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => realNorm2 q.1.2.1 :=
    hc_ξ1.abs.max hc_ξ2.abs
  have hc_nζ : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => realNorm2 q.1.2.2 :=
    hc_ζ1.abs.max hc_ζ2.abs
  have hc_nη : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => realNorm2 q.2 :=
    hc_η1.abs.max hc_η2.abs
  have hc_F1 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => |F1RealVec q.1.2.1 q.2| :=
    ((hc_ξ1.mul hc_η2).sub (hc_ξ2.mul hc_η1)).abs
  have hc_F2 : Continuous fun q : (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      |F2RealVec q.1.2.1 q.1.2.2 q.2| :=
    (((hc_ξ1.mul hc_η1).mul hc_ζ2).sub ((hc_ξ2.mul hc_η2).mul hc_ζ1)).abs
  have hmeas_S : MeasurableSet S_joint :=
    (isOpen_lt (continuous_const.mul hc_nξ) hc_nη).measurableSet.inter
      ((isOpen_lt (continuous_const.mul hc_E) hc_F1).measurableSet.inter
        (isClosed_le (((hc_nξ.mul hc_nη).mul hc_nζ).mul ((hc_F1.mul hc_nζ).max hc_F2))
          (hc_E.mul continuous_const)).measurableSet)
  have hmeas_vol :
      Measurable fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        ∫⁻ η : ℝ × ℝ, S_joint.indicator
          (1 : ((ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ≥0∞) (p, η) ∂volume :=
    (measurable_const.indicator hmeas_S).lintegral_prod_right'
  have heq : (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => contShavedYArea B H p.1 p.2.1 p.2.2) =
      fun p => (∫⁻ η : ℝ × ℝ, S_joint.indicator
        (1 : ((ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ≥0∞) (p, η) ∂volume).toReal := by
    ext p
    have hind : (fun η : ℝ × ℝ => S_joint.indicator
        (1 : ((ℝ × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ≥0∞) (p, η)) =
        (contShavedYSet B H p.1 p.2.1 p.2.2).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) := by
      ext η
      by_cases h : η ∈ contShavedYSet B H p.1 p.2.1 p.2.2
      · have hj : (p, η) ∈ S_joint := h
        simp [h, hj]
      · have hj : (p, η) ∉ S_joint := h
        simp [h, hj]
    rw [hind]
    unfold contShavedYSet contShavedYArea
    rw [lintegral_indicator_one (measurableSet_contParamYSet _ _ H p.1 p.2.1 p.2.2)]
    rfl
  rw [heq]
  exact ENNReal.measurable_toReal.comp hmeas_vol

/-- Joint measurability of `(E, ξ, ζ) ↦ normShavedYArea B H E ξ ζ`. -/
lemma measurable_normShavedYArea (B H : ℝ) :
    Measurable fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => normShavedYArea B H p.1 p.2.1 p.2.2 := by
  let S_pos : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) := { p | 0 < p.1 }
  have hS : MeasurableSet S_pos :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ))
      continuous_fst).measurableSet
  have heq : (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => normShavedYArea B H p.1 p.2.1 p.2.2) =
      S_pos.indicator (fun p => contShavedYArea B H p.1 p.2.1 p.2.2 / p.1) := by
    ext p; unfold normShavedYArea; dsimp [S_pos]; by_cases h : 0 < p.1 <;> simp [h]
  rw [heq]
  exact ((measurable_contShavedYArea B H).div measurable_fst).indicator hS

lemma measurable_hypScaleE (E₀ c_inv : ℝ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => hypScaleE E₀ c_inv p.1 p.2 := by
  have hcont : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => hypScaleE E₀ c_inv p.1 p.2 := by
    unfold hypScaleE sQuadReal
    have hx1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 := continuous_fst.comp continuous_fst
    have hx2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := continuous_snd.comp continuous_fst
    have hz1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 := continuous_fst.comp continuous_snd
    have hz2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
    exact continuous_const.add
      (continuous_const.mul (((hz2.mul (hx1.pow 2)).sub (hz1.mul (hx2.pow 2))).abs))
  exact hcont.measurable

private lemma setIntegral_preimage_smul_R2 {r : ℝ} (hr : 0 < r) {D : Set (ℝ × ℝ)}
    (hD : MeasurableSet D) {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f D volume) :
    (∫ p in (fun p : ℝ × ℝ => r • p) ⁻¹' D, f (r • p)) =
      (1 / r ^ 2) * ∫ q in D, f q := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdet : r * r - 0 * 0 ≠ 0 := by nlinarith only [hr]
  have hT : (fun p : ℝ × ℝ => r • p) = ⇑(shearLin r 0 0 r) := by
    ext ⟨p₁, p₂⟩ <;> simp [shearLin_apply]
  have hcont : Continuous (fun p : ℝ × ℝ => r • p) := hT.symm ▸ continuous_shearLin r 0 0 r
  have hmap : Measure.map (fun p : ℝ × ℝ => r • p) volume =
      ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure (ℝ × ℝ)) := by
    ext s hs
    rw [Measure.map_apply hcont.measurable hs, Measure.smul_apply, smul_eq_mul,
      hT, volume_preimage_shearLin hdet]
    congr 2
    rw [abs_of_pos (by nlinarith only [hr] : 0 < r * r - 0 * 0)]
    ring
  have hInt_ind : Integrable (D.indicator f) volume := (integrable_indicator_iff hD).mpr hf
  have hInt_map : Integrable (D.indicator f) (Measure.map (fun p : ℝ × ℝ => r • p) volume) := by
    rw [hmap]
    exact hInt_ind.smul_measure ENNReal.ofReal_ne_top
  have hmap_eq := MeasureTheory.integral_map hcont.aemeasurable hInt_map.aestronglyMeasurable
  have hind_comp :
      (((fun p : ℝ × ℝ => r • p) ⁻¹' D).indicator fun p => f (r • p)) =
        fun p => D.indicator f (r • p) := by
    ext p
    by_cases hp : r • p ∈ D <;> simp [hp]
  rw [← MeasureTheory.integral_indicator (hD.preimage hcont.measurable), hind_comp,
    ← hmap_eq, hmap, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hr2_pos.le),
    MeasureTheory.integral_indicator hD, smul_eq_mul, one_div]

private def latPt2 (u w ab : ℤ × ℤ) : ℤ × ℤ :=
  (ab.1 * u.1 + ab.2 * w.1, ab.1 * u.2 + ab.2 * w.2)

private lemma latPt2_inj {u w : ℤ × ℤ} {m' : ℕ} (hm' : 1 ≤ m')
    (hdet : F1Int u w = (m' : ℤ)) : Function.Injective (latPt2 u w) := by
  intro ab₁ ab₂ heq
  have hm_ne : (m' : ℤ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
  have h1 : F1Int (latPt2 u w ab₁) w = F1Int (latPt2 u w ab₂) w := by rw [heq]
  have h2 : F1Int u (latPt2 u w ab₁) = F1Int u (latPt2 u w ab₂) := by rw [heq]
  have ha1 : F1Int (latPt2 u w ab₁) w = ab₁.1 * F1Int u w := by unfold F1Int latPt2; dsimp; ring
  have ha2 : F1Int (latPt2 u w ab₂) w = ab₂.1 * F1Int u w := by unfold F1Int latPt2; dsimp; ring
  have hb1 : F1Int u (latPt2 u w ab₁) = ab₁.2 * F1Int u w := by unfold F1Int latPt2; dsimp; ring
  have hb2 : F1Int u (latPt2 u w ab₂) = ab₂.2 * F1Int u w := by unfold F1Int latPt2; dsimp; ring
  rw [ha1, ha2, hdet] at h1
  rw [hb1, hb2, hdet] at h2
  exact Prod.ext (mul_right_cancel₀ hm_ne h1) (mul_right_cancel₀ hm_ne h2)

/-- **Abstract 2D Scaled Sublattice Cell-Tiling Comparison Theorem**:
Compares the discrete sum of `f (ℓ • p')` over `{ p' ∈ intBox2 R_nat | (ℓ • p') ∈ D ∧ m' ∣ F1Int v p' }`
with `(1 / (m' * ℓ²)) * ∫_D f` via the fundamental parallelogram tiling `sublatticeCell u w a b`. -/
private theorem abs_sublattice_tiling_sub_integral_le
    {v u w : ℤ × ℤ} {m' ℓ R_nat : ℕ} (hm' : 1 ≤ m') (hℓ : 1 ≤ ℓ) (_hR_nat : 1 ≤ R_nat)
    (hbas : IsSublatticeBasis v m' u w) (hdet : F1Int u w = (m' : ℤ))
    (hu_pos : 1 ≤ MaxNorm2 u) (hu_le_2w : (MaxNorm2 u : ℝ) ≤ 2 * (MaxNorm2 w : ℝ))
    (hcoerc : ∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 u : ℝ)) (|b| * (MaxNorm2 w : ℝ)) ≤
        realNorm2 (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (a, b)))
    {D D_good D_bad : Set (ℝ × ℝ)}
    (hD_meas : MeasurableSet D) (hDbad_meas : MeasurableSet D_bad)
    (hD_sub_R : ∀ q ∈ D, realNorm2 q ≤ (R_nat : ℝ))
    (hDbad_fin : volume D_bad ≠ ⊤)
    {f : ℝ × ℝ → ℝ} {M_sup M_err : ℝ}
    (hMsup_nn : 0 ≤ M_sup) (hMerr_nn : 0 ≤ M_err)
    (hf_meas : Measurable f)
    (hf_nn : ∀ q ∈ D, 0 ≤ f q) (hf_le : ∀ q ∈ D, f q ≤ M_sup)
    (hgood_cell : ∀ ab : ℤ × ℤ, ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D_good →
      (∀ p' ∈ sublatticeCell u w ab.1 ab.2, ((ℓ : ℝ) • p') ∈ D ∧
        |f ((ℓ : ℝ) • p') - f ((ℓ : ℝ) • intCast2 (latPt2 u w ab))| ≤ M_err))
    (hbad_cell : ∀ ab : ℤ × ℤ, ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∉ D_good →
      (∃ p₀ ∈ sublatticeCell u w ab.1 ab.2, ((ℓ : ℝ) • p₀) ∈ D) →
      (∀ p' ∈ sublatticeCell u w ab.1 ab.2, ((ℓ : ℝ) • p') ∈ D_bad)) :
    |(∑ p' ∈ (intBox2 R_nat).filter (fun p' =>
          ((ℓ : ℝ) • intCast2 p') ∈ D ∧ (m' : ℤ) ∣ F1Int v p'),
        f ((ℓ : ℝ) • intCast2 p')) -
      (1 / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * (∫ q in D, f q)| ≤
      (MeasureTheory.volume.real D / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err +
        (MeasureTheory.volume.real D_bad / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup := by
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hu_pos_r : (0 : ℝ) < (MaxNorm2 u : ℝ) := by exact_mod_cast hu_pos
  have hw_pos : 1 ≤ MaxNorm2 w := by
    by_contra h0; have hw0 : MaxNorm2 w = 0 := by omega
    rw [hw0] at hu_le_2w; push_cast at hu_le_2w; linarith
  have hw_pos_r : (0 : ℝ) < (MaxNorm2 w : ℝ) := by exact_mod_cast hw_pos
  let D' : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (ℓ : ℝ) • p) ⁻¹' D
  let D'_bad : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (ℓ : ℝ) • p) ⁻¹' D_bad
  have hT_smul : (fun p : ℝ × ℝ => (ℓ : ℝ) • p) = ⇑(shearLin (ℓ : ℝ) 0 0 (ℓ : ℝ)) := by
    ext ⟨p₁, p₂⟩ <;> simp [shearLin_apply]
  have hcont_smul : Continuous (fun p : ℝ × ℝ => (ℓ : ℝ) • p) :=
    hT_smul.symm ▸ continuous_shearLin (ℓ : ℝ) 0 0 (ℓ : ℝ)
  have hD'_meas : MeasurableSet D' := hD_meas.preimage hcont_smul.measurable
  have hD'bad_meas : MeasurableSet D'_bad := hDbad_meas.preimage hcont_smul.measurable
  have hD_fin : volume D ≠ ⊤ := by
    have hsub : D ⊆ Set.Icc (-(R_nat : ℝ)) (R_nat : ℝ) ×ˢ Set.Icc (-(R_nat : ℝ)) (R_nat : ℝ) :=
      fun q hq => ⟨abs_le.mp ((le_max_left _ _).trans (hD_sub_R q hq)),
        abs_le.mp ((le_max_right _ _).trans (hD_sub_R q hq))⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hdet_ℓ : 0 < (ℓ : ℝ) * (ℓ : ℝ) - 0 * 0 := by nlinarith only [hℓ_pos]
  have hD'_fin : volume D' ≠ ⊤ := by
    dsimp [D']; rw [hT_smul, volume_preimage_shearLin hdet_ℓ.ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin
  have hD'bad_fin : volume D'_bad ≠ ⊤ := by
    dsimp [D'_bad]; rw [hT_smul, volume_preimage_shearLin hdet_ℓ.ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDbad_fin
  have hvol_D' : MeasureTheory.volume.real D' = MeasureTheory.volume.real D / ((ℓ : ℝ) ^ 2) := by
    dsimp [D']
    rw [hT_smul, volume_real_preimage_shearLin hdet_ℓ D]
    ring
  have hvol_D'bad :
      MeasureTheory.volume.real D'_bad = MeasureTheory.volume.real D_bad / ((ℓ : ℝ) ^ 2) := by
    dsimp [D'_bad]
    rw [hT_smul, volume_real_preimage_shearLin hdet_ℓ D_bad]
    ring
  have hf_int_D : IntegrableOn f D volume := by
    refine Integrable.mono' (integrableOn_const (hs := hD_fin) (C := M_sup))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_meas] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn q hq)]
    exact hf_le q hq
  have hf_int_D' : IntegrableOn (fun p' : ℝ × ℝ => f ((ℓ : ℝ) • p')) D' volume := by
    refine Integrable.mono' (integrableOn_const (hs := hD'_fin) (C := M_sup))
      (hf_meas.comp hcont_smul.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD'_meas] with p' hp'
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _ hp')]
    exact hf_le _ hp'
  -- Build finite index box `IdxBox` covering every cell intersecting `D'`:
  let δ_cell : ℝ := (1 / 2 : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ))
  let K_nat : ℕ := Nat.ceil (2 * ((R_nat : ℝ) + δ_cell)) + 1
  let IdxBox : Finset (ℤ × ℤ) :=
    Finset.Icc (-(K_nat : ℤ)) (K_nat : ℤ) ×ˢ Finset.Icc (-(K_nat : ℤ)) (K_nat : ℤ)
  have hcell_in_Idx : ∀ ab : ℤ × ℤ,
      (sublatticeCell u w ab.1 ab.2 ∩ D').Nonempty → ab ∈ IdxBox := by
    intro ab ⟨p', hp_cell, hp_D'⟩
    have hnorm_lp : (ℓ : ℝ) * realNorm2 p' ≤ (R_nat : ℝ) := by
      have h1 : realNorm2 ((ℓ : ℝ) • p') ≤ (R_nat : ℝ) := hD_sub_R _ hp_D'
      have h2 : realNorm2 ((ℓ : ℝ) • p') = (ℓ : ℝ) * realNorm2 p' := by
        unfold realNorm2; dsimp
        rw [abs_mul, abs_mul, abs_of_pos hℓ_pos, ← mul_max_of_nonneg _ _ hℓ_pos.le]
      rwa [← h2]
    have hnorm_p : realNorm2 p' ≤ (R_nat : ℝ) := by
      have h1 : 1 * realNorm2 p' ≤ (ℓ : ℝ) * realNorm2 p' :=
        mul_le_mul_of_nonneg_right hℓ_ge1 (realNorm2_nonneg p')
      linarith only [h1, hnorm_lp]
    have hdiff := realNorm2_sub_center_of_mem_sublatticeCell hp_cell
    have htri := abs_realNorm2_sub_le p' (intCast2 (latPt2 u w ab))
    have hcenter_le : realNorm2 (intCast2 (latPt2 u w ab)) ≤ (R_nat : ℝ) + δ_cell := by
      have := (abs_le.mp (htri.trans hdiff)).1
      dsimp [δ_cell, latPt2] at this ⊢
      linarith only [hnorm_p, this]
    have hsh : realNorm2 (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (ab.1, ab.2)) =
        realNorm2 (intCast2 (latPt2 u w ab)) := by
      rw [shearLin_apply]; unfold intCast2 latPt2; dsimp; push_cast; congr 1; ext <;> dsimp <;> ring
    have hc := hcoerc ab.1 ab.2
    rw [hsh] at hc
    have ha_le : |(ab.1 : ℝ)| ≤ 2 * ((R_nat : ℝ) + δ_cell) := by
      have h1 : (1 : ℝ) ≤ (MaxNorm2 u : ℝ) := by exact_mod_cast hu_pos
      have h2 : |(ab.1 : ℝ)| ≤ |(ab.1 : ℝ)| * (MaxNorm2 u : ℝ) :=
        le_mul_of_one_le_right (abs_nonneg _) h1
      have h3 := (mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (hc.trans hcenter_le)
      linarith only [h3]
    have hb_le : |(ab.2 : ℝ)| ≤ 2 * ((R_nat : ℝ) + δ_cell) := by
      have h1 : (1 : ℝ) ≤ (MaxNorm2 w : ℝ) := by exact_mod_cast hw_pos
      have h2 : |(ab.2 : ℝ)| ≤ |(ab.2 : ℝ)| * (MaxNorm2 w : ℝ) :=
        le_mul_of_one_le_right (abs_nonneg _) h1
      have h3 := (mul_le_mul_of_nonneg_left (h2.trans (le_max_right _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (hc.trans hcenter_le)
      linarith only [h3]
    have hK_ge : 2 * ((R_nat : ℝ) + δ_cell) ≤ (K_nat : ℝ) := by
      dsimp [K_nat]; push_cast; linarith [Nat.le_ceil (2 * ((R_nat : ℝ) + δ_cell))]
    have ha_K : |(ab.1 : ℝ)| ≤ (K_nat : ℝ) := ha_le.trans hK_ge
    have hb_K : |(ab.2 : ℝ)| ≤ (K_nat : ℝ) := hb_le.trans hK_ge
    have ha_i : -(K_nat : ℤ) ≤ ab.1 ∧ ab.1 ≤ (K_nat : ℤ) := by
      obtain ⟨h1, h2⟩ := abs_le.mp ha_K
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hb_i : -(K_nat : ℤ) ≤ ab.2 ∧ ab.2 ≤ (K_nat : ℤ) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hb_K
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha_i, Finset.mem_Icc.mpr hb_i⟩
  -- Rewrite discrete sum over `IdxBox`:
  have hdisc_eq :
      (∑ p' ∈ (intBox2 R_nat).filter (fun p' =>
          ((ℓ : ℝ) • intCast2 p') ∈ D ∧ (m' : ℤ) ∣ F1Int v p'),
        f ((ℓ : ℝ) • intCast2 p')) =
      ∑ ab ∈ IdxBox,
        if ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D then
          f ((ℓ : ℝ) • intCast2 (latPt2 u w ab))
        else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun ab _ => latPt2 u w ab) ?_ ?_ ?_ ?_).symm
    · intro ab hab
      have hD_mem := (Finset.mem_filter.mp hab).2
      have hnorm_lp : (ℓ : ℝ) * (MaxNorm2 (latPt2 u w ab) : ℝ) ≤ (R_nat : ℝ) := by
        rw [← realNorm2_intCast2]
        have h1 := hD_sub_R _ hD_mem
        have h2 : realNorm2 ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) =
            (ℓ : ℝ) * realNorm2 (intCast2 (latPt2 u w ab)) := by
          unfold realNorm2; dsimp
          rw [abs_mul, abs_mul, abs_of_pos hℓ_pos, ← mul_max_of_nonneg _ _ hℓ_pos.le]
        rwa [← h2]
      have hmn_le : MaxNorm2 (latPt2 u w ab) ≤ R_nat := by
        have hr : (MaxNorm2 (latPt2 u w ab) : ℝ) ≤ (R_nat : ℝ) := by
          have := mul_le_mul_of_nonneg_right hℓ_ge1 (Nat.cast_nonneg (MaxNorm2 (latPt2 u w ab)))
          linarith only [this, hnorm_lp]
        exact_mod_cast hr
      have hdvd : (m' : ℤ) ∣ F1Int v (latPt2 u w ab) :=
        (hbas.1 _).mpr ⟨ab.1, ab.2, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_intBox2_of_maxNorm2_le hmn_le, hD_mem, hdvd⟩
    · intro ab₁ _ ab₂ _ heq
      exact latPt2_inj hm' hdet heq
    · intro p' hp'
      obtain ⟨_, hD_mem, hdvd⟩ := Finset.mem_filter.mp hp'
      obtain ⟨a, b, rfl⟩ := (hbas.1 p').mp hdvd
      have hmem_idx : (a, b) ∈ IdxBox :=
        hcell_in_Idx (a, b) ⟨intCast2 (latPt2 u w (a, b)),
          mem_sublatticeCell_self u w a b, hD_mem⟩
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨hmem_idx, hD_mem⟩, rfl⟩
    · intro _ _; rfl
  -- Rewrite integral over `IdxBox` cells:
  have hint_eq :
      (1 / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * (∫ q in D, f q) =
        ∑ ab ∈ IdxBox,
          (1 / (m' : ℝ)) * ∫ p' in sublatticeCell u w ab.1 ab.2 ∩ D', f ((ℓ : ℝ) • p') := by
    have hsmul_int := setIntegral_preimage_smul_R2 hℓ_pos hD_meas hf_int_D
    have h1 : (1 / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * (∫ q in D, f q) =
        (1 / (m' : ℝ)) * ∫ p' in D', f ((ℓ : ℝ) • p') := by
      dsimp [D']; rw [hsmul_int]; ring
    rw [h1, ← Finset.mul_sum]
    congr 1
    have hunion : (⋃ ab ∈ IdxBox, sublatticeCell u w ab.1 ab.2 ∩ D') = D' := by
      ext p'
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, _, _, hD'⟩; exact hD'
      · intro hD'
        have huniv : p' ∈ (Set.univ : Set (ℝ × ℝ)) := Set.mem_univ p'
        rw [← iUnion_sublatticeCell_eq_univ hm' hdet] at huniv
        obtain ⟨ab, hp_cell⟩ := Set.mem_iUnion.mp huniv
        exact ⟨ab, hcell_in_Idx ab ⟨p', hp_cell, hD'⟩, hp_cell, hD'⟩
    have hdisj : Set.PairwiseDisjoint (IdxBox : Set (ℤ × ℤ))
        (fun ab => sublatticeCell u w ab.1 ab.2 ∩ D') := by
      intro ab₁ _ ab₂ _ hne
      exact (pairwiseDisjoint_sublatticeCell hm' hdet hne).mono
        Set.inter_subset_left Set.inter_subset_left
    conv_lhs => rw [← hunion]
    exact MeasureTheory.integral_biUnion_finset IdxBox
      (fun ab _ => (measurableSet_sublatticeCell hm' hdet ab.1 ab.2).inter hD'_meas) hdisj
      (fun ab _ => hf_int_D'.mono_set Set.inter_subset_right)
  rw [hdisc_eq, hint_eq, ← Finset.sum_sub_distrib]
  -- Partition `IdxBox` into `Good` and `Bad`:
  let term (ab : ℤ × ℤ) : ℝ :=
    (if ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D then
      f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) else 0) -
    (1 / (m' : ℝ)) * ∫ p' in sublatticeCell u w ab.1 ab.2 ∩ D', f ((ℓ : ℝ) • p')
  let Good := IdxBox.filter fun ab => ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D_good
  let ActiveBad := IdxBox.filter fun ab =>
    ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∉ D_good ∧
      (sublatticeCell u w ab.1 ab.2 ∩ D').Nonempty
  have hsplit_gb :
      (∑ ab ∈ IdxBox, term ab) =
        (∑ ab ∈ Good, term ab) +
          (∑ ab ∈ IdxBox.filter (fun ab => ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∉ D_good),
            term ab) :=
    (Finset.sum_filter_add_sum_filter_not IdxBox
      (fun ab => ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D_good) term).symm
  have hbad_reduce :
      (∑ ab ∈ IdxBox.filter (fun ab => ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∉ D_good),
        term ab) = ∑ ab ∈ ActiveBad, term ab := by
    symm
    refine Finset.sum_subset
      (fun ab hab => by
        obtain ⟨hidx, hng, _⟩ := Finset.mem_filter.mp hab
        exact Finset.mem_filter.mpr ⟨hidx, hng⟩)
      (fun ab hab hnot => ?_)
    obtain ⟨hidx, hng⟩ := Finset.mem_filter.mp hab
    have hemp : sublatticeCell u w ab.1 ab.2 ∩ D' = ∅ := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hidx, hng, Set.nonempty_iff_ne_empty.mpr hne⟩)
    have hnot_D : ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∉ D := by
      intro hmem
      have : intCast2 (latPt2 u w ab) ∈ sublatticeCell u w ab.1 ab.2 ∩ D' :=
        ⟨mem_sublatticeCell_self u w ab.1 ab.2, hmem⟩
      rw [hemp] at this
      exact this
    dsimp [term]
    simp [hnot_D, hemp]
  rw [hsplit_gb, hbad_reduce]
  -- Bound `Good` terms:
  have hgood_term : ∀ ab ∈ Good, |term ab| ≤ M_err := by
    intro ab hab
    have hg := (Finset.mem_filter.mp hab).2
    have hcell := hgood_cell ab hg
    have hsub_D' : sublatticeCell u w ab.1 ab.2 ⊆ D' := fun p' hp' => (hcell p' hp').1
    have hinter_eq : sublatticeCell u w ab.1 ab.2 ∩ D' = sublatticeCell u w ab.1 ab.2 :=
      Set.inter_eq_left.mpr hsub_D'
    have hcenter_D : ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D :=
      (hcell _ (mem_sublatticeCell_self u w ab.1 ab.2)).1
    have hvol_cell : MeasureTheory.volume.real (sublatticeCell u w ab.1 ab.2) = (m' : ℝ) :=
      volume_real_sublatticeCell hm' hdet ab.1 ab.2
    have hcell_fin : volume (sublatticeCell u w ab.1 ab.2) ≠ ⊤ := by
      rw [volume_sublatticeCell hm' hdet]; exact ENNReal.ofReal_ne_top
    have hconst_int :
        f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) =
          (1 / (m' : ℝ)) * ∫ _p' in sublatticeCell u w ab.1 ab.2,
            f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol_cell]
      field_simp [hm'_pos.ne']
    dsimp [term]
    simp only [hcenter_D, ↓reduceIte, hinter_eq]
    have hsub_int :
        f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) -
          (1 / (m' : ℝ)) * (∫ p' in sublatticeCell u w ab.1 ab.2, f ((ℓ : ℝ) • p')) =
        (1 / (m' : ℝ)) * ∫ p' in sublatticeCell u w ab.1 ab.2,
          (f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) - f ((ℓ : ℝ) • p')) := by
      conv_lhs => rw [hconst_int]
      rw [← mul_sub, ← MeasureTheory.integral_sub
        (integrableOn_const (hs := hcell_fin))
        (hf_int_D'.mono_set hsub_D')]
    rw [hsub_int, abs_mul, abs_of_pos (one_div_pos.mpr hm'_pos)]
    have hnorm_int :
        |∫ p' in sublatticeCell u w ab.1 ab.2,
            (f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) - f ((ℓ : ℝ) • p'))| ≤
          M_err * (m' : ℝ) := by
      have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const hcell_fin.lt_top (C := M_err)
        (f := fun p' => f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) - f ((ℓ : ℝ) • p'))
        (fun p' hp' => by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (hcell p' hp').2)
      rw [Real.norm_eq_abs, hvol_cell] at hle
      exact hle
    calc (1 / (m' : ℝ)) *
            |∫ p' in sublatticeCell u w ab.1 ab.2,
              (f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) - f ((ℓ : ℝ) • p'))|
        ≤ (1 / (m' : ℝ)) * (M_err * (m' : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = M_err := by field_simp [hm'_pos.ne']
  have hgood_card : (Good.card : ℝ) * (m' : ℝ) ≤ MeasureTheory.volume.real D' := by
    have hsub : (⋃ ab ∈ Good, sublatticeCell u w ab.1 ab.2) ⊆ D' := by
      intro p' hp'
      obtain ⟨ab, hab, hp_c⟩ := Set.mem_iUnion₂.mp hp'
      exact (hgood_cell ab (Finset.mem_filter.mp hab).2 p' hp_c).1
    have hdisj : Set.PairwiseDisjoint (Good : Set (ℤ × ℤ))
        (fun ab => sublatticeCell u w ab.1 ab.2) := fun _ _ _ _ hne =>
      pairwiseDisjoint_sublatticeCell hm' hdet hne
    have hv : volume (⋃ ab ∈ Good, sublatticeCell u w ab.1 ab.2) ≤ volume D' :=
      measure_mono hsub
    rw [measure_biUnion_finset hdisj (fun ab _ => measurableSet_sublatticeCell hm' hdet ab.1 ab.2)] at hv
    have hv_sum : (∑ ab ∈ Good, volume (sublatticeCell u w ab.1 ab.2)) =
        ENNReal.ofReal ((Good.card : ℝ) * (m' : ℝ)) := by
      simp_rw [volume_sublatticeCell hm' hdet, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hv_sum] at hv
    rw [MeasureTheory.measureReal_def]
    have htr := ENNReal.toReal_mono hD'_fin hv
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  -- Bound `ActiveBad` terms:
  have hbad_term : ∀ ab ∈ ActiveBad, |term ab| ≤ M_sup := by
    intro ab hab
    let d_val : ℝ := if ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D then
      f ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) else 0
    let i_val : ℝ := (1 / (m' : ℝ)) * ∫ p' in sublatticeCell u w ab.1 ab.2 ∩ D', f ((ℓ : ℝ) • p')
    have hd_nn : 0 ≤ d_val := by
      dsimp [d_val]; split_ifs with h
      · exact hf_nn _ h
      · exact le_rfl
    have hd_le : d_val ≤ M_sup := by
      dsimp [d_val]; split_ifs with h
      · exact hf_le _ h
      · exact hMsup_nn
    have hi_nn : 0 ≤ i_val := by
      dsimp [i_val]
      refine mul_nonneg (by positivity) ?_
      exact MeasureTheory.setIntegral_nonneg
        ((measurableSet_sublatticeCell hm' hdet ab.1 ab.2).inter hD'_meas)
        (fun p' hp' => hf_nn _ hp'.2)
    have hi_le : i_val ≤ M_sup := by
      have hcell_fin : volume (sublatticeCell u w ab.1 ab.2) ≠ ⊤ := by
        rw [volume_sublatticeCell hm' hdet]; exact ENNReal.ofReal_ne_top
      have hinter_fin : volume (sublatticeCell u w ab.1 ab.2 ∩ D') ≠ ⊤ :=
        ne_top_of_le_ne_top hcell_fin (measure_mono Set.inter_subset_left)
      have hv_inter : MeasureTheory.volume.real (sublatticeCell u w ab.1 ab.2 ∩ D') ≤ (m' : ℝ) := by
        calc MeasureTheory.volume.real (sublatticeCell u w ab.1 ab.2 ∩ D')
            ≤ MeasureTheory.volume.real (sublatticeCell u w ab.1 ab.2) :=
              MeasureTheory.measureReal_mono Set.inter_subset_left hcell_fin
          _ = (m' : ℝ) := volume_real_sublatticeCell hm' hdet ab.1 ab.2
      have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const hinter_fin.lt_top (C := M_sup)
        (f := fun p' => f ((ℓ : ℝ) • p'))
        (fun p' hp' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _ hp'.2)]
          exact hf_le _ hp'.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.setIntegral_nonneg
        ((measurableSet_sublatticeCell hm' hdet ab.1 ab.2).inter hD'_meas)
        (fun p' hp' => hf_nn _ hp'.2))] at hint_le
      dsimp [i_val]
      calc (1 / (m' : ℝ)) * (∫ p' in sublatticeCell u w ab.1 ab.2 ∩ D', f ((ℓ : ℝ) • p'))
          ≤ (1 / (m' : ℝ)) * (M_sup * MeasureTheory.volume.real (sublatticeCell u w ab.1 ab.2 ∩ D')) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ ≤ (1 / (m' : ℝ)) * (M_sup * (m' : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_inter hMsup_nn) (by positivity)
        _ = M_sup := by field_simp [hm'_pos.ne']
    change |d_val - i_val| ≤ M_sup
    rw [abs_le]
    exact ⟨by linarith only [hd_nn, hi_le], by linarith only [hd_le, hi_nn]⟩
  have hbad_card : (ActiveBad.card : ℝ) * (m' : ℝ) ≤ MeasureTheory.volume.real D'_bad := by
    have hsub : (⋃ ab ∈ ActiveBad, sublatticeCell u w ab.1 ab.2) ⊆ D'_bad := by
      intro p' hp'
      obtain ⟨ab, hab, hp_c⟩ := Set.mem_iUnion₂.mp hp'
      obtain ⟨_, hng, ⟨p₀, hp₀_c, hp₀_D⟩⟩ := Finset.mem_filter.mp hab
      exact hbad_cell ab hng ⟨p₀, hp₀_c, hp₀_D⟩ p' hp_c
    have hdisj : Set.PairwiseDisjoint (ActiveBad : Set (ℤ × ℤ))
        (fun ab => sublatticeCell u w ab.1 ab.2) := fun _ _ _ _ hne =>
      pairwiseDisjoint_sublatticeCell hm' hdet hne
    have hv : volume (⋃ ab ∈ ActiveBad, sublatticeCell u w ab.1 ab.2) ≤ volume D'_bad :=
      measure_mono hsub
    rw [measure_biUnion_finset hdisj (fun ab _ => measurableSet_sublatticeCell hm' hdet ab.1 ab.2)] at hv
    have hv_sum : (∑ ab ∈ ActiveBad, volume (sublatticeCell u w ab.1 ab.2)) =
        ENNReal.ofReal ((ActiveBad.card : ℝ) * (m' : ℝ)) := by
      simp_rw [volume_sublatticeCell hm' hdet, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hv_sum] at hv
    rw [MeasureTheory.measureReal_def]
    have htr := ENNReal.toReal_mono hD'bad_fin hv
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  -- Assemble both bounds:
  have hg_sum : |∑ ab ∈ Good, term ab| ≤
      (MeasureTheory.volume.real D / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err := by
    have hc_le : (Good.card : ℝ) ≤ MeasureTheory.volume.real D / ((m' : ℝ) * ((ℓ : ℝ) ^ 2)) := by
      rw [le_div_iff₀ (mul_pos hm'_pos (sq_pos_of_pos hℓ_pos))]
      have h1 : (Good.card : ℝ) * (m' : ℝ) * ((ℓ : ℝ) ^ 2) ≤ MeasureTheory.volume.real D := by
        rw [hvol_D'] at hgood_card
        exact (le_div_iff₀ (sq_pos_of_pos hℓ_pos)).mp hgood_card
      linarith only [h1]
    calc |∑ ab ∈ Good, term ab|
        ≤ ∑ ab ∈ Good, |term ab| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ab ∈ Good, M_err := Finset.sum_le_sum hgood_term
      _ = (Good.card : ℝ) * M_err := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (MeasureTheory.volume.real D / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err :=
          mul_le_mul_of_nonneg_right hc_le hMerr_nn
  have hb_sum : |∑ ab ∈ ActiveBad, term ab| ≤
      (MeasureTheory.volume.real D_bad / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup := by
    have hc_le : (ActiveBad.card : ℝ) ≤
        MeasureTheory.volume.real D_bad / ((m' : ℝ) * ((ℓ : ℝ) ^ 2)) := by
      rw [le_div_iff₀ (mul_pos hm'_pos (sq_pos_of_pos hℓ_pos))]
      have h1 : (ActiveBad.card : ℝ) * (m' : ℝ) * ((ℓ : ℝ) ^ 2) ≤ MeasureTheory.volume.real D_bad := by
        rw [hvol_D'bad] at hbad_card
        exact (le_div_iff₀ (sq_pos_of_pos hℓ_pos)).mp hbad_card
      linarith only [h1]
    calc |∑ ab ∈ ActiveBad, term ab|
        ≤ ∑ ab ∈ ActiveBad, |term ab| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ab ∈ ActiveBad, M_sup := Finset.sum_le_sum hbad_term
      _ = (ActiveBad.card : ℝ) * M_sup := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (MeasureTheory.volume.real D_bad / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup :=
          mul_le_mul_of_nonneg_right hc_le hMsup_nn
  exact (abs_add_le _ _).trans (add_le_add hg_sum hb_sum)

lemma measurableSet_contZSliceSet (Z_lo Z_hi : ℕ) (S_cut : ℝ) (ξ : ℝ × ℝ) :
    MeasurableSet (contZSliceSet Z_lo Z_hi S_cut ξ) := by
  have hnorm : Continuous (realNorm2 : ℝ × ℝ → ℝ) := continuous_fst.abs.max continuous_snd.abs
  have hsq : Continuous fun ζ : ℝ × ℝ => |sQuadReal ζ ξ| := by
    unfold sQuadReal
    exact ((continuous_snd.mul continuous_const).sub (continuous_fst.mul continuous_const)).abs
  exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    ((isOpen_lt continuous_const hnorm).measurableSet.inter
      ((isClosed_le hnorm continuous_const).measurableSet.inter
        (isClosed_le continuous_const hsq).measurableSet))

lemma measurableSet_contXSliceSet (X_lo X_hi : ℕ) (S_cut : ℝ) (ζ : ℝ × ℝ) :
    MeasurableSet (contXSliceSet X_lo X_hi S_cut ζ) := by
  have hnorm : Continuous (realNorm2 : ℝ × ℝ → ℝ) := continuous_fst.abs.max continuous_snd.abs
  have hsq : Continuous fun ξ : ℝ × ℝ => |sQuadReal ζ ξ| := by
    unfold sQuadReal
    exact ((continuous_const.mul (continuous_fst.pow 2)).sub
      (continuous_const.mul (continuous_snd.pow 2))).abs
  exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    ((isOpen_lt continuous_const hnorm).measurableSet.inter
      ((isClosed_le hnorm continuous_const).measurableSet.inter
        (isClosed_le continuous_const hsq).measurableSet))

private lemma volume_of_norm_le_fin {R : ℝ} (hR : 0 ≤ R) {S : Set (ℝ × ℝ)}
    (hsub : ∀ p ∈ S, realNorm2 p ≤ R) :
    volume S ≠ ⊤ ∧ MeasureTheory.volume.real S ≤ 4 * R ^ 2 := by
  let Box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hinc : S ⊆ Box := fun p hp =>
    ⟨abs_le.mp ((le_max_left _ _).trans (hsub p hp)),
      abs_le.mp ((le_max_right _ _).trans (hsub p hp))⟩
  have hvol_box : volume Box = ENNReal.ofReal (4 * R ^ 2) := by
    dsimp [Box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  have hle : volume S ≤ ENNReal.ofReal (4 * R ^ 2) := hvol_box ▸ measure_mono hinc
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
    (ENNReal.toReal_ofReal (by positivity)).le

private lemma volume_real_union_le {A B : Set (ℝ × ℝ)}
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    MeasureTheory.volume.real (A ∪ B) ≤
      MeasureTheory.volume.real A + MeasureTheory.volume.real B := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (measure_union_le A B)).trans
    (ENNReal.toReal_add hA hB).le

private lemma volume_real_norm_annulus_le {A B_hi : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B_hi) :
    MeasureTheory.volume.real { p : ℝ × ℝ | A ≤ realNorm2 p ∧ realNorm2 p ≤ B_hi } ≤
      8 * B_hi * (B_hi - A) := by
  have hB_nn : 0 ≤ B_hi := hA.trans hAB
  let R₁ : Set (ℝ × ℝ) := Set.Icc (-B_hi) (-A) ×ˢ Set.Icc (-B_hi) B_hi
  let R₂ : Set (ℝ × ℝ) := Set.Icc A B_hi ×ˢ Set.Icc (-B_hi) B_hi
  let R₃ : Set (ℝ × ℝ) := Set.Icc (-B_hi) B_hi ×ˢ Set.Icc (-B_hi) (-A)
  let R₄ : Set (ℝ × ℝ) := Set.Icc (-B_hi) B_hi ×ˢ Set.Icc A B_hi
  have hsub : { p : ℝ × ℝ | A ≤ realNorm2 p ∧ realNorm2 p ≤ B_hi } ⊆
      (R₁ ∪ R₂) ∪ (R₃ ∪ R₄) := by
    rintro ⟨p₁, p₂⟩ ⟨hlo, hhi⟩
    have hp1 : p₁ ∈ Set.Icc (-B_hi) B_hi := abs_le.mp ((le_max_left _ _).trans hhi)
    have hp2 : p₂ ∈ Set.Icc (-B_hi) B_hi := abs_le.mp ((le_max_right _ _).trans hhi)
    rcases max_choice |p₁| |p₂| with hm1 | hm2
    · unfold realNorm2 at hlo; rw [hm1] at hlo
      rcases le_abs.mp hlo with hpos | hneg
      · exact Or.inl (Or.inr ⟨⟨hpos, hp1.2⟩, hp2⟩)
      · exact Or.inl (Or.inl ⟨⟨hp1.1, by linarith⟩, hp2⟩)
    · unfold realNorm2 at hlo; rw [hm2] at hlo
      rcases le_abs.mp hlo with hpos | hneg
      · exact Or.inr (Or.inr ⟨hp1, ⟨hpos, hp2.2⟩⟩)
      · exact Or.inr (Or.inl ⟨hp1, ⟨hp2.1, by linarith⟩⟩)
  have hv1 : volume R₁ = ENNReal.ofReal (2 * B_hi * (B_hi - A)) := by
    dsimp [R₁]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]; ring_nf
  have hv2 : volume R₂ = ENNReal.ofReal (2 * B_hi * (B_hi - A)) := by
    dsimp [R₂]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]; ring_nf
  have hv3 : volume R₃ = ENNReal.ofReal (2 * B_hi * (B_hi - A)) := by
    dsimp [R₃]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]; ring_nf
  have hv4 : volume R₄ = ENNReal.ofReal (2 * B_hi * (B_hi - A)) := by
    dsimp [R₄]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]; ring_nf
  have hvol : volume { p : ℝ × ℝ | A ≤ realNorm2 p ∧ realNorm2 p ≤ B_hi } ≤
      ENNReal.ofReal (8 * B_hi * (B_hi - A)) := by
    calc volume { p : ℝ × ℝ | A ≤ realNorm2 p ∧ realNorm2 p ≤ B_hi }
        ≤ volume ((R₁ ∪ R₂) ∪ (R₃ ∪ R₄)) := measure_mono hsub
      _ ≤ volume (R₁ ∪ R₂) + volume (R₃ ∪ R₄) := measure_union_le _ _
      _ ≤ (volume R₁ + volume R₂) + (volume R₃ + volume R₄) :=
          add_le_add (measure_union_le _ _) (measure_union_le _ _)
      _ = ENNReal.ofReal (8 * B_hi * (B_hi - A)) := by
          rw [hv1, hv2, hv3, hv4, ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
            ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
          ring_nf
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans
    (ENNReal.toReal_ofReal (by nlinarith)).le

private lemma volume_real_fst_strip_le {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    MeasureTheory.volume.real { p : ℝ × ℝ | realNorm2 p ≤ R ∧ |p.1| ≤ δ } ≤ 4 * R * δ := by
  have hinc : { p : ℝ × ℝ | realNorm2 p ≤ R ∧ |p.1| ≤ δ } ⊆
      Set.Icc (-δ) δ ×ˢ Set.Icc (-R) R := fun p ⟨hn, h1⟩ =>
    ⟨abs_le.mp h1, abs_le.mp ((le_max_right _ _).trans hn)⟩
  have hv : volume (Set.Icc (-δ) δ ×ˢ Set.Icc (-R) R) = ENNReal.ofReal (4 * R * δ) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  have hle : volume { p : ℝ × ℝ | realNorm2 p ≤ R ∧ |p.1| ≤ δ } ≤ ENNReal.ofReal (4 * R * δ) :=
    hv ▸ measure_mono hinc
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
    (ENNReal.toReal_ofReal (by positivity)).le

private lemma volume_real_snd_strip_le {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    MeasureTheory.volume.real { p : ℝ × ℝ | realNorm2 p ≤ R ∧ |p.2| ≤ δ } ≤ 4 * R * δ := by
  have hinc : { p : ℝ × ℝ | realNorm2 p ≤ R ∧ |p.2| ≤ δ } ⊆
      Set.Icc (-R) R ×ˢ Set.Icc (-δ) δ := fun p ⟨hn, h2⟩ =>
    ⟨abs_le.mp ((le_max_left _ _).trans hn), abs_le.mp h2⟩
  have hv : volume (Set.Icc (-R) R ×ˢ Set.Icc (-δ) δ) = ENNReal.ofReal (4 * R * δ) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  have hle : volume { p : ℝ × ℝ | realNorm2 p ≤ R ∧ |p.2| ≤ δ } ≤ ENNReal.ofReal (4 * R * δ) :=
    hv ▸ measure_mono hinc
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
    (ENNReal.toReal_ofReal (by positivity)).le

private def zSliceBadSet (Z_lo Z_hi : ℕ) (S_cut : ℝ) (ξ : ℝ × ℝ)
    (δ S_min Δ_S R_bad : ℝ) : Set (ℝ × ℝ) :=
  (({ ζ | realNorm2 ζ ≤ R_bad ∧ |ζ.2| ≤ 2 * δ } ∪
    { ζ | (Z_lo : ℝ) - 2 * δ ≤ realNorm2 ζ ∧ realNorm2 ζ ≤ (Z_lo : ℝ) + 2 * δ }) ∪
    { ζ | (Z_hi : ℝ) - 2 * δ ≤ realNorm2 ζ ∧ realNorm2 ζ ≤ (Z_hi : ℝ) + 2 * δ }) ∪
  (({ ζ | realNorm2 ζ ≤ R_bad ∧ |sQuadReal ζ ξ - 0| ≤ S_min + 2 * Δ_S } ∪
    { ζ | realNorm2 ζ ≤ R_bad ∧ |sQuadReal ζ ξ - S_cut| ≤ 2 * Δ_S }) ∪
    { ζ | realNorm2 ζ ≤ R_bad ∧ |sQuadReal ζ ξ - (-S_cut)| ≤ 2 * Δ_S })

private lemma zSliceBadSet_props {X_lo Z_lo Z_hi : ℕ} {S_cut L δ : ℝ} {ξ : ℝ × ℝ}
    (hX_pos : (0 : ℝ) < (X_lo : ℝ)) (hZ_pos : (0 : ℝ) < (Z_lo : ℝ))
    (hL : 32 ≤ L) (hZle_r : (Z_lo : ℝ) ≤ (Z_hi : ℝ)) (hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ))
    (hξ_lo : (X_lo : ℝ) ≤ realNorm2 ξ) (hδ_pos : 0 < δ)
    (hwell : δ ≤ (Z_lo : ℝ) / (512 * L ^ 6)) :
    let S_min : ℝ := ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 3)
    let Δ_S : ℝ := 8 * ((X_lo : ℝ) ^ 2) * δ
    let R_bad : ℝ := 3 * (Z_lo : ℝ)
    let D_bad := zSliceBadSet Z_lo Z_hi S_cut ξ δ S_min Δ_S R_bad
    MeasurableSet D_bad ∧ volume D_bad ≠ ⊤ ∧
      MeasureTheory.volume.real D_bad ≤ 51 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
  have hL_pos : 0 < L := by linarith
  let S_min : ℝ := ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 3)
  let Δ_S : ℝ := 8 * ((X_lo : ℝ) ^ 2) * δ
  let R_bad : ℝ := 3 * (Z_lo : ℝ)
  have h2δ_le_Z : 2 * δ ≤ (Z_lo : ℝ) := by
    have h1 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
    have h2 : (512 : ℝ) ≤ 512 * L ^ 6 := le_mul_of_one_le_right (by norm_num) h1
    have h3 : (Z_lo : ℝ) / (512 * L ^ 6) ≤ (Z_lo : ℝ) / 512 :=
      div_le_div_of_nonneg_left hZ_pos.le (by norm_num) h2
    linarith only [hwell, h3, hZ_pos]
  have h2Δ_le_Smin : 2 * Δ_S ≤ S_min := by
    dsimp [Δ_S, S_min]
    have h1 : 16 * ((X_lo : ℝ) ^ 2) * δ ≤ 16 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) / (512 * L ^ 6)) :=
      mul_le_mul_of_nonneg_left hwell (by positivity)
    have h2 : 16 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) / (512 * L ^ 6)) ≤
        ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 3) := by
      rw [show 16 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) / (512 * L ^ 6)) =
          ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (32 * L ^ 6) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h36 : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
      have h6_nn : 0 ≤ L ^ 6 := by positivity
      linarith
    linarith only [h1, h2]
  let B₁ : Set (ℝ × ℝ) := { ζ | realNorm2 ζ ≤ R_bad ∧ |ζ.2| ≤ 2 * δ }
  let B₂ : Set (ℝ × ℝ) :=
    { ζ | (Z_lo : ℝ) - 2 * δ ≤ realNorm2 ζ ∧ realNorm2 ζ ≤ (Z_lo : ℝ) + 2 * δ }
  let B₃ : Set (ℝ × ℝ) :=
    { ζ | (Z_hi : ℝ) - 2 * δ ≤ realNorm2 ζ ∧ realNorm2 ζ ≤ (Z_hi : ℝ) + 2 * δ }
  let B₄ : Set (ℝ × ℝ) := { ζ | realNorm2 ζ ≤ R_bad ∧ |sQuadReal ζ ξ - 0| ≤ S_min + 2 * Δ_S }
  let B₅ : Set (ℝ × ℝ) := { ζ | realNorm2 ζ ≤ R_bad ∧ |sQuadReal ζ ξ - S_cut| ≤ 2 * Δ_S }
  let B₆ : Set (ℝ × ℝ) := { ζ | realNorm2 ζ ≤ R_bad ∧ |sQuadReal ζ ξ - (-S_cut)| ≤ 2 * Δ_S }
  let D_bad : Set (ℝ × ℝ) := zSliceBadSet Z_lo Z_hi S_cut ξ δ S_min Δ_S R_bad
  change MeasurableSet D_bad ∧ volume D_bad ≠ ⊤ ∧
    MeasureTheory.volume.real D_bad ≤ 51 * ((Z_lo : ℝ) ^ 2) / (L ^ 3)
  have hnorm_c : Continuous (realNorm2 : ℝ × ℝ → ℝ) := continuous_fst.abs.max continuous_snd.abs
  have hsq_c : Continuous fun ζ : ℝ × ℝ => sQuadReal ζ ξ := by
    unfold sQuadReal; exact (continuous_snd.mul continuous_const).sub (continuous_fst.mul continuous_const)
  have hDbad_meas : MeasurableSet D_bad := by
    unfold D_bad zSliceBadSet
    exact (((isClosed_le hnorm_c continuous_const).measurableSet.inter
            (isClosed_le continuous_snd.abs continuous_const).measurableSet |>.union
          ((isClosed_le continuous_const hnorm_c).measurableSet.inter
            (isClosed_le hnorm_c continuous_const).measurableSet)).union
        ((isClosed_le continuous_const hnorm_c).measurableSet.inter
          (isClosed_le hnorm_c continuous_const).measurableSet)).union
      ((((isClosed_le hnorm_c continuous_const).measurableSet.inter
            (isClosed_le (hsq_c.sub continuous_const).abs continuous_const).measurableSet).union
          ((isClosed_le hnorm_c continuous_const).measurableSet.inter
            (isClosed_le (hsq_c.sub continuous_const).abs continuous_const).measurableSet)).union
        ((isClosed_le hnorm_c continuous_const).measurableSet.inter
          (isClosed_le (hsq_c.sub continuous_const).abs continuous_const).measurableSet))
  have hDbad_norm : ∀ ζ ∈ D_bad, realNorm2 ζ ≤ R_bad := by
    rintro ζ (((h1 | h2) | h3) | ((h4 | h5) | h6))
    · exact h1.1
    · dsimp [R_bad]; linarith only [h2.2, h2δ_le_Z]
    · dsimp [R_bad]; linarith only [h3.2, hZhi_r, h2δ_le_Z]
    · exact h4.1
    · exact h5.1
    · exact h6.1
  have hDbad_fin : volume D_bad ≠ ⊤ :=
    (volume_of_norm_le_fin (by dsimp [R_bad]; positivity) hDbad_norm).1
  have hZ2_L3_nn : 0 ≤ ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by positivity
  have hδ_Z2_L3 : (Z_lo : ℝ) * δ ≤ ((Z_lo : ℝ) ^ 2) / (512 * L ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hwell hZ_pos.le
    have h2 : (Z_lo : ℝ) * ((Z_lo : ℝ) / (512 * L ^ 6)) ≤ ((Z_lo : ℝ) ^ 2) / (512 * L ^ 3) := by
      rw [mul_div_assoc', ← sq]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    exact h1.trans h2
  have hvB1 : MeasureTheory.volume.real B₁ ≤ ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₁ ≤ 4 * R_bad * (2 * δ) :=
          volume_real_snd_strip_le (by dsimp [R_bad]; positivity) (by positivity)
      _ = 24 * ((Z_lo : ℝ) * δ) := by dsimp [R_bad]; ring
      _ ≤ 24 * (((Z_lo : ℝ) ^ 2) / (512 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left hδ_Z2_L3 (by norm_num)
      _ = (3 / 64 : ℝ) * (((Z_lo : ℝ) ^ 2) / (L ^ 3)) := by ring
      _ ≤ ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by linarith only [hZ2_L3_nn]
  have hvB2 : MeasureTheory.volume.real B₂ ≤ ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₂
        ≤ 8 * ((Z_lo : ℝ) + 2 * δ) * (((Z_lo : ℝ) + 2 * δ) - ((Z_lo : ℝ) - 2 * δ)) :=
          volume_real_norm_annulus_le (by linarith only [h2δ_le_Z]) (by linarith only [hδ_pos])
      _ ≤ 8 * (3 * (Z_lo : ℝ)) * (4 * δ) := by
          have : ((Z_lo : ℝ) + 2 * δ) - ((Z_lo : ℝ) - 2 * δ) = 4 * δ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (show 8 * ((Z_lo : ℝ) + 2 * δ) ≤ 8 * (3 * (Z_lo : ℝ)) by linarith only [h2δ_le_Z])
            (by positivity)
      _ = 96 * ((Z_lo : ℝ) * δ) := by ring
      _ ≤ 96 * (((Z_lo : ℝ) ^ 2) / (512 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left hδ_Z2_L3 (by norm_num)
      _ = (3 / 16 : ℝ) * (((Z_lo : ℝ) ^ 2) / (L ^ 3)) := by ring
      _ ≤ ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by linarith only [hZ2_L3_nn]
  have hvB3 : MeasureTheory.volume.real B₃ ≤ ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₃
        ≤ 8 * ((Z_hi : ℝ) + 2 * δ) * (((Z_hi : ℝ) + 2 * δ) - ((Z_hi : ℝ) - 2 * δ)) :=
          volume_real_norm_annulus_le (by linarith only [h2δ_le_Z, hZle_r]) (by linarith only [hδ_pos])
      _ ≤ 8 * (3 * (Z_lo : ℝ)) * (4 * δ) := by
          have : ((Z_hi : ℝ) + 2 * δ) - ((Z_hi : ℝ) - 2 * δ) = 4 * δ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (show 8 * ((Z_hi : ℝ) + 2 * δ) ≤ 8 * (3 * (Z_lo : ℝ)) by linarith only [hZhi_r, h2δ_le_Z])
            (by positivity)
      _ = 96 * ((Z_lo : ℝ) * δ) := by ring
      _ ≤ 96 * (((Z_lo : ℝ) ^ 2) / (512 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left hδ_Z2_L3 (by norm_num)
      _ = (3 / 16 : ℝ) * (((Z_lo : ℝ) ^ 2) / (L ^ 3)) := by ring
      _ ≤ ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by linarith only [hZ2_L3_nn]
  have h4R_nn : 0 ≤ 4 * R_bad := by dsimp [R_bad]; positivity
  have hvB4 : MeasureTheory.volume.real B₄ ≤ 24 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₄
        ≤ (4 * R_bad * (S_min + 2 * Δ_S)) / ((X_lo : ℝ) ^ 2) :=
          volume_real_linear_sQuad_strip_le hX_pos (by dsimp [R_bad]; positivity)
            (by dsimp [S_min, Δ_S]; positivity) hξ_lo
      _ ≤ (4 * R_bad * (2 * S_min)) / ((X_lo : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (show S_min + 2 * Δ_S ≤ 2 * S_min by linarith only [h2Δ_le_Smin]) h4R_nn)
            (by positivity)
      _ = 24 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
          dsimp [R_bad, S_min]; field_simp [hX_pos.ne', hL_pos.ne']; ring
  have hvB5 : MeasureTheory.volume.real B₅ ≤ 12 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₅
        ≤ (4 * R_bad * (2 * Δ_S)) / ((X_lo : ℝ) ^ 2) :=
          volume_real_linear_sQuad_strip_le hX_pos (by dsimp [R_bad]; positivity)
            (by dsimp [Δ_S]; positivity) hξ_lo
      _ ≤ (4 * R_bad * S_min) / ((X_lo : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2Δ_le_Smin h4R_nn)
            (by positivity)
      _ = 12 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
          dsimp [R_bad, S_min]; field_simp [hX_pos.ne', hL_pos.ne']; ring
  have hvB6 : MeasureTheory.volume.real B₆ ≤ 12 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₆
        ≤ (4 * R_bad * (2 * Δ_S)) / ((X_lo : ℝ) ^ 2) :=
          volume_real_linear_sQuad_strip_le hX_pos (by dsimp [R_bad]; positivity)
            (by dsimp [Δ_S]; positivity) hξ_lo
      _ ≤ (4 * R_bad * S_min) / ((X_lo : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2Δ_le_Smin h4R_nn)
            (by positivity)
      _ = 12 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
          dsimp [R_bad, S_min]; field_simp [hX_pos.ne', hL_pos.ne']; ring
  have hfin_sub : ∀ S : Set (ℝ × ℝ), S ⊆ D_bad → volume S ≠ ⊤ := fun S hS =>
    ne_top_of_le_ne_top hDbad_fin (measure_mono hS)
  have hvol_Dbad : MeasureTheory.volume.real D_bad ≤ 51 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by
    change MeasureTheory.volume.real (((B₁ ∪ B₂) ∪ B₃) ∪ ((B₄ ∪ B₅) ∪ B₆)) ≤ _
    have h12 := volume_real_union_le
      (hfin_sub B₁ (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))
      (hfin_sub B₂ (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)))
    have h123 := volume_real_union_le
      (hfin_sub (B₁ ∪ B₂) (Set.subset_union_left.trans Set.subset_union_left))
      (hfin_sub B₃ (Set.subset_union_right.trans Set.subset_union_left))
    have h45 := volume_real_union_le
      (hfin_sub B₄ (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_right)))
      (hfin_sub B₅ (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_right)))
    have h456 := volume_real_union_le
      (hfin_sub (B₄ ∪ B₅) (Set.subset_union_left.trans Set.subset_union_right))
      (hfin_sub B₆ (Set.subset_union_right.trans Set.subset_union_right))
    have hall := volume_real_union_le
      (hfin_sub ((B₁ ∪ B₂) ∪ B₃) Set.subset_union_left)
      (hfin_sub ((B₄ ∪ B₅) ∪ B₆) Set.subset_union_right)
    have heq : ((Z_lo : ℝ) ^ 2) / (L ^ 3) + ((Z_lo : ℝ) ^ 2) / (L ^ 3) +
        ((Z_lo : ℝ) ^ 2) / (L ^ 3) + 24 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) +
        12 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) + 12 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) =
        51 * ((Z_lo : ℝ) ^ 2) / (L ^ 3) := by ring
    linarith only [h12, h123, h45, h456, hall, hvB1, hvB2, hvB3, hvB4, hvB5, hvB6, heq]
  exact ⟨hDbad_meas, hDbad_fin, hvol_Dbad⟩

/-- **Regime 1 Well-Rounded `z`-Sublattice-to-Integral Comparison Theorem**:
At fixed `x` (`X_lo < ‖x‖_∞ ≤ X_hi`), compares the discrete `z'`-sublattice sum of
`normShavedYArea B H (hypScaleE E₀ c_inv ξ (ℓ • z')) ξ (ℓ • z')` over `contZSliceSet Z_lo Z_hi S_cut ξ`
with `(1 / (m' * ℓ²)) * ∫_{contZSliceSet} normShavedYArea` whenever the Gauss–Lagrange basis `(u, w)`
has cell radius `(1/2) ℓ (‖u‖_∞ + ‖w‖_∞) ≤ Z_lo / (512 (log B)^6)`. -/
theorem abs_zSublattice_sum_sub_integral_le {B H : ℝ}
    (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    {E₀ c_inv S_cut : ℝ} (hE₀_nn : 0 ≤ E₀) (hc_nn : 0 ≤ c_inv)
    (_hS_nn : 0 ≤ S_cut) (hE_ge1 : 1 ≤ E₀ + c_inv * S_cut)
    {ξ : ℝ × ℝ} {v u w s₀ : ℤ × ℤ}
    (hξ_lo : (X_lo : ℝ) ≤ realNorm2 ξ) (hξ_hi_raw : realNorm2 ξ ≤ (X_hi : ℝ))
    {m' ℓ : ℕ} (hm' : 1 ≤ m') (hℓ : 1 ≤ ℓ) (hs₀ : MaxNorm2 s₀ < ℓ)
    (hbas : IsSublatticeBasis v m' u w)
    (hdet : F1Int u w = (m' : ℤ))
    (hu_pos : 1 ≤ MaxNorm2 u) (hu_le_2w : (MaxNorm2 u : ℝ) ≤ 2 * (MaxNorm2 w : ℝ))
    (hcoerc : ∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 u : ℝ)) (|b| * (MaxNorm2 w : ℝ)) ≤
        realNorm2 (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (a, b)))
    (hwell : (1 / 2 : ℝ) * (ℓ : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) ≤
      (Z_lo : ℝ) / (512 * (Real.log B) ^ 6)) :
    |(∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
          (intCast2 s₀ + (ℓ : ℝ) • intCast2 z') ∈ contZSliceSet Z_lo Z_hi S_cut ξ ∧
            (m' : ℤ) ∣ F1Int v z'),
        normShavedYArea B H
          (hypScaleE E₀ c_inv ξ (intCast2 s₀ + (ℓ : ℝ) • intCast2 z'))
          ξ (intCast2 s₀ + (ℓ : ℝ) • intCast2 z')) -
      (1 / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) *
        (∫ ζ in contZSliceSet Z_lo Z_hi S_cut ξ,
          normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ)| ≤
      (160000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * (Real.log B) ^ 2) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_ge1 : 1 ≤ X_lo := (X_cut_ge_one_hyp hB).trans hX_cut
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut
    unfold Z_cut
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
    push_cast; linarith
  have hZhi_ge1 : 1 ≤ Z_hi := by omega
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
  have hZle_r : (Z_lo : ℝ) ≤ (Z_hi : ℝ) := by exact_mod_cast hZ_le
  have hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
  have hξ_hi : realNorm2 ξ ≤ 2 * (X_lo : ℝ) := hξ_hi_raw.trans hXhi_r
  have hξ_ge1 : 1 ≤ realNorm2 ξ := le_trans (by exact_mod_cast hX_ge1) hξ_lo
  let L := Real.log B
  let ε : ℝ := 1 / (L ^ 3)
  let δ : ℝ := (1 / 2 : ℝ) * (ℓ : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ))
  let S_min : ℝ := ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 3)
  let Δ_S : ℝ := 8 * ((X_lo : ℝ) ^ 2) * δ
  let R_bad : ℝ := 3 * (Z_lo : ℝ)
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (MaxNorm2 u : ℝ) := by exact_mod_cast hu_pos
    dsimp [δ]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_hi : ε ≤ 1 / 16 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (pow_pos hL_pos 3) (by norm_num : (0 : ℝ) < 16)]
    have : (32 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    linarith
  have hSmin_pos : 0 < S_min := by dsimp [S_min]; positivity
  have h2δ_le_Z : 2 * δ ≤ (Z_lo : ℝ) := by
    have h1 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
    have h2 : (512 : ℝ) ≤ 512 * L ^ 6 := le_mul_of_one_le_right (by norm_num) h1
    have h3 : (Z_lo : ℝ) / (512 * L ^ 6) ≤ (Z_lo : ℝ) / 512 :=
      div_le_div_of_nonneg_left hZ_pos.le (by norm_num) h2
    dsimp only [δ]; linarith only [hwell, h3, hZ_pos]
  have hΔ_le_epsS : Δ_S ≤ (ε / 64) * S_min := by
    dsimp [Δ_S, ε, S_min]
    have h1 : 8 * ((X_lo : ℝ) ^ 2) * δ ≤
        8 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) / (512 * L ^ 6)) :=
      mul_le_mul_of_nonneg_left hwell (by positivity)
    have heq : 8 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) / (512 * L ^ 6)) =
        (1 / (L ^ 3) / 64) * (((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 3)) := by
      field_simp [hL_pos.ne']; ring
    linarith only [h1, heq]
  have hsQuad_lip : ∀ ζ₁ ζ₂ : ℝ × ℝ, realNorm2 (ζ₁ - ζ₂) ≤ δ →
      |sQuadReal ζ₁ ξ - sQuadReal ζ₂ ξ| ≤ Δ_S := by
    intro ζ₁ ζ₂ hd
    have h1 : |ζ₁.1 - ζ₂.1| ≤ δ := (le_max_left _ _).trans hd
    have h2 : |ζ₁.2 - ζ₂.2| ≤ δ := (le_max_right _ _).trans hd
    have hx1 : ξ.1 ^ 2 ≤ 4 * (X_lo : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg ξ.1) ((le_max_left _ _).trans hξ_hi) 2
      rw [sq_abs] at this; linarith only [this]
    have hx2 : ξ.2 ^ 2 ≤ 4 * (X_lo : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg ξ.2) ((le_max_right _ _).trans hξ_hi) 2
      rw [sq_abs] at this; linarith only [this]
    have heq : sQuadReal ζ₁ ξ - sQuadReal ζ₂ ξ =
        (ζ₁.2 - ζ₂.2) * ξ.1 ^ 2 + (-(ζ₁.1 - ζ₂.1)) * ξ.2 ^ 2 := by
      unfold sQuadReal; ring
    rw [heq]
    calc |(ζ₁.2 - ζ₂.2) * ξ.1 ^ 2 + (-(ζ₁.1 - ζ₂.1)) * ξ.2 ^ 2|
        ≤ |(ζ₁.2 - ζ₂.2) * ξ.1 ^ 2| + |(-(ζ₁.1 - ζ₂.1)) * ξ.2 ^ 2| :=
          abs_add_le _ _
      _ = |ζ₁.2 - ζ₂.2| * ξ.1 ^ 2 + |ζ₁.1 - ζ₂.1| * ξ.2 ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (sq_nonneg ξ.1), abs_of_nonneg (sq_nonneg ξ.2)]
      _ ≤ δ * (4 * (X_lo : ℝ) ^ 2) + δ * (4 * (X_lo : ℝ) ^ 2) :=
          add_le_add (mul_le_mul h2 hx1 (sq_nonneg _) hδ_pos.le)
            (mul_le_mul h1 hx2 (sq_nonneg _) hδ_pos.le)
      _ = Δ_S := by dsimp [Δ_S]; ring
  let D_good : Set (ℝ × ℝ) :=
    { ζ | δ < ζ.2 ∧ (Z_lo : ℝ) + δ < realNorm2 ζ ∧ realNorm2 ζ ≤ (Z_hi : ℝ) - δ ∧
      max S_min S_cut + Δ_S ≤ |sQuadReal ζ ξ| }
  let M_sup : ℝ := (64 * H * L) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  let M_err : ℝ := (8000 * H) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * (L ^ 2))
  obtain ⟨hDbad_meas, hDbad_fin, hvol_Dbad⟩ :=
    zSliceBadSet_props (S_cut := S_cut) hX_pos hZ_pos hL hZle_r hZhi_r hξ_lo hδ_pos hwell
  have hf_meas : Measurable (fun ζ : ℝ × ℝ =>
      normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ) :=
    (measurable_normShavedYArea B H).comp
      ((measurable_hypScaleE E₀ c_inv).comp (measurable_const.prodMk measurable_id) |>.prodMk
        (measurable_const.prodMk measurable_id))
  have hf_nn : ∀ ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ,
      0 ≤ normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ := by
    intro ζ _; unfold normShavedYArea
    split_ifs with hE
    · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
    · exact le_rfl
  have hf_le : ∀ ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ,
      normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ ≤ M_sup := by
    intro ζ ⟨_, hlo, _, _⟩
    have hζ2 : 2 ≤ realNorm2 ζ := le_trans (by exact_mod_cast hZ_ge2) hlo.le
    calc normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
        ≤ (64 * H * L) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
          normShavedYArea_le_div hB hH_pos hH_hi _ hξ_ge1 hζ2
      _ ≤ M_sup := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hX_pos.le hξ_lo 2)
            (pow_le_pow_left₀ hZ_pos.le hlo.le 2) (by positivity) (by positivity))
  have hcell_dist : ∀ ab : ℤ × ℤ, ∀ p' ∈ sublatticeCell u w ab.1 ab.2,
      realNorm2 ((ℓ : ℝ) • p' - (ℓ : ℝ) • intCast2 (latPt2 u w ab)) ≤ δ := by
    intro ab p' hp'
    have heq : (ℓ : ℝ) • p' - (ℓ : ℝ) • intCast2 (latPt2 u w ab) =
        (ℓ : ℝ) • (p' - intCast2 (latPt2 u w ab)) := by ext <;> dsimp <;> ring
    rw [heq, realNorm2_smul_nonneg hℓ_pos.le]
    have hc := realNorm2_sub_center_of_mem_sublatticeCell hp'
    dsimp [δ, latPt2] at hc ⊢
    nlinarith only [hc, hℓ_pos]
  let T_sh : ℝ × ℝ → ℝ × ℝ := fun q => intCast2 s₀ + q
  have hT_cont : Continuous T_sh := continuous_const.add continuous_id
  have hgood_cell : ∀ ab : ℤ × ℤ, ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ T_sh ⁻¹' D_good →
      (∀ p' ∈ sublatticeCell u w ab.1 ab.2,
        ((ℓ : ℝ) • p') ∈ T_sh ⁻¹' (contZSliceSet Z_lo Z_hi S_cut ξ) ∧
        |normShavedYArea B H (hypScaleE E₀ c_inv ξ (T_sh ((ℓ : ℝ) • p')))
            ξ (T_sh ((ℓ : ℝ) • p')) -
          normShavedYArea B H
            (hypScaleE E₀ c_inv ξ (T_sh ((ℓ : ℝ) • intCast2 (latPt2 u w ab))))
            ξ (T_sh ((ℓ : ℝ) • intCast2 (latPt2 u w ab)))| ≤ M_err) := by
    intro ab ⟨hζ2_gt, hlo_gt, hhi_le, hs_ge⟩ p' hp'
    set ζ := T_sh ((ℓ : ℝ) • intCast2 (latPt2 u w ab))
    set ζ' := T_sh ((ℓ : ℝ) • p')
    have hd : realNorm2 (ζ' - ζ) ≤ δ := by
      have hsub : ζ' - ζ = (ℓ : ℝ) • p' - (ℓ : ℝ) • intCast2 (latPt2 u w ab) := by
        dsimp [ζ', ζ, T_sh]; ext <;> dsimp <;> ring
      rw [hsub]; exact hcell_dist ab p' hp'
    have hnorm_d : |realNorm2 ζ' - realNorm2 ζ| ≤ δ := (abs_realNorm2_sub_le ζ' ζ).trans hd
    have h2_d : |ζ'.2 - ζ.2| ≤ δ := (le_max_right _ _).trans hd
    have hs_abs_d : |(|sQuadReal ζ' ξ| - |sQuadReal ζ ξ|)| ≤ Δ_S :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (hsQuad_lip ζ' ζ hd)
    have hmem_D : ζ' ∈ contZSliceSet Z_lo Z_hi S_cut ξ := by
      refine ⟨by linarith [(abs_le.mp h2_d).1],
        by linarith [(abs_le.mp hnorm_d).1],
        by linarith [(abs_le.mp hnorm_d).2], ?_⟩
      have h1 : max S_min S_cut ≤ |sQuadReal ζ' ξ| := by
        linarith [(abs_le.mp hs_abs_d).1, hs_ge]
      exact (le_max_right _ _).trans h1
    refine ⟨hmem_D, ?_⟩
    have hζ_lo : (Z_lo : ℝ) ≤ realNorm2 ζ := by linarith only [hlo_gt, hδ_pos]
    have hζ_ge2 : 2 ≤ realNorm2 ζ := le_trans (by exact_mod_cast hZ_ge2) hζ_lo
    have hSmin_le : S_min ≤ |sQuadReal ζ ξ| := by
      have : S_min ≤ max S_min S_cut := le_max_left _ _
      linarith only [this, hs_ge, show 0 ≤ Δ_S by dsimp [Δ_S]; positivity]
    have hScut_le : S_cut ≤ |sQuadReal ζ ξ| := by
      have : S_cut ≤ max S_min S_cut := le_max_right _ _
      linarith only [this, hs_ge, show 0 ≤ Δ_S by dsimp [Δ_S]; positivity]
    have hE_ge : 1 ≤ hypScaleE E₀ c_inv ξ ζ := by
      unfold hypScaleE
      have := mul_le_mul_of_nonneg_left hScut_le hc_nn
      linarith only [hE_ge1, this]
    have hδ_z : δ ≤ (ε / 16) * realNorm2 ζ := by
      have h1 : (Z_lo : ℝ) / (512 * L ^ 6) ≤ (ε / 16) * (Z_lo : ℝ) := by
        dsimp [ε]
        rw [show (1 / L ^ 3 / 16) * (Z_lo : ℝ) = (Z_lo : ℝ) / (16 * L ^ 3) by ring]
        refine div_le_div_of_nonneg_left hZ_pos.le (by positivity) ?_
        have h36 : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
        have h6_nn : 0 ≤ L ^ 6 := by positivity
        linarith
      exact hwell.trans (h1.trans (mul_le_mul_of_nonneg_left hζ_lo (by positivity)))
    have hδ_S : ((realNorm2 ξ) ^ 2 * δ) / S_min ≤ ε / 64 := by
      have hξ_sq : (realNorm2 ξ) ^ 2 ≤ 4 * (X_lo : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (realNorm2_nonneg _) hξ_hi 2; linarith only [this]
      calc ((realNorm2 ξ) ^ 2 * δ) / S_min
          ≤ (4 * (X_lo : ℝ) ^ 2 * δ) / S_min :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hξ_sq hδ_pos.le) hSmin_pos.le
        _ ≤ Δ_S / S_min := div_le_div_of_nonneg_right
            (by
              dsimp [Δ_S]
              have : 0 ≤ (X_lo : ℝ) ^ 2 * δ := by positivity
              linarith) hSmin_pos.le
        _ ≤ ε / 64 := (div_le_iff₀ hSmin_pos).mpr hΔ_le_epsS
    have hE_diff : |hypScaleE E₀ c_inv ξ ζ' - hypScaleE E₀ c_inv ξ ζ| ≤
        (ε / 4) * hypScaleE E₀ c_inv ξ ζ := by
      unfold hypScaleE
      have heq : (E₀ + c_inv * |sQuadReal ζ' ξ|) -
          (E₀ + c_inv * |sQuadReal ζ ξ|) =
          c_inv * (|sQuadReal ζ' ξ| - |sQuadReal ζ ξ|) := by ring
      rw [heq, abs_mul, abs_of_nonneg hc_nn]
      have h1 : Δ_S ≤ (ε / 4) * |sQuadReal ζ ξ| := by
        calc Δ_S ≤ (ε / 64) * S_min := hΔ_le_epsS
          _ ≤ (ε / 4) * S_min :=
              mul_le_mul_of_nonneg_right (by linarith only [hε_pos]) hSmin_pos.le
          _ ≤ (ε / 4) * |sQuadReal ζ ξ| :=
              mul_le_mul_of_nonneg_left hSmin_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (hs_abs_d.trans h1) hc_nn
      have h3 : 0 ≤ (ε / 4) * E₀ := mul_nonneg (by positivity) hE₀_nn
      linarith only [h2, h3]
    have hpert := abs_normShavedYArea_sub_of_zeta_perturb hB hH_pos hH_hi hE_ge hSmin_pos
      hξ_ge1 hζ_ge2 hSmin_le hδ_pos.le hd hε_pos hε_hi hδ_z hδ_S hE_diff
    calc |normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ') ξ ζ' -
            normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ|
        ≤ (8000 * ε * H * L) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := hpert
      _ ≤ (8000 * ε * H * L) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul (pow_le_pow_left₀ hX_pos.le hξ_lo 2)
              (pow_le_pow_left₀ hZ_pos.le hζ_lo 2) (by positivity) (by positivity))
      _ = M_err := by dsimp [ε, M_err]; field_simp [hL_pos.ne']
  have hbad_cell : ∀ ab : ℤ × ℤ, ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∉ T_sh ⁻¹' D_good →
      (∃ p₀ ∈ sublatticeCell u w ab.1 ab.2,
        ((ℓ : ℝ) • p₀) ∈ T_sh ⁻¹' (contZSliceSet Z_lo Z_hi S_cut ξ)) →
      (∀ p' ∈ sublatticeCell u w ab.1 ab.2,
        ((ℓ : ℝ) • p') ∈ T_sh ⁻¹' (zSliceBadSet Z_lo Z_hi S_cut ξ δ S_min Δ_S R_bad)) := by
    intro ab hng ⟨p₀, hp₀_c, hζ₀_2, hζ₀_lo, hζ₀_hi, hζ₀_s⟩ p' hp'_c
    change T_sh ((ℓ : ℝ) • p') ∈ zSliceBadSet Z_lo Z_hi S_cut ξ δ S_min Δ_S R_bad
    unfold zSliceBadSet
    set ζ := T_sh ((ℓ : ℝ) • intCast2 (latPt2 u w ab))
    set ζ₀ := T_sh ((ℓ : ℝ) • p₀)
    set ζ' := T_sh ((ℓ : ℝ) • p')
    have hd₀ : realNorm2 (ζ₀ - ζ) ≤ δ := by
      have hsub : ζ₀ - ζ = (ℓ : ℝ) • p₀ - (ℓ : ℝ) • intCast2 (latPt2 u w ab) := by
        dsimp [ζ₀, ζ, T_sh]; ext <;> dsimp <;> ring
      rw [hsub]; exact hcell_dist ab p₀ hp₀_c
    have hd' : realNorm2 (ζ' - ζ) ≤ δ := by
      have hsub : ζ' - ζ = (ℓ : ℝ) • p' - (ℓ : ℝ) • intCast2 (latPt2 u w ab) := by
        dsimp [ζ', ζ, T_sh]; ext <;> dsimp <;> ring
      rw [hsub]; exact hcell_dist ab p' hp'_c
    have hn₀ := (abs_realNorm2_sub_le ζ₀ ζ).trans hd₀
    have hn' := (abs_realNorm2_sub_le ζ' ζ).trans hd'
    have h2₀ : |ζ₀.2 - ζ.2| ≤ δ := (le_max_right _ _).trans hd₀
    have h2' : |ζ'.2 - ζ.2| ≤ δ := (le_max_right _ _).trans hd'
    have hs₀ : |(|sQuadReal ζ₀ ξ| - |sQuadReal ζ ξ|)| ≤ Δ_S :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (hsQuad_lip ζ₀ ζ hd₀)
    have hs' : |(|sQuadReal ζ' ξ| - |sQuadReal ζ ξ|)| ≤ Δ_S :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (hsQuad_lip ζ' ζ hd')
    have hζ'_rb : realNorm2 ζ' ≤ R_bad := by
      dsimp [R_bad]
      linarith [(abs_le.mp hn₀).1, (abs_le.mp hn').2, hζ₀_hi, hZhi_r, h2δ_le_Z]
    by_cases hc1 : δ < ζ.2
    · by_cases hc2 : (Z_lo : ℝ) + δ < realNorm2 ζ
      · by_cases hc3 : realNorm2 ζ ≤ (Z_hi : ℝ) - δ
        · have hc4 : |sQuadReal ζ ξ| < max S_min S_cut + Δ_S := by
            by_contra hge; exact hng ⟨hc1, hc2, hc3, not_lt.mp hge⟩
          rcases max_choice S_min S_cut with hmax | hmax
          · rw [hmax] at hc4
            refine Or.inr (Or.inl (Or.inl ⟨hζ'_rb, ?_⟩))
            rw [sub_zero]
            linarith [(abs_le.mp hs').2, hc4]
          · rw [hmax] at hc4
            have hlo_s : S_cut - 2 * Δ_S ≤ |sQuadReal ζ' ξ| := by
              linarith [(abs_le.mp hs₀).2, (abs_le.mp hs').1, hζ₀_s]
            have hhi_s : |sQuadReal ζ' ξ| ≤ S_cut + 2 * Δ_S := by
              linarith [(abs_le.mp hs').2, hc4]
            by_cases hsign : 0 ≤ sQuadReal ζ' ξ
            · rw [abs_of_nonneg hsign] at hlo_s hhi_s
              exact Or.inr (Or.inl (Or.inr ⟨hζ'_rb, abs_le.mpr ⟨by linarith, by linarith⟩⟩))
            · rw [abs_of_neg (lt_of_not_ge hsign)] at hlo_s hhi_s
              exact Or.inr (Or.inr ⟨hζ'_rb, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
        · rw [not_le] at hc3
          exact Or.inl (Or.inr ⟨by linarith [(abs_le.mp hn').1],
            by linarith [(abs_le.mp hn₀).1, (abs_le.mp hn').2, hζ₀_hi]⟩)
      · rw [not_lt] at hc2
        exact Or.inl (Or.inl (Or.inr ⟨by linarith [(abs_le.mp hn₀).2, (abs_le.mp hn').1, hζ₀_lo],
          by linarith [(abs_le.mp hn').2]⟩))
    · rw [not_lt] at hc1
      refine Or.inl (Or.inl (Or.inl ⟨hζ'_rb, abs_le.mpr ⟨?_, ?_⟩⟩))
      · linarith [(abs_le.mp h2₀).2, (abs_le.mp h2').1, hζ₀_2]
      · linarith [(abs_le.mp h2').2, hc1]
  let D₀ := contZSliceSet Z_lo Z_hi S_cut ξ
  let Dbad₀ := zSliceBadSet Z_lo Z_hi S_cut ξ δ S_min Δ_S R_bad
  have hD₀_meas : MeasurableSet D₀ := measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ
  have hDsh_meas : MeasurableSet (T_sh ⁻¹' D₀) := hD₀_meas.preimage hT_cont.measurable
  have hDbadsh_meas : MeasurableSet (T_sh ⁻¹' Dbad₀) := hDbad_meas.preimage hT_cont.measurable
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hvol_sh : ∀ S : Set (ℝ × ℝ), volume (T_sh ⁻¹' S) = volume S :=
    fun S => MeasureTheory.measure_preimage_add (volume : Measure (ℝ × ℝ)) (intCast2 s₀) S
  have hvol_r_sh : ∀ S : Set (ℝ × ℝ),
      MeasureTheory.volume.real (T_sh ⁻¹' S) = MeasureTheory.volume.real S := by
    intro S; simp only [MeasureTheory.measureReal_def, hvol_sh]
  have hDbadsh_fin : volume (T_sh ⁻¹' Dbad₀) ≠ ⊤ := by rw [hvol_sh]; exact hDbad_fin
  have hsub_Rsh : ∀ q ∈ T_sh ⁻¹' D₀, realNorm2 q ≤ ((Z_hi + ℓ : ℕ) : ℝ) := by
    intro q hq
    have h1 : realNorm2 (intCast2 s₀ + q) ≤ (Z_hi : ℝ) := hq.2.2.1
    have h2 : realNorm2 (intCast2 s₀) ≤ (ℓ : ℝ) := by
      rw [realNorm2_intCast2]; exact_mod_cast hs₀.le
    have htri : realNorm2 q ≤ realNorm2 (intCast2 s₀ + q) + realNorm2 (intCast2 s₀) := by
      have h3 : q = (intCast2 s₀ + q) - intCast2 s₀ := by ext <;> dsimp <;> ring
      conv_lhs => rw [h3]
      unfold realNorm2; dsimp
      exact max_le
        ((abs_sub _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((abs_sub _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    push_cast; linarith only [htri, h1, h2]
  have hZhi_ℓ_ge1 : 1 ≤ Z_hi + ℓ := by omega
  have htiling_raw := abs_sublattice_tiling_sub_integral_le hm' hℓ hZhi_ℓ_ge1 hbas hdet hu_pos hu_le_2w
    hcoerc hDsh_meas hDbadsh_meas hsub_Rsh hDbadsh_fin
    (by dsimp [M_sup]; positivity) (by dsimp [M_err]; positivity)
    (hf_meas.comp hT_cont.measurable)
    (fun q hq => hf_nn (T_sh q) hq) (fun q hq => hf_le (T_sh q) hq) hgood_cell hbad_cell
  have hbox_eq :
      (intBox2 (Z_hi + ℓ)).filter (fun z' =>
        ((ℓ : ℝ) • intCast2 z') ∈ T_sh ⁻¹' D₀ ∧ (m' : ℤ) ∣ F1Int v z') =
      (intBox2 Z_hi).filter (fun z' =>
        (intCast2 s₀ + (ℓ : ℝ) • intCast2 z') ∈ D₀ ∧ (m' : ℤ) ∣ F1Int v z') := by
    ext z'
    simp only [Finset.mem_filter, mem_intBox2_iff, Set.mem_preimage, T_sh]
    refine ⟨fun ⟨_, hmem, hdvd⟩ => ⟨?_, hmem, hdvd⟩,
      fun ⟨hnorm, hmem, hdvd⟩ => ⟨hnorm.trans (Nat.le_add_right _ _), hmem, hdvd⟩⟩
    have hnorm_sh : realNorm2 (intCast2 s₀ + (ℓ : ℝ) • intCast2 z') ≤ (Z_hi : ℝ) := hmem.2.2.1
    have hcoord : ∀ (s zc : ℤ), s.natAbs < ℓ →
        |(s : ℝ) + (ℓ : ℝ) * (zc : ℝ)| ≤ (Z_hi : ℝ) → zc.natAbs ≤ Z_hi := by
      intro s zc hs_lt habs_r
      have habs_z : |(s + (ℓ : ℤ) * zc)| ≤ (Z_hi : ℤ) := by
        have : (|(s + (ℓ : ℤ) * zc : ℤ)| : ℝ) ≤ (Z_hi : ℝ) := by push_cast; exact habs_r
        exact_mod_cast this
      have hs_z : |s| ≤ (ℓ : ℤ) - 1 := by
        have : s.natAbs ≤ ℓ - 1 := by omega
        have h1 : (|s| : ℤ) = (s.natAbs : ℤ) := Int.abs_eq_natAbs s
        rw [h1]; omega
      have hprod_le : (ℓ : ℤ) * (zc.natAbs : ℤ) - ((ℓ : ℤ) - 1) ≤ (Z_hi : ℤ) := by
        have h1 : |(ℓ : ℤ) * zc| - |s| ≤ |s + (ℓ : ℤ) * zc| := by
          have := abs_sub_abs_le_abs_sub ((ℓ : ℤ) * zc) (-s)
          simpa [sub_neg_eq_add, add_comm] using this
        have h2 : |(ℓ : ℤ) * zc| = (ℓ : ℤ) * (zc.natAbs : ℤ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ), Int.abs_eq_natAbs]
        linarith only [h1, h2, hs_z, habs_z]
      rcases eq_zero_or_pos zc.natAbs with h0 | hpos
      · omega
      · have hk1 : (1 : ℤ) ≤ (zc.natAbs : ℤ) := by exact_mod_cast hpos
        have hl1 : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
        have hge : (zc.natAbs : ℤ) ≤ (ℓ : ℤ) * (zc.natAbs : ℤ) - ((ℓ : ℤ) - 1) := by
          nlinarith only [hk1, hl1]
        have : (zc.natAbs : ℤ) ≤ (Z_hi : ℤ) := hge.trans hprod_le
        exact_mod_cast this
    have hs1 : s₀.1.natAbs < ℓ := lt_of_le_of_lt (le_max_left _ _) hs₀
    have hs2 : s₀.2.natAbs < ℓ := lt_of_le_of_lt (le_max_right _ _) hs₀
    exact max_le
      (hcoord s₀.1 z'.1 hs1 ((le_max_left _ _).trans hnorm_sh))
      (hcoord s₀.2 z'.2 hs2 ((le_max_right _ _).trans hnorm_sh))
  have hint_eq :
      (∫ q in T_sh ⁻¹' D₀,
        normShavedYArea B H (hypScaleE E₀ c_inv ξ (T_sh q)) ξ (T_sh q)) =
      ∫ ζ in D₀, normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ := by
    let g₀ : ℝ × ℝ → ℝ := D₀.indicator
      (fun ζ => normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
    have hind : ((T_sh ⁻¹' D₀).indicator fun q =>
        normShavedYArea B H (hypScaleE E₀ c_inv ξ (T_sh q)) ξ (T_sh q)) =
        fun q => g₀ (intCast2 s₀ + q) := by
      ext q
      by_cases hq : T_sh q ∈ D₀ <;> simp [g₀, T_sh, hq]
    rw [← MeasureTheory.integral_indicator hDsh_meas, hind,
        MeasureTheory.integral_add_left_eq_self g₀ (intCast2 s₀),
        MeasureTheory.integral_indicator hD₀_meas]
  dsimp only [Function.comp] at htiling_raw
  rw [hbox_eq, hint_eq, hvol_r_sh D₀, hvol_r_sh Dbad₀] at htiling_raw
  have htiling := htiling_raw
  have hvol_D : MeasureTheory.volume.real (contZSliceSet Z_lo Z_hi S_cut ξ) ≤
      16 * ((Z_lo : ℝ) ^ 2) := by
    have hv := (volume_of_norm_le_fin
      (S := contZSliceSet Z_lo Z_hi S_cut ξ) (by positivity : 0 ≤ 2 * (Z_lo : ℝ))
      (fun ζ hζ => hζ.2.2.1.trans hZhi_r)).2
    linarith only [hv]
  have hterm1 :
      (MeasureTheory.volume.real (contZSliceSet Z_lo Z_hi S_cut ξ) /
          ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err ≤
        (128000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
    calc (MeasureTheory.volume.real (contZSliceSet Z_lo Z_hi S_cut ξ) /
            ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err
        ≤ ((16 * ((Z_lo : ℝ) ^ 2)) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hvol_D (by positivity))
            (by dsimp [M_err]; positivity)
      _ = (128000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
          dsimp [M_err, L]; field_simp [hm'_pos.ne', hℓ_pos.ne', hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
  have hterm2 :
      (MeasureTheory.volume.real
          (zSliceBadSet Z_lo Z_hi S_cut ξ δ S_min Δ_S R_bad) /
          ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup ≤
        (32000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
    calc (MeasureTheory.volume.real
            (zSliceBadSet Z_lo Z_hi S_cut ξ δ S_min Δ_S R_bad) /
            ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup
        ≤ ((51 * ((Z_lo : ℝ) ^ 2) / (L ^ 3)) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hvol_Dbad (by positivity))
            (by dsimp [M_sup]; positivity)
      _ = (3264 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
          dsimp [M_sup, L]; field_simp [hm'_pos.ne', hℓ_pos.ne', hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
      _ ≤ (32000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact (htiling.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

private def xSliceBadSet (X_lo X_hi : ℕ) (S_cut : ℝ) (ζ : ℝ × ℝ)
    (δ X_min S_min Δ_S R_bad : ℝ) : Set (ℝ × ℝ) :=
  ((({ ξ | realNorm2 ξ ≤ R_bad ∧ |ξ.1| ≤ 3 * X_min } ∪
     { ξ | realNorm2 ξ ≤ R_bad ∧ |ξ.2| ≤ 3 * X_min }) ∪
    ({ ξ | (X_lo : ℝ) - 2 * δ ≤ realNorm2 ξ ∧ realNorm2 ξ ≤ (X_lo : ℝ) + 2 * δ } ∪
     { ξ | (X_hi : ℝ) - 2 * δ ≤ realNorm2 ξ ∧ realNorm2 ξ ≤ (X_hi : ℝ) + 2 * δ })) ∪
   (({ ξ | realNorm2 ξ ≤ R_bad ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
       |sQuadReal ζ ξ - 0| ≤ S_min + 2 * Δ_S } ∪
     { ξ | realNorm2 ξ ≤ R_bad ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
       |sQuadReal ζ ξ - S_cut| ≤ 2 * Δ_S }) ∪
    { ξ | realNorm2 ξ ≤ R_bad ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ ξ - (-S_cut)| ≤ 2 * Δ_S }))

private lemma xSliceBadSet_props {X_lo X_hi Z_lo : ℕ} {S_cut L δ : ℝ} {ζ : ℝ × ℝ}
    (hX_pos : (0 : ℝ) < (X_lo : ℝ)) (hZ_pos : (0 : ℝ) < (Z_lo : ℝ))
    (hL : 32 ≤ L) (hXle_r : (X_lo : ℝ) ≤ (X_hi : ℝ)) (hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ))
    (hζ_lo : (Z_lo : ℝ) ≤ realNorm2 ζ) (hδ_pos : 0 < δ)
    (hwell : δ ≤ (X_lo : ℝ) / (512 * L ^ 11)) :
    let X_min : ℝ := (X_lo : ℝ) / (L ^ 3)
    let S_min : ℝ := ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 6)
    let Δ_S : ℝ := 24 * (X_lo : ℝ) * (Z_lo : ℝ) * δ
    let R_bad : ℝ := 3 * (X_lo : ℝ)
    let D_bad := xSliceBadSet X_lo X_hi S_cut ζ δ X_min S_min Δ_S R_bad
    MeasurableSet D_bad ∧ volume D_bad ≠ ⊤ ∧
      MeasureTheory.volume.real D_bad ≤ 170 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
  have hL_pos : 0 < L := by linarith
  let X_min : ℝ := (X_lo : ℝ) / (L ^ 3)
  let S_min : ℝ := ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 6)
  let Δ_S : ℝ := 24 * (X_lo : ℝ) * (Z_lo : ℝ) * δ
  let R_bad : ℝ := 3 * (X_lo : ℝ)
  have hXmin_pos : 0 < X_min := by dsimp [X_min]; positivity
  have h2δ_le_X : 2 * δ ≤ (X_lo : ℝ) := by
    have h1 : (1 : ℝ) ≤ L ^ 11 := one_le_pow₀ (by linarith)
    have h2 : (512 : ℝ) ≤ 512 * L ^ 11 := le_mul_of_one_le_right (by norm_num) h1
    have h3 : (X_lo : ℝ) / (512 * L ^ 11) ≤ (X_lo : ℝ) / 512 :=
      div_le_div_of_nonneg_left hX_pos.le (by norm_num) h2
    linarith only [hwell, h3, hX_pos]
  have h2Δ_le_Smin : 2 * Δ_S ≤ S_min := by
    dsimp [Δ_S, S_min]
    have h1 : 2 * (24 * (X_lo : ℝ) * (Z_lo : ℝ) * δ) ≤
        48 * (X_lo : ℝ) * (Z_lo : ℝ) * ((X_lo : ℝ) / (512 * L ^ 11)) := by
      have := mul_le_mul_of_nonneg_left hwell (show 0 ≤ 48 * (X_lo : ℝ) * (Z_lo : ℝ) by positivity)
      linarith only [this]
    have h2 : 48 * (X_lo : ℝ) * (Z_lo : ℝ) * ((X_lo : ℝ) / (512 * L ^ 11)) ≤
        ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 6) := by
      rw [show 48 * (X_lo : ℝ) * (Z_lo : ℝ) * ((X_lo : ℝ) / (512 * L ^ 11)) =
          (3 * (X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (32 * L ^ 11) by ring,
          show ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 6) =
          (3 * (X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (3 * L ^ 6) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h611 : L ^ 6 ≤ L ^ 11 := pow_le_pow_right₀ (by linarith) (by omega)
      have h11_nn : 0 ≤ L ^ 11 := by positivity
      linarith
    linarith only [h1, h2]
  let B₁ : Set (ℝ × ℝ) := { ξ | realNorm2 ξ ≤ R_bad ∧ |ξ.1| ≤ 3 * X_min }
  let B₂ : Set (ℝ × ℝ) := { ξ | realNorm2 ξ ≤ R_bad ∧ |ξ.2| ≤ 3 * X_min }
  let B₃ : Set (ℝ × ℝ) :=
    { ξ | (X_lo : ℝ) - 2 * δ ≤ realNorm2 ξ ∧ realNorm2 ξ ≤ (X_lo : ℝ) + 2 * δ }
  let B₄ : Set (ℝ × ℝ) :=
    { ξ | (X_hi : ℝ) - 2 * δ ≤ realNorm2 ξ ∧ realNorm2 ξ ≤ (X_hi : ℝ) + 2 * δ }
  let B₅ : Set (ℝ × ℝ) :=
    { ξ | realNorm2 ξ ≤ R_bad ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ ξ - 0| ≤ S_min + 2 * Δ_S }
  let B₆ : Set (ℝ × ℝ) :=
    { ξ | realNorm2 ξ ≤ R_bad ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ ξ - S_cut| ≤ 2 * Δ_S }
  let B₇ : Set (ℝ × ℝ) :=
    { ξ | realNorm2 ξ ≤ R_bad ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ ξ - (-S_cut)| ≤ 2 * Δ_S }
  let D_bad : Set (ℝ × ℝ) := xSliceBadSet X_lo X_hi S_cut ζ δ X_min S_min Δ_S R_bad
  change MeasurableSet D_bad ∧ volume D_bad ≠ ⊤ ∧
    MeasureTheory.volume.real D_bad ≤ 170 * ((X_lo : ℝ) ^ 2) / (L ^ 3)
  have hnorm_c : Continuous (realNorm2 : ℝ × ℝ → ℝ) := continuous_fst.abs.max continuous_snd.abs
  have hsq_c : Continuous fun ξ : ℝ × ℝ => sQuadReal ζ ξ := by
    unfold sQuadReal
    exact (continuous_const.mul (continuous_fst.pow 2)).sub
      (continuous_const.mul (continuous_snd.pow 2))
  have hquad_meas : ∀ A Δ : ℝ, MeasurableSet
      { ξ : ℝ × ℝ | realNorm2 ξ ≤ R_bad ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
        |sQuadReal ζ ξ - A| ≤ Δ } := fun A Δ =>
    (isClosed_le hnorm_c continuous_const).measurableSet.inter
      ((isClosed_le continuous_const continuous_fst.abs).measurableSet.inter
        ((isClosed_le continuous_const continuous_snd.abs).measurableSet.inter
          (isClosed_le (hsq_c.sub continuous_const).abs continuous_const).measurableSet))
  have hDbad_meas : MeasurableSet D_bad := by
    unfold D_bad xSliceBadSet
    exact ((((isClosed_le hnorm_c continuous_const).measurableSet.inter
              (isClosed_le continuous_fst.abs continuous_const).measurableSet).union
            ((isClosed_le hnorm_c continuous_const).measurableSet.inter
              (isClosed_le continuous_snd.abs continuous_const).measurableSet)).union
          (((isClosed_le continuous_const hnorm_c).measurableSet.inter
              (isClosed_le hnorm_c continuous_const).measurableSet).union
            ((isClosed_le continuous_const hnorm_c).measurableSet.inter
              (isClosed_le hnorm_c continuous_const).measurableSet))).union
      (((hquad_meas 0 (S_min + 2 * Δ_S)).union (hquad_meas S_cut (2 * Δ_S))).union
        (hquad_meas (-S_cut) (2 * Δ_S)))
  have hDbad_norm : ∀ ξ ∈ D_bad, realNorm2 ξ ≤ R_bad := by
    rintro ξ (((h1 | h2) | (h3 | h4)) | ((h5 | h6) | h7))
    · exact h1.1
    · exact h2.1
    · dsimp [R_bad]; linarith only [h3.2, h2δ_le_X]
    · dsimp [R_bad]; linarith only [h4.2, hXhi_r, h2δ_le_X]
    · exact h5.1
    · exact h6.1
    · exact h7.1
  have hDbad_fin : volume D_bad ≠ ⊤ :=
    (volume_of_norm_le_fin (by dsimp [R_bad]; positivity) hDbad_norm).1
  have hX2_L3_nn : 0 ≤ ((X_lo : ℝ) ^ 2) / (L ^ 3) := by positivity
  have hδ_X2_L3 : (X_lo : ℝ) * δ ≤ ((X_lo : ℝ) ^ 2) / (512 * L ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hwell hX_pos.le
    have h2 : (X_lo : ℝ) * ((X_lo : ℝ) / (512 * L ^ 11)) ≤ ((X_lo : ℝ) ^ 2) / (512 * L ^ 3) := by
      rw [mul_div_assoc', ← sq]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : L ^ 3 ≤ L ^ 11 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    exact h1.trans h2
  have hvB1 : MeasureTheory.volume.real B₁ ≤ 36 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₁ ≤ 4 * R_bad * (3 * X_min) :=
          volume_real_fst_strip_le (by dsimp [R_bad]; positivity) (by positivity)
      _ = 36 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by dsimp [R_bad, X_min]; ring
  have hvB2 : MeasureTheory.volume.real B₂ ≤ 36 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₂ ≤ 4 * R_bad * (3 * X_min) :=
          volume_real_snd_strip_le (by dsimp [R_bad]; positivity) (by positivity)
      _ = 36 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by dsimp [R_bad, X_min]; ring
  have hvB3 : MeasureTheory.volume.real B₃ ≤ ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₃
        ≤ 8 * ((X_lo : ℝ) + 2 * δ) * (((X_lo : ℝ) + 2 * δ) - ((X_lo : ℝ) - 2 * δ)) :=
          volume_real_norm_annulus_le (by linarith only [h2δ_le_X]) (by linarith only [hδ_pos])
      _ ≤ 8 * (3 * (X_lo : ℝ)) * (4 * δ) := by
          have : ((X_lo : ℝ) + 2 * δ) - ((X_lo : ℝ) - 2 * δ) = 4 * δ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (show 8 * ((X_lo : ℝ) + 2 * δ) ≤ 8 * (3 * (X_lo : ℝ)) by linarith only [h2δ_le_X])
            (by positivity)
      _ = 96 * ((X_lo : ℝ) * δ) := by ring
      _ ≤ 96 * (((X_lo : ℝ) ^ 2) / (512 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left hδ_X2_L3 (by norm_num)
      _ = (3 / 16 : ℝ) * (((X_lo : ℝ) ^ 2) / (L ^ 3)) := by ring
      _ ≤ ((X_lo : ℝ) ^ 2) / (L ^ 3) := by linarith only [hX2_L3_nn]
  have hvB4 : MeasureTheory.volume.real B₄ ≤ ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₄
        ≤ 8 * ((X_hi : ℝ) + 2 * δ) * (((X_hi : ℝ) + 2 * δ) - ((X_hi : ℝ) - 2 * δ)) :=
          volume_real_norm_annulus_le (by linarith only [h2δ_le_X, hXle_r]) (by linarith only [hδ_pos])
      _ ≤ 8 * (3 * (X_lo : ℝ)) * (4 * δ) := by
          have : ((X_hi : ℝ) + 2 * δ) - ((X_hi : ℝ) - 2 * δ) = 4 * δ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (show 8 * ((X_hi : ℝ) + 2 * δ) ≤ 8 * (3 * (X_lo : ℝ)) by linarith only [hXhi_r, h2δ_le_X])
            (by positivity)
      _ = 96 * ((X_lo : ℝ) * δ) := by ring
      _ ≤ 96 * (((X_lo : ℝ) ^ 2) / (512 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left hδ_X2_L3 (by norm_num)
      _ = (3 / 16 : ℝ) * (((X_lo : ℝ) ^ 2) / (L ^ 3)) := by ring
      _ ≤ ((X_lo : ℝ) ^ 2) / (L ^ 3) := by linarith only [hX2_L3_nn]
  have h8R_nn : 0 ≤ 8 * R_bad := by dsimp [R_bad]; positivity
  have hvB5 : MeasureTheory.volume.real B₅ ≤ 48 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₅
        ≤ (8 * R_bad * (S_min + 2 * Δ_S)) / ((Z_lo : ℝ) * X_min) :=
          volume_real_quad_sQuad_strip_le hZ_pos hXmin_pos (by dsimp [R_bad]; positivity)
            (by dsimp [S_min, Δ_S]; positivity) hζ_lo
      _ ≤ (8 * R_bad * (2 * S_min)) / ((Z_lo : ℝ) * X_min) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (show S_min + 2 * Δ_S ≤ 2 * S_min by linarith only [h2Δ_le_Smin]) h8R_nn)
            (by positivity)
      _ = 48 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
          dsimp [R_bad, S_min, X_min]; field_simp [hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
  have hvB6 : MeasureTheory.volume.real B₆ ≤ 24 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₆
        ≤ (8 * R_bad * (2 * Δ_S)) / ((Z_lo : ℝ) * X_min) :=
          volume_real_quad_sQuad_strip_le hZ_pos hXmin_pos (by dsimp [R_bad]; positivity)
            (by dsimp [Δ_S]; positivity) hζ_lo
      _ ≤ (8 * R_bad * S_min) / ((Z_lo : ℝ) * X_min) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2Δ_le_Smin h8R_nn)
            (by positivity)
      _ = 24 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
          dsimp [R_bad, S_min, X_min]; field_simp [hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
  have hvB7 : MeasureTheory.volume.real B₇ ≤ 24 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    calc MeasureTheory.volume.real B₇
        ≤ (8 * R_bad * (2 * Δ_S)) / ((Z_lo : ℝ) * X_min) :=
          volume_real_quad_sQuad_strip_le hZ_pos hXmin_pos (by dsimp [R_bad]; positivity)
            (by dsimp [Δ_S]; positivity) hζ_lo
      _ ≤ (8 * R_bad * S_min) / ((Z_lo : ℝ) * X_min) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2Δ_le_Smin h8R_nn)
            (by positivity)
      _ = 24 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
          dsimp [R_bad, S_min, X_min]; field_simp [hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
  have hfin_sub : ∀ S : Set (ℝ × ℝ), S ⊆ D_bad → volume S ≠ ⊤ := fun S hS =>
    ne_top_of_le_ne_top hDbad_fin (measure_mono hS)
  have hvol_Dbad : MeasureTheory.volume.real D_bad ≤ 170 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by
    change MeasureTheory.volume.real (((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) ∪ ((B₅ ∪ B₆) ∪ B₇)) ≤ _
    have hu12 := volume_real_union_le
      (hfin_sub B₁ (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))
      (hfin_sub B₂ (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)))
    have hu34 := volume_real_union_le
      (hfin_sub B₃ (Set.subset_union_left.trans (Set.subset_union_right.trans Set.subset_union_left)))
      (hfin_sub B₄ (Set.subset_union_right.trans (Set.subset_union_right.trans Set.subset_union_left)))
    have hu1234 := volume_real_union_le
      (hfin_sub (B₁ ∪ B₂) (Set.subset_union_left.trans Set.subset_union_left))
      (hfin_sub (B₃ ∪ B₄) (Set.subset_union_right.trans Set.subset_union_left))
    have hu56 := volume_real_union_le
      (hfin_sub B₅ (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_right)))
      (hfin_sub B₆ (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_right)))
    have hu567 := volume_real_union_le
      (hfin_sub (B₅ ∪ B₆) (Set.subset_union_left.trans Set.subset_union_right))
      (hfin_sub B₇ (Set.subset_union_right.trans Set.subset_union_right))
    have hall := volume_real_union_le
      (hfin_sub ((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) Set.subset_union_left)
      (hfin_sub ((B₅ ∪ B₆) ∪ B₇) Set.subset_union_right)
    have heq : 36 * ((X_lo : ℝ) ^ 2) / (L ^ 3) + 36 * ((X_lo : ℝ) ^ 2) / (L ^ 3) +
        ((X_lo : ℝ) ^ 2) / (L ^ 3) + ((X_lo : ℝ) ^ 2) / (L ^ 3) +
        48 * ((X_lo : ℝ) ^ 2) / (L ^ 3) + 24 * ((X_lo : ℝ) ^ 2) / (L ^ 3) +
        24 * ((X_lo : ℝ) ^ 2) / (L ^ 3) = 170 * ((X_lo : ℝ) ^ 2) / (L ^ 3) := by ring
    linarith only [hu12, hu34, hu1234, hu56, hu567, hall, hvB1, hvB2, hvB3, hvB4, hvB5, hvB6, hvB7, heq]
  exact ⟨hDbad_meas, hDbad_fin, hvol_Dbad⟩

/-- **Regime 2 Well-Rounded `x`-Sublattice-to-Integral Comparison Theorem**:
At fixed `z` (`Z_lo < ‖z‖_∞ ≤ Z_hi`) and linear congruence vector `v`, compares the discrete
`x'`-sublattice sum of `normShavedYArea B H (hypScaleE E₀ c_inv (ℓ • x') ζ) (ℓ • x') ζ` over
`contXSliceSet X_lo X_hi S_cut ζ` with `(1 / (m' * ℓ²)) * ∫_{contXSliceSet} normShavedYArea`
whenever the Gauss–Lagrange basis `(u, w)` has cell radius
`(1/2) ℓ (‖u‖_∞ + ‖w‖_∞) ≤ X_lo / (512 (log B)^{11})`. -/
theorem abs_xSublattice_sum_sub_integral_le {B H : ℝ}
    (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    {E₀ c_inv S_cut : ℝ} (hE₀_nn : 0 ≤ E₀) (hc_nn : 0 ≤ c_inv)
    (_hS_nn : 0 ≤ S_cut) (hE_ge1 : 1 ≤ E₀ + c_inv * S_cut)
    {ζ : ℝ × ℝ} {v u w : ℤ × ℤ} (hζ_lo : (Z_lo : ℝ) ≤ realNorm2 ζ) (hζ_hi_raw : realNorm2 ζ ≤ (Z_hi : ℝ))
    {m' ℓ : ℕ} (hm' : 1 ≤ m') (hℓ : 1 ≤ ℓ)
    (hbas : IsSublatticeBasis v m' u w)
    (hdet : F1Int u w = (m' : ℤ))
    (hu_pos : 1 ≤ MaxNorm2 u) (hu_le_2w : (MaxNorm2 u : ℝ) ≤ 2 * (MaxNorm2 w : ℝ))
    (hcoerc : ∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 u : ℝ)) (|b| * (MaxNorm2 w : ℝ)) ≤
        realNorm2 (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (a, b)))
    (hwell : (1 / 2 : ℝ) * (ℓ : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) ≤
      (X_lo : ℝ) / (512 * (Real.log B) ^ 11)) :
    |(∑ x' ∈ (intBox2 X_hi).filter (fun x' =>
          ((ℓ : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
            (m' : ℤ) ∣ F1Int v x'),
        normShavedYArea B H
          (hypScaleE E₀ c_inv ((ℓ : ℝ) • intCast2 x') ζ)
          ((ℓ : ℝ) • intCast2 x') ζ) -
      (1 / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) *
        (∫ ξ in contXSliceSet X_lo X_hi S_cut ζ,
          normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ)| ≤
      (160000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * (Real.log B) ^ 2) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_ge1 : 1 ≤ X_lo := (X_cut_ge_one_hyp hB).trans hX_cut
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut
    unfold Z_cut
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
    push_cast; linarith
  have hXhi_ge1 : 1 ≤ X_hi := by omega
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
  have hXle_r : (X_lo : ℝ) ≤ (X_hi : ℝ) := by exact_mod_cast hX_le
  have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
  have hζ_hi : realNorm2 ζ ≤ 2 * (Z_lo : ℝ) := hζ_hi_raw.trans hZhi_r
  have hζ_ge2 : 2 ≤ realNorm2 ζ := le_trans (by exact_mod_cast hZ_ge2) hζ_lo
  let L := Real.log B
  let ε : ℝ := 1 / (L ^ 3)
  let δ : ℝ := (1 / 2 : ℝ) * (ℓ : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ))
  let X_min : ℝ := (X_lo : ℝ) / (L ^ 3)
  let W : ℝ := (X_lo : ℝ) / (L ^ 8)
  let S_min : ℝ := ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 6)
  let Δ_S : ℝ := 24 * (X_lo : ℝ) * (Z_lo : ℝ) * δ
  let R_bad : ℝ := 3 * (X_lo : ℝ)
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (MaxNorm2 u : ℝ) := by exact_mod_cast hu_pos
    dsimp [δ]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_hi : ε ≤ 1 / 16 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (pow_pos hL_pos 3) (by norm_num : (0 : ℝ) < 16)]
    have : (32 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    linarith
  have hXmin_pos : 0 < X_min := by dsimp [X_min]; positivity
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have hSmin_pos : 0 < S_min := by dsimp [S_min]; positivity
  have h2δ_le_Xmin : 2 * δ ≤ X_min := by
    have h1 : 2 * δ ≤ 2 * ((X_lo : ℝ) / (512 * L ^ 11)) :=
      mul_le_mul_of_nonneg_left hwell (by norm_num)
    have h2 : 2 * ((X_lo : ℝ) / (512 * L ^ 11)) ≤ (X_lo : ℝ) / (L ^ 3) := by
      rw [show 2 * ((X_lo : ℝ) / (512 * L ^ 11)) = (X_lo : ℝ) / (256 * L ^ 11) by ring]
      refine div_le_div_of_nonneg_left hX_pos.le (by positivity) ?_
      have h311 : L ^ 3 ≤ L ^ 11 := pow_le_pow_right₀ (by linarith) (by omega)
      have h11_nn : 0 ≤ L ^ 11 := by positivity
      linarith
    exact h1.trans h2
  have hXmin_le_X : X_min ≤ (X_lo : ℝ) / 32 := by
    dsimp [X_min]
    refine div_le_div_of_nonneg_left hX_pos.le (by norm_num) ?_
    have : (32 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    linarith
  have h2δ_le_X : 2 * δ ≤ (X_lo : ℝ) := by linarith only [h2δ_le_Xmin, hXmin_le_X, hX_pos]
  have hΔ_le_epsS : Δ_S ≤ (ε / 64) * S_min := by
    dsimp [Δ_S, ε, S_min]
    have h1 : 24 * (X_lo : ℝ) * (Z_lo : ℝ) * δ ≤
        24 * (X_lo : ℝ) * (Z_lo : ℝ) * ((X_lo : ℝ) / (512 * L ^ 11)) :=
      mul_le_mul_of_nonneg_left hwell (by positivity)
    have h2 : 24 * (X_lo : ℝ) * (Z_lo : ℝ) * ((X_lo : ℝ) / (512 * L ^ 11)) ≤
        (1 / L ^ 3 / 64) * (((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 6)) := by
      rw [show 24 * (X_lo : ℝ) * (Z_lo : ℝ) * ((X_lo : ℝ) / (512 * L ^ 11)) =
            (3 * (X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (64 * L ^ 11) by ring,
          show (1 / L ^ 3 / 64) * (((X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (L ^ 6)) =
            (3 * (X_lo : ℝ) ^ 2 * (Z_lo : ℝ)) / (192 * L ^ 9) by
            field_simp [hL_pos.ne']; ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hpow : (32 : ℝ) ^ 2 * L ^ 9 ≤ L ^ 11 := by
        calc (32 : ℝ) ^ 2 * L ^ 9 ≤ L ^ 2 * L ^ 9 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2) (by positivity)
          _ = L ^ 11 := by ring
      have h9_nn : 0 ≤ L ^ 9 := by positivity
      linarith
    exact h1.trans h2
  have hsQuad_lip : ∀ ξ₁ ξ₂ : ℝ × ℝ,
      realNorm2 ξ₁ ≤ R_bad → realNorm2 ξ₂ ≤ R_bad → realNorm2 (ξ₁ - ξ₂) ≤ δ →
      |sQuadReal ζ ξ₁ - sQuadReal ζ ξ₂| ≤ Δ_S := by
    intro ξ₁ ξ₂ h1_rb h2_rb hd
    have hd1 : |ξ₁.1 - ξ₂.1| ≤ δ := (le_max_left _ _).trans hd
    have hd2 : |ξ₁.2 - ξ₂.2| ≤ δ := (le_max_right _ _).trans hd
    have hs1 : |ξ₁.1 + ξ₂.1| ≤ 6 * (X_lo : ℝ) := by
      calc |ξ₁.1 + ξ₂.1| ≤ |ξ₁.1| + |ξ₂.1| := abs_add_le _ _
        _ ≤ R_bad + R_bad := add_le_add ((le_max_left _ _).trans h1_rb) ((le_max_left _ _).trans h2_rb)
        _ = 6 * (X_lo : ℝ) := by dsimp [R_bad]; ring
    have hs2 : |ξ₁.2 + ξ₂.2| ≤ 6 * (X_lo : ℝ) := by
      calc |ξ₁.2 + ξ₂.2| ≤ |ξ₁.2| + |ξ₂.2| := abs_add_le _ _
        _ ≤ R_bad + R_bad := add_le_add ((le_max_right _ _).trans h1_rb) ((le_max_right _ _).trans h2_rb)
        _ = 6 * (X_lo : ℝ) := by dsimp [R_bad]; ring
    have hz1 : |ζ.1| ≤ 2 * (Z_lo : ℝ) := (le_max_left _ _).trans hζ_hi
    have hz2 : |ζ.2| ≤ 2 * (Z_lo : ℝ) := (le_max_right _ _).trans hζ_hi
    have heq : sQuadReal ζ ξ₁ - sQuadReal ζ ξ₂ =
        ζ.2 * ((ξ₁.1 - ξ₂.1) * (ξ₁.1 + ξ₂.1)) +
          (-ζ.1) * ((ξ₁.2 - ξ₂.2) * (ξ₁.2 + ξ₂.2)) := by unfold sQuadReal; ring
    rw [heq]
    calc |ζ.2 * ((ξ₁.1 - ξ₂.1) * (ξ₁.1 + ξ₂.1)) +
            (-ζ.1) * ((ξ₁.2 - ξ₂.2) * (ξ₁.2 + ξ₂.2))|
        ≤ |ζ.2 * ((ξ₁.1 - ξ₂.1) * (ξ₁.1 + ξ₂.1))| +
            |(-ζ.1) * ((ξ₁.2 - ξ₂.2) * (ξ₁.2 + ξ₂.2))| := abs_add_le _ _
      _ = |ζ.2| * (|ξ₁.1 - ξ₂.1| * |ξ₁.1 + ξ₂.1|) +
            |ζ.1| * (|ξ₁.2 - ξ₂.2| * |ξ₁.2 + ξ₂.2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg]
      _ ≤ (2 * (Z_lo : ℝ)) * (δ * (6 * (X_lo : ℝ))) +
            (2 * (Z_lo : ℝ)) * (δ * (6 * (X_lo : ℝ))) :=
          add_le_add
            (mul_le_mul hz2 (mul_le_mul hd1 hs1 (abs_nonneg _) hδ_pos.le) (by positivity) (by positivity))
            (mul_le_mul hz1 (mul_le_mul hd2 hs2 (abs_nonneg _) hδ_pos.le) (by positivity) (by positivity))
      _ = Δ_S := by dsimp [Δ_S]; ring
  let D_good : Set (ℝ × ℝ) :=
    { ξ | 2 * X_min < |ξ.1| ∧ 2 * X_min < ξ.2 ∧
      (X_lo : ℝ) + δ < realNorm2 ξ ∧ realNorm2 ξ ≤ (X_hi : ℝ) - δ ∧
      max S_min S_cut + Δ_S ≤ |sQuadReal ζ ξ| }
  let M_sup : ℝ := (64 * H * L) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  let M_err : ℝ := (9064 * H) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * (L ^ 2))
  obtain ⟨hDbad_meas, hDbad_fin, hvol_Dbad⟩ :=
    xSliceBadSet_props (S_cut := S_cut) hX_pos hZ_pos hL hXle_r hXhi_r hζ_lo hδ_pos hwell
  have hf_meas : Measurable (fun ξ : ℝ × ℝ =>
      normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ) :=
    (measurable_normShavedYArea B H).comp
      ((measurable_hypScaleE E₀ c_inv).comp (measurable_id.prodMk measurable_const) |>.prodMk
        (measurable_id.prodMk measurable_const))
  have hf_nn : ∀ ξ ∈ contXSliceSet X_lo X_hi S_cut ζ,
      0 ≤ normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ := by
    intro ξ _; unfold normShavedYArea
    split_ifs with hE
    · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
    · exact le_rfl
  have hf_le : ∀ ξ ∈ contXSliceSet X_lo X_hi S_cut ζ,
      normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ ≤ M_sup := by
    intro ξ ⟨_, hlo, _, _⟩
    have hξ1 : 1 ≤ realNorm2 ξ := le_trans (by exact_mod_cast hX_ge1) hlo.le
    calc normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
        ≤ (64 * H * L) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
          normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ_ge2
      _ ≤ M_sup := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hX_pos.le hlo.le 2)
            (pow_le_pow_left₀ hZ_pos.le hζ_lo 2) (by positivity) (by positivity))
  have hcell_dist : ∀ ab : ℤ × ℤ, ∀ p' ∈ sublatticeCell u w ab.1 ab.2,
      realNorm2 ((ℓ : ℝ) • p' - (ℓ : ℝ) • intCast2 (latPt2 u w ab)) ≤ δ := by
    intro ab p' hp'
    have heq : (ℓ : ℝ) • p' - (ℓ : ℝ) • intCast2 (latPt2 u w ab) =
        (ℓ : ℝ) • (p' - intCast2 (latPt2 u w ab)) := by ext <;> dsimp <;> ring
    rw [heq, realNorm2_smul_nonneg hℓ_pos.le]
    have hc := realNorm2_sub_center_of_mem_sublatticeCell hp'
    dsimp [δ, latPt2] at hc ⊢
    nlinarith only [hc, hℓ_pos]
  have hgood_cell : ∀ ab : ℤ × ℤ, ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∈ D_good →
      (∀ p' ∈ sublatticeCell u w ab.1 ab.2,
        ((ℓ : ℝ) • p') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
        |normShavedYArea B H (hypScaleE E₀ c_inv ((ℓ : ℝ) • p') ζ)
            ((ℓ : ℝ) • p') ζ -
          normShavedYArea B H
            (hypScaleE E₀ c_inv ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ζ)
            ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ζ| ≤ M_err) := by
    intro ab ⟨hξ1_gt, hξ2_gt, hlo_gt, hhi_le, hs_ge⟩ p' hp'
    set ξ := (ℓ : ℝ) • intCast2 (latPt2 u w ab)
    set ξ' := (ℓ : ℝ) • p'
    have hd : realNorm2 (ξ' - ξ) ≤ δ := hcell_dist ab p' hp'
    have hnorm_d : |realNorm2 ξ' - realNorm2 ξ| ≤ δ := (abs_realNorm2_sub_le ξ' ξ).trans hd
    have h2_d : |ξ'.2 - ξ.2| ≤ δ := (le_max_right _ _).trans hd
    have hξ_rb : realNorm2 ξ ≤ R_bad := by dsimp [R_bad]; linarith only [hhi_le, hXhi_r, hδ_pos, hX_pos]
    have hξ'_rb : realNorm2 ξ' ≤ R_bad := by
      dsimp [R_bad]; linarith [(abs_le.mp hnorm_d).2, hhi_le, hXhi_r, hX_pos]
    have hs_abs_d : |(|sQuadReal ζ ξ'| - |sQuadReal ζ ξ|)| ≤ Δ_S :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (hsQuad_lip ξ' ξ hξ'_rb hξ_rb hd)
    have hmem_D : ξ' ∈ contXSliceSet X_lo X_hi S_cut ζ := by
      refine ⟨by linarith [(abs_le.mp h2_d).1, h2δ_le_Xmin, hXmin_pos],
        by linarith [(abs_le.mp hnorm_d).1],
        by linarith [(abs_le.mp hnorm_d).2], ?_⟩
      have h1 : max S_min S_cut ≤ |sQuadReal ζ ξ'| := by
        linarith [(abs_le.mp hs_abs_d).1, hs_ge]
      exact (le_max_right _ _).trans h1
    refine ⟨hmem_D, ?_⟩
    have hξ_lo : (X_lo : ℝ) ≤ realNorm2 ξ := by linarith only [hlo_gt, hδ_pos]
    have hξ_hi : realNorm2 ξ ≤ 2 * (X_lo : ℝ) := by linarith only [hhi_le, hXhi_r, hδ_pos]
    have hξ_ge1 : 1 ≤ realNorm2 ξ := le_trans (by exact_mod_cast hX_ge1) hξ_lo
    have hW_le : W ≤ realNorm2 ξ := by
      have : W ≤ (X_lo : ℝ) := div_le_self hX_pos.le (one_le_pow₀ (by linarith))
      exact this.trans hξ_lo
    have hSmin_le : S_min ≤ |sQuadReal ζ ξ| := by
      have : S_min ≤ max S_min S_cut := le_max_left _ _
      linarith only [this, hs_ge, show 0 ≤ Δ_S by dsimp [Δ_S]; positivity]
    have hScut_le : S_cut ≤ |sQuadReal ζ ξ| := by
      have : S_cut ≤ max S_min S_cut := le_max_right _ _
      linarith only [this, hs_ge, show 0 ≤ Δ_S by dsimp [Δ_S]; positivity]
    have hE_ge : 1 ≤ hypScaleE E₀ c_inv ξ ζ := by
      unfold hypScaleE
      have := mul_le_mul_of_nonneg_left hScut_le hc_nn
      linarith only [hE_ge1, this]
    have hδ_W : δ ≤ (ε / 16) * W := by
      have h1 : (X_lo : ℝ) / (512 * L ^ 11) ≤ (ε / 16) * W := by
        dsimp [ε, W]
        rw [show (1 / L ^ 3 / 16) * ((X_lo : ℝ) / L ^ 8) = (X_lo : ℝ) / (16 * L ^ 11) by
          field_simp [hL_pos.ne']]
        refine div_le_div_of_nonneg_left hX_pos.le (by positivity) ?_
        have : 0 ≤ L ^ 11 := by positivity
        linarith
      exact hwell.trans h1
    have hδ_S : (realNorm2 ξ * realNorm2 ζ * δ) / S_min ≤ ε / 64 := by
      have hprod : realNorm2 ξ * realNorm2 ζ ≤ 4 * (X_lo : ℝ) * (Z_lo : ℝ) := by
        have := mul_le_mul hξ_hi hζ_hi (realNorm2_nonneg _) (by positivity)
        linarith only [this]
      calc (realNorm2 ξ * realNorm2 ζ * δ) / S_min
          ≤ (4 * (X_lo : ℝ) * (Z_lo : ℝ) * δ) / S_min :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hδ_pos.le) hSmin_pos.le
        _ ≤ Δ_S / S_min := div_le_div_of_nonneg_right
            (by
              dsimp [Δ_S]
              have hprod_nn : 0 ≤ (X_lo : ℝ) * (Z_lo : ℝ) * δ := by positivity
              linarith only [hprod_nn]) hSmin_pos.le
        _ ≤ ε / 64 := (div_le_iff₀ hSmin_pos).mpr hΔ_le_epsS
    have hE_diff : |hypScaleE E₀ c_inv ξ' ζ - hypScaleE E₀ c_inv ξ ζ| ≤
        (ε / 8) * hypScaleE E₀ c_inv ξ ζ := by
      unfold hypScaleE
      have heq : (E₀ + c_inv * |sQuadReal ζ ξ'|) -
          (E₀ + c_inv * |sQuadReal ζ ξ|) =
          c_inv * (|sQuadReal ζ ξ'| - |sQuadReal ζ ξ|) := by ring
      rw [heq, abs_mul, abs_of_nonneg hc_nn]
      have h1 : Δ_S ≤ (ε / 8) * |sQuadReal ζ ξ| := by
        calc Δ_S ≤ (ε / 64) * S_min := hΔ_le_epsS
          _ ≤ (ε / 8) * S_min :=
              mul_le_mul_of_nonneg_right (by linarith only [hε_pos]) hSmin_pos.le
          _ ≤ (ε / 8) * |sQuadReal ζ ξ| :=
              mul_le_mul_of_nonneg_left hSmin_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (hs_abs_d.trans h1) hc_nn
      have h3 : 0 ≤ (ε / 8) * E₀ := mul_nonneg (by positivity) hE₀_nn
      linarith only [h2, h3]
    have hpert := abs_normShavedYArea_sub_of_xi_perturb hB hH_pos hH_hi hE_ge hW_pos hSmin_pos
      hξ_ge1 hζ_ge2 hW_le hSmin_le hd hε_pos hε_hi hδ_W hδ_S hE_diff
    calc |normShavedYArea B H (hypScaleE E₀ c_inv ξ' ζ) ξ' ζ -
            normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ|
        ≤ (9000 * ε * H * L) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
            (64 * W * H) / (realNorm2 ξ * realNorm2 ζ * S_min) := hpert
      _ ≤ (9000 * ε * H * L) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) +
            (64 * W * H) / ((X_lo : ℝ) * (Z_lo : ℝ) * S_min) :=
          add_le_add
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul (pow_le_pow_left₀ hX_pos.le hξ_lo 2)
                (pow_le_pow_left₀ hZ_pos.le hζ_lo 2) (by positivity) (by positivity)))
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hξ_lo hζ_lo hZ_pos.le (realNorm2_nonneg _)) hSmin_pos.le))
      _ = M_err := by
          dsimp [ε, W, S_min, M_err]
          field_simp [hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
  have hbad_cell : ∀ ab : ℤ × ℤ, ((ℓ : ℝ) • intCast2 (latPt2 u w ab)) ∉ D_good →
      (∃ p₀ ∈ sublatticeCell u w ab.1 ab.2,
        ((ℓ : ℝ) • p₀) ∈ contXSliceSet X_lo X_hi S_cut ζ) →
      (∀ p' ∈ sublatticeCell u w ab.1 ab.2,
        ((ℓ : ℝ) • p') ∈ xSliceBadSet X_lo X_hi S_cut ζ δ X_min S_min Δ_S R_bad) := by
    intro ab hng ⟨p₀, hp₀_c, hξ₀_2, hξ₀_lo, hξ₀_hi, hξ₀_s⟩ p' hp'_c
    unfold xSliceBadSet
    set ξ := (ℓ : ℝ) • intCast2 (latPt2 u w ab)
    set ξ₀ := (ℓ : ℝ) • p₀
    set ξ' := (ℓ : ℝ) • p'
    have hd₀ : realNorm2 (ξ₀ - ξ) ≤ δ := hcell_dist ab p₀ hp₀_c
    have hd' : realNorm2 (ξ' - ξ) ≤ δ := hcell_dist ab p' hp'_c
    have hn₀ := (abs_realNorm2_sub_le ξ₀ ξ).trans hd₀
    have hn' := (abs_realNorm2_sub_le ξ' ξ).trans hd'
    have h1' : |ξ'.1 - ξ.1| ≤ δ := (le_max_left _ _).trans hd'
    have h2₀ : |ξ₀.2 - ξ.2| ≤ δ := (le_max_right _ _).trans hd₀
    have h2' : |ξ'.2 - ξ.2| ≤ δ := (le_max_right _ _).trans hd'
    have hξ₀_rb : realNorm2 ξ₀ ≤ R_bad := by dsimp [R_bad]; linarith only [hξ₀_hi, hXhi_r, hX_pos]
    have hξ_rb : realNorm2 ξ ≤ R_bad := by
      dsimp [R_bad]; linarith [(abs_le.mp hn₀).1, hξ₀_hi, hXhi_r, h2δ_le_X]
    have hξ'_rb : realNorm2 ξ' ≤ R_bad := by
      dsimp [R_bad]; linarith [(abs_le.mp hn₀).1, (abs_le.mp hn').2, hξ₀_hi, hXhi_r, h2δ_le_X]
    have hs₀ : |(|sQuadReal ζ ξ₀| - |sQuadReal ζ ξ|)| ≤ Δ_S :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (hsQuad_lip ξ₀ ξ hξ₀_rb hξ_rb hd₀)
    have hs' : |(|sQuadReal ζ ξ'| - |sQuadReal ζ ξ|)| ≤ Δ_S :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (hsQuad_lip ξ' ξ hξ'_rb hξ_rb hd')
    by_cases hc1 : 2 * X_min < |ξ.1|
    · by_cases hc2 : 2 * X_min < ξ.2
      · by_cases hc3 : (X_lo : ℝ) + δ < realNorm2 ξ
        · by_cases hc4 : realNorm2 ξ ≤ (X_hi : ℝ) - δ
          · have hc5 : |sQuadReal ζ ξ| < max S_min S_cut + Δ_S := by
              by_contra hge; exact hng ⟨hc1, hc2, hc3, hc4, not_lt.mp hge⟩
            have hξ'1_ge : X_min ≤ |ξ'.1| := by
              have := abs_sub_abs_le_abs_sub ξ.1 ξ'.1
              rw [abs_sub_comm] at this
              linarith only [hc1, this, h1', h2δ_le_Xmin, hδ_pos]
            have hξ'2_ge : X_min ≤ |ξ'.2| := by
              have hpos : X_min ≤ ξ'.2 := by
                linarith [(abs_le.mp h2').1, hc2, h2δ_le_Xmin, hδ_pos]
              exact hpos.trans (le_abs_self _)
            rcases max_choice S_min S_cut with hmax | hmax
            · rw [hmax] at hc5
              refine Or.inr (Or.inl (Or.inl ⟨hξ'_rb, hξ'1_ge, hξ'2_ge, ?_⟩))
              rw [sub_zero]
              linarith [(abs_le.mp hs').2, hc5]
            · rw [hmax] at hc5
              have hlo_s : S_cut - 2 * Δ_S ≤ |sQuadReal ζ ξ'| := by
                linarith [(abs_le.mp hs₀).2, (abs_le.mp hs').1, hξ₀_s]
              have hhi_s : |sQuadReal ζ ξ'| ≤ S_cut + 2 * Δ_S := by
                linarith [(abs_le.mp hs').2, hc5]
              by_cases hsign : 0 ≤ sQuadReal ζ ξ'
              · rw [abs_of_nonneg hsign] at hlo_s hhi_s
                exact Or.inr (Or.inl (Or.inr
                  ⟨hξ'_rb, hξ'1_ge, hξ'2_ge, abs_le.mpr ⟨by linarith, by linarith⟩⟩))
              · rw [abs_of_neg (lt_of_not_ge hsign)] at hlo_s hhi_s
                exact Or.inr (Or.inr
                  ⟨hξ'_rb, hξ'1_ge, hξ'2_ge, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
          · rw [not_le] at hc4
            exact Or.inl (Or.inr (Or.inr ⟨by linarith [(abs_le.mp hn').1],
              by linarith [(abs_le.mp hn₀).1, (abs_le.mp hn').2, hξ₀_hi]⟩))
        · rw [not_lt] at hc3
          exact Or.inl (Or.inr (Or.inl ⟨by linarith [(abs_le.mp hn₀).2, (abs_le.mp hn').1, hξ₀_lo],
            by linarith [(abs_le.mp hn').2]⟩))
      · rw [not_lt] at hc2
        refine Or.inl (Or.inl (Or.inr ⟨hξ'_rb, abs_le.mpr ⟨?_, ?_⟩⟩))
        · linarith [(abs_le.mp h2₀).2, (abs_le.mp h2').1, hξ₀_2, h2δ_le_Xmin, hXmin_pos]
        · linarith [(abs_le.mp h2').2, hc2, h2δ_le_Xmin, hδ_pos]
    · rw [not_lt] at hc1
      refine Or.inl (Or.inl (Or.inl ⟨hξ'_rb, ?_⟩))
      have := abs_sub_abs_le_abs_sub ξ'.1 ξ.1
      linarith only [this, h1', hc1, h2δ_le_Xmin, hδ_pos]
  have htiling := abs_sublattice_tiling_sub_integral_le hm' hℓ hXhi_ge1 hbas hdet hu_pos hu_le_2w
    hcoerc (measurableSet_contXSliceSet X_lo X_hi S_cut ζ) hDbad_meas
    (fun ξ hξ => hξ.2.2.1) hDbad_fin
    (by dsimp [M_sup]; positivity) (by dsimp [M_err]; positivity)
    hf_meas hf_nn hf_le hgood_cell hbad_cell
  have hvol_D : MeasureTheory.volume.real (contXSliceSet X_lo X_hi S_cut ζ) ≤
      16 * ((X_lo : ℝ) ^ 2) := by
    have hv := (volume_of_norm_le_fin
      (S := contXSliceSet X_lo X_hi S_cut ζ) (by positivity : 0 ≤ 2 * (X_lo : ℝ))
      (fun ξ hξ => hξ.2.2.1.trans hXhi_r)).2
    linarith only [hv]
  have hterm1 :
      (MeasureTheory.volume.real (contXSliceSet X_lo X_hi S_cut ζ) /
          ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err ≤
        (146000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
    calc (MeasureTheory.volume.real (contXSliceSet X_lo X_hi S_cut ζ) /
            ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err
        ≤ ((16 * ((X_lo : ℝ) ^ 2)) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_err :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hvol_D (by positivity))
            (by dsimp [M_err]; positivity)
      _ = (145024 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
          dsimp [M_err, L]; field_simp [hm'_pos.ne', hℓ_pos.ne', hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
      _ ≤ (146000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hterm2 :
      (MeasureTheory.volume.real
          (xSliceBadSet X_lo X_hi S_cut ζ δ X_min S_min Δ_S R_bad) /
          ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup ≤
        (14000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
    calc (MeasureTheory.volume.real
            (xSliceBadSet X_lo X_hi S_cut ζ δ X_min S_min Δ_S R_bad) /
            ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup
        ≤ ((170 * ((X_lo : ℝ) ^ 2) / (L ^ 3)) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2))) * M_sup :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hvol_Dbad (by positivity))
            (by dsimp [M_sup]; positivity)
      _ = (10880 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
          dsimp [M_sup, L]; field_simp [hm'_pos.ne', hℓ_pos.ne', hX_pos.ne', hZ_pos.ne', hL_pos.ne']; ring
      _ ≤ (14000 * H) / ((m' : ℝ) * ((ℓ : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact (htiling.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

end TruthMines.Results.FanoThreefold43Manin

end
