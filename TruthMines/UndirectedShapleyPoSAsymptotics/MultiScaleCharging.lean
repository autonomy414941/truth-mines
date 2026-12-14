import TruthMines.UndirectedShapleyPoSAsymptotics.BridgeAbsorption

/-!
# Multi-Scale Euler-Tour Disjoint-Interval Charging and General-Graph Constant-Factor Assembly

Machine-checks the complete multi-scale dyadic-256 interval charging engine (generalizing
Bilò, Flammini, and Moscardelli, *FOCS* 2013 / *Games and Economic Behavior* 2020, and
Freeman, Haney, and Panigrahi, *WINE* 2016 / `arXiv:1610.06515`, Claim 1 and Lemma 13) using
pure elementary polynomial bounds on `harmonicSum` (zero transcendental dependencies), and couples
it with `SteinerContraction` (`γ = 1 / 2`) and `EulerTourCharging`:

1. **Elementary Eighth-Power Linear Dominance (`harmonicSum_two_pow_le`,
   `harmonicSum_pow_eight_le_linear`)**:
   Proves `H_{2^k} ≤ k + 1` and `(H_n)^8 ≤ 10^9 · n` for all `n : ℕ` purely by rational induction,
   converting `H_{n_β}^2 ≥ c_1 · 16^{α - β}` directly into `n_β ≥ c_2 · 65536^{α - β} = c_2 · 256^{2(α - β)}`
   so that Case-2 multi-scale charging converges as an exact `(1 / 256)^{α - β}` geometric series.
2. **Case-1 Heavy-Boundary & Case-2 Saturated-Interval Charging
   (`case1_heavy_boundary_charging_le`, `case2_saturated_interval_charging_le`,
   `multiscale_disjoint_interval_charging_bound`)**:
   For any finite reference step set `Ref` (such as the `T★` Euler-tour step sequence of total cost
   `≤ 2 OPT`) with base-`256` classes `cls s` (`256^{cls s} ≤ c_ref s`) and any family `E_star` of
   external super-edges (`c_ext e ≤ 256^{α e + 1}`) whose same-class intervals `I e ⊆ Ref` are
   pairwise disjoint, proves
   `∑_{e ∈ E_star} c_ext(e) ≤ multiScaleChargingConst * ∑_{s ∈ Ref} c_ref(s)`.
3. **General-Graph Three-Regime Tree Decomposition Bound
   (`general_graph_contracted_plus_multiscale_cost_le`)**:
   Combines `far_steiner_superEdges_le_nine_mul_close` (`c(E_v) ≤ (1 / 2) δ_U(v)`, factor `9`) with
   `multiscale_disjoint_interval_charging_bound` (`c(E_v) > (1 / 2) δ_U(v)`, enabled across the
   entire intermediate and close regimes by `groupBridgeAbsorb_potential_lt_of_le_two_mul_ear` at
   `k = 25`), bounding the total cost of *all* branching and terminal super-edges by an explicit
   universal constant multiple of `∑_{s ∈ Ref} c_ref(s)`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph
open scoped Classical

namespace ShapleyNetworkGame

/-! ## 1. Elementary Polynomial Dominance `(harmonicSum n) ^ 8 ≤ 10^9 * n` -/

/-- Dyadic harmonic bound `H_{2^k} ≤ k + 1` for all `k : ℕ`. -/
lemma harmonicSum_two_pow_le : ∀ k : ℕ, harmonicSum (2 ^ k) ≤ (k : ℝ) + 1
  | 0 => by simp [harmonicSum]
  | k + 1 => by
      have ih := harmonicSum_two_pow_le k
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hle : 2 ^ k ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        omega
      have hstep := harmonicSum_sub_le_mul_inv hle le_rfl hpos
      have hdiff : ((2 ^ (k + 1) - 2 ^ k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
        have hnat : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
          rw [Nat.pow_succ]
          omega
        rw [hnat]
      have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
      rw [hdiff, div_self hne] at hstep
      push_cast
      linarith

private lemma exists_two_pow_sandwich (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  induction n using Nat.strongRecOn with
  | ind m ihm =>
      by_cases hm1 : m = 1
      · subst hm1
        exact ⟨0, by norm_num, by norm_num⟩
      · have hm2 : 2 ≤ m := by omega
        have hhalf_pos : 0 < m / 2 := by omega
        have hhalf_lt : m / 2 < m := by omega
        obtain ⟨k', hlo, hhi⟩ := ihm (m / 2) hhalf_lt hhalf_pos
        refine ⟨k' + 1, ?_, ?_⟩
        · rw [Nat.pow_succ]
          omega
        · rw [Nat.pow_succ] at hhi ⊢
          rw [Nat.pow_succ]
          omega

private lemma pow_eight_add_two_le :
    ∀ k : ℕ, ((k : ℝ) + 2) ^ 8 ≤ (10 ^ 9 : ℝ) * (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
      by_cases hk : k < 10
      · have hk9 : (k : ℝ) ≤ 9 := by
          have hk9_nat : k ≤ 9 := by omega
          exact_mod_cast hk9_nat
        have hle12 : (((k + 1 : ℕ) : ℝ) + 2) ≤ 12 := by
          push_cast
          linarith
        have hp12 : (((k + 1 : ℕ) : ℝ) + 2) ^ 8 ≤ (12 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (by positivity) hle12 8
        have h2_ge_1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
          one_le_pow₀ (by norm_num)
        have h12_lt : (12 : ℝ) ^ 8 ≤ (10 ^ 9 : ℝ) * 1 := by norm_num
        calc (((k + 1 : ℕ) : ℝ) + 2) ^ 8
            ≤ (12 : ℝ) ^ 8 := hp12
          _ ≤ (10 ^ 9 : ℝ) * 1 := h12_lt
          _ ≤ (10 ^ 9 : ℝ) * (2 : ℝ) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left h2_ge_1 (by norm_num)
      · have ih := pow_eight_add_two_le k
        have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
          have hk_nat : 10 ≤ k := by omega
          exact_mod_cast hk_nat
        have hlin : 12 * (((k + 1 : ℕ) : ℝ) + 2) ≤ 13 * ((k : ℝ) + 2) := by
          push_cast
          linarith
        have hpow12 :
            (12 * (((k + 1 : ℕ) : ℝ) + 2)) ^ 8 ≤ (13 * ((k : ℝ) + 2)) ^ 8 :=
          pow_le_pow_left₀ (by positivity) hlin 8
        have hstep : (((k + 1 : ℕ) : ℝ) + 2) ^ 8 ≤ 2 * ((k : ℝ) + 2) ^ 8 := by
          have h1 : (12 : ℝ) ^ 8 * (((k + 1 : ℕ) : ℝ) + 2) ^ 8 ≤
              (13 : ℝ) ^ 8 * ((k : ℝ) + 2) ^ 8 := by
            calc (12 : ℝ) ^ 8 * (((k + 1 : ℕ) : ℝ) + 2) ^ 8
                = (12 * (((k + 1 : ℕ) : ℝ) + 2)) ^ 8 := (mul_pow _ _ _).symm
              _ ≤ (13 * ((k : ℝ) + 2)) ^ 8 := hpow12
              _ = (13 : ℝ) ^ 8 * ((k : ℝ) + 2) ^ 8 := mul_pow _ _ _
          have h13_12 : (13 : ℝ) ^ 8 ≤ 2 * (12 : ℝ) ^ 8 := by norm_num
          have hnn : 0 ≤ ((k : ℝ) + 2) ^ 8 := by positivity
          have h2 : (13 : ℝ) ^ 8 * ((k : ℝ) + 2) ^ 8 ≤
              (12 : ℝ) ^ 8 * (2 * ((k : ℝ) + 2) ^ 8) := by
            calc (13 : ℝ) ^ 8 * ((k : ℝ) + 2) ^ 8
                ≤ (2 * (12 : ℝ) ^ 8) * ((k : ℝ) + 2) ^ 8 :=
                  mul_le_mul_of_nonneg_right h13_12 hnn
              _ = (12 : ℝ) ^ 8 * (2 * ((k : ℝ) + 2) ^ 8) := by ring
          have h12_pos : (0 : ℝ) < (12 : ℝ) ^ 8 := by norm_num
          exact le_of_mul_le_mul_left (h1.trans h2) h12_pos
        calc (((k + 1 : ℕ) : ℝ) + 2) ^ 8
            ≤ 2 * ((k : ℝ) + 2) ^ 8 := hstep
          _ ≤ 2 * ((10 ^ 9 : ℝ) * (2 : ℝ) ^ k) := by linarith
          _ = (10 ^ 9 : ℝ) * (2 : ℝ) ^ (k + 1) := by
              rw [pow_succ]
              ring

/-- Universal eighth-power linear upper bound `(H_n)^8 ≤ 10^9 · n` for all `n : ℕ`. -/
theorem harmonicSum_pow_eight_le_linear (n : ℕ) :
    (harmonicSum n) ^ 8 ≤ (10 ^ 9 : ℝ) * (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    simp [harmonicSum]
  · obtain ⟨k, hlo, hhi⟩ := exists_two_pow_sandwich n (Nat.pos_of_ne_zero hn)
    have hH_le : harmonicSum n ≤ (k : ℝ) + 2 := by
      have h1 : harmonicSum n ≤ harmonicSum (2 ^ (k + 1)) := harmonicSum_mono hhi.le
      have h2 : harmonicSum (2 ^ (k + 1)) ≤ ((k + 1 : ℕ) : ℝ) + 1 :=
        harmonicSum_two_pow_le (k + 1)
      push_cast at h2
      linarith
    have hpow : (harmonicSum n) ^ 8 ≤ ((k : ℝ) + 2) ^ 8 :=
      pow_le_pow_left₀ (harmonicSum_nonneg n) hH_le 8
    have h2k : ((2 : ℝ) ^ k) ≤ (n : ℝ) := by
      have hcast : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlo
      simpa using hcast
    calc (harmonicSum n) ^ 8
        ≤ ((k : ℝ) + 2) ^ 8 := hpow
      _ ≤ (10 ^ 9 : ℝ) * (2 : ℝ) ^ k := pow_eight_add_two_le k
      _ ≤ (10 ^ 9 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left h2k (by norm_num)

/-! ## 2. Exact Finite Geometric Sum Identities -/

private lemma geom_sum_256_identity :
    ∀ m : ℕ, (255 : ℝ) * (∑ α ∈ range m, (256 : ℝ) ^ (α + 1)) =
      256 * ((256 : ℝ) ^ m - 1)
  | 0 => by norm_num
  | m + 1 => by
      rw [sum_range_succ, mul_add, geom_sum_256_identity m, pow_succ]
      ring

private lemma sum_pow_256_le (μ : ℕ) :
    (∑ α ∈ range (μ + 2), (256 : ℝ) ^ (α + 1)) ≤ (256 ^ 3 : ℝ) * (256 : ℝ) ^ μ := by
  have hid := geom_sum_256_identity (μ + 2)
  have h1 : (255 : ℝ) * (∑ α ∈ range (μ + 2), (256 : ℝ) ^ (α + 1)) ≤
      (255 : ℝ) * ((256 ^ 3 : ℝ) * (256 : ℝ) ^ μ) := by
    have hpos : (0 : ℝ) ≤ (256 : ℝ) ^ μ := by positivity
    have hpow : (256 : ℝ) ^ (μ + 2) = (256 ^ 2 : ℝ) * (256 : ℝ) ^ μ := by
      rw [pow_add]
      ring
    rw [hid, hpow]
    linarith
  linarith

private lemma geom_sum_16_identity :
    ∀ m : ℕ, (15 : ℝ) * (∑ β ∈ range m, (16 : ℝ) ^ β) = (16 : ℝ) ^ m - 1
  | 0 => by norm_num
  | m + 1 => by
      rw [sum_range_succ, mul_add, geom_sum_16_identity m, pow_succ]
      ring

private lemma geom_sum_inv_256_identity :
    ∀ m : ℕ, (255 : ℝ) * (∑ z ∈ range m, ((1 / 256 : ℝ) ^ z)) =
      256 * (1 - (1 / 256 : ℝ) ^ m)
  | 0 => by norm_num
  | m + 1 => by
      rw [sum_range_succ, mul_add, geom_sum_inv_256_identity m, pow_succ]
      ring

private lemma sum_inv_256_pow_le (m : ℕ) :
    (∑ z ∈ range m, ((1 / 256 : ℝ) ^ z)) ≤ 2 := by
  have hid := geom_sum_inv_256_identity m
  have hnn : (0 : ℝ) ≤ (1 / 256 : ℝ) ^ m := by positivity
  linarith

/-! ## 3. Case 1 (Heavy Boundary) and Case 2 (Saturated Interval) Multi-Scale Charging -/

/-- Explicit universal charging constant `256^3 + 2 * (256 * 16384^4 * 10^9)` for base-`256`
multi-scale Case-1 + Case-2 Euler-tour interval charging. -/
def multiScaleChargingConst : ℝ :=
  (256 ^ 3 : ℝ) + 2 * ((256 : ℝ) * (16384 : ℝ) ^ 4 * (10 ^ 9 : ℝ))

lemma multiScaleChargingConst_pos : 0 < multiScaleChargingConst := by
  unfold multiScaleChargingConst
  norm_num

/-- **Case 1 — Heavy Boundary Multi-Scale Charging Lemma** (Freeman–Haney–Panigrahi 2016,
Lemma 13, Case 1):
If each external edge `e ∈ E₁` (`c_ext e ≤ 256^{α e + 1}`) is assigned to a heavy boundary step
`b e ∈ Ref` (`α e ≤ cls (b e) + 1`, `256^{cls s} ≤ c_ref s`) with at most one edge of each class
`α` assigned to any given `s ∈ Ref`, then `∑_{e ∈ E₁} c_ext(e) ≤ 256^3 * ∑_{s ∈ Ref} c_ref(s)`. -/
theorem case1_heavy_boundary_charging_le
    {E S : Type*} [DecidableEq E] [DecidableEq S]
    (Ref : Finset S) (c_ref : S → ℝ) (cls : S → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (E₁ : Finset E) (c_ext : E → ℝ) (α : E → ℕ) (b : E → S)
    (hc_ext_upper : ∀ e ∈ E₁, c_ext e ≤ (256 : ℝ) ^ (α e + 1))
    (hb_mem : ∀ e ∈ E₁, b e ∈ Ref)
    (hb_heavy : ∀ e ∈ E₁, α e ≤ cls (b e) + 1)
    (hb_inj : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, α e₁ = α e₂ → b e₁ = b e₂ → e₁ = e₂) :
    (∑ e ∈ E₁, c_ext e) ≤ (256 ^ 3 : ℝ) * (∑ s ∈ Ref, c_ref s) := by
  let tag : E → Σ _ : S, ℕ := fun e ↦ ⟨b e, α e⟩
  have hinj_on : Set.InjOn tag ↑E₁ := by
    intro e₁ he₁ e₂ he₂ heq
    have hb_eq : b e₁ = b e₂ := congrArg Sigma.fst heq
    have hα_eq : α e₁ = α e₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact hb_inj e₁ he₁ e₂ he₂ hα_eq hb_eq
  have hsub : E₁.image tag ⊆ Ref.sigma (fun s ↦ range (cls s + 2)) := by
    intro p hp
    rcases mem_image.mp hp with ⟨e, he, rfl⟩
    exact mem_sigma.mpr ⟨hb_mem e he, mem_range.mpr (Nat.lt_succ_of_le (hb_heavy e he))⟩
  calc (∑ e ∈ E₁, c_ext e)
      ≤ ∑ e ∈ E₁, (256 : ℝ) ^ (α e + 1) := sum_le_sum hc_ext_upper
    _ = ∑ p ∈ E₁.image tag, (256 : ℝ) ^ (p.2 + 1) :=
        (sum_image (f := fun p : Σ _ : S, ℕ ↦ (256 : ℝ) ^ (p.2 + 1)) hinj_on).symm
    _ ≤ ∑ p ∈ Ref.sigma (fun s ↦ range (cls s + 2)), (256 : ℝ) ^ (p.2 + 1) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ s ∈ Ref, ∑ a ∈ range (cls s + 2), (256 : ℝ) ^ (a + 1) := sum_sigma _ _ _
    _ ≤ ∑ s ∈ Ref, (256 ^ 3 : ℝ) * (256 : ℝ) ^ (cls s) :=
        sum_le_sum fun s _ ↦ sum_pow_256_le (cls s)
    _ ≤ ∑ s ∈ Ref, (256 ^ 3 : ℝ) * c_ref s :=
        sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (href_cls s hs) (by norm_num)
    _ = (256 ^ 3 : ℝ) * (∑ s ∈ Ref, c_ref s) := (mul_sum _ _ _).symm

/-- **Dominant Sub-Class Extraction in Saturated Homogenization Intervals**
(Freeman–Haney–Panigrahi 2016, Claim 1):
If `2 ≤ α` and `(256 : ℝ) ^ α / 64 ≤ ∑ β ∈ range (α - 1), 256^{β + 1} · (H_{n_β})^2`, then there
exists `β < α - 1` such that `16^{α - β} ≤ 16384 · (H_{n_β})^2` (and in particular `0 < n_β`). -/
lemma exists_dominant_class_in_saturated_interval
    {α : ℕ} (hα : 2 ≤ α) (n : ℕ → ℕ)
    (hsat : (256 : ℝ) ^ α / 64 ≤
      ∑ β ∈ range (α - 1), (256 : ℝ) ^ (β + 1) * (harmonicSum (n β)) ^ 2) :
    ∃ β ∈ range (α - 1),
      (16 : ℝ) ^ (α - β) ≤ (16384 : ℝ) * (harmonicSum (n β)) ^ 2 ∧ 0 < n β := by
  by_contra hnone
  push Not at hnone
  have hterm_lt :
      ∀ β ∈ range (α - 1),
        (64 : ℝ) * ((256 : ℝ) ^ (β + 1) * (harmonicSum (n β)) ^ 2) <
          (16 : ℝ) ^ α * (16 : ℝ) ^ β := by
    intro β hβ
    have hβ_lt : β < α - 1 := mem_range.mp hβ
    have hstrict : (16384 : ℝ) * (harmonicSum (n β)) ^ 2 < (16 : ℝ) ^ (α - β) := by
      by_contra hge
      push Not at hge
      have hpos_n : 0 < n β := by
        by_contra hn0
        have hzero : n β = 0 := by omega
        rw [hzero] at hge
        simp only [harmonicSum, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero] at hge
        have h16_pos : (0 : ℝ) < (16 : ℝ) ^ (α - β) := by positivity
        linarith
      have hle0 := hnone β hβ hge
      omega
    have hmul := mul_lt_mul_of_pos_left hstrict (show (0 : ℝ) < (256 : ℝ) ^ β by positivity)
    have h256_eq : (256 : ℝ) ^ β * (16 : ℝ) ^ (α - β) = (16 : ℝ) ^ α * (16 : ℝ) ^ β := by
      have h1 : (256 : ℝ) ^ β = ((16 : ℝ) ^ 2) ^ β := by norm_num
      rw [h1, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    have hlhs_eq :
        (256 : ℝ) ^ β * ((16384 : ℝ) * (harmonicSum (n β)) ^ 2) =
          (64 : ℝ) * ((256 : ℝ) ^ (β + 1) * (harmonicSum (n β)) ^ 2) := by
      rw [pow_succ]
      ring
    linarith
  have hne_range : (range (α - 1)).Nonempty :=
    nonempty_range_iff.mpr (by omega)
  have hsum_lt :
      (∑ β ∈ range (α - 1),
          (64 : ℝ) * ((256 : ℝ) ^ (β + 1) * (harmonicSum (n β)) ^ 2)) <
        ∑ β ∈ range (α - 1), (16 : ℝ) ^ α * (16 : ℝ) ^ β :=
    sum_lt_sum_of_nonempty hne_range hterm_lt
  rw [← mul_sum, ← mul_sum] at hsum_lt
  have hgeom := geom_sum_16_identity (α - 1)
  have hsum16_le : (∑ β ∈ range (α - 1), (16 : ℝ) ^ β) ≤ (16 : ℝ) ^ (α - 1) := by
    have hnn : (0 : ℝ) ≤ ∑ β ∈ range (α - 1), (16 : ℝ) ^ β :=
      sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hrhs_le : (16 : ℝ) ^ α * (∑ β ∈ range (α - 1), (16 : ℝ) ^ β) ≤ (256 : ℝ) ^ α := by
    have h1 : (16 : ℝ) ^ α * (∑ β ∈ range (α - 1), (16 : ℝ) ^ β) ≤
        (16 : ℝ) ^ α * (16 : ℝ) ^ (α - 1) :=
      mul_le_mul_of_nonneg_left hsum16_le (by positivity)
    have h2 : (16 : ℝ) ^ α * (16 : ℝ) ^ (α - 1) ≤ (256 : ℝ) ^ α := by
      have h256 : (256 : ℝ) ^ α = (16 : ℝ) ^ (2 * α) := by
        have : (256 : ℝ) = (16 : ℝ) ^ 2 := by norm_num
        rw [this, ← pow_mul]
      rw [← pow_add, h256]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans h2
  linarith

/-- **Case 2 — Saturated Homogenization-Interval Multi-Scale Charging Lemma**
(Freeman–Haney–Panigrahi 2016, Lemma 13, Case 2):
Distributes each saturated-interval external edge `e ∈ E₂` across the dominant class `β` inside
`I e`, proving `∑_{e ∈ E₂} c_ext(e) ≤ 2 * (256 * 16384^4 * 10^9) * ∑_{s ∈ Ref} c_ref(s)`. -/
theorem case2_saturated_interval_charging_le
    {E S : Type*} [DecidableEq E] [DecidableEq S]
    (Ref : Finset S) (c_ref : S → ℝ) (cls : S → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (E₂ : Finset E) (c_ext : E → ℝ) (α : E → ℕ) (I : E → Finset S)
    (hc_ext_upper : ∀ e ∈ E₂, c_ext e ≤ (256 : ℝ) ^ (α e + 1))
    (hI_sub : ∀ e ∈ E₂, I e ⊆ Ref)
    (hdisj : ∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → α e₁ = α e₂ → Disjoint (I e₁) (I e₂))
    (hα_ge : ∀ e ∈ E₂, 2 ≤ α e)
    (hsat : ∀ e ∈ E₂,
      (256 : ℝ) ^ (α e) / 64 ≤
        ∑ β ∈ range (α e - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum (((I e).filter fun s ↦ cls s = β).card)) ^ 2) :
    (∑ e ∈ E₂, c_ext e) ≤
      (2 * ((256 : ℝ) * (16384 : ℝ) ^ 4 * (10 ^ 9 : ℝ))) * (∑ s ∈ Ref, c_ref s) := by
  let K₂ : ℝ := (256 : ℝ) * (16384 : ℝ) ^ 4 * (10 ^ 9 : ℝ)
  have hK₂_pos : 0 < K₂ := by
    dsimp only [K₂]
    norm_num
  -- For each `e ∈ E₂`, select its dominant sub-class `dom e < α e - 1`.
  let dom : E → ℕ := fun e ↦
    if he : e ∈ E₂ then
      Classical.choose
        (exists_dominant_class_in_saturated_interval (hα_ge e he)
          (fun β ↦ ((I e).filter fun s ↦ cls s = β).card) (hsat e he))
    else 0
  let J : E → Finset S := fun e ↦ (I e).filter (fun s ↦ cls s = dom e)
  have hdom_spec :
      ∀ e (he : e ∈ E₂),
        dom e ∈ range (α e - 1) ∧
          (16 : ℝ) ^ (α e - dom e) ≤ (16384 : ℝ) * (harmonicSum (J e).card) ^ 2 ∧
          0 < (J e).card := by
    intro e he
    have hdom_eq :
        dom e = Classical.choose
          (exists_dominant_class_in_saturated_interval (hα_ge e he)
            (fun β ↦ ((I e).filter fun s ↦ cls s = β).card) (hsat e he)) := by
      simp [dom, he]
    have hspec := Classical.choose_spec
      (exists_dominant_class_in_saturated_interval (hα_ge e he)
        (fun β ↦ ((I e).filter fun s ↦ cls s = β).card) (hsat e he))
    dsimp only [J]
    rw [hdom_eq]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩
  -- Pointwise per-step charge upper bound for `s ∈ J e`:
  have hshare_le :
      ∀ e ∈ E₂, ∀ s ∈ J e,
        c_ext e / ((J e).card : ℝ) ≤
          K₂ * (256 : ℝ) ^ (cls s) * ((1 / 256 : ℝ) ^ (α e - cls s)) := by
    intro e he s hsJ
    obtain ⟨hdom_lt, h16, hJ_pos⟩ := hdom_spec e he
    have hcls_eq : cls s = dom e := (mem_filter.mp hsJ).2
    have hβ_lt_α : cls s < α e := by
      have h1 : dom e < α e - 1 := mem_range.mp hdom_lt
      omega
    -- Raise `16^{α - cls s} ≤ 16384 * H^2` to the 4th power:
    rw [← hcls_eq] at h16
    have hpow4 :
        ((16 : ℝ) ^ (α e - cls s)) ^ 4 ≤
          ((16384 : ℝ) * (harmonicSum (J e).card) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h16 4
    have hlhs4 :
        ((16 : ℝ) ^ (α e - cls s)) ^ 4 =
          (256 : ℝ) ^ (α e - cls s) * (256 : ℝ) ^ (α e - cls s) := by
      rw [← pow_mul, ← pow_add]
      have h16_256 : (256 : ℝ) = (16 : ℝ) ^ 2 := by norm_num
      rw [h16_256, ← pow_mul]
      congr 1
      omega
    have hrhs4 :
        ((16384 : ℝ) * (harmonicSum (J e).card) ^ 2) ^ 4 ≤
          ((16384 : ℝ) ^ 4 * (10 ^ 9 : ℝ)) * ((J e).card : ℝ) := by
      have hH8 := harmonicSum_pow_eight_le_linear (J e).card
      calc ((16384 : ℝ) * (harmonicSum (J e).card) ^ 2) ^ 4
          = (16384 : ℝ) ^ 4 * (harmonicSum (J e).card) ^ 8 := by ring
        _ ≤ (16384 : ℝ) ^ 4 * ((10 ^ 9 : ℝ) * ((J e).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hH8 (by norm_num)
        _ = ((16384 : ℝ) ^ 4 * (10 ^ 9 : ℝ)) * ((J e).card : ℝ) := by ring
    have hcard_bound :
        (256 : ℝ) ^ (α e - cls s) * (256 : ℝ) ^ (α e - cls s) ≤
          ((16384 : ℝ) ^ 4 * (10 ^ 9 : ℝ)) * ((J e).card : ℝ) := by
      linarith
    have hJ_real_pos : (0 : ℝ) < ((J e).card : ℝ) := Nat.cast_pos.mpr hJ_pos
    rw [div_le_iff₀ hJ_real_pos]
    have hα_split :
        (256 : ℝ) ^ (α e + 1) =
          (256 : ℝ) * (256 : ℝ) ^ (cls s) * (256 : ℝ) ^ (α e - cls s) := by
      rw [mul_assoc, ← pow_add]
      have h1 : (256 : ℝ) * (256 : ℝ) ^ (cls s + (α e - cls s)) =
          (256 : ℝ) ^ (cls s + (α e - cls s) + 1) := by
        rw [pow_succ]
        ring
      rw [h1]
      congr 1
      omega
    have hinv_eq :
        ((1 / 256 : ℝ) ^ (α e - cls s)) * (256 : ℝ) ^ (α e - cls s) = 1 := by
      rw [← mul_pow]
      norm_num
    calc c_ext e
        ≤ (256 : ℝ) ^ (α e + 1) := hc_ext_upper e he
      _ = ((256 : ℝ) * (256 : ℝ) ^ (cls s) * ((1 / 256 : ℝ) ^ (α e - cls s))) *
            ((256 : ℝ) ^ (α e - cls s) * (256 : ℝ) ^ (α e - cls s)) := by
          rw [hα_split]
          calc (256 : ℝ) * (256 : ℝ) ^ (cls s) * (256 : ℝ) ^ (α e - cls s)
              = (256 : ℝ) * (256 : ℝ) ^ (cls s) * 1 * (256 : ℝ) ^ (α e - cls s) := by ring
            _ = (256 : ℝ) * (256 : ℝ) ^ (cls s) *
                  (((1 / 256 : ℝ) ^ (α e - cls s)) * (256 : ℝ) ^ (α e - cls s)) *
                  (256 : ℝ) ^ (α e - cls s) := by rw [hinv_eq]
            _ = ((256 : ℝ) * (256 : ℝ) ^ (cls s) * ((1 / 256 : ℝ) ^ (α e - cls s))) *
                  ((256 : ℝ) ^ (α e - cls s) * (256 : ℝ) ^ (α e - cls s)) := by ring
      _ ≤ ((256 : ℝ) * (256 : ℝ) ^ (cls s) * ((1 / 256 : ℝ) ^ (α e - cls s))) *
            (((16384 : ℝ) ^ 4 * (10 ^ 9 : ℝ)) * ((J e).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_bound (by positivity)
      _ = (K₂ * (256 : ℝ) ^ (cls s) * ((1 / 256 : ℝ) ^ (α e - cls s))) * ((J e).card : ℝ) := by
          dsimp only [K₂]
          ring
  -- Distribute `c_ext e` over `s ∈ J e ⊆ Ref` and swap sums!
  have he_eq_sum :
      ∀ e ∈ E₂,
        c_ext e = ∑ s ∈ Ref, (if s ∈ J e then c_ext e / ((J e).card : ℝ) else 0) := by
    intro e he
    obtain ⟨_, _, hJ_pos⟩ := hdom_spec e he
    have hJ_sub_Ref : J e ⊆ Ref := filter_subset _ _ |>.trans (hI_sub e he)
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hJ_sub_Ref,
      sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hJ_pos))]
  have hswap :
      (∑ e ∈ E₂, c_ext e) =
        ∑ s ∈ Ref, ∑ e ∈ E₂.filter (fun e ↦ s ∈ J e), (c_ext e / ((J e).card : ℝ)) := by
    calc (∑ e ∈ E₂, c_ext e)
        = ∑ e ∈ E₂, ∑ s ∈ Ref, (if s ∈ J e then c_ext e / ((J e).card : ℝ) else 0) :=
          sum_congr rfl he_eq_sum
      _ = ∑ s ∈ Ref, ∑ e ∈ E₂, (if s ∈ J e then c_ext e / ((J e).card : ℝ) else 0) :=
          sum_comm
      _ = ∑ s ∈ Ref, ∑ e ∈ E₂.filter (fun e ↦ s ∈ J e), (c_ext e / ((J e).card : ℝ)) := by
          apply sum_congr rfl
          intro s _
          rw [sum_filter]
  rw [hswap]
  let A_top := E₂.sup α + 1
  have hper_s :
      ∀ s ∈ Ref,
        (∑ e ∈ E₂.filter (fun e ↦ s ∈ J e), (c_ext e / ((J e).card : ℝ))) ≤
          (2 * K₂) * c_ref s := by
    intro s hsRef
    let E₂_s := E₂.filter (fun e ↦ s ∈ J e)
    let z_of : E → ℕ := fun e ↦ α e - cls s
    have hinj_z : Set.InjOn z_of ↑E₂_s := by
      intro e₁ he₁ e₂ he₂ hz_eq
      rcases mem_filter.mp he₁ with ⟨he₁_E₂, hs_J₁⟩
      rcases mem_filter.mp he₂ with ⟨he₂_E₂, hs_J₂⟩
      have hcls₁ : cls s = dom e₁ := (mem_filter.mp hs_J₁).2
      have hcls₂ : cls s = dom e₂ := (mem_filter.mp hs_J₂).2
      have hlt₁ : cls s < α e₁ := by
        have := mem_range.mp (hdom_spec e₁ he₁_E₂).1
        omega
      have hlt₂ : cls s < α e₂ := by
        have := mem_range.mp (hdom_spec e₂ he₂_E₂).1
        omega
      have hα_eq : α e₁ = α e₂ := by
        dsimp only [z_of] at hz_eq
        omega
      by_contra hne_e
      have hdis := hdisj e₁ he₁_E₂ e₂ he₂_E₂ hne_e hα_eq
      exact Finset.disjoint_left.mp hdis (mem_filter.mp hs_J₁).1 (mem_filter.mp hs_J₂).1
    have himg_sub : E₂_s.image z_of ⊆ range A_top := by
      intro z hz
      rcases mem_image.mp hz with ⟨e, he_s, rfl⟩
      have he_E₂ : e ∈ E₂ := (mem_filter.mp he_s).1
      have hle_sup : α e ≤ E₂.sup α := le_sup he_E₂
      dsimp only [z_of, A_top]
      exact mem_range.mpr (by omega)
    have hgeom_s :
        (∑ e ∈ E₂_s, ((1 / 256 : ℝ) ^ (α e - cls s))) ≤ 2 := by
      calc (∑ e ∈ E₂_s, ((1 / 256 : ℝ) ^ (z_of e)))
          = ∑ z ∈ E₂_s.image z_of, ((1 / 256 : ℝ) ^ z) := (sum_image hinj_z).symm
        _ ≤ ∑ z ∈ range A_top, ((1 / 256 : ℝ) ^ z) :=
            sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
        _ ≤ 2 := sum_inv_256_pow_le A_top
    calc (∑ e ∈ E₂_s, (c_ext e / ((J e).card : ℝ)))
        ≤ ∑ e ∈ E₂_s, (K₂ * (256 : ℝ) ^ (cls s) * ((1 / 256 : ℝ) ^ (α e - cls s))) := by
          apply sum_le_sum
          intro e he_s
          rcases mem_filter.mp he_s with ⟨he_E₂, hsJ⟩
          exact hshare_le e he_E₂ s hsJ
      _ = (K₂ * (256 : ℝ) ^ (cls s)) * (∑ e ∈ E₂_s, ((1 / 256 : ℝ) ^ (α e - cls s))) :=
          (mul_sum _ _ _).symm
      _ ≤ (K₂ * (256 : ℝ) ^ (cls s)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom_s (by positivity)
      _ = (2 * K₂) * (256 : ℝ) ^ (cls s) := by ring
      _ ≤ (2 * K₂) * c_ref s :=
          mul_le_mul_of_nonneg_left (href_cls s hsRef) (by positivity)
  calc (∑ s ∈ Ref, ∑ e ∈ E₂.filter (fun e ↦ s ∈ J e), (c_ext e / ((J e).card : ℝ)))
      ≤ ∑ s ∈ Ref, (2 * K₂) * c_ref s := sum_le_sum hper_s
    _ = (2 * K₂) * (∑ s ∈ Ref, c_ref s) := (mul_sum _ _ _).symm

/-- **Unified Multi-Scale Disjoint-Interval Charging Theorem** (Bilò–Flammini–Moscardelli 2013 /
Freeman–Haney–Panigrahi 2016, Lemma 13, generalized to arbitrary base-`256` reference step systems):
Combining Case 1 (heavy boundary steps `b e ∈ Ref` with `α e ≤ cls (b e) + 1`) and Case 2
(saturated homogenization intervals `I e ⊆ Ref` with same-class disjointness) bounds
`∑_{e ∈ E_star} c_ext(e) ≤ multiScaleChargingConst * ∑_{s ∈ Ref} c_ref(s)`. -/
theorem multiscale_disjoint_interval_charging_bound
    {E S : Type*} [DecidableEq E] [DecidableEq S]
    (Ref : Finset S) (c_ref : S → ℝ) (cls : S → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (E_star : Finset E) (c_ext : E → ℝ) (α : E → ℕ)
    (isCase1 : E → Bool) (b : E → S) (I : E → Finset S)
    (hc_ext_upper : ∀ e ∈ E_star, c_ext e ≤ (256 : ℝ) ^ (α e + 1))
    -- Case 1 hypotheses (`isCase1 e = true`):
    (hb_mem : ∀ e ∈ E_star, isCase1 e = true → b e ∈ Ref)
    (hb_heavy : ∀ e ∈ E_star, isCase1 e = true → α e ≤ cls (b e) + 1)
    (hb_inj : ∀ e₁ ∈ E_star, ∀ e₂ ∈ E_star,
      isCase1 e₁ = true → isCase1 e₂ = true → α e₁ = α e₂ → b e₁ = b e₂ → e₁ = e₂)
    -- Case 2 hypotheses (`isCase1 e = false`):
    (hI_sub : ∀ e ∈ E_star, isCase1 e = false → I e ⊆ Ref)
    (hdisj : ∀ e₁ ∈ E_star, ∀ e₂ ∈ E_star,
      isCase1 e₁ = false → isCase1 e₂ = false → e₁ ≠ e₂ → α e₁ = α e₂ → Disjoint (I e₁) (I e₂))
    (hα_ge : ∀ e ∈ E_star, isCase1 e = false → 2 ≤ α e)
    (hsat : ∀ e ∈ E_star, isCase1 e = false →
      (256 : ℝ) ^ (α e) / 64 ≤
        ∑ β ∈ range (α e - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum (((I e).filter fun s ↦ cls s = β).card)) ^ 2) :
    (∑ e ∈ E_star, c_ext e) ≤ multiScaleChargingConst * (∑ s ∈ Ref, c_ref s) := by
  let E₁ := E_star.filter (fun e ↦ isCase1 e = true)
  let E₂ := E_star.filter (fun e ↦ isCase1 e = false)
  have hdisj_12 : Disjoint E₁ E₂ := by
    rw [disjoint_iff_ne]
    intro e₁ he₁ e₂ he₂ heq
    subst heq
    have h1 := (mem_filter.mp he₁).2
    have h2 := (mem_filter.mp he₂).2
    rw [h1] at h2
    cases h2
  have hunion_12 : E_star = E₁ ∪ E₂ := by
    ext e
    simp only [E₁, E₂, mem_union, mem_filter]
    cases isCase1 e <;> simp
  have hsplit : (∑ e ∈ E_star, c_ext e) = (∑ e ∈ E₁, c_ext e) + ∑ e ∈ E₂, c_ext e := by
    conv_lhs => rw [hunion_12]
    exact sum_union hdisj_12
  have h1 := case1_heavy_boundary_charging_le Ref c_ref cls href_cls E₁ c_ext α b
    (fun e he ↦ hc_ext_upper e (mem_filter.mp he).1)
    (fun e he ↦ hb_mem e (mem_filter.mp he).1 (mem_filter.mp he).2)
    (fun e he ↦ hb_heavy e (mem_filter.mp he).1 (mem_filter.mp he).2)
    (fun e₁ he₁ e₂ he₂ ↦ hb_inj e₁ (mem_filter.mp he₁).1 e₂ (mem_filter.mp he₂).1
      (mem_filter.mp he₁).2 (mem_filter.mp he₂).2)
  have h2 := case2_saturated_interval_charging_le Ref c_ref cls href_cls E₂ c_ext α I
    (fun e he ↦ hc_ext_upper e (mem_filter.mp he).1)
    (fun e he ↦ hI_sub e (mem_filter.mp he).1 (mem_filter.mp he).2)
    (fun e₁ he₁ e₂ he₂ hne ↦ hdisj e₁ (mem_filter.mp he₁).1 e₂ (mem_filter.mp he₂).1
      (mem_filter.mp he₁).2 (mem_filter.mp he₂).2 hne)
    (fun e he ↦ hα_ge e (mem_filter.mp he).1 (mem_filter.mp he).2)
    (fun e he ↦ hsat e (mem_filter.mp he).1 (mem_filter.mp he).2)
  unfold multiScaleChargingConst
  linarith

/-! ## 4. General-Graph Contracting + Non-Contracting Super-Edge Cost Assembly -/

/-- **General-Graph Super-Edge Tree Decomposition Constant-Factor Theorem**:
In any undirected Shapley network design game `G`, partition all active degree-2-contracted
super-edges `W u : u → parent u` (`u ∈ B`) into:
- Contracting Steiner branching vertices `C ⊆ B` (`c(W v) ≤ (1 / 2) dist_G(v, U)`, `≥ 2` children),
  and
- Non-contracting / terminal vertices `B \ C` (`w ∈ U` or `(1 / 2) dist_G(w, U) ≤ c(W w)`),
  charged via `multiscale_disjoint_interval_charging_bound` against a reference Euler-tour step set
  `Ref` (with `∑_{s ∈ Ref} c_ref(s) ≤ 2 * OPT`).
Then the *entire* super-edge forest `∑_{u ∈ B} walkCost (W u)` is bounded by
`(20 * multiScaleChargingConst) * OPT`! -/
theorem general_graph_contracted_plus_multiscale_cost_le
    {V Player S : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    [DecidableEq S]
    (G : ShapleyNetworkGame V Player)
    (U : Set V) (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hreach : ∀ u ∈ B, ∃ z ∈ U, G.graph.Reachable u z)
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter (fun u ↦ parent u = v)).card)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ (1 / 2 : ℝ) * G.distToVertexSet U v)
    (hclose : ∀ w ∈ B \ C, w ∈ U ∨ (1 / 2 : ℝ) * G.distToVertexSet U w ≤ G.walkCost (W w))
    (Ref : Finset S) (c_ref : S → ℝ) (cls : S → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (α : V → ℕ) (isCase1 : V → Bool) (b : V → S) (I : V → Finset S)
    (hc_upper : ∀ w ∈ B \ C, G.walkCost (W w) ≤ (256 : ℝ) ^ (α w + 1))
    (hb_mem : ∀ w ∈ B \ C, isCase1 w = true → b w ∈ Ref)
    (hb_heavy : ∀ w ∈ B \ C, isCase1 w = true → α w ≤ cls (b w) + 1)
    (hb_inj : ∀ w₁ ∈ B \ C, ∀ w₂ ∈ B \ C,
      isCase1 w₁ = true → isCase1 w₂ = true → α w₁ = α w₂ → b w₁ = b w₂ → w₁ = w₂)
    (hI_sub : ∀ w ∈ B \ C, isCase1 w = false → I w ⊆ Ref)
    (hdisj : ∀ w₁ ∈ B \ C, ∀ w₂ ∈ B \ C,
      isCase1 w₁ = false → isCase1 w₂ = false → w₁ ≠ w₂ → α w₁ = α w₂ → Disjoint (I w₁) (I w₂))
    (hα_ge : ∀ w ∈ B \ C, isCase1 w = false → 2 ≤ α w)
    (hsat : ∀ w ∈ B \ C, isCase1 w = false →
      (256 : ℝ) ^ (α w) / 64 ≤
        ∑ β ∈ range (α w - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum (((I w).filter fun s ↦ cls s = β).card)) ^ 2)
    {OPT : ℝ}
    (htour : (∑ s ∈ Ref, c_ref s) ≤ 2 * OPT) :
    (∑ u ∈ B, G.walkCost (W u)) ≤ (20 * multiScaleChargingConst) * OPT := by
  have hfar_bound :
      (∑ v ∈ C, G.walkCost (W v)) ≤ 9 * (∑ w ∈ B \ C, G.walkCost (W w)) :=
    G.far_steiner_superEdges_le_nine_mul_close U B C hCB parent W hreach hbranch hfar hclose
  have hclose_bound :
      (∑ w ∈ B \ C, G.walkCost (W w)) ≤ multiScaleChargingConst * (∑ s ∈ Ref, c_ref s) :=
    multiscale_disjoint_interval_charging_bound Ref c_ref cls href_cls (B \ C)
      (fun w ↦ G.walkCost (W w)) α isCase1 b I
      hc_upper hb_mem hb_heavy hb_inj hI_sub hdisj hα_ge hsat
  have hsplit_B :
      (∑ u ∈ B, G.walkCost (W u)) =
        (∑ v ∈ C, G.walkCost (W v)) + ∑ w ∈ B \ C, G.walkCost (W w) := by
    have hdisj_BC : Disjoint C (B \ C) := disjoint_sdiff_self_right
    have hunion_BC : C ∪ (B \ C) = B := union_sdiff_of_subset hCB
    conv_lhs => rw [← hunion_BC]
    exact sum_union hdisj_BC
  have hC_pos := multiScaleChargingConst_pos
  nlinarith

/-! ## 5. `priceOfStability` Constant-Upper-Bound Certificates -/

lemma bestNashSocialCost_le
    {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player) {σ : G.Profile} (hnash : G.IsPureNash σ) :
    G.bestNashSocialCost ≤ G.socialCost σ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact G.socialCost_nonneg τ⟩
  · exact ⟨σ, hnash, rfl⟩

/-- Upper-bound certificate for `G.priceOfStability`: any pure Nash equilibrium `σ` with
`G.socialCost σ ≤ C * G.optSocialCost` (`0 ≤ C`) certifies `G.priceOfStability ≤ C`. -/
theorem priceOfStability_le_of_isPureNash
    {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player) {σ : G.Profile} (hnash : G.IsPureNash σ)
    {C : ℝ} (hC : 0 ≤ C) (hcost : G.socialCost σ ≤ C * G.optSocialCost) :
    G.priceOfStability ≤ C := by
  unfold ShapleyNetworkGame.priceOfStability
  by_cases hopt0 : G.optSocialCost = 0
  · rw [hopt0, div_zero]
    exact hC
  · have hopt_nn : 0 ≤ G.optSocialCost := by
      obtain ⟨σ₀, h₀⟩ := G.exists_optSocialCost_eq
      rw [← h₀]
      exact G.socialCost_nonneg σ₀
    have hopt_pos : 0 < G.optSocialCost := lt_of_le_of_ne hopt_nn (Ne.symm hopt0)
    rw [div_le_iff₀ hopt_pos]
    exact (G.bestNashSocialCost_le hnash).trans hcost

/-- **End-to-End `priceOfStability` Universal Constant Upper-Bound Certificate**:
Whenever a pure Nash equilibrium `σ_star` decomposes its external active edges outside an optimal
profile `σ_opt` (`G.socialCost σ_opt = G.optSocialCost`) into a degree-2-contracted super-edge
forest `W u : u → parent u` (`u ∈ B`) partitioned into `1 / 2`-contracting Steiner vertices `C`
and multi-scale Euler-tour-charged non-contracting vertices `B \ C`,
`G.priceOfStability ≤ 1 + 20 * multiScaleChargingConst`. -/
theorem priceOfStability_le_of_multiscale_superEdge_decomposition
    {V Player S : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    [DecidableEq S]
    (G : ShapleyNetworkGame V Player)
    (σ_opt σ_star : G.Profile)
    (hopt : G.socialCost σ_opt = G.optSocialCost)
    (hnash : G.IsPureNash σ_star)
    (U : Set V) (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hcover : ∀ e ∈ G.graph.edgeFinset,
      0 < G.edgeLoad σ_star e → 0 = G.edgeLoad σ_opt e → ∃ u ∈ B, e ∈ (W u).edges.toFinset)
    (hreach : ∀ u ∈ B, ∃ z ∈ U, G.graph.Reachable u z)
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter (fun u ↦ parent u = v)).card)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ (1 / 2 : ℝ) * G.distToVertexSet U v)
    (hclose : ∀ w ∈ B \ C, w ∈ U ∨ (1 / 2 : ℝ) * G.distToVertexSet U w ≤ G.walkCost (W w))
    (Ref : Finset S) (c_ref : S → ℝ) (cls : S → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (α : V → ℕ) (isCase1 : V → Bool) (b : V → S) (I : V → Finset S)
    (hc_upper : ∀ w ∈ B \ C, G.walkCost (W w) ≤ (256 : ℝ) ^ (α w + 1))
    (hb_mem : ∀ w ∈ B \ C, isCase1 w = true → b w ∈ Ref)
    (hb_heavy : ∀ w ∈ B \ C, isCase1 w = true → α w ≤ cls (b w) + 1)
    (hb_inj : ∀ w₁ ∈ B \ C, ∀ w₂ ∈ B \ C,
      isCase1 w₁ = true → isCase1 w₂ = true → α w₁ = α w₂ → b w₁ = b w₂ → w₁ = w₂)
    (hI_sub : ∀ w ∈ B \ C, isCase1 w = false → I w ⊆ Ref)
    (hdisj : ∀ w₁ ∈ B \ C, ∀ w₂ ∈ B \ C,
      isCase1 w₁ = false → isCase1 w₂ = false → w₁ ≠ w₂ → α w₁ = α w₂ → Disjoint (I w₁) (I w₂))
    (hα_ge : ∀ w ∈ B \ C, isCase1 w = false → 2 ≤ α w)
    (hsat : ∀ w ∈ B \ C, isCase1 w = false →
      (256 : ℝ) ^ (α w) / 64 ≤
        ∑ β ∈ range (α w - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum (((I w).filter fun s ↦ cls s = β).card)) ^ 2)
    (htour : (∑ s ∈ Ref, c_ref s) ≤ 2 * G.optSocialCost) :
    G.priceOfStability ≤ 1 + 20 * multiScaleChargingConst := by
  have htree := G.general_graph_contracted_plus_multiscale_cost_le U B C hCB parent W
    hreach hbranch hfar hclose Ref c_ref cls href_cls α isCase1 b I
    hc_upper hb_mem hb_heavy hb_inj hI_sub hdisj hα_ge hsat htour
  let E_act := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_star e)
  let E_opt_edges := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_opt e)
  have hsub_cover : E_act ⊆ E_opt_edges ∪ B.biUnion (fun u ↦ (W u).edges.toFinset) := by
    intro e he
    rcases mem_filter.mp he with ⟨hedge, hpos_star⟩
    by_cases hpos_opt : 0 < G.edgeLoad σ_opt e
    · exact mem_union_left _ (mem_filter.mpr ⟨hedge, hpos_opt⟩)
    · have hz_opt : 0 = G.edgeLoad σ_opt e := (Nat.eq_zero_of_not_pos hpos_opt).symm
      obtain ⟨u, huB, heW⟩ := hcover e hedge hpos_star hz_opt
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, huB, heW⟩)
  have hbi_le :
      (∑ e ∈ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e) ≤
        ∑ u ∈ B, G.walkCost (W u) := by
    have hbi_aux :
        ∀ S_sub : Finset V,
          (∑ e ∈ S_sub.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e) ≤
            ∑ u ∈ S_sub, ∑ e ∈ (W u).edges.toFinset, G.cost e := by
      intro S_sub
      refine Finset.induction_on S_sub (by simp) ?_
      intro a s ha ih
      rw [biUnion_insert, sum_insert ha]
      have hdisj_u :
          Disjoint ((W a).edges.toFinset)
            ((s.biUnion (fun u ↦ (W u).edges.toFinset)) \ (W a).edges.toFinset) :=
        disjoint_sdiff_self_right
      have heq_u :
          (W a).edges.toFinset ∪ s.biUnion (fun u ↦ (W u).edges.toFinset) =
            (W a).edges.toFinset ∪
              ((s.biUnion (fun u ↦ (W u).edges.toFinset)) \ (W a).edges.toFinset) :=
        union_sdiff_self_eq_union.symm
      rw [heq_u, sum_union hdisj_u]
      have hle_s :
          (∑ e ∈ (s.biUnion (fun u ↦ (W u).edges.toFinset)) \ (W a).edges.toFinset, G.cost e) ≤
            ∑ e ∈ s.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.cost_nonneg e)
      linarith
    calc (∑ e ∈ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e)
        ≤ ∑ u ∈ B, ∑ e ∈ (W u).edges.toFinset, G.cost e := hbi_aux B
      _ = ∑ u ∈ B, G.walkEdgeCost (W u) := rfl
      _ ≤ ∑ u ∈ B, G.walkCost (W u) :=
          sum_le_sum fun u _ ↦ G.walkEdgeCost_le_walkCost (W u)
  have hunion_le :
      (∑ e ∈ E_opt_edges ∪ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e) ≤
        G.optSocialCost + ∑ u ∈ B, G.walkCost (W u) := by
    have hdisj_sdiff : Disjoint E_opt_edges ((B.biUnion (fun u ↦ (W u).edges.toFinset)) \ E_opt_edges) :=
      disjoint_sdiff_self_right
    have hunion_eq :
        E_opt_edges ∪ B.biUnion (fun u ↦ (W u).edges.toFinset) =
          E_opt_edges ∪ ((B.biUnion (fun u ↦ (W u).edges.toFinset)) \ E_opt_edges) :=
      union_sdiff_self_eq_union.symm
    rw [hunion_eq, sum_union hdisj_sdiff]
    have hopt_eq : (∑ e ∈ E_opt_edges, G.cost e) = G.optSocialCost := by
      rw [← hopt]
      rfl
    have hsdiff_le :
        (∑ e ∈ (B.biUnion (fun u ↦ (W u).edges.toFinset)) \ E_opt_edges, G.cost e) ≤
          ∑ e ∈ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.cost_nonneg e)
    linarith
  have hstar_le :
      G.socialCost σ_star ≤ (1 + 20 * multiScaleChargingConst) * G.optSocialCost := by
    have h1 : G.socialCost σ_star ≤
        ∑ e ∈ E_opt_edges ∪ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e := by
      unfold ShapleyNetworkGame.socialCost
      exact sum_le_sum_of_subset_of_nonneg hsub_cover (fun e _ _ ↦ G.cost_nonneg e)
    linarith
  have hC_nn : 0 ≤ 1 + 20 * multiScaleChargingConst := by
    have := multiScaleChargingConst_pos
    linarith
  exact G.priceOfStability_le_of_isPureNash hnash hC_nn hstar_le

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
