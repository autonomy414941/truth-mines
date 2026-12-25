module

public import TruthMines.Core.OperatorTheory.CoupledBlocks.Step
public import TruthMines.Core.OperatorTheory.CoupledBlocks.Tower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Alternating 2-Root / 3-Root Coupled-Block Towers, All-Powers Transitivity, and Super-Decay

Constructs for **any** positive rate sequence `φ : ℕ → ℝ` (`∀ k, 0 < φ k`) a norm-contractive
operator `T : ℓ2 →L[ℂ] ℓ2` on `ℓ²(ℕ, ℂ)` simultaneously enjoying:
1. **Halmos's All-Powers Invariant Subspace Property**: for every integer `m ≥ 1`, the only closed
   `T ^ m`-invariant subspaces of `ℓ²` are `{0}` and `ℓ²`;
2. **Persistent Strong-Operator-Topology Power Limits**: explicit positive scalars `c₂ k, c₃ k > 0`
   and block dimensions `d_n` (`(n + 1)! ∣ d_n`) such that `(c₂ k) • T ^ (2 * d_{2k}) → T ^ 2` and
   `(c₃ k) • T ^ (3 * d_{2k+1}) → T ^ 3` in the strong operator topology on `ℓ²`;
3. **Arbitrary All-`k` Super-Quasinilpotent Power Decay**: `‖T ^ k‖ ≤ (φ k) ^ k` for **every**
   `k ≥ 1` (not merely along a subsequence `d_n`).

Specializing `φ k = ((k + 1 : ℝ) ^ 2)⁻¹` yields `‖T ^ k‖ ≤ ((k + 1 : ℝ) ^ 2)⁻¹ ^ k` for all
`k ≥ 1`, hence `lim_{k → ∞} k ‖(T ^ m) ^ k‖^{1/k} = 0` and super-exponential factorial decay
`∀ C > 0, ∃ M > 0, ∀ n, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / n!)` for every power `T ^ m` (`m ≥ 1`).
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open TruthMines.Core.OperatorTheory.CoupledBlocks

noncomputable section

@[expose] public section

namespace TruthMines.Results.PowerTransitiveOperators

/-! ## Monotone decay envelope `decayEnv` -/

/-- Monotone envelope `ψ_k ∈ (0, 1/2]` bounded by `φ k / 2` for every `k`. -/
def decayEnv (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (1 / 2) (φ 0 / 2)
  | k + 1 => min (decayEnv φ k) (φ (k + 1) / 2)

theorem decayEnv_pos {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) (k : ℕ) : 0 < decayEnv φ k := by
  induction k with
  | zero => exact lt_min (by norm_num) (half_pos (hφ 0))
  | succ k ih => exact lt_min ih (half_pos (hφ (k + 1)))

theorem decayEnv_le_half (φ : ℕ → ℝ) (k : ℕ) : decayEnv φ k ≤ 1 / 2 := by
  induction k with
  | zero => exact min_le_left _ _
  | succ k ih => exact (min_le_left _ _).trans ih

theorem decayEnv_antitone (φ : ℕ → ℝ) : Antitone (decayEnv φ) :=
  antitone_nat_of_succ_le fun _ => min_le_left _ _

theorem two_mul_decayEnv_le (φ : ℕ → ℝ) (k : ℕ) : 2 * decayEnv φ k ≤ φ k := by
  cases k with
  | zero =>
    have := min_le_right (1 / 2) (φ 0 / 2)
    change decayEnv φ 0 ≤ φ 0 / 2 at this
    linarith
  | succ k =>
    have := min_le_right (decayEnv φ k) (φ (k + 1) / 2)
    change decayEnv φ (k + 1) ≤ φ (k + 1) / 2 at this
    linarith

theorem two_mul_decayEnv_pow_le {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) {k : ℕ} (hk : 1 ≤ k) :
    2 * (decayEnv φ k) ^ k ≤ (φ k) ^ k := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hpos := (decayEnv_pos hφ (r + 1)).le
  have h2 := two_mul_decayEnv_le φ (r + 1)
  have h1 : decayEnv φ (r + 1) ≤ φ (r + 1) := by linarith
  calc 2 * (decayEnv φ (r + 1)) ^ (r + 1)
      = (2 * decayEnv φ (r + 1)) * (decayEnv φ (r + 1)) ^ r := by rw [pow_succ']; ring
    _ ≤ φ (r + 1) * (φ (r + 1)) ^ r :=
        mul_le_mul h2 (pow_le_pow_left₀ hpos h1 r) (pow_nonneg hpos r) (hφ (r + 1)).le
    _ = (φ (r + 1)) ^ (r + 1) := (pow_succ' _ _).symm

/-! ## Alternating 2-root / 3-root tower construction -/

/-- Alternating exponent `2` at even steps and `3` at odd steps. -/
def stepExp (n : ℕ) : ℕ := if n % 2 = 0 then 2 else 3

theorem stepExp_even (k : ℕ) : stepExp (2 * k) = 2 := by
  unfold stepExp; rw [if_pos (by omega)]

theorem stepExp_odd (k : ℕ) : stepExp (2 * k + 1) = 3 := by
  unfold stepExp; rw [if_neg (by omega)]

private theorem ell_X_pow_le (k : ℕ) : ell (X ^ k : ℂ[X]) ≤ k := by
  have h : (X ^ k : ℂ[X]).support ⊆ {k} := by
    intro j hj
    rw [Polynomial.mem_support_iff, coeff_X_pow] at hj
    split_ifs at hj with hjk
    · exact Finset.mem_singleton.2 hjk
    · exact absurd rfl hj
  unfold ell
  refine (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans ?_
  simp [coeff_X_pow]

/-- One level of the alternating 2-root / 3-root coupled-block recursion. -/
structure AltLevel where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  T : K →L[ℂ] K
  q : ℕ
  one_le_q : 1 ≤ q
  block : IsBlock T q
  τ : ℝ
  μ : ℝ
  μmin : ℝ
  ε : ℝ
  prev_poly : ℂ[X]
  τ_pos : 0 < τ
  μ_pos : 0 < μ
  μmin_pos : 0 < μmin
  ε_pos : 0 < ε
  μmin_le : μmin ≤ μ
  norm_T : ‖T‖ + τ ≤ 1

attribute [instance] AltLevel.nacg AltLevel.ips AltLevel.fd

private def baseAltLevel : AltLevel where
  K := ℂ
  T := 0
  q := 1
  one_le_q := le_rfl
  block := by
    refine isBlock_of_cyclic (x0 := (1 : ℂ)) (Module.finrank_self ℂ) (by simp) fun ξ => ⟨C ξ, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    simp
  τ := 1
  μ := 1
  μmin := 1
  ε := 1
  prev_poly := 0
  τ_pos := one_pos
  μ_pos := one_pos
  μmin_pos := one_pos
  ε_pos := one_pos
  μmin_le := le_rfl
  norm_T := by simp

/-- Coupling link from level `n` (`a`) to level `n + 1` (`b`), recording cubic `I1K 3` tower bounds,
factorial dimension divisibility `(n + 2)! ∣ b.q`, uniform all-`k` decay bounds, and persistent
quadratic/cubic power bounds. -/
structure AltLink (φ : ℕ → ℝ) (n : ℕ) (a b : AltLevel) where
  V : a.K →ₗᵢ[ℂ] b.K
  Vm : b.K →L[ℂ] a.K
  Vp : b.K →L[ℂ] a.K
  τ_half : b.τ ≤ a.τ / 2
  γ_le : 40 * LconstK 3 a.T * b.τ ≤ (1 / 2) ^ (n + 3) * a.μmin
  μmin_eq : b.μmin = min a.μmin b.μ
  inter : ∀ v : a.K, ‖b.T (V v) - V (a.T v)‖ ≤ b.τ * ‖v‖
  aeval_le : ∀ p : ℂ[X], ‖aeval b.T p‖ ≤ ‖aeval a.T p‖ + ell p * b.τ
  Vm_V : ∀ v : a.K, Vm (V v) = v
  Vp_V : ∀ v : a.K, Vp (V v) = v
  pyth : ∀ v : b.K, (‖Vm v‖ ^ 2 + ‖Vp v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  reach : ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm v‖ → 1 / 2 ≤ ‖Vp w‖ →
    ∃ A ∈ I1K 3 b.T, b.μ ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ I1K 3 a.T → Am ∈ I1K 3 a.T →
    ∃ G ∈ I1K 3 b.T, ∀ v w : b.K,
      ‖⟪w, G v⟫_ℂ - (⟪Vp w, Ap (Vp v)⟫_ℂ + ⟪Vm w, Am (Vm v)⟫_ℂ) / 2‖
        ≤ 40 * LconstK 3 a.T * b.τ * ‖v‖ * ‖w‖
  rank_lt : finrank ℂ a.K < finrank ℂ b.K
  q_lt : a.q < b.q
  fact_dvd : (n + 2).factorial ∣ b.q
  pow_q_le : ‖b.T ^ a.q‖ ≤ (decayEnv φ b.q) ^ b.q
  decay_τ_le : 2 * (a.q : ℝ) * b.τ ≤ (decayEnv φ a.q) ^ a.q
  prev_ell_τ_le : 2 * (ell a.prev_poly * b.τ) ≤ (1 / 2) ^ (n + 1)
  prev_poly_eq : b.prev_poly =
    C (((b.ε ^ stepExp n)⁻¹ : ℝ) : ℂ) * X ^ (stepExp n * a.q)
  prev_poly_norm_le : ‖aeval b.T b.prev_poly‖ ≤ 8
  prev_poly_inter : ∀ v : a.K,
    ‖aeval b.T b.prev_poly (V v) - V ((a.T ^ stepExp n) v)‖ ≤ 14 * b.τ * ‖v‖

private theorem aeval_C_mul_X_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (c : ℂ) (r : ℕ) :
    aeval A (C c * X ^ r) = c • (A ^ r) := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, aeval_X, smul_mul_assoc, one_mul]

private theorem AltLevel.exists_next {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) (a : AltLevel) (n : ℕ) :
    Nonempty (Σ b : AltLevel, AltLink φ n a b) := by
  have hL := one_le_LconstK 3 a.T
  have hτ := a.τ_pos
  have hμ := a.μmin_pos
  have hell0 := ell_nonneg a.prev_poly
  have hqpos : (0 : ℝ) < 2 * (a.q : ℝ) := by
    have : (1 : ℝ) ≤ (a.q : ℝ) := by exact_mod_cast a.one_le_q
    linarith
  have hdec_pos : 0 < (decayEnv φ a.q) ^ a.q := pow_pos (decayEnv_pos hφ a.q) a.q
  let τ1 : ℝ := min (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (40 * LconstK 3 a.T))
  let τ2 : ℝ := min ((decayEnv φ a.q) ^ a.q / (2 * (a.q : ℝ)))
    ((1 / 2) ^ (n + 1) / (2 * ell a.prev_poly + 1))
  set τ' : ℝ := min τ1 τ2
  have hτ1_pos : 0 < τ1 := lt_min (by positivity) (by positivity)
  have hτ2_pos : 0 < τ2 := lt_min (by positivity) (by positivity)
  have hτ'0 : 0 < τ' := lt_min hτ1_pos hτ2_pos
  have hτ'1 : τ' ≤ a.τ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ'2 : 40 * LconstK 3 a.T * τ' ≤ (1 / 2) ^ (n + 3) * a.μmin := by
    have h := (min_le_left τ1 τ2).trans
      (min_le_right (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (40 * LconstK 3 a.T)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hτ'3 : 2 * (a.q : ℝ) * τ' ≤ (decayEnv φ a.q) ^ a.q := by
    have h := (min_le_right τ1 τ2).trans (min_le_left _ _)
    rw [le_div_iff₀ hqpos] at h
    linarith
  have hτ'4 : 2 * (ell a.prev_poly * τ') ≤ (1 / 2) ^ (n + 1) := by
    have h := (min_le_right τ1 τ2).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [hτ'0.le]
  have hn : ‖a.T‖ + τ' ≤ 1 := by linarith [a.norm_T]
  let ε_bound : ℕ → ℝ := fun d => (decayEnv φ (a.q * (d + 1))) ^ (a.q * (d + 1)) / 2
  have hεb : ∀ d, 0 < ε_bound d := fun d =>
    half_pos (pow_pos (decayEnv_pos hφ (a.q * (d + 1))) _)
  have hM : 1 ≤ (n + 2).factorial := Nat.factorial_pos (n + 2)
  have hstep : ∃ d : ℕ, 2 ≤ d ∧ (n + 2).factorial ∣ (d + 1) ∧
      ∃ (S : Pw d a.K →L[ℂ] Pw d a.K) (μ' ε' : ℝ),
        0 < μ' ∧ 0 < ε' ∧ ε' ≤ ε_bound d ∧
        IsBlock S (a.q * (d + 1)) ∧
        ‖S - lift d a.T‖ ≤ τ' ∧ ‖S‖ ≤ 1 ∧
        ‖S ^ a.q‖ ≤ 2 * ε' ∧
        ‖(((ε' ^ stepExp n)⁻¹ : ℝ) : ℂ) • (S ^ (stepExp n * a.q))‖ ≤ 8 ∧
        (∀ v : a.K,
          ‖((((ε' ^ stepExp n)⁻¹ : ℝ) : ℂ) • (S ^ (stepExp n * a.q))) (Vmap d a.K v) -
              Vmap d a.K ((a.T ^ stepExp n) v)‖ ≤ 14 * τ' * ‖v‖) ∧
        (∀ v w : Pw d a.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d a.K v‖ →
          1 / 2 ≤ ‖Vplus d a.K w‖ → ∃ A ∈ I1K 3 S, μ' ≤ (⟪w, A v⟫_ℂ).re) ∧
        (∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ I1K 3 a.T → Am ∈ I1K 3 a.T →
          ∃ G ∈ I1K 3 S, ‖G - sepOp d Ap Am‖ ≤ 40 * LconstK 3 a.T * τ') := by
    by_cases hev : n % 2 = 0
    · have hse : stepExp n = 2 := if_pos hev
      rw [hse]
      obtain ⟨d, hd2, hdvd, S, μ', ε', hμ', hε', hεb', hblk, ha, hS1, hSq, hS2n, hS2v, hr, hs⟩ :=
        step_two_root a.T a.q (n + 2).factorial a.block a.one_le_q hM τ' hτ'0 hn ε_bound hεb
      refine ⟨d, hd2, hdvd, S, μ', ε', hμ', hε', hεb', hblk, ha, hS1, hSq,
        hS2n.trans (by norm_num), fun v => (hS2v v).trans ?_, hr, hs⟩
      nlinarith [hτ'0.le, norm_nonneg v]
    · have hse : stepExp n = 3 := if_neg hev
      rw [hse]
      exact step_three_root a.T a.q (n + 2).factorial a.block a.one_le_q hM τ' hτ'0 hn ε_bound hεb
  obtain ⟨d, hd2, hdvd, S, μ', ε', hμ', hε', hεb', hblock, ha, hS1, hSq, hSn, hSv, hreach,
    hsplit⟩ := hstep
  have hd1 : 1 ≤ d := by omega
  have ht1 : ‖a.T‖ ≤ 1 := by linarith
  have hx1 : ‖lift d a.T‖ ≤ 1 := (norm_lift_le _).trans ht1
  let p_next : ℂ[X] := C (((ε' ^ stepExp n)⁻¹ : ℝ) : ℂ) * X ^ (stepExp n * a.q)
  let b : AltLevel :=
    { K := Pw d a.K, T := S, q := a.q * (d + 1), one_le_q := by nlinarith [a.one_le_q]
      block := hblock, τ := τ', μ := μ', μmin := min a.μmin μ', ε := ε', prev_poly := p_next
      τ_pos := hτ'0, μ_pos := hμ', μmin_pos := lt_min hμ hμ', ε_pos := hε'
      μmin_le := min_le_right _ _
      norm_T := by
        have := norm_le_norm_add_norm_sub' S (lift d a.T)
        have := norm_lift_le (d := d) a.T
        linarith [a.norm_T] }
  refine ⟨⟨b, ⟨⟨(Vmap d a.K).toLinearMap, norm_Vmap hd1⟩, Vminus d a.K, Vplus d a.K,
    hτ'1, hτ'2, rfl, ?_, ?_, fun v => Vminus_Vmap hd1 v, fun v => Vplus_Vmap hd1 v,
    fun v => pyth_V hd1 v, hreach, ?_, ?_, ?_, ?_, ?_, hτ'3, hτ'4, rfl, ?_, ?_⟩⟩⟩
  · intro v
    change ‖S (Vmap d a.K v) - Vmap d a.K (a.T v)‖ ≤ τ' * ‖v‖
    rw [← lift_Vmap, ← _root_.sub_apply]
    refine ((S - lift d a.T).le_opNorm _).trans ?_
    rw [norm_Vmap hd1]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · intro p
    have h1 := norm_le_norm_add_norm_sub' (aeval S p) (aeval (lift d a.T) p)
    have h2 := norm_aeval_sub_le S (lift d a.T) hS1 hx1 p
    have h3 : ‖aeval (lift d a.T) p‖ ≤ ‖aeval a.T p‖ := by
      rw [aeval_lift]; exact norm_lift_le _
    have h4 := mul_le_mul_of_nonneg_left ha (ell_nonneg p)
    change ‖aeval S p‖ ≤ ‖aeval a.T p‖ + ell p * τ'
    linarith
  · intro Ap Am hAp hAm
    obtain ⟨G, hG, hGn⟩ := hsplit Ap Am hAp hAm
    refine ⟨G, hG, fun v w => ?_⟩
    change ‖⟪w, G v⟫_ℂ - (⟪Vplus d a.K w, Ap (Vplus d a.K v)⟫_ℂ +
      ⟪Vminus d a.K w, Am (Vminus d a.K v)⟫_ℂ) / 2‖ ≤ 40 * LconstK 3 a.T * τ' * ‖v‖ * ‖w‖
    rw [← inner_sepOp_V hd1, ← inner_sub_right, ← _root_.sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    have := (G - sepOp d Ap Am).le_opNorm v
    have h2 : ‖G - sepOp d Ap Am‖ * ‖v‖ ≤ 40 * LconstK 3 a.T * τ' * ‖v‖ :=
      mul_le_mul_of_nonneg_right hGn (norm_nonneg _)
    nlinarith [norm_nonneg w, norm_nonneg v]
  · change finrank ℂ a.K < finrank ℂ (Pw d a.K)
    rw [finrank_Pw, a.block.finrank_eq]
    nlinarith [a.one_le_q]
  · change a.q < a.q * (d + 1)
    nlinarith [a.one_le_q]
  · exact dvd_mul_of_dvd_right hdvd a.q
  · change ‖S ^ a.q‖ ≤ (decayEnv φ (a.q * (d + 1))) ^ (a.q * (d + 1))
    dsimp only [ε_bound] at hεb'
    linarith
  · change ‖aeval S p_next‖ ≤ 8
    dsimp only [p_next]
    rwa [aeval_C_mul_X_pow]
  · intro v
    change ‖aeval S p_next (Vmap d a.K v) - Vmap d a.K ((a.T ^ stepExp n) v)‖ ≤ 14 * τ' * ‖v‖
    dsimp only [p_next]
    rw [aeval_C_mul_X_pow]
    exact hSv v

private def altLevelSeq {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) : ℕ → AltLevel
  | 0 => baseAltLevel
  | n + 1 => (Classical.choice ((altLevelSeq hφ n).exists_next hφ n)).1

private def altLinkSeq {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) (n : ℕ) :
    AltLink φ n (altLevelSeq hφ n) (altLevelSeq hφ (n + 1)) :=
  (Classical.choice ((altLevelSeq hφ n).exists_next hφ n)).2

private theorem alt_μmin_le_μ {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) (k n : ℕ) (h : k ≤ n) :
    (altLevelSeq hφ n).μmin ≤ (altLevelSeq hφ k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (altLevelSeq hφ 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · rw [(altLinkSeq hφ n).μmin_eq]
      exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp h1))
    · exact (altLevelSeq hφ (n + 1)).μmin_le

/-- The coupled-block `Tower` generated by the alternating 2-root / 3-root recursion. -/
private def altTower {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) : Tower where
  K := fun n => (altLevelSeq hφ n).K
  T := fun n => (altLevelSeq hφ n).T
  V := fun n => (altLinkSeq hφ n).V
  Vm := fun n => (altLinkSeq hφ n).Vm
  Vp := fun n => (altLinkSeq hφ n).Vp
  τ := fun n => (altLevelSeq hφ n).τ
  μ := fun n => (altLevelSeq hφ n).μ
  τ_pos := fun n => (altLevelSeq hφ n).τ_pos
  μ_pos := fun n => (altLevelSeq hφ n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (altLinkSeq hφ n).τ_half
  γ_le := fun n k hk => (altLinkSeq hφ n).γ_le.trans
    (mul_le_mul_of_nonneg_left (alt_μmin_le_μ hφ k n hk) (by positivity))
  norm_T := fun n => by
    have := (altLevelSeq hφ n).norm_T
    have := (altLinkSeq hφ n).τ_half
    have := (altLevelSeq hφ (n + 1)).τ_pos
    linarith
  inter := fun n => (altLinkSeq hφ n).inter
  aeval_le := fun n => (altLinkSeq hφ n).aeval_le
  Vm_V := fun n => (altLinkSeq hφ n).Vm_V
  Vp_V := fun n => (altLinkSeq hφ n).Vp_V
  pyth := fun n => (altLinkSeq hφ n).pyth
  reach := fun n => (altLinkSeq hφ n).reach
  split := fun n => (altLinkSeq hφ n).split
  rank_lt := fun n => (altLinkSeq hφ n).rank_lt

private theorem alt_factorial_dvd_q {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) (n : ℕ) :
    (n + 1).factorial ∣ (altLevelSeq hφ n).q := by
  cases n with
  | zero => exact ⟨1, rfl⟩
  | succ n => exact (altLinkSeq hφ n).fact_dvd

/-! ## Uniform all-`k` super-quasinilpotent power decay -/

private theorem exists_q_interval {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, (altLevelSeq hφ n).q ≤ k ∧ k ≤ (altLevelSeq hφ (n + 1)).q := by
  have hsm : StrictMono (fun n => (altLevelSeq hφ n).q) :=
    strictMono_nat_of_lt_succ fun n => (altLinkSeq hφ n).q_lt
  have haux : ∀ m : ℕ, k ≤ (altLevelSeq hφ m).q →
      ∃ n : ℕ, (altLevelSeq hφ n).q ≤ k ∧ k ≤ (altLevelSeq hφ (n + 1)).q := by
    intro m
    induction m with
    | zero =>
      intro hm0
      have hq0 : (altLevelSeq hφ 0).q = 1 := rfl
      have hk1 : k = 1 := by omega
      refine ⟨0, by omega, ?_⟩
      have := (altLinkSeq hφ 0).q_lt
      omega
    | succ m ih =>
      intro hm1
      by_cases hkm : k ≤ (altLevelSeq hφ m).q
      · exact ih hkm
      · exact ⟨m, by omega, hm1⟩
  have hle : k ≤ (altLevelSeq hφ k).q := by
    simpa using hsm.id_le k
  exact haux k hle

private theorem limit_pow_le {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k)
    (J : ∀ n, (altTower hφ).K n →ₗᵢ[ℂ] ℓ2) (T : ℓ2 →L[ℂ] ℓ2)
    (hT : (altTower hφ).IsLimit J T) {k : ℕ} (hk : 1 ≤ k) :
    ‖T ^ k‖ ≤ (φ k) ^ k := by
  obtain ⟨n, hqn, hkqn1⟩ := exists_q_interval hφ hk
  let 𝔗 := altTower hφ
  have hTn1 : ‖𝔗.T (n + 1)‖ ≤ 1 := 𝔗.norm_T_le_one (n + 1)
  have hpow_n1 : ‖𝔗.T (n + 1) ^ k‖ ≤
      (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ (altLevelSeq hφ (n + 1)).q := by
    have hsplit : k = (altLevelSeq hφ n).q + (k - (altLevelSeq hφ n).q) := by omega
    rw [hsplit, pow_add]
    calc ‖𝔗.T (n + 1) ^ (altLevelSeq hφ n).q *
            𝔗.T (n + 1) ^ (k - (altLevelSeq hφ n).q)‖
        ≤ ‖𝔗.T (n + 1) ^ (altLevelSeq hφ n).q‖ * 1 :=
          _root_.norm_mul_le_of_le le_rfl (norm_pow_le_one _ hTn1 _)
      _ = ‖(altLevelSeq hφ (n + 1)).T ^ (altLevelSeq hφ n).q‖ := by rw [mul_one]; rfl
      _ ≤ (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ (altLevelSeq hφ (n + 1)).q :=
          (altLinkSeq hφ n).pow_q_le
  have haev := hT.aeval_norm (n + 1) (X ^ k)
  rw [map_pow, aeval_X, map_pow, aeval_X] at haev
  have hτ_pos : 0 < 𝔗.τ (n + 2) := 𝔗.τ_pos (n + 2)
  have hell_le : 2 * (ell (X ^ k : ℂ[X]) * 𝔗.τ (n + 2)) ≤
      (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ (altLevelSeq hφ (n + 1)).q := by
    have h1 : ell (X ^ k : ℂ[X]) ≤ ((altLevelSeq hφ (n + 1)).q : ℝ) :=
      (ell_X_pow_le k).trans (by exact_mod_cast hkqn1)
    have h2 := mul_le_mul_of_nonneg_right h1 hτ_pos.le
    have h3 := (altLinkSeq hφ (n + 1)).decay_τ_le
    change 2 * ((altLevelSeq hφ (n + 1)).q : ℝ) * 𝔗.τ (n + 2) ≤ _ at h3
    linarith
  have hsum : ‖T ^ k‖ ≤
      2 * (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ (altLevelSeq hφ (n + 1)).q := by
    linarith
  have hdec_pos := (decayEnv_pos hφ (altLevelSeq hφ (n + 1)).q).le
  have hdec_one : decayEnv φ (altLevelSeq hφ (n + 1)).q ≤ 1 :=
    (decayEnv_le_half φ _).trans (by norm_num)
  have hmon1 : (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ (altLevelSeq hφ (n + 1)).q ≤
      (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ k :=
    pow_le_pow_of_le_one hdec_pos hdec_one hkqn1
  have hmon2 : (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ k ≤ (decayEnv φ k) ^ k :=
    pow_le_pow_left₀ hdec_pos (decayEnv_antitone φ hkqn1) k
  calc ‖T ^ k‖
      ≤ 2 * (decayEnv φ (altLevelSeq hφ (n + 1)).q) ^ (altLevelSeq hφ (n + 1)).q := hsum
    _ ≤ 2 * (decayEnv φ k) ^ k := by linarith [hmon1.trans hmon2]
    _ ≤ (φ k) ^ k := two_mul_decayEnv_pow_le hφ hk

/-! ## Persistent SOT powers and Halmos's All-Powers Invariant Subspace Theorem -/

private def scaledPowOp {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) (T : ℓ2 →L[ℂ] ℓ2) (n : ℕ) :
    ℓ2 →L[ℂ] ℓ2 :=
  ((((altLevelSeq hφ (n + 1)).ε ^ stepExp n)⁻¹ : ℝ) : ℂ) •
    (T ^ (stepExp n * (altLevelSeq hφ n).q))

private theorem scaledPowOp_eq_aeval {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k)
    (T : ℓ2 →L[ℂ] ℓ2) (n : ℕ) :
    scaledPowOp hφ T n = aeval T (altLevelSeq hφ (n + 1)).prev_poly := by
  rw [(altLinkSeq hφ n).prev_poly_eq, aeval_C_mul_X_pow]
  rfl

private theorem norm_scaledPowOp_le_nine {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k)
    (J : ∀ n, (altTower hφ).K n →ₗᵢ[ℂ] ℓ2) (T : ℓ2 →L[ℂ] ℓ2)
    (hT : (altTower hφ).IsLimit J T) (n : ℕ) :
    ‖scaledPowOp hφ T n‖ ≤ 9 := by
  rw [scaledPowOp_eq_aeval]
  have h1 := hT.aeval_norm (n + 1) (altLevelSeq hφ (n + 1)).prev_poly
  have h2 := (altLinkSeq hφ n).prev_poly_norm_le
  have h3 : 2 * (ell (altLevelSeq hφ (n + 1)).prev_poly * (altTower hφ).τ (n + 1 + 1)) ≤ 1 := by
    refine ((altLinkSeq hφ (n + 1)).prev_ell_τ_le).trans ?_
    exact pow_le_one₀ (by norm_num) (by norm_num)
  change ‖aeval ((altTower hφ).T (n + 1)) (altLevelSeq hφ (n + 1)).prev_poly‖ ≤ 8 at h2
  linarith

private theorem scaledPowOp_sub_on_level {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k)
    (J : ∀ n, (altTower hφ).K n →ₗᵢ[ℂ] ℓ2) (hJ : IsEmbed (altTower hφ).V J)
    (T : ℓ2 →L[ℂ] ℓ2) (hT : (altTower hφ).IsLimit J T)
    (m n : ℕ) (hmn : m ≤ n) (u : (altTower hφ).K m) :
    ‖scaledPowOp hφ T n (J m u) - (T ^ stepExp n) (J m u)‖ ≤
      ((1 / 2) ^ (n + 2) + 20 * (altTower hφ).τ (n + 1)) * ‖u‖ := by
  let 𝔗 := altTower hφ
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  set v : 𝔗.K (m + k) := 𝔗.up m k u
  have hJv : J (m + k) v = J m u := 𝔗.J_up J hJ m k u
  have hnv : ‖v‖ = ‖u‖ := 𝔗.norm_up m k u
  set w : 𝔗.K (m + k + 1) := 𝔗.V (m + k) v
  have hJw : J (m + k + 1) w = J m u := (hJ.comp (m + k) v).trans hJv
  have hnw : ‖w‖ = ‖u‖ := ((𝔗.V (m + k)).norm_map v).trans hnv
  set p := (altLevelSeq hφ (m + k + 1)).prev_poly
  have e1 : ‖scaledPowOp hφ T (m + k) (J m u) - J (m + k + 1) (aeval (𝔗.T (m + k + 1)) p w)‖ ≤
      (1 / 2) ^ (m + k + 2) * ‖u‖ := by
    rw [scaledPowOp_eq_aeval, ← hJw]
    refine (hT.aeval_inter (m + k + 1) p w).trans ?_
    rw [hnw]
    exact mul_le_mul_of_nonneg_right ((altLinkSeq hφ (m + k + 1)).prev_ell_τ_le) (norm_nonneg u)
  have e2 : ‖J (m + k + 1) (aeval (𝔗.T (m + k + 1)) p w) -
      J (m + k) ((𝔗.T (m + k) ^ stepExp (m + k)) v)‖ ≤ 14 * 𝔗.τ (m + k + 1) * ‖u‖ := by
    rw [← hJ.comp (m + k) ((𝔗.T (m + k) ^ stepExp (m + k)) v), ← map_sub,
      LinearIsometry.norm_map, ← hnv]
    exact (altLinkSeq hφ (m + k)).prev_poly_inter v
  have e3 : ‖J (m + k) ((𝔗.T (m + k) ^ stepExp (m + k)) v) -
      (T ^ stepExp (m + k)) (J m u)‖ ≤ 6 * 𝔗.τ (m + k + 1) * ‖u‖ := by
    rw [← hJv, norm_sub_rev]
    have hi := hT.aeval_inter (m + k) (X ^ stepExp (m + k)) v
    rw [map_pow, aeval_X, map_pow, aeval_X, hnv] at hi
    refine hi.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    have hse : (stepExp (m + k) : ℝ) ≤ 3 := by
      unfold stepExp; split_ifs <;> norm_num
    have hell := (ell_X_pow_le (stepExp (m + k))).trans hse
    have hτ0 := (𝔗.τ_pos (m + k + 1)).le
    nlinarith
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (scaledPowOp hφ T (m + k) (J m u))
    (J (m + k + 1) (aeval (𝔗.T (m + k + 1)) p w))
    ((T ^ stepExp (m + k)) (J m u))
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (J (m + k + 1) (aeval (𝔗.T (m + k + 1)) p w))
    (J (m + k) ((𝔗.T (m + k) ^ stepExp (m + k)) v))
    ((T ^ stepExp (m + k)) (J m u))
  linarith

private theorem sot_tendsto_along_parity {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k)
    (J : ∀ n, (altTower hφ).K n →ₗᵢ[ℂ] ℓ2) (hJ : IsEmbed (altTower hφ).V J)
    (T : ℓ2 →L[ℂ] ℓ2) (hT : (altTower hφ).IsLimit J T)
    (idx : ℕ → ℕ) (r : ℕ) (hmono : Tendsto idx atTop atTop)
    (hexp : ∀ k, stepExp (idx k) = r) (x : ℓ2) :
    Tendsto (fun k => scaledPowOp hφ T (idx k) x) atTop (𝓝 ((T ^ r) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := hJ.dense x (ε / 30) (by linarith)
  obtain ⟨v, hv⟩ := hM M le_rfl
  have herr_lim : Tendsto
      (fun n => ((1 / 2 : ℝ) ^ (n + 2) + 20 * (altTower hφ).τ (n + 1)) * ‖v‖)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    have h2 := ((altTower hφ).τ_tendsto).const_mul 20
    simpa using (h1.add h2).mul_const ‖v‖
  have hcomp := herr_lim.comp hmono
  have hev := ((hcomp.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).and
    (hmono.eventually (eventually_ge_atTop M)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  refine ⟨K₀, fun k hk => ?_⟩
  obtain ⟨hsmall, hge⟩ := hK₀ k hk
  dsimp only [Function.comp_apply] at hsmall
  have hmid := scaledPowOp_sub_on_level hφ J hJ T hT M (idx k) hge v
  rw [hexp k] at hmid
  have hP9 := norm_scaledPowOp_le_nine hφ J T hT (idx k)
  have hTr1 : ‖T ^ r‖ ≤ 1 := norm_pow_le_one T hT.norm_le r
  have hsplit : scaledPowOp hφ T (idx k) x - (T ^ r) x =
      scaledPowOp hφ T (idx k) (x - J M v) +
      (scaledPowOp hφ T (idx k) (J M v) - (T ^ r) (J M v)) -
      (T ^ r) (x - J M v) := by
    simp only [map_sub]; abel
  rw [dist_eq_norm, hsplit]
  have b1 : ‖scaledPowOp hφ T (idx k) (x - J M v)‖ ≤ 9 * ‖x - J M v‖ :=
    (scaledPowOp hφ T (idx k)).le_of_opNorm_le hP9 _
  have b2 : ‖(T ^ r) (x - J M v)‖ ≤ 1 * ‖x - J M v‖ :=
    (T ^ r).le_of_opNorm_le hTr1 _
  have t1 := norm_sub_le
    (scaledPowOp hφ T (idx k) (x - J M v) + (scaledPowOp hφ T (idx k) (J M v) - (T ^ r) (J M v)))
    ((T ^ r) (x - J M v))
  have t2 := norm_add_le
    (scaledPowOp hφ T (idx k) (x - J M v))
    (scaledPowOp hφ T (idx k) (J M v) - (T ^ r) (J M v))
  linarith

private theorem pow_mul_mem_of_pow_mem {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) {m : ℕ} (hinv : ∀ x ∈ M, (T ^ m) x ∈ M)
    {N : ℕ} (hdvd : m ∣ N) : ∀ x ∈ M, (T ^ N) x ∈ M := by
  obtain ⟨r, rfl⟩ := hdvd
  induction r with
  | zero => intro x hx; simpa using hx
  | succ r ih =>
    intro x hx
    rw [Nat.mul_succ, pow_add, mul_apply_eq_comp]
    exact ih _ (hinv x hx)

/-- **Master All-Powers & Arbitrary-Decay Theorem on `ℓ²`**:
For **every** positive sequence `φ : ℕ → ℝ` (`∀ k, 0 < φ k`), there exists a bounded contraction
`T : ℓ2 →L[ℂ] ℓ2` on `ℓ²(ℕ, ℂ)` together with strictly increasing block dimensions `d : ℕ → ℕ`
(`(n + 1)! ∣ d n`) and positive scalars `c₂, c₃ : ℕ → ℝ` such that:
1. `‖T‖ ≤ 1`;
2. **All-`k` super-decay**: `‖T ^ k‖ ≤ (φ k) ^ k` for **every** `k ≥ 1`;
3. **SOT persistent powers**: `(c₂ k) • T ^ (2 * d (2 * k)) → T ^ 2` and
   `(c₃ k) • T ^ (3 * d (2 * k + 1)) → T ^ 3` strongly on `ℓ²`;
4. **Halmos's All-Powers Invariant Subspace Property**: for **every** `m ≥ 1`, the only closed
   `T ^ m`-invariant subspaces of `ℓ²` are `⊥` (`{0}`) and `⊤` (`ℓ²`). -/
theorem exists_all_powers_transitive_with_decay (φ : ℕ → ℝ) (hφ : ∀ k, 0 < φ k) :
    ∃ (T : ℓ2 →L[ℂ] ℓ2) (d : ℕ → ℕ) (c₂ c₃ : ℕ → ℝ),
      ‖T‖ ≤ 1 ∧
      (∀ n, (n + 1).factorial ∣ d n) ∧
      (∀ k, 0 < c₂ k ∧ 0 < c₃ k) ∧
      (∀ k, 1 ≤ k → ‖T ^ k‖ ≤ (φ k) ^ k) ∧
      (∀ x : ℓ2, Tendsto (fun k => ((c₂ k : ℂ) • (T ^ (2 * d (2 * k)))) x)
        atTop (𝓝 ((T ^ 2) x))) ∧
      (∀ x : ℓ2, Tendsto (fun k => ((c₃ k : ℂ) • (T ^ (3 * d (2 * k + 1)))) x)
        atTop (𝓝 ((T ^ 3) x))) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  let 𝔗 := altTower hφ
  obtain ⟨J, hJ⟩ := exists_embed 𝔗.K 𝔗.V 𝔗.rank_lt
  obtain ⟨T, hT⟩ := 𝔗.exists_limit J hJ
  let d : ℕ → ℕ := fun n => (altLevelSeq hφ n).q
  let c₂ : ℕ → ℝ := fun k => ((altLevelSeq hφ (2 * k + 1)).ε ^ 2)⁻¹
  let c₃ : ℕ → ℝ := fun k => ((altLevelSeq hφ (2 * k + 2)).ε ^ 3)⁻¹
  have hsot2 : ∀ x : ℓ2, Tendsto (fun k => ((c₂ k : ℂ) • (T ^ (2 * d (2 * k)))) x)
      atTop (𝓝 ((T ^ 2) x)) := by
    intro x
    have h := sot_tendsto_along_parity hφ J hJ T hT (fun k => 2 * k) 2
      (Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩)
      stepExp_even x
    refine h.congr fun k => ?_
    simp only [scaledPowOp, stepExp_even, d, c₂, Complex.ofReal_inv, Complex.ofReal_pow]
  have hsot3 : ∀ x : ℓ2, Tendsto (fun k => ((c₃ k : ℂ) • (T ^ (3 * d (2 * k + 1)))) x)
      atTop (𝓝 ((T ^ 3) x)) := by
    intro x
    have h := sot_tendsto_along_parity hφ J hJ T hT (fun k => 2 * k + 1) 3
      (Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩)
      stepExp_odd x
    refine h.congr fun k => ?_
    simp only [scaledPowOp, stepExp_odd, d, c₃, Complex.ofReal_inv, Complex.ofReal_pow]
  refine ⟨T, d, c₂, c₃, hT.norm_le, alt_factorial_dvd_q hφ, ?_,
    fun k hk => limit_pow_le hφ J T hT hk, hsot2, hsot3, ?_⟩
  · intro k
    exact ⟨inv_pos.mpr (pow_pos (altLevelSeq hφ (2 * k + 1)).ε_pos 2),
      inv_pos.mpr (pow_pos (altLevelSeq hφ (2 * k + 2)).ε_pos 3)⟩
  · intro m hm M hM hinv
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact 𝔗.no_invariant_subspace J hJ T hT M hM (by simpa using hinv)
    have hinv2 : ∀ x ∈ M, (T ^ 2) x ∈ M := by
      intro x hx
      refine hM.mem_of_tendsto (hsot2 x) ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      have hdvd1 : m ∣ (2 * k + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      have hdvd2 : m ∣ 2 * d (2 * k) :=
        dvd_mul_of_dvd_right (hdvd1.trans (alt_factorial_dvd_q hφ (2 * k))) 2
      rw [smul_apply]
      exact M.smul_mem _ (pow_mul_mem_of_pow_mem T M hinv hdvd2 x hx)
    have hinv3 : ∀ x ∈ M, (T ^ 3) x ∈ M := by
      intro x hx
      refine hM.mem_of_tendsto (hsot3 x) ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      have hdvd1 : m ∣ (2 * k + 2).factorial := Nat.dvd_factorial (by omega) (by omega)
      have hdvd2 : m ∣ 3 * d (2 * k + 1) :=
        dvd_mul_of_dvd_right (hdvd1.trans (alt_factorial_dvd_q hφ (2 * k + 1))) 3
      rw [smul_apply]
      exact M.smul_mem _ (pow_mul_mem_of_pow_mem T M hinv hdvd2 x hx)
    exact 𝔗.no_invariant_subspace_of_sq_and_cube J hJ T hT M hM hinv2 hinv3

/-! ## Concrete super-decay specialization `φ k = ((k + 1)² )⁻¹` -/

/-- Super-quasinilpotent factorial power-decay condition: for every `C > 0`, `‖A ^ n‖ = O(C^n / n!)`.
Equivalently, the resolvent power series `∑ z^n A^n` defines an entire operator-valued function of
exponential type zero. -/
def IsSuperQuasinilpotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ M * (C ^ n / (n.factorial : ℝ))

private theorem factorial_le_succ_pow (n : ℕ) : (n.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    push_cast
    have hn1 : ((n : ℝ) + 1) ^ n ≤ ((n : ℝ) + 1 + 1) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    calc ((n : ℝ) + 1) * (n.factorial : ℝ)
        ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 1) ^ n :=
          mul_le_mul (by linarith) hn1 (by positivity) (by positivity)
      _ = ((n : ℝ) + 1 + 1) ^ (n + 1) := (pow_succ' _ _).symm

/-- If `‖T ^ k‖ ≤ (((k + 1) : ℝ) ^ 2)⁻¹ ^ k` for all `k ≥ 1`, then every positive power `T ^ m`
(`m ≥ 1`) satisfies `IsSuperQuasinilpotent (T ^ m)` AND `lim_{k → ∞} k ‖(T ^ m) ^ k‖^{1/k} = 0`. -/
theorem isSuperQuasinilpotent_pow_of_inv_sq_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (hdec : ∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ ≤ ((((k : ℝ) + 1) ^ 2)⁻¹) ^ k)
    {m : ℕ} (hm : 1 ≤ m) :
    IsSuperQuasinilpotent (T ^ m) ∧
      Tendsto (fun k : ℕ => (k : ℝ) * ‖(T ^ m) ^ k‖ ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
  have hAm : ∀ n : ℕ, 1 ≤ n → ‖(T ^ m) ^ n‖ ≤ ((((n : ℝ) + 1) ^ 2)⁻¹) ^ n := by
    intro n hn
    rw [← pow_mul]
    have hmn : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
    refine (hdec (m * n) hmn).trans ?_
    have hle1 : ((n : ℝ) + 1) ^ 2 ≤ (((m * n : ℕ) : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n (by omega)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hinv : ((((m * n : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hle1
    have hpow1 : ((((m * n : ℕ) : ℝ) + 1) ^ 2)⁻¹ ^ (m * n) ≤
        ((((m * n : ℕ) : ℝ) + 1) ^ 2)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by
          have h0 : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by positivity
          nlinarith))
        (Nat.le_mul_of_pos_left n (by omega))
    exact hpow1.trans (pow_le_pow_left₀ (by positivity) hinv n)
  refine ⟨fun C hC => ?_, ?_⟩
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt C⁻¹
    let M : ℝ := 1 + ∑ j ∈ Finset.range (N₀ + 1), ‖(T ^ m) ^ j‖ * ((j.factorial : ℝ) / C ^ j)
    have hM0 : 0 < M := by
      have : 0 ≤ ∑ j ∈ Finset.range (N₀ + 1), ‖(T ^ m) ^ j‖ * ((j.factorial : ℝ) / C ^ j) :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith
    refine ⟨M, hM0, fun n => ?_⟩
    by_cases hn : n ≤ N₀
    · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.2 (by omega)
      have hterm : ‖(T ^ m) ^ n‖ * ((n.factorial : ℝ) / C ^ n) ≤ M := by
        have hle := Finset.single_le_sum
          (f := fun j => ‖(T ^ m) ^ j‖ * ((j.factorial : ℝ) / C ^ j))
          (fun j _ => by positivity) hmem
        linarith
      have hCn : 0 < C ^ n := pow_pos hC n
      have hfn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      rw [← mul_div_assoc, le_div_iff₀ hfn]
      have h1 : ‖(T ^ m) ^ n‖ * (n.factorial : ℝ) ≤ M * C ^ n := by
        have := mul_le_mul_of_nonneg_right hterm hCn.le
        rwa [mul_assoc, div_mul_cancel₀ _ hCn.ne'] at this
      exact h1
    · have hn1 : 1 ≤ n := by omega
      have hCn1 : ((n : ℝ) + 1)⁻¹ ≤ C := by
        have hlt : C⁻¹ < (n : ℝ) + 1 := by
          have : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast not_le.1 hn
          linarith
        rw [inv_le_comm₀ (by positivity) hC]
        exact hlt.le
      have hfac := factorial_le_succ_pow n
      have hM1 : 1 ≤ M := by
        have : 0 ≤ ∑ j ∈ Finset.range (N₀ + 1), ‖(T ^ m) ^ j‖ * ((j.factorial : ℝ) / C ^ j) :=
          Finset.sum_nonneg fun j _ => by positivity
        linarith
      calc ‖(T ^ m) ^ n‖
          ≤ ((((n : ℝ) + 1) ^ 2)⁻¹) ^ n := hAm n hn1
        _ = (((n : ℝ) + 1)⁻¹ ^ n) / (((n : ℝ) + 1) ^ n) := by
            rw [sq, mul_inv, mul_pow, inv_pow, div_eq_mul_inv]
        _ ≤ (C ^ n) / (n.factorial : ℝ) := by
            refine div_le_div₀ (pow_nonneg hC.le n)
              (pow_le_pow_left₀ (by positivity) hCn1 n)
              (by exact_mod_cast Nat.factorial_pos n) hfac
        _ ≤ M * (C ^ n / (n.factorial : ℝ)) :=
            le_mul_of_one_le_left (by positivity) hM1
  · have hle : ∀ᶠ k : ℕ in atTop,
        (k : ℝ) * ‖(T ^ m) ^ k‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ ((k : ℝ) + 1)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1 := Real.rpow_le_rpow (norm_nonneg _) (hAm k hk) (by positivity : 0 ≤ (1 : ℝ) / k)
      rw [← Real.rpow_natCast ((((k : ℝ) + 1) ^ 2)⁻¹) k,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hk0.ne', Real.rpow_one] at h1
      calc (k : ℝ) * ‖(T ^ m) ^ k‖ ^ ((1 : ℝ) / (k : ℝ))
          ≤ (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 hk0.le
        _ ≤ (((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((k : ℝ) + 1)⁻¹ := by
            have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hnonneg : ∀ᶠ k : ℕ in atTop,
        0 ≤ (k : ℝ) * ‖(T ^ m) ^ k‖ ^ ((1 : ℝ) / (k : ℝ)) := by
      filter_upwards [eventually_ge_atTop 0] with k _
      positivity
    have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have : (fun k : ℕ => ((k : ℝ) + 1)⁻¹) = (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
        ext k; simp [one_div]
      rw [this]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hle

end TruthMines.Results.PowerTransitiveOperators
