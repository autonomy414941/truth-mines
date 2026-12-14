module

public import TruthMines.TwinPrimeParityBarrier.LiouvilleParityBridge
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantitative Proper-Prime-Power Collision Bounds for Signed Bilinear Sieves

`exists_prime_pair_of_signed_vonMangoldt` (`LiouvilleParityBridge.lean`) shows that an arbitrary
signed weight `ν : ℕ → ℝ` forces a genuine prime pair `(n + h₁, n + h₂)` whenever its shifted
von Mangoldt correlation exceeds the proper-prime-power collision sum. Without an `ℓ^∞` bound on
`ν`, however, an adversarial signed weight could concentrate mass on proper prime powers.

This module proves an explicit, unconditional `O(B √M (log₂ M) (log M)^2)` upper bound on the
non-prime-pair collision sum for **every** `ℓ^∞`-bounded signed weight `|ν(n)| ≤ B` on
`S ⊆ [0, N]` (`M = N + max h₁ h₂`), yielding the concrete signed bilinear parity-escape criterion
`exists_prime_pair_of_linfty_signed_vonMangoldt`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-- Proper prime powers `p^e` (`p` prime, `e ≥ 2`) in `[1, M]`. -/
noncomputable def properPrimePowersUpTo (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)

/-- The number of proper prime powers in `[1, M]` is at most `⌊√M⌋ * ⌊log₂ M⌋`. -/
theorem properPrimePowersUpTo_card_le (M : ℕ) :
    (properPrimePowersUpTo M).card ≤ M.sqrt * Nat.log 2 M := by
  classical
  let grid := (Finset.Icc 2 M.sqrt) ×ˢ (Finset.Icc 2 (Nat.log 2 M))
  have hsub : properPrimePowersUpTo M ⊆ grid.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro m hm
    simp only [properPrimePowersUpTo, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨_, hmM⟩, hm_pp, hm_np⟩
    rcases (isPrimePow_nat_iff m).mp hm_pp with ⟨p, e, hp, he_pos, rfl⟩
    have he2 : 2 ≤ e := by
      by_contra hlt2
      have he1 : e = 1 := by omega
      rw [he1, pow_one] at hm_np
      exact hm_np hp
    have hp_sq : p * p ≤ M := by
      calc
        p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        _ ≤ M := hmM
    have hp_sqrt : p ≤ M.sqrt := Nat.le_sqrt.mpr hp_sq
    have h2_pow : 2 ^ e ≤ M := (Nat.pow_le_pow_left hp.two_le e).trans hmM
    have he_log : e ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) h2_pow
    refine Finset.mem_image.mpr ⟨(p, e), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_sqrt⟩,
      Finset.mem_Icc.mpr ⟨he2, he_log⟩⟩
  have hc1 : (Finset.Icc 2 M.sqrt).card ≤ M.sqrt := by
    rw [Nat.card_Icc]
    omega
  have hc2 : (Finset.Icc 2 (Nat.log 2 M)).card ≤ Nat.log 2 M := by
    rw [Nat.card_Icc]
    omega
  calc
    (properPrimePowersUpTo M).card
        ≤ (grid.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
    _ ≤ grid.card := Finset.card_image_le
    _ = (Finset.Icc 2 M.sqrt).card * (Finset.Icc 2 (Nat.log 2 M)).card := Finset.card_product _ _
    _ ≤ M.sqrt * Nat.log 2 M := Nat.mul_le_mul hc1 hc2

lemma vonMangoldt_le_log_of_le {m M : ℕ} (hmM : m ≤ M) (hM : 1 ≤ M) :
    ArithmeticFunction.vonMangoldt m ≤ Real.log (M : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · calc
      ArithmeticFunction.vonMangoldt 0 ≤ Real.log ((0 : ℕ) : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      _ = 0 := by simp
      _ ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hm_pos (by exact_mod_cast hmM))

private lemma card_filter_shift_mem_properPrimePowers_le
    (S : Finset ℕ) (h M : ℕ) :
    (S.filter (fun n => n + h ∈ properPrimePowersUpTo M)).card ≤ M.sqrt * Nat.log 2 M := by
  classical
  let T := S.filter (fun n => n + h ∈ properPrimePowersUpTo M)
  have hsub : T.image (· + h) ⊆ properPrimePowersUpTo M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    exact (Finset.mem_filter.mp hn).2
  have hcard_eq : (T.image (· + h)).card = T.card :=
    Finset.card_image_of_injective T (add_left_injective h)
  calc
    T.card = (T.image (· + h)).card := hcard_eq.symm
    _ ≤ (properPrimePowersUpTo M).card := Finset.card_le_card hsub
    _ ≤ M.sqrt * Nat.log 2 M := properPrimePowersUpTo_card_le M

/-- **Explicit `ℓ^∞` Proper-Prime-Power Collision Bound**:
For every `S ⊆ [0, N]`, `h₁, h₂ : ℕ` with `M = N + max h₁ h₂ ≥ 1`, and any signed weight
`ν : ℕ → ℝ` satisfying `|ν(n)| ≤ B` (`B ≥ 0`) on `S`, the non-prime-pair von Mangoldt collision
sum is at most `2 * B * ⌊√M⌋ * ⌊log₂ M⌋ * (log M)^2`. -/
theorem nonPrimePairCollisionSum_le
    (S : Finset ℕ) (ν : ℕ → ℝ) (N h₁ h₂ : ℕ) (B : ℝ)
    (hS : ∀ n ∈ S, n ≤ N)
    (hM : 1 ≤ N + max h₁ h₂)
    (hB_nn : 0 ≤ B)
    (hν : ∀ n ∈ S, |ν n| ≤ B) :
    (∑ n ∈ S.filter (fun n => ¬ (Nat.Prime (n + h₁) ∧ Nat.Prime (n + h₂))),
      |ν n| * ArithmeticFunction.vonMangoldt (n + h₁) *
        ArithmeticFunction.vonMangoldt (n + h₂)) ≤
      2 * B * ((N + max h₁ h₂).sqrt : ℝ) *
        (Nat.log 2 (N + max h₁ h₂) : ℝ) * (Real.log ((N + max h₁ h₂ : ℕ) : ℝ)) ^ 2 := by
  classical
  set M := N + max h₁ h₂
  let U₁ := S.filter (fun n => n + h₁ ∈ properPrimePowersUpTo M)
  let U₂ := S.filter (fun n => n + h₂ ∈ properPrimePowersUpTo M)
  let U := U₁ ∪ U₂
  let F := S.filter (fun n => ¬ (Nat.Prime (n + h₁) ∧ Nat.Prime (n + h₂)))
  let term : ℕ → ℝ := fun n =>
    |ν n| * ArithmeticFunction.vonMangoldt (n + h₁) * ArithmeticFunction.vonMangoldt (n + h₂)
  have hterm_nn : ∀ n, 0 ≤ term n := fun n =>
    mul_nonneg (mul_nonneg (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
      ArithmeticFunction.vonMangoldt_nonneg
  have hvanish : ∀ n ∈ F, n ∉ U → term n = 0 := by
    intro n hnF hnU
    rcases Finset.mem_filter.mp hnF with ⟨hnS, hnotboth⟩
    by_contra hne0
    dsimp [term] at hne0
    have hΛ1_ne : ArithmeticFunction.vonMangoldt (n + h₁) ≠ 0 :=
      fun h0 => hne0 (by rw [h0]; ring)
    have hΛ2_ne : ArithmeticFunction.vonMangoldt (n + h₂) ≠ 0 :=
      fun h0 => hne0 (by rw [h0]; ring)
    have hpp1 : IsPrimePow (n + h₁) := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ1_ne
    have hpp2 : IsPrimePow (n + h₂) := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ2_ne
    have h1_pos : 1 ≤ n + h₁ := by
      rcases (isPrimePow_nat_iff (n + h₁)).mp hpp1 with ⟨p, e, hp, _, hpe⟩
      rw [← hpe]
      exact Nat.one_le_pow e p hp.pos
    have h2_pos : 1 ≤ n + h₂ := by
      rcases (isPrimePow_nat_iff (n + h₂)).mp hpp2 with ⟨p, e, hp, _, hpe⟩
      rw [← hpe]
      exact Nat.one_le_pow e p hp.pos
    have hnN : n ≤ N := hS n hnS
    have h1_le : n + h₁ ≤ M := by
      have : h₁ ≤ max h₁ h₂ := le_max_left h₁ h₂
      omega
    have h2_le : n + h₂ ≤ M := by
      have : h₂ ≤ max h₁ h₂ := le_max_right h₁ h₂
      omega
    by_cases hp1 : Nat.Prime (n + h₁)
    · have hnp2 : ¬ Nat.Prime (n + h₂) := fun hp2 => hnotboth ⟨hp1, hp2⟩
      have hmem2 : n ∈ U₂ := Finset.mem_filter.mpr ⟨hnS, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h2_pos, h2_le⟩, hpp2, hnp2⟩⟩
      exact hnU (Finset.mem_union_right U₁ hmem2)
    · have hmem1 : n ∈ U₁ := Finset.mem_filter.mpr ⟨hnS, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1_pos, h1_le⟩, hpp1, hp1⟩⟩
      exact hnU (Finset.mem_union_left U₂ hmem1)
  have hsum_le_U : ∑ n ∈ F, term n ≤ ∑ n ∈ U, term n := by
    calc
      ∑ n ∈ F, term n = ∑ n ∈ F ∩ U, term n := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left (fun n hnF hnFU => ?_)
        exact hvanish n hnF (fun hnU => hnFU (Finset.mem_inter.mpr ⟨hnF, hnU⟩))
      _ ≤ ∑ n ∈ U, term n :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun n _ _ => hterm_nn n)
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hpt_le : ∀ n ∈ U, term n ≤ B * (Real.log (M : ℝ)) ^ 2 := by
    intro n hnU
    have hnS : n ∈ S := by
      rcases Finset.mem_union.mp hnU with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    have hnN : n ≤ N := hS n hnS
    have h1_le : n + h₁ ≤ M := by
      have : h₁ ≤ max h₁ h₂ := le_max_left h₁ h₂
      omega
    have h2_le : n + h₂ ≤ M := by
      have : h₂ ≤ max h₁ h₂ := le_max_right h₁ h₂
      omega
    have hΛ1 := vonMangoldt_le_log_of_le h1_le hM
    have hΛ2 := vonMangoldt_le_log_of_le h2_le hM
    have hνn := hν n hnS
    dsimp [term]
    calc
      |ν n| * ArithmeticFunction.vonMangoldt (n + h₁) * ArithmeticFunction.vonMangoldt (n + h₂)
          ≤ B * Real.log (M : ℝ) * Real.log (M : ℝ) := by
        refine mul_le_mul (mul_le_mul hνn hΛ1 ArithmeticFunction.vonMangoldt_nonneg hB_nn)
          hΛ2 ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg hB_nn hlog_nn)
      _ = B * (Real.log (M : ℝ)) ^ 2 := by ring
  have hU_card : U.card ≤ 2 * (M.sqrt * Nat.log 2 M) := by
    calc
      U.card ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
      _ ≤ M.sqrt * Nat.log 2 M + M.sqrt * Nat.log 2 M :=
        Nat.add_le_add (card_filter_shift_mem_properPrimePowers_le S h₁ M)
          (card_filter_shift_mem_properPrimePowers_le S h₂ M)
      _ = 2 * (M.sqrt * Nat.log 2 M) := (two_mul _).symm
  calc
    ∑ n ∈ F, term n ≤ ∑ n ∈ U, term n := hsum_le_U
    _ ≤ ∑ _n ∈ U, (B * (Real.log (M : ℝ)) ^ 2) := Finset.sum_le_sum hpt_le
    _ = (U.card : ℝ) * (B * (Real.log (M : ℝ)) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * (M.sqrt * Nat.log 2 M) : ℕ) : ℝ) * (B * (Real.log (M : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hU_card)
        (mul_nonneg hB_nn (sq_nonneg _))
    _ = 2 * B * (M.sqrt : ℝ) * (Nat.log 2 M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
      push_cast
      ring

/-- **Concrete `ℓ^∞`-Bounded Signed Bilinear Parity-Escape Criterion**:
For any signed weight `ν : ℕ → ℝ` satisfying `|ν(n)| ≤ B` (`B ≥ 0`) on `S ⊆ [0, N]`
(`M = N + max h₁ h₂ ≥ 1`), if `|∑_{n ∈ S} ν(n) Λ(n + h₁) Λ(n + h₂)|` strictly exceeds
`2 B ⌊√M⌋ ⌊log₂ M⌋ (log M)^2`, then `S` contains an `n` with both `n + h₁` and `n + h₂` prime. -/
theorem exists_prime_pair_of_linfty_signed_vonMangoldt
    (S : Finset ℕ) (ν : ℕ → ℝ) (N h₁ h₂ : ℕ) (B : ℝ)
    (hS : ∀ n ∈ S, n ≤ N)
    (hM : 1 ≤ N + max h₁ h₂)
    (hB_nn : 0 ≤ B)
    (hν : ∀ n ∈ S, |ν n| ≤ B)
    (hcorr :
      2 * B * ((N + max h₁ h₂).sqrt : ℝ) *
        (Nat.log 2 (N + max h₁ h₂) : ℝ) * (Real.log ((N + max h₁ h₂ : ℕ) : ℝ)) ^ 2 <
      |∑ n ∈ S, ν n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)|) :
    ∃ n ∈ S, Nat.Prime (n + h₁) ∧ Nat.Prime (n + h₂) :=
  exists_prime_pair_of_signed_vonMangoldt S ν h₁ h₂
    ((nonPrimePairCollisionSum_le S ν N h₁ h₂ B hS hM hB_nn hν).trans_lt hcorr)

/-- **Non-Negative Envelope Signed Decomposition Theorem (Overcoming the Uniform-`B` Threshold)**:
Because `Λ ≥ 0`, applying `exists_prime_pair_of_linfty_signed_vonMangoldt` directly to a spiky
signed weight `w_struct` (e.g., a well-factorable divisor sum or major-arc kernel with
`‖w_struct‖_∞ ≈ τ(n)^C ≫ B₀`) would inflate the prime-power threshold by `‖w_struct‖_∞`.
Instead, decomposing a **non-negative bounded target envelope** `0 ≤ w(n) ≤ B₀` as
`w(n) = w_struct(n) - w_osc(n)` pays **only** the `B₀` proper-prime-power collision penalty
`2 B₀ ⌊√M⌋ ⌊log₂ M⌋ (log M)^2` (independent of `‖w_struct‖_∞` and `‖w_osc‖_∞`), while evaluating
the main term on `w_struct` (at higher level of distribution `θ > 1/2`) minus oscillatory spectral
cancellation on `w_osc`. -/
theorem exists_prime_pair_of_nonneg_envelope_signed_split
    (S : Finset ℕ) (w w_struct w_osc : ℕ → ℝ) (N h₁ h₂ : ℕ) (B₀ : ℝ)
    (hS : ∀ n ∈ S, n ≤ N)
    (hM : 1 ≤ N + max h₁ h₂)
    (hB₀_nn : 0 ≤ B₀)
    (hw_nn : ∀ n ∈ S, 0 ≤ w n)
    (hw_le : ∀ n ∈ S, w n ≤ B₀)
    (hsplit : ∀ n ∈ S, w n = w_struct n - w_osc n)
    (hcorr :
      2 * B₀ * ((N + max h₁ h₂).sqrt : ℝ) *
        (Nat.log 2 (N + max h₁ h₂) : ℝ) * (Real.log ((N + max h₁ h₂ : ℕ) : ℝ)) ^ 2 <
      (∑ n ∈ S, w_struct n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)) -
        |∑ n ∈ S, w_osc n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)|) :
    ∃ n ∈ S, Nat.Prime (n + h₁) ∧ Nat.Prime (n + h₂) := by
  have hw_abs : ∀ n ∈ S, |w n| ≤ B₀ := fun n hn => by
    rw [abs_of_nonneg (hw_nn n hn)]
    exact hw_le n hn
  have hsum_eq : (∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt (n + h₁) *
        ArithmeticFunction.vonMangoldt (n + h₂)) =
      (∑ n ∈ S, w_struct n * ArithmeticFunction.vonMangoldt (n + h₁) *
        ArithmeticFunction.vonMangoldt (n + h₂)) -
      (∑ n ∈ S, w_osc n * ArithmeticFunction.vonMangoldt (n + h₁) *
        ArithmeticFunction.vonMangoldt (n + h₂)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hsplit n hn]
    ring
  have hle_abs :
      (∑ n ∈ S, w_struct n * ArithmeticFunction.vonMangoldt (n + h₁) *
        ArithmeticFunction.vonMangoldt (n + h₂)) -
      |∑ n ∈ S, w_osc n * ArithmeticFunction.vonMangoldt (n + h₁) *
        ArithmeticFunction.vonMangoldt (n + h₂)| ≤
      |∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt (n + h₁) *
        ArithmeticFunction.vonMangoldt (n + h₂)| := by
    have h1 : (∑ n ∈ S, w_osc n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)) ≤
        |∑ n ∈ S, w_osc n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)| := le_abs_self _
    have h2 : (∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)) ≤
        |∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)| := le_abs_self _
    linarith
  exact exists_prime_pair_of_linfty_signed_vonMangoldt S w N h₁ h₂ B₀ hS hM hB₀_nn hw_abs
    (hcorr.trans_le hle_abs)

end TruthMines.TwinPrimeParityBarrier
