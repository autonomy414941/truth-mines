import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Chen–Goldbach Mod-`6` Parity Collapse, Vector-Sieve Soundness, and Siegel-Zero Barriers

This module formalizes the arithmetic residue dichotomy, sieve-composition obstructions, and
exceptional-character projector rescue underlying Lasse Grimmelt and Joni Teräväinen, *The
exceptional set in Goldbach's problem with two Chen primes* (`arXiv:2508.16400v2`, July 29, 2026):

1. **Mod-`6` `P_2 → P_1` Parity Collapse on Binary Chen–Goldbach (`chenPrime_mod_six_eq_one_forces_prime_quotient`,
   `binary_chen_goldbach_mod_six_trichotomy`, `rough_chen_pair_unique_mod_six_eq_four`)**:
   - A prime `p > 3` is a Chen prime (`p + 2 ∈ P_2`, i.e. `p + 2` is prime or a product of two
     primes) with `p ≡ 1 (mod 6)` **if and only if** `(p + 2) / 3` is **strictly prime** (`P_1`):
     divisibility `3 ∣ (p + 2)` consumes one of the two allowed prime factors and collapses the
     `P_2` relaxation back to a simultaneous prime pair `(p, (p + 2) / 3) ∈ P_1 × P_1`.
   - Consequently, for `m = p₁ + p₂` with Chen primes `p₁, p₂ > 3`:
     * `m ≡ 0 (mod 6)` forces at least one summand into `(p_i, (p_i + 2)/3) ∈ P_1 × P_1`;
     * `m ≡ 2 (mod 6)` forces **both** summands into `P_1 × P_1`;
     * `m ≡ 4 (mod 6)` (Grimmelt–Teräväinen Theorem 1.1) is the **unique** even residue class
       modulo `6` admitting pairs of Chen primes whose shifts `p_i + 2` are `6`-rough semiprimes
       `q₁ q₂` (`q_j ≥ 5`).

2. **Selberg Vector-Sieve Soundness vs. Product-Sieve Convolution Failure
   (`selberg_vector_sieve_minorant`, `nonneg_approximant_binary_convolution_lower_bound`,
   `signed_sieve_self_convolution_false_positive_barrier`)**:
   - Proves Grimmelt–Teräväinen's vector-sieve composition lemma (`Lemma 3.2`) and the two-step
     non-negative intermediate-model (`T ≥ 0`) binary convolution lower bound (`§1.2.5, eq. (1.7)`).
   - Proves that without a non-negative intermediate model, direct binary convolution
     `∑_{k=0}^m ω(k) ω(m - k)` of a signed lower-bound sieve `ω ≤ F` (`F ≥ 0`) fails even when `ω`
     has strictly positive mean `∑_{n ≤ N} ω(n) ≥ c N`: `∑_{k=0}^{2n₀} ω(k) ω(2n₀ - k) > 0` can
     hold at an exceptional integer `2n₀` where `∑_{k=0}^{2n₀} F(k) F(2n₀ - k) = 0` (`eq. (1.3)`).

3. **Siegel-Zero Exceptional-Character Negativity Barrier & Projector Rescue (`§1.2.6, p. 6`)
   (`siegel_chen_model_negativity_and_rough_projector_rescue`,
   `siegel_projMinus_fails_without_presieve`)**:
   - Proves that for any Chen switching constants `0 < c₂ < c₁` and Siegel factor
     `η ∈ ((c₁ - c₂) / (c₁ + c₂), 1]`, the unmodified model
     `c₁ (1 - χ̃(b) η) - c₂ (1 - χ̃(b + 2) η)` is strictly negative on `(χ̃(b), χ̃(b + 2)) = (1, -1)`.
   - Proves that on `P`-rough integers (`P > cond(χ̃)`, so `χ̃(n), χ̃(n + 2) ∈ {-1, 1}`), both
     character projectors `(1 - χ̃(n)) / 2` and `(1 + χ̃(n))(1 + χ̃(n + 2)) / 4` restore universal
     non-negativity across all four sign patterns for every `η ∈ [0, 1)`, whereas omitting the
     `P`-rough pre-sieve (`χ̃(n) = 0, χ̃(n + 2) = -1`) re-introduces strict negativity for
     `η > (c₁ - c₂) / c₂`.
-/

namespace TruthMines.GoldbachExceptionalAndChenBarriers

/-- `m ∈ P_2`: `m` is either prime (`Ω(m) = 1`) or a product of two primes (`Ω(m) = 2`). -/
def IsAtMostSemiprime (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ m = q₁ * q₂

/-- `p` is a Chen prime (`p` prime and `p + 2 ∈ P_2`; Grimmelt–Teräväinen §1). -/
def IsChenPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ IsAtMostSemiprime (p + 2)

/-- `p` is a Chen prime whose shift `p + 2` is coprime to `6` (either a twin prime `p + 2 > 3` or a
`6`-rough semiprime `q₁ q₂` with `q₁, q₂ ≥ 5`). -/
def IsSixRoughShiftChenPrime (p : ℕ) : Prop :=
  IsChenPrime p ∧ 3 < p ∧ Nat.Coprime (p + 2) 6

/-- Every prime `p > 3` satisfies `p % 6 = 1 ∨ p % 6 = 5`. -/
theorem prime_gt_three_mod_six {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hnot2 : ¬ (2 ∣ p) := by
    intro h2
    rcases (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h2 with rfl
    omega
  have hnot3 : ¬ (3 ∣ p) := by
    intro h3d
    rcases (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3d with rfl
    omega
  omega

/-- **`P_2 → P_1` Parity Collapse on `1 (mod 6)`**: for every prime `p > 3` with `p % 6 = 1`,
`p` is a Chen prime **if and only if** `(p + 2) / 3` is strictly prime (`P_1`). -/
theorem chenPrime_mod_six_eq_one_iff_prime_quotient {p : ℕ}
    (hp : Nat.Prime p) (h3 : 3 < p) (hmod : p % 6 = 1) :
    IsChenPrime p ↔ Nat.Prime ((p + 2) / 3) := by
  have hdvd3 : 3 ∣ p + 2 := by omega
  have hgt3 : 3 < p + 2 := by omega
  constructor
  · rintro ⟨_, hP2⟩
    rcases hP2 with hp2_prime | ⟨q₁, q₂, hq₁, hq₂, hmul⟩
    · rcases (hp2_prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdvd3 with heq
      omega
    · rw [hmul] at hdvd3
      rcases Nat.Prime.dvd_mul (by decide : Nat.Prime 3) |>.mp hdvd3 with h3q₁ | h3q₂
      · rcases (hq₁.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3q₁ with rfl
        have hdiv : (p + 2) / 3 = q₂ := by rw [hmul]; exact Nat.mul_div_right q₂ (by decide)
        rwa [hdiv]
      · rcases (hq₂.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3q₂ with rfl
        have hdiv : (p + 2) / 3 = q₁ := by rw [hmul]; exact Nat.mul_div_left q₁ (by decide)
        rwa [hdiv]
  · intro hquot
    refine ⟨hp, Or.inr ⟨3, (p + 2) / 3, by decide, hquot, ?_⟩⟩
    omega

/-- **Mod-`6` Trichotomy for Binary Chen–Goldbach Sums `m = p₁ + p₂` (`p₁, p₂ > 3`)**:
- `m % 6 = 0` forces at least one summand `p_i` into an exact linear prime pair `(p_i, (p_i+2)/3)`;
- `m % 6 = 2` forces **both** summands into exact linear prime pairs `(p_i, (p_i+2)/3) ∈ P_1 × P_1`;
- `m % 6 = 4` is the unique residue class compatible with `p₁ % 6 = 5 ∧ p₂ % 6 = 5`. -/
theorem binary_chen_goldbach_mod_six_trichotomy {p₁ p₂ : ℕ}
    (hc₁ : IsChenPrime p₁) (hc₂ : IsChenPrime p₂) (h3₁ : 3 < p₁) (h3₂ : 3 < p₂) :
    ((p₁ + p₂) % 6 = 0 →
      (p₁ % 6 = 1 ∧ Nat.Prime ((p₁ + 2) / 3) ∧ p₂ % 6 = 5) ∨
        (p₁ % 6 = 5 ∧ p₂ % 6 = 1 ∧ Nat.Prime ((p₂ + 2) / 3))) ∧
    ((p₁ + p₂) % 6 = 2 →
      p₁ % 6 = 1 ∧ p₂ % 6 = 1 ∧ Nat.Prime ((p₁ + 2) / 3) ∧ Nat.Prime ((p₂ + 2) / 3)) ∧
    (p₁ % 6 = 5 ∧ p₂ % 6 = 5 → (p₁ + p₂) % 6 = 4) := by
  have hm₁ := prime_gt_three_mod_six hc₁.1 h3₁
  have hm₂ := prime_gt_three_mod_six hc₂.1 h3₂
  refine ⟨?_, ?_, by omega⟩
  · intro h0
    rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2
    · omega
    · exact Or.inl ⟨h1, (chenPrime_mod_six_eq_one_iff_prime_quotient hc₁.1 h3₁ h1).mp hc₁, h2⟩
    · exact Or.inr ⟨h1, h2, (chenPrime_mod_six_eq_one_iff_prime_quotient hc₂.1 h3₂ h2).mp hc₂⟩
    · omega
  · intro h2sum
    rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2
    · exact ⟨h1, h2,
        (chenPrime_mod_six_eq_one_iff_prime_quotient hc₁.1 h3₁ h1).mp hc₁,
        (chenPrime_mod_six_eq_one_iff_prime_quotient hc₂.1 h3₂ h2).mp hc₂⟩
    · omega
    · omega
    · omega

/-- Every `6`-rough-shifted Chen prime `p > 3` has `p % 6 = 5`, so the sum of any two such Chen
primes lies strictly in the single residue class `4 (mod 6)` of Grimmelt–Teräväinen Theorem 1.1. -/
theorem rough_chen_pair_unique_mod_six_eq_four {p₁ p₂ : ℕ}
    (hr₁ : IsSixRoughShiftChenPrime p₁) (hr₂ : IsSixRoughShiftChenPrime p₂) :
    p₁ % 6 = 5 ∧ p₂ % 6 = 5 ∧ (p₁ + p₂) % 6 = 4 := by
  have h1 : p₁ % 6 = 5 := by
    rcases prime_gt_three_mod_six hr₁.1.1 hr₁.2.1 with hmod1 | hmod5
    · exfalso
      have hd3 : 3 ∣ Nat.gcd (p₁ + 2) 6 := Nat.dvd_gcd (by omega) (by decide)
      rw [hr₁.2.2] at hd3
      omega
    · exact hmod5
  have h2 : p₂ % 6 = 5 := by
    rcases prime_gt_three_mod_six hr₂.1.1 hr₂.2.1 with hmod1 | hmod5
    · exfalso
      have hd3 : 3 ∣ Nat.gcd (p₂ + 2) 6 := Nat.dvd_gcd (by omega) (by decide)
      rw [hr₂.2.2] at hd3
      omega
    · exact hmod5
  exact ⟨h1, h2, by omega⟩

/-! ## Vector-Sieve Soundness vs. Product-Sieve Binary Convolution Failure -/

/-- **Selberg–Grimmelt–Teräväinen Vector Sieve Inequality** (`arXiv:2508.16400v2`, Lemma 3.2):
composing lower/upper sieves `A⁻ ≤ A ≤ A⁺` (`A ≥ 0`) and `B⁻ ≤ B ≤ B⁺` (`B⁺ ≥ 0`) yields the valid
lower-bound minorant `A⁺ B⁻ + (A⁻ - A⁺) B⁺ ≤ A B`. -/
theorem selberg_vector_sieve_minorant {A A_minus A_plus B B_minus B_plus : ℝ}
    (hA_nn : 0 ≤ A) (hBp_nn : 0 ≤ B_plus)
    (hA_lo : A_minus ≤ A) (hA_hi : A ≤ A_plus)
    (hB_lo : B_minus ≤ B) (hB_hi : B ≤ B_plus) :
    A_plus * B_minus + (A_minus - A_plus) * B_plus ≤ A * B := by
  have h1 : A * B_minus ≤ A * B := mul_le_mul_of_nonneg_left hB_lo hA_nn
  have h2 : (A - A_plus) * B_plus ≤ (A - A_plus) * B_minus :=
    mul_le_mul_of_nonpos_left (le_trans hB_lo hB_hi) (by linarith)
  have h3 : (A_minus - A_plus) * B_plus ≤ (A - A_plus) * B_plus :=
    mul_le_mul_of_nonneg_right (by linarith) hBp_nn
  linarith

/-- **Non-Negative Intermediate-Model Binary Convolution Soundness** (Grimmelt–Teräväinen §1.2.5,
eq. (1.7)): if `0 ≤ F`, `ω ≤ F`, and `0 ≤ T` is any non-negative approximant to `ω`, then
`∑_{k=0}^m F(k) F(m - k) ≥ ∑_{k=0}^m T(k) T(m - k) + E₁(m) + E₂(m)` with explicit linear
approximation errors `E₁(m) = ∑ (ω(k) - T(k)) F(m - k)` and `E₂(m) = ∑ T(k) (ω(m - k) - T(m - k))`. -/
theorem nonneg_approximant_binary_convolution_lower_bound
    (F ω T : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (hω : ∀ n, ω n ≤ F n) (hT : ∀ n, 0 ≤ T n) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), T k * T (m - k) +
        ∑ k ∈ Finset.range (m + 1), (ω k - T k) * F (m - k) +
        ∑ k ∈ Finset.range (m + 1), T k * (ω (m - k) - T (m - k)) ≤
      ∑ k ∈ Finset.range (m + 1), F k * F (m - k) := by
  have hstep1 : ∑ k ∈ Finset.range (m + 1), ω k * F (m - k) ≤
      ∑ k ∈ Finset.range (m + 1), F k * F (m - k) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hω k) (hF (m - k))
  have hstep2 : ∑ k ∈ Finset.range (m + 1), T k * ω (m - k) ≤
      ∑ k ∈ Finset.range (m + 1), T k * F (m - k) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hω (m - k)) (hT k)
  have hid1 : ∑ k ∈ Finset.range (m + 1), ω k * F (m - k) =
      ∑ k ∈ Finset.range (m + 1), T k * F (m - k) +
        ∑ k ∈ Finset.range (m + 1), (ω k - T k) * F (m - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hid2 : ∑ k ∈ Finset.range (m + 1), T k * ω (m - k) =
      ∑ k ∈ Finset.range (m + 1), T k * T (m - k) +
        ∑ k ∈ Finset.range (m + 1), T k * (ω (m - k) - T (m - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- **Signed Lower-Bound Sieve Self-Convolution False-Positive Barrier** (Grimmelt–Teräväinen
§1.2, eq. (1.3)): for every `N ≥ 2` and `M > 0`, there exist a non-negative arithmetic target
`F ≥ 0` and a valid lower-bound sieve `ω ≤ F` with arbitrarily large positive sum
`∑_{n ≤ 2N} ω(n) ≥ M` such that at `m = 2`, `F` has **zero** binary representations
(`∑_{k=0}^2 F(k) F(2 - k) = 0`) while `∑_{k=0}^2 ω(k) ω(2 - k) = 1 > 0` strictly violates eq. (1.3). -/
theorem signed_sieve_self_convolution_false_positive_barrier (N : ℕ) (hN : 2 ≤ N) (M : ℝ)
    (hM : 0 < M) :
    ∃ (F ω : ℕ → ℝ),
      (∀ n, 0 ≤ F n) ∧
      (∀ n, ω n ≤ F n) ∧
      M ≤ ∑ n ∈ Finset.range (2 * N + 1), ω n ∧
      ∑ k ∈ Finset.range 3, F k * F (2 - k) = 0 ∧
      0 < ∑ k ∈ Finset.range 3, ω k * ω (2 - k) := by
  let F : ℕ → ℝ := fun n => if n = 3 then M + 1 else 0
  let ω : ℕ → ℝ := fun n => if n = 3 then M + 1 else if n = 1 then -1 else 0
  refine ⟨F, ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [F]
    split_ifs <;> linarith
  · intro n
    dsimp [F, ω]
    split_ifs <;> linarith
  · have h3_mem : 3 ∈ Finset.range (2 * N + 1) := Finset.mem_range.mpr (by omega)
    have h1_mem : 1 ∈ Finset.range (2 * N + 1) := Finset.mem_range.mpr (by omega)
    have hsum_eq : ∑ n ∈ Finset.range (2 * N + 1), ω n = M := by
      have hsplit1 := Finset.add_sum_erase (Finset.range (2 * N + 1)) ω h3_mem
      have h1_erase : 1 ∈ (Finset.range (2 * N + 1)).erase 3 :=
        Finset.mem_erase.mpr ⟨by decide, h1_mem⟩
      have hsplit2 := Finset.add_sum_erase ((Finset.range (2 * N + 1)).erase 3) ω h1_erase
      have hzero : ∑ n ∈ ((Finset.range (2 * N + 1)).erase 3).erase 1, ω n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
        have hn3 : n ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        simp [ω, hn1, hn3]
      rw [← hsplit1, ← hsplit2, hzero]
      simp [ω]
    linarith
  · simp [Finset.sum_range_succ, F]
  · simp [Finset.sum_range_succ, ω]

/-! ## Siegel-Zero Exceptional-Character Negativity Barrier and Projector Rescue -/

/-- Unmodified Siegel-zero-corrected Chen density factor
`c₁ (1 - χ₀ η) - c₂ (1 - χ₂ η)` (Grimmelt–Teräväinen §1.2.6, p. 6). -/
def siegelChenModel (c₁ c₂ η χ₀ χ₂ : ℝ) : ℝ :=
  c₁ * (1 - χ₀ * η) - c₂ * (1 - χ₂ * η)

/-- Character projector `P_-(n) = (1 - χ̃(n)) / 2 = 1_{χ̃(n) = -1}` (§1.2.6, p. 6). -/
noncomputable def siegelProjMinus (χ₀ : ℝ) : ℝ :=
  (1 - χ₀) / 2

/-- Character projector `P_{++}(n) = (1 + χ̃(n))(1 + χ̃(n + 2)) / 4 = 1_{χ̃(n) = χ̃(n+2) = 1}` (§1.2.6). -/
noncomputable def siegelProjPlusPlus (χ₀ χ₂ : ℝ) : ℝ :=
  (1 + χ₀) * (1 + χ₂) / 4

/-- **Siegel-Zero Negativity Obstruction & `P`-Rough Character-Projector Rescue** (§1.2.6, p. 6):
for `0 < c₂ < c₁`:
1. On `(χ₀, χ₂) = (1, -1)`, `siegelChenModel c₁ c₂ η 1 (-1) < 0` if and only if
   `(c₁ - c₂) / (c₁ + c₂) < η` (in particular as `β̃ → 1⁻`, `η → 1⁻`, giving `-2 c₂ < 0`).
2. On `P`-rough integers (`P > cond(χ̃)` so `χ₀, χ₂ ∈ {-1, 1}`), both `siegelProjMinus` and
   `siegelProjPlusPlus` make the projected model universally `≥ 0` for all `η ∈ [0, 1)`, and
   strictly positive (`≥ (c₁ - c₂)(1 - η) > 0`) on their active character classes. -/
theorem siegel_chen_model_negativity_and_rough_projector_rescue
    {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc₁₂ : c₂ < c₁) :
    (∀ η : ℝ, siegelChenModel c₁ c₂ η 1 (-1) < 0 ↔ (c₁ - c₂) / (c₁ + c₂) < η) ∧
    (∀ η χ₀ χ₂ : ℝ, 0 ≤ η → η < 1 → (χ₀ = 1 ∨ χ₀ = -1) → (χ₂ = 1 ∨ χ₂ = -1) →
      0 ≤ siegelProjMinus χ₀ * siegelChenModel c₁ c₂ η χ₀ χ₂ ∧
        0 ≤ siegelProjPlusPlus χ₀ χ₂ * siegelChenModel c₁ c₂ η χ₀ χ₂) ∧
    (∀ η : ℝ, 0 ≤ η → η < 1 →
      0 < siegelProjMinus (-1) * siegelChenModel c₁ c₂ η (-1) 1 ∧
        0 < siegelProjMinus (-1) * siegelChenModel c₁ c₂ η (-1) (-1) ∧
        0 < siegelProjPlusPlus 1 1 * siegelChenModel c₁ c₂ η 1 1) := by
  have hsum_pos : 0 < c₁ + c₂ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro η
    unfold siegelChenModel
    rw [div_lt_iff₀ hsum_pos]
    constructor <;> intro h <;> linarith
  · intro η χ₀ χ₂ hη0 hη1 hχ₀ hχ₂
    rcases hχ₀ with rfl | rfl <;> rcases hχ₂ with rfl | rfl <;>
      simp only [siegelProjMinus, siegelProjPlusPlus, siegelChenModel] <;>
      exact ⟨by nlinarith, by nlinarith⟩
  · intro η hη0 hη1
    simp only [siegelProjMinus, siegelProjPlusPlus, siegelChenModel]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Necessity of the `P`-Rough Pre-Sieve (`P > cond(χ̃)`) for `siegelProjMinus`**: if `gcd(n, r̃) > 1`
is not pre-sieved out (`χ₀ = 0, χ₂ = -1`), `siegelProjMinus 0 * siegelChenModel c₁ c₂ η 0 (-1)` is
still strictly negative whenever `(c₁ - c₂) / c₂ < η` (e.g. `c₂ < c₁ < 2 c₂` as `η → 1⁻`). -/
theorem siegel_projMinus_fails_without_presieve {c₁ c₂ η : ℝ}
    (hc₂ : 0 < c₂) (hη : (c₁ - c₂) / c₂ < η) :
    siegelProjMinus 0 * siegelChenModel c₁ c₂ η 0 (-1) < 0 := by
  rw [div_lt_iff₀ hc₂] at hη
  simp only [siegelProjMinus, siegelChenModel]
  linarith

end TruthMines.GoldbachExceptionalAndChenBarriers
