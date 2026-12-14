import Mathlib.Data.Int.ModEq
import TruthMines.LittlewoodConjecture.HardCoreBadCantorAndStabilizer

/-!
# Universal Real Quadratic Hard-Core `Bad(ℝ)²` Cantor Resolution, Lagrange Pell Existence, and Parry–Pisot Cylinder Entropy Rigidity

This module establishes three unconditional advances for the 1930 real Littlewood conjecture:

1. **Unconditional Lagrange–Dirichlet–Brahmagupta Pell Unit Theorem (`exists_pell_unit`,
   `exists_pell_unit_nat`)**:
   - Proves from first principles (via 1D Dirichlet approximation `exists_one_form_dirichlet`,
     explicit quadratic-surd badness `isBadlyApproxReal_sqrt`, finite `Fin`-product residue-class
     pigeonhole, and Brahmagupta norm-quotient divisibility) that for **every** non-square `d : ℕ`,
     there exist integers `u ≥ 2` and `v ≥ 1` satisfying `u² - d v² = 1`.

2. **Universal Real Quadratic Hard-Core `Bad(ℝ)²` Cantor Continuum Resolution
   (`cfReal_pellAltPQ`, `quadHardCoreCantor_in_hard_core`, `exists_sqrt_hardCoreBadCantor`,
   `littlewoodPair_sqrt3_hardCoreBadCantor`, `isBadlyApproxReal_rat_affine`,
   `exists_quadratic_irrational_hardCoreBadCantor`)**:
   - Proves the exact period-2 simple continued-fraction evaluation
     `[0; 1, 2 u - 2, 1, 2 u - 2, …] = 1 - u + v √d` for every Pell unit `u² - d v² = 1`
     (`u ≥ 2`, `v ≥ 1`).
   - Constructs an explicit injective Cantor continuum `quadHardCoreCantor u : (ℕ → Bool) ↪ ℝ`
     with partial quotients bounded by `2 u` such that for **every** non-square `d : ℕ` (including
     `√3`, `√6`, `√7`, and all `√d`) and **every** real quadratic irrational `α ∈ ℝ` (defined
     intrinsically as any irrational real root of `A α² + B α + C = 0` with `A, B, C ∈ ℤ`,
     `A ≠ 0`, including `(1 + √5) / 2`), `α ∈ Bad(ℝ)` and there is an explicit injective Cantor
     continuum `f : (ℕ → Bool) ↪ Bad(ℝ)` linearly independent of `{1, α}` over `ℚ` such that
     `LittlewoodPair α (f ω)` holds unconditionally for all `ω : ℕ → Bool`.

3. **Exact Uncapped Parry–Pisot β-Transformation on `[0, 1)` and Uniform Exponential Cylinder
   Occupation of Putative Counterexamples (`pellPisotRem_mem_Ico_one`,
   `pellPisotRem_same_word_sub_lt`, `littlewoodPair_sqrt_of_pisot_common_blocks`,
   `pisot_forbidden_common_blocks_of_not_littlewoodPair`,
   `pisot_distinct_word_card_lower_bound_of_not_littlewoodPair`,
   `sqrt2_sqrt3_parry_cylinder_growth_of_not_littlewoodPair`)**:
   - Shows that on `[0, 1)`, `pellPisotStep d u v` agrees identically with Parry's uncapped
     β-transformation `x ↦ λ x - ⌊λ x⌋₊`, preserving `[0, 1)` and contracting points sharing `L`
     consecutive digits to distance `< λ̄ᴸ`.
   - Proves that any putative counterexample `(√d, β)` (and in particular `(√2, √3)`) forbids
     common length-`L` Parry–Pisot digit blocks across `{w₁ β}` and `{w₂ β}` whenever
     `η₀ λᴸ ≥ |w₁ - w₂|`, forcing `{0, {β}, {2 β}, …, {⌊η₀ λᴸ⌋₊ β}}` to occupy
     `⌊η₀ λᴸ⌋₊ + 1 > η₀ λᴸ` pairwise distinct length-`L` Parry–Pisot cylinders simultaneously at
     **every** iterate `k ∈ ℕ`.
-/

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Unconditional Lagrange–Dirichlet–Brahmagupta Pell Unit Theorem -/

/-- Step generator for Lagrange's Pell proof: above any denominator threshold `Q₀ ≥ 1`, Dirichlet's
theorem produces an integer pair `(p, q)` with `Q₀ ≤ q`, `1 ≤ p`, and bounded non-zero quadratic
norm `0 < |p² - d q²| ≤ 2 d + 1`. -/
private lemma exists_bounded_norm_approx_above {d : ℕ} (hd : ¬ IsSquare d)
    {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) :
    ∃ p : ℤ, ∃ q : ℕ,
      Q₀ ≤ q ∧
      1 ≤ p ∧
      p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2 ≠ 0 ∧
      |p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2| ≤ (2 * d + 1 : ℤ) := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (d : ℝ) := by
    have h1 : (1 : ℝ) ^ 2 < (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (d : ℝ)]
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  let M : ℕ := (2 * d + 1) * Q₀
  have hM1 : 1 ≤ M := Nat.mul_pos (by omega) hQ₀
  obtain ⟨q, hq1, hqM, hdist⟩ := exists_one_form_dirichlet (Real.sqrt (d : ℝ)) hM1
  have hq_ge_Q₀ : Q₀ ≤ q := by
    by_contra hnot
    have hlt : q < Q₀ := lt_of_not_ge hnot
    have hbad := (isBadlyApproxReal_sqrt hd).1 q hq1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hq_mul :
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) ≤ (q : ℝ) / (M : ℝ) := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdist (le_of_lt hq_pos)
    have hq_lt_Q₀ : (q : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hlt
    have hM_eq : (M : ℝ) = ((2 * d + 1 : ℕ) : ℝ) * (Q₀ : ℝ) := by
      dsimp [M]; push_cast; ring
    have h2d1_pos : (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ) := by positivity
    have hfrac_lt : (q : ℝ) / (M : ℝ) < 1 / ((2 * d + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ hM_pos h2d1_pos, hM_eq]
      nlinarith
    have hdenom_le : 2 * Real.sqrt (d : ℝ) + 1 ≤ ((2 * d + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hdenom_pos : 0 < 2 * Real.sqrt (d : ℝ) + 1 := by positivity
    have hinv_le : 1 / ((2 * d + 1 : ℕ) : ℝ) ≤ 1 / (2 * Real.sqrt (d : ℝ) + 1) :=
      one_div_le_one_div_of_le hdenom_pos hdenom_le
    linarith
  let p : ℤ := round ((q : ℝ) * Real.sqrt (d : ℝ))
  have hp_err : |(p : ℝ) - (q : ℝ) * Real.sqrt (d : ℝ)| ≤ 1 / (q : ℝ) := by
    have h1 : |(p : ℝ) - (q : ℝ) * Real.sqrt (d : ℝ)| =
        nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) := by
      dsimp [nearestIntDist, p]
      rw [abs_sub_comm]
    rw [h1]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq_le_M : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqM
    exact le_trans hdist (one_div_le_one_div_of_le hq_pos hq_le_M)
  have hq_ge1_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hinv_q_le1 : 1 / (q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hp_pos : 1 ≤ p := by
    have hq_sqrt_gt1 : (1 : ℝ) < (q : ℝ) * Real.sqrt (d : ℝ) := by nlinarith
    have hp_real_gt0 : (0 : ℝ) < (p : ℝ) := by
      have hlo := (abs_le.mp hp_err).1
      linarith
    have : (0 : ℤ) < p := by exact_mod_cast hp_real_gt0
    omega
  have hnz : p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2 ≠ 0 :=
    int_sq_sub_mul_sq_ne_zero hd p hq1
  have hnorm_le : |p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2| ≤ (2 * d + 1 : ℤ) := by
    have hreal_norm :
        |((p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| < (2 * (d : ℝ) + 2) := by
      have hfac :
          ((p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ) =
            ((p : ℝ) - (q : ℝ) * Real.sqrt (d : ℝ)) *
              ((p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)) := by
        have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
        push_cast
        linear_combination (q : ℝ) ^ 2 * hsq
      rw [hfac, abs_mul]
      have hsum_pos : 0 < (p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ) := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show (0 : ℤ) < p by omega)
        positivity
      rw [abs_of_pos hsum_pos]
      have hsum_le :
          (p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ) ≤
            2 * (q : ℝ) * Real.sqrt (d : ℝ) + 1 / (q : ℝ) := by
        have hhi := (abs_le.mp hp_err).2
        linarith
      have hq_ne : (q : ℝ) ≠ 0 := by linarith
      have hprod_le :
          |(p : ℝ) - (q : ℝ) * Real.sqrt (d : ℝ)| *
              ((p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)) ≤
            (1 / (q : ℝ)) * (2 * (q : ℝ) * Real.sqrt (d : ℝ) + 1 / (q : ℝ)) :=
        mul_le_mul hp_err hsum_le (le_of_lt hsum_pos) (by positivity)
      have hrhs_eq :
          (1 / (q : ℝ)) * (2 * (q : ℝ) * Real.sqrt (d : ℝ) + 1 / (q : ℝ)) =
            2 * Real.sqrt (d : ℝ) + (1 / (q : ℝ)) ^ 2 := by
        field_simp [hq_ne]
      have hinv_sq_le1 : (1 / (q : ℝ)) ^ 2 ≤ 1 := by
        nlinarith [show 0 ≤ 1 / (q : ℝ) by positivity]
      linarith
    have hint_lt : |p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2| < (2 * (d : ℤ) + 2) := by
      exact_mod_cast hreal_norm
    omega
  exact ⟨p, q, hq_ge_Q₀, hp_pos, hnz, hnorm_le⟩

/-- Recursive sequence of strictly increasing bounded-norm approximations `(p_n, q_n)` to `√d`. -/
private noncomputable def pellApproxChain {d : ℕ} (hd : ¬ IsSquare d) : ℕ → ℤ × ℕ
  | 0 =>
      let h := exists_bounded_norm_approx_above hd (Q₀ := 1) le_rfl
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
  | n + 1 =>
      let prev := pellApproxChain hd n
      let h := exists_bounded_norm_approx_above hd (Q₀ := prev.2 + 1) (by omega)
      (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma pellApproxChain_spec {d : ℕ} (hd : ¬ IsSquare d) (n : ℕ) :
    1 ≤ (pellApproxChain hd n).2 ∧
    1 ≤ (pellApproxChain hd n).1 ∧
    (pellApproxChain hd n).1 ^ 2 - (d : ℤ) * ((pellApproxChain hd n).2 : ℤ) ^ 2 ≠ 0 ∧
    |(pellApproxChain hd n).1 ^ 2 - (d : ℤ) * ((pellApproxChain hd n).2 : ℤ) ^ 2| ≤
      (2 * d + 1 : ℤ) := by
  cases n with
  | zero =>
      dsimp [pellApproxChain]
      have h := Classical.choose_spec
        (Classical.choose_spec (exists_bounded_norm_approx_above hd (Q₀ := 1) le_rfl))
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  | succ m =>
      dsimp [pellApproxChain]
      have h := Classical.choose_spec (Classical.choose_spec
        (exists_bounded_norm_approx_above hd
          (Q₀ := (pellApproxChain hd m).2 + 1) (by omega)))
      exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

private lemma pellApproxChain_strictMono {d : ℕ} (hd : ¬ IsSquare d) :
    StrictMono (fun n => (pellApproxChain hd n).2) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  dsimp [pellApproxChain]
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_bounded_norm_approx_above hd
      (Q₀ := (pellApproxChain hd n).2 + 1) (by omega)))
  omega

/-- Finite residue-and-norm pigeonhole: produces two distinct approximations `(p₁, q₁)` and
`(p₂, q₂)` (`1 ≤ q₁ < q₂`) with the same non-zero quadratic norm `k₀` and congruent mod `k₀`. -/
private lemma exists_two_congruent_same_norm {d : ℕ} (hd : ¬ IsSquare d) :
    ∃ p₁ p₂ q₁ q₂ k₀ : ℤ,
      1 ≤ q₁ ∧
      q₁ < q₂ ∧
      k₀ ≠ 0 ∧
      p₁ ^ 2 - (d : ℤ) * q₁ ^ 2 = k₀ ∧
      p₂ ^ 2 - (d : ℤ) * q₂ ^ 2 = k₀ ∧
      k₀ ∣ (p₂ - p₁) ∧
      k₀ ∣ (q₂ - q₁) := by
  let B : ℕ := 2 * d + 1
  let kOf : ℕ → ℤ := fun n =>
    (pellApproxChain hd n).1 ^ 2 - (d : ℤ) * ((pellApproxChain hd n).2 : ℤ) ^ 2
  have hk_nz : ∀ n, kOf n ≠ 0 := fun n => (pellApproxChain_spec hd n).2.2.1
  have hk_abs : ∀ n, |kOf n| ≤ (B : ℤ) := fun n => (pellApproxChain_spec hd n).2.2.2
  have hk_pos : ∀ n, (0 : ℤ) < ((kOf n).natAbs : ℤ) := by
    intro n
    have h1 : 1 ≤ (kOf n).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hk_nz n))
    exact_mod_cast (show 0 < (kOf n).natAbs by omega)
  have hk_le : ∀ n, ((kOf n).natAbs : ℤ) ≤ (B : ℤ) := by
    intro n
    rw [Int.natCast_natAbs]
    exact hk_abs n
  let Φ : ℕ → Fin (2 * B + 1) × Fin B × Fin B := fun n =>
    have h1_lt : (kOf n + (B : ℤ)).toNat < 2 * B + 1 := by
      have hlo := (abs_le.mp (hk_abs n)).1
      have hhi := (abs_le.mp (hk_abs n)).2
      omega
    have h2_lt : ((pellApproxChain hd n).1 % ((kOf n).natAbs : ℤ)).toNat < B := by
      have hnn := Int.emod_nonneg (pellApproxChain hd n).1 (ne_of_gt (hk_pos n))
      have hlt := Int.emod_lt_of_pos (pellApproxChain hd n).1 (hk_pos n)
      have hle := hk_le n
      omega
    have h3_lt : (((pellApproxChain hd n).2 : ℤ) % ((kOf n).natAbs : ℤ)).toNat < B := by
      have hnn := Int.emod_nonneg ((pellApproxChain hd n).2 : ℤ) (ne_of_gt (hk_pos n))
      have hlt := Int.emod_lt_of_pos ((pellApproxChain hd n).2 : ℤ) (hk_pos n)
      have hle := hk_le n
      omega
    (⟨(kOf n + (B : ℤ)).toNat, h1_lt⟩,
     ⟨((pellApproxChain hd n).1 % ((kOf n).natAbs : ℤ)).toNat, h2_lt⟩,
     ⟨(((pellApproxChain hd n).2 : ℤ) % ((kOf n).natAbs : ℤ)).toNat, h3_lt⟩)
  let N : ℕ := (2 * B + 1) * (B * B) + 1
  have hcard :
      Fintype.card (Fin (2 * B + 1) × Fin B × Fin B) < Fintype.card (Fin N) := by
    simp [Fintype.card_prod, Fintype.card_fin, N]
  obtain ⟨i, j, hij_ne, hΦ_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin N => Φ idx.val) hcard
  obtain ⟨n₁, n₂, hn_lt, hΦ₁₂⟩ : ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ Φ n₁ = Φ n₂ := by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact ⟨i.val, j.val, hlt, hΦ_eq⟩
    · exact False.elim (hij_ne (Fin.ext heq))
    · exact ⟨j.val, i.val, hgt, hΦ_eq.symm⟩
  have hk_eq : kOf n₁ = kOf n₂ := by
    have hfst : (Φ n₁).1.val = (Φ n₂).1.val := congrArg (fun x => x.1.val) hΦ₁₂
    dsimp [Φ] at hfst
    have hlo₁ := (abs_le.mp (hk_abs n₁)).1
    have hlo₂ := (abs_le.mp (hk_abs n₂)).1
    omega
  have hm_eq : ((kOf n₂).natAbs : ℤ) = ((kOf n₁).natAbs : ℤ) := by rw [hk_eq]
  have hp_mod :
      (pellApproxChain hd n₁).1 % ((kOf n₁).natAbs : ℤ) =
        (pellApproxChain hd n₂).1 % ((kOf n₁).natAbs : ℤ) := by
    have hsnd : (Φ n₁).2.1.val = (Φ n₂).2.1.val := congrArg (fun x => x.2.1.val) hΦ₁₂
    dsimp [Φ] at hsnd
    rw [hm_eq] at hsnd
    have hnn₁ := Int.emod_nonneg (pellApproxChain hd n₁).1 (ne_of_gt (hk_pos n₁))
    have hnn₂ := Int.emod_nonneg (pellApproxChain hd n₂).1 (ne_of_gt (hk_pos n₁))
    omega
  have hq_mod :
      ((pellApproxChain hd n₁).2 : ℤ) % ((kOf n₁).natAbs : ℤ) =
        ((pellApproxChain hd n₂).2 : ℤ) % ((kOf n₁).natAbs : ℤ) := by
    have htrd : (Φ n₁).2.2.val = (Φ n₂).2.2.val := congrArg (fun x => x.2.2.val) hΦ₁₂
    dsimp [Φ] at htrd
    rw [hm_eq] at htrd
    have hnn₁ := Int.emod_nonneg ((pellApproxChain hd n₁).2 : ℤ) (ne_of_gt (hk_pos n₁))
    have hnn₂ := Int.emod_nonneg ((pellApproxChain hd n₂).2 : ℤ) (ne_of_gt (hk_pos n₁))
    omega
  have hk_dvd_m : kOf n₁ ∣ ((kOf n₁).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases abs_choice (kOf n₁) with hpos | hneg
    · exact ⟨1, by rw [hpos, mul_one]⟩
    · exact ⟨-1, by rw [hneg]; ring⟩
  have hm_dvd_p :
      ((kOf n₁).natAbs : ℤ) ∣ ((pellApproxChain hd n₂).1 - (pellApproxChain hd n₁).1) :=
    Int.ModEq.dvd hp_mod
  have hm_dvd_q :
      ((kOf n₁).natAbs : ℤ) ∣
        (((pellApproxChain hd n₂).2 : ℤ) - ((pellApproxChain hd n₁).2 : ℤ)) :=
    Int.ModEq.dvd hq_mod
  refine ⟨(pellApproxChain hd n₁).1, (pellApproxChain hd n₂).1,
    ((pellApproxChain hd n₁).2 : ℤ), ((pellApproxChain hd n₂).2 : ℤ), kOf n₁, ?_, ?_,
    hk_nz n₁, rfl, hk_eq.symm, dvd_trans hk_dvd_m hm_dvd_p, dvd_trans hk_dvd_m hm_dvd_q⟩
  · exact_mod_cast (pellApproxChain_spec hd n₁).1
  · exact_mod_cast pellApproxChain_strictMono hd hn_lt

/-- Pure Brahmagupta quotient step: two congruent norm-`k₀` pairs yield a Pell unit `u² - d v² = 1`
with `u ≥ 2`, `v ≥ 1`. -/
private lemma pell_unit_of_congruent_same_norm {d : ℕ} (hd2 : 2 ≤ d)
    {p₁ p₂ q₁ q₂ k₀ : ℤ}
    (hq₁_pos : 1 ≤ q₁) (hq_lt : q₁ < q₂) (hk₀_ne : k₀ ≠ 0)
    (hp₁_norm : p₁ ^ 2 - (d : ℤ) * q₁ ^ 2 = k₀)
    (hp₂_norm : p₂ ^ 2 - (d : ℤ) * q₂ ^ 2 = k₀)
    (hdvd_p : k₀ ∣ (p₂ - p₁)) (hdvd_q : k₀ ∣ (q₂ - q₁)) :
    ∃ u v : ℤ, 2 ≤ u ∧ 1 ≤ v ∧ u ^ 2 - (d : ℤ) * v ^ 2 = 1 := by
  rcases hdvd_p with ⟨a₁, ha₁⟩
  rcases hdvd_q with ⟨a₂, ha₂⟩
  let U₀ : ℤ := 1 + p₁ * a₁ - (d : ℤ) * q₁ * a₂
  let V₀ : ℤ := p₁ * a₂ - q₁ * a₁
  have hU₀_mul : k₀ * U₀ = p₁ * p₂ - (d : ℤ) * q₁ * q₂ := by
    dsimp [U₀]
    linear_combination -hp₁_norm - p₁ * ha₁ + (d : ℤ) * q₁ * ha₂
  have hV₀_mul : k₀ * V₀ = p₁ * q₂ - p₂ * q₁ := by
    dsimp [V₀]
    linear_combination q₁ * ha₁ - p₁ * ha₂
  have hbrahma :
      k₀ ^ 2 * (U₀ ^ 2 - (d : ℤ) * V₀ ^ 2) = k₀ ^ 2 * 1 := by
    calc k₀ ^ 2 * (U₀ ^ 2 - (d : ℤ) * V₀ ^ 2)
        = (k₀ * U₀) ^ 2 - (d : ℤ) * (k₀ * V₀) ^ 2 := by ring
      _ = (p₁ * p₂ - (d : ℤ) * q₁ * q₂) ^ 2 - (d : ℤ) * (p₁ * q₂ - p₂ * q₁) ^ 2 := by
          rw [hU₀_mul, hV₀_mul]
      _ = (p₁ ^ 2 - (d : ℤ) * q₁ ^ 2) * (p₂ ^ 2 - (d : ℤ) * q₂ ^ 2) := by ring
      _ = k₀ ^ 2 * 1 := by rw [hp₁_norm, hp₂_norm]; ring
  have hnorm_one : U₀ ^ 2 - (d : ℤ) * V₀ ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hk₀_ne) hbrahma
  have hV₀_ne : V₀ ≠ 0 := by
    intro hV0
    have hpq_eq : p₁ * q₂ = p₂ * q₁ := by
      rw [hV0, mul_zero] at hV₀_mul
      linarith
    have hq_sq_mul : q₂ ^ 2 * k₀ = q₁ ^ 2 * k₀ := by
      calc q₂ ^ 2 * k₀ = q₂ ^ 2 * (p₁ ^ 2 - (d : ℤ) * q₁ ^ 2) := by rw [← hp₁_norm]
        _ = (p₁ * q₂) ^ 2 - (d : ℤ) * q₁ ^ 2 * q₂ ^ 2 := by ring
        _ = (p₂ * q₁) ^ 2 - (d : ℤ) * q₁ ^ 2 * q₂ ^ 2 := by rw [hpq_eq]
        _ = q₁ ^ 2 * (p₂ ^ 2 - (d : ℤ) * q₂ ^ 2) := by ring
        _ = q₁ ^ 2 * k₀ := by rw [hp₂_norm]
    have hq_sq_eq : q₂ ^ 2 = q₁ ^ 2 := mul_right_cancel₀ hk₀_ne hq_sq_mul
    nlinarith
  have hv_ge1 : 1 ≤ |V₀| := Int.one_le_abs hV₀_ne
  have hu_norm : |U₀| ^ 2 - (d : ℤ) * |V₀| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    exact hnorm_one
  have hu_ge2 : 2 ≤ |U₀| := by
    have hu_nn : 0 ≤ |U₀| := abs_nonneg U₀
    have hd_int : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
    have hv_sq : 1 ≤ |V₀| ^ 2 := by nlinarith
    have hu_sq : 3 ≤ |U₀| ^ 2 := by nlinarith
    by_contra hlt2
    have hu_le1 : |U₀| ≤ 1 := by omega
    have : |U₀| ^ 2 ≤ 1 := by nlinarith
    omega
  exact ⟨|U₀|, |V₀|, hu_ge2, hv_ge1, hu_norm⟩

/-- **Unconditional Lagrange–Dirichlet–Brahmagupta Pell Unit Theorem**:
for every non-square `d : ℕ`, there exist integers `u ≥ 2` and `v ≥ 1` such that
`u² - d v² = 1`. -/
theorem exists_pell_unit {d : ℕ} (hd : ¬ IsSquare d) :
    ∃ u v : ℤ, 2 ≤ u ∧ 1 ≤ v ∧ u ^ 2 - (d : ℤ) * v ^ 2 = 1 := by
  obtain ⟨p₁, p₂, q₁, q₂, k₀, hq₁, hq_lt, hk₀, hn₁, hn₂, hdp, hdq⟩ :=
    exists_two_congruent_same_norm hd
  exact pell_unit_of_congruent_same_norm (two_le_of_not_isSquare hd)
    hq₁ hq_lt hk₀ hn₁ hn₂ hdp hdq

/-- Natural-number formulation of Lagrange's Pell unit theorem (`2 ≤ u`, `1 ≤ v`). -/
theorem exists_pell_unit_nat {d : ℕ} (hd : ¬ IsSquare d) :
    ∃ u v : ℕ, 2 ≤ u ∧ 1 ≤ v ∧ (u : ℤ) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 = 1 := by
  obtain ⟨u, v, hu2, hv1, heq⟩ := exists_pell_unit hd
  refine ⟨u.toNat, v.toNat, by omega, by omega, ?_⟩
  have hu_cast : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg (by omega)
  have hv_cast : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (by omega)
  rw [hu_cast, hv_cast]
  exact heq

/-! ## Section 2: Period-2 Continued-Fraction Evaluation & Universal Real Quadratic Hard-Core `Bad(ℝ)²` Cantor Resolution -/

/-- Universal 2-step Fibonacci doubling law for continued-fraction denominators:
`2ᵐ q_t ≤ q_{t + 2m}` for **every** partial-quotient sequence `c` with `1 ≤ c_n`. -/
theorem cfDen_two_step_mul_two {c : ℕ → ℕ} (hc : ∀ n, 1 ≤ c n) (t : ℕ) :
    ∀ m : ℕ, 2 ^ m * cfDen c t ≤ cfDen c (t + 2 * m) := by
  intro m
  induction m with
  | zero => simp
  | succ s ih =>
      have hidx : t + 2 * (s + 1) = (t + 2 * s) + 2 := by ring
      rw [hidx]
      dsimp [cfDen]
      have hc1 : 1 ≤ c ((t + 2 * s) + 1) := hc ((t + 2 * s) + 1)
      have hmono : cfDen c (t + 2 * s) ≤ cfDen c ((t + 2 * s) + 1) :=
        cfDen_mono_succ hc (t + 2 * s)
      have hmul : cfDen c ((t + 2 * s) + 1) ≤
          c ((t + 2 * s) + 1) * cfDen c ((t + 2 * s) + 1) :=
        Nat.le_mul_of_pos_left _ hc1
      rw [pow_succ, mul_comm (2 ^ s) 2, mul_assoc]
      omega

/-- Alternating period-2 partial-quotient sequence `[0; 1, 2u - 2, 1, 2u - 2, …]` (`u ≥ 2`). -/
def pellAltPQ (u : ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then 1 else 2 * u - 2

/-- Phase-shifted period-2 partial-quotient sequence `[0; 2u - 2, 1, 2u - 2, 1, …]` (`u ≥ 2`). -/
def pellAltOdd (u : ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * u - 2 else 1

private lemma pellAltPQ_bounds {u : ℕ} (hu : 2 ≤ u) (n : ℕ) :
    1 ≤ pellAltPQ u n ∧ pellAltPQ u n ≤ 2 * u - 2 := by
  dsimp [pellAltPQ]; split_ifs <;> omega

private lemma pellAltOdd_ge_one {u : ℕ} (hu : 2 ≤ u) (n : ℕ) :
    1 ≤ pellAltOdd u n := by
  dsimp [pellAltOdd]; split_ifs <;> omega

private lemma cfShift_pellAltPQ_one (u : ℕ) :
    cfShift (pellAltPQ u) 1 = pellAltOdd u := by
  funext j
  dsimp [cfShift, pellAltPQ, pellAltOdd]
  by_cases h : j % 2 = 0
  · have h1 : (1 + j) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (1 + j) % 2 = 0 := by omega
    simp [h, h1]

private lemma cfShift_pellAltOdd_one (u : ℕ) :
    cfShift (pellAltOdd u) 1 = pellAltPQ u := by
  funext j
  dsimp [cfShift, pellAltPQ, pellAltOdd]
  by_cases h : j % 2 = 0
  · have h1 : (1 + j) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (1 + j) % 2 = 0 := by omega
    simp [h, h1]

/-- **Exact Period-2 Continued-Fraction Evaluation for Any Pell Unit**:
whenever `u ≥ 2`, `v ≥ 1`, and `u² - d v² = 1`, `[0; 1, 2u - 2, 1, 2u - 2, …] = 1 - u + v √d`. -/
theorem cfReal_pellAltPQ {d u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hpell : (u : ℤ) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 = 1) :
    cfReal (pellAltPQ u) = 1 - (u : ℝ) + (v : ℝ) * Real.sqrt (d : ℝ) := by
  have _ := hv
  let θ : ℝ := cfReal (pellAltPQ u)
  let φ : ℝ := cfReal (pellAltOdd u)
  have hθ_pos : 0 < θ := (cfReal_pos_and_lt_one (fun n => (pellAltPQ_bounds hu n).1)).1
  have hφ_pos : 0 < φ := (cfReal_pos_and_lt_one (pellAltOdd_ge_one hu)).1
  have hA_cast : ((2 * u - 2 : ℕ) : ℝ) = 2 * (u : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hu_real : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have h1 : θ = 1 / (1 + φ) := by
    have hs := cfReal_shift_one (fun n => (pellAltPQ_bounds hu n).1)
    rw [cfShift_pellAltPQ_one] at hs
    simpa [θ, φ, pellAltPQ] using hs
  have h2 : φ = 1 / ((2 * (u : ℝ) - 2) + θ) := by
    have hs := cfReal_shift_one (pellAltOdd_ge_one hu)
    rw [cfShift_pellAltOdd_one] at hs
    dsimp [pellAltOdd] at hs
    rw [hA_cast] at hs
    exact hs
  have hθ_quad : θ ^ 2 + (2 * (u : ℝ) - 2) * θ - (2 * (u : ℝ) - 2) = 0 := by
    have hd1 : (2 * (u : ℝ) - 2) + θ ≠ 0 := by linarith
    have hd2 : 1 + φ ≠ 0 := by linarith
    have hmul1 : θ * (1 + φ) = 1 := (eq_div_iff hd2).mp h1
    have hmul2 : φ * ((2 * (u : ℝ) - 2) + θ) = 1 := (eq_div_iff hd1).mp h2
    linear_combination ((2 * (u : ℝ) - 2) + θ) * hmul1 - θ * hmul2
  let η : ℝ := 1 - (u : ℝ) + (v : ℝ) * Real.sqrt (d : ℝ)
  have hs_sq : ((v : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (u : ℝ) ^ 2 - 1 := by
    have hpell_real : (u : ℝ) ^ 2 - (d : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
    have hsqrt_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    linear_combination (v : ℝ) ^ 2 * hsqrt_sq - hpell_real
  have hη_pos : 0 < η := by
    have hsq_lt : ((u : ℝ) - 1) ^ 2 < ((v : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by
      rw [hs_sq]; linarith
    have hnn : 0 ≤ (v : ℝ) * Real.sqrt (d : ℝ) := by positivity
    dsimp [η]
    nlinarith
  have hη_quad : η ^ 2 + (2 * (u : ℝ) - 2) * η - (2 * (u : ℝ) - 2) = 0 := by
    dsimp [η]
    linear_combination hs_sq
  have hfac : (θ - η) * (θ + η + (2 * (u : ℝ) - 2)) = 0 := by
    linear_combination hθ_quad - hη_quad
  rcases mul_eq_zero.mp hfac with hzero | hsum
  · exact sub_eq_zero.mp hzero
  · exfalso; linarith

/-- Half-block length `M(u, k, r) ≥ 4` separating consecutive odd Cantor bit positions. -/
def quadHalfLen (u k r : ℕ) : ℕ :=
  (u + 1) * (4 * k + 4) + r + 3

/-- Odd separator index positions `k_r` (`k_0 = 1`, `k_{r+1} = k_r + 2 M(u, k_r, r)`). -/
def quadSepPos (u : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => quadSepPos u r + 2 * quadHalfLen u (quadSepPos u r) r

theorem quadSepPos_strictMono (u : ℕ) : StrictMono (quadSepPos u) :=
  strictMono_nat_of_lt_succ (fun r => by dsimp [quadSepPos, quadHalfLen]; omega)

theorem quadSepPos_ge_and_odd (u r : ℕ) :
    1 ≤ quadSepPos u r ∧ r + 1 ≤ quadSepPos u r ∧ quadSepPos u r % 2 = 1 := by
  induction r with
  | zero => simp [quadSepPos]
  | succ m ih =>
      dsimp [quadSepPos, quadHalfLen] at *
      omega

/-- Period-2 Cantor partial-quotient sequence for general Pell units (`u ≥ 2`):
at `n = quadSepPos u r` (always odd), emits `2 u` (`ω r = true`) or `2 u - 1` (`ω r = false`);
at all intermediate positions, emits `pellAltPQ u n ∈ {1, 2 u - 2}`. -/
noncomputable def quadCantorPQSeq (u : ℕ) (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ r : ℕ, quadSepPos u r = n then
    if ω (Classical.choose h) then 2 * u else 2 * u - 1
  else
    pellAltPQ u n

/-- Explicit Cantor embedding `(ℕ → Bool) → ℝ` into `Bad(ℝ)` for any Pell unit with trace `2 u`. -/
noncomputable def quadHardCoreCantor (u : ℕ) (ω : ℕ → Bool) : ℝ :=
  cfReal (quadCantorPQSeq u ω)

theorem quadCantorPQSeq_at_sepPos (u : ℕ) (ω : ℕ → Bool) (r : ℕ) :
    quadCantorPQSeq u ω (quadSepPos u r) = if ω r then 2 * u else 2 * u - 1 := by
  classical
  have hex : ∃ s : ℕ, quadSepPos u s = quadSepPos u r := ⟨r, rfl⟩
  dsimp [quadCantorPQSeq]
  simp only [hex, ↓reduceDIte]
  have heq : Classical.choose hex = r :=
    (quadSepPos_strictMono u).injective (Classical.choose_spec hex)
  rw [heq]

theorem quadCantorPQSeq_zero (u : ℕ) (ω : ℕ → Bool) :
    quadCantorPQSeq u ω 0 = 1 := by
  classical
  have hnot : ¬ ∃ r : ℕ, quadSepPos u r = 0 := by
    rintro ⟨r, hr⟩
    have := (quadSepPos_ge_and_odd u r).1
    omega
  dsimp [quadCantorPQSeq, pellAltPQ]
  simp only [hnot, ↓reduceDIte]

theorem quadCantorPQSeq_between (u : ℕ) (ω : ℕ → Bool) (r : ℕ) {j : ℕ}
    (hj : j < 2 * quadHalfLen u (quadSepPos u r) r - 1) :
    quadCantorPQSeq u ω (quadSepPos u r + 1 + j) = pellAltPQ u j := by
  classical
  have hnot : ¬ ∃ s : ℕ, quadSepPos u s = quadSepPos u r + 1 + j := by
    rintro ⟨s, hs⟩
    rcases le_or_gt s r with hle | hgt
    · have : quadSepPos u s ≤ quadSepPos u r :=
        (quadSepPos_strictMono u).monotone hle
      omega
    · have : quadSepPos u (r + 1) ≤ quadSepPos u s :=
        (quadSepPos_strictMono u).monotone hgt
      dsimp [quadSepPos] at this
      omega
  dsimp [quadCantorPQSeq]
  simp only [hnot, ↓reduceDIte]
  have hodd : quadSepPos u r % 2 = 1 := (quadSepPos_ge_and_odd u r).2.2
  dsimp [pellAltPQ]
  have hmod : (quadSepPos u r + 1 + j) % 2 = j % 2 := by omega
  rw [hmod]

theorem quadCantorPQSeq_bounds {u : ℕ} (hu : 2 ≤ u) (ω : ℕ → Bool) (n : ℕ) :
    1 ≤ quadCantorPQSeq u ω n ∧ quadCantorPQSeq u ω n ≤ 2 * u := by
  classical
  dsimp [quadCantorPQSeq, pellAltPQ]
  split_ifs <;> omega

/-- **Injectivity of the General Quadratic Hard-Core Cantor Map `(ℕ → Bool) ↪ ℝ`**. -/
theorem quadHardCoreCantor_injective {u : ℕ} (hu : 2 ≤ u) :
    Function.Injective (quadHardCoreCantor u) := by
  intro ω₁ ω₂ heq
  have hseq : quadCantorPQSeq u ω₁ = quadCantorPQSeq u ω₂ :=
    cfReal_injective
      (fun n => (quadCantorPQSeq_bounds hu ω₁ n).1)
      (fun n => (quadCantorPQSeq_bounds hu ω₂ n).1) heq
  funext r
  have hr := congrFun hseq (quadSepPos u r)
  rw [quadCantorPQSeq_at_sepPos, quadCantorPQSeq_at_sepPos] at hr
  cases h1 : ω₁ r <;> cases h2 : ω₂ r
  · rfl
  · rw [h1, h2] at hr; dsimp at hr; omega
  · rw [h1, h2] at hr; dsimp at hr; omega
  · rfl

/-- **Uniform `Bad(ℝ)` Membership of `quadHardCoreCantor u ω`**. -/
theorem isBadlyApproxReal_quadHardCoreCantor {u : ℕ} (hu : 2 ≤ u) (ω : ℕ → Bool) :
    (∀ q : ℕ, 1 ≤ q →
      1 / (((2 * u + 1) * (2 * u + 2) : ℕ) : ℝ) ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * quadHardCoreCantor u ω)) ∧
    IsBadlyApproxReal (quadHardCoreCantor u ω) :=
  isBadlyApproxReal_cfReal (b := quadCantorPQSeq u ω) (M := 2 * u)
    (fun n => (quadCantorPQSeq_bounds hu ω n).1)
    (fun n => (quadCantorPQSeq_bounds hu ω n).2)

private lemma two_mul_add_one_le_four_pow (u : ℕ) : 2 * u + 1 ≤ 4 ^ (u + 1) := by
  induction u with
  | zero => norm_num
  | succ m ih =>
      have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega

/-- Stage-`r` rationalized-Möbius dual witness for `(√d, quadHardCoreCantor u ω)` under
`u² - d v² = 1` (`u ≥ 2`, `v ≥ 1`). -/
private lemma exists_quadCantor_stage_witness {d u v : ℕ}
    (hd : ¬ IsSquare d) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hpell : (u : ℤ) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 = 1)
    (ω : ℕ → Bool) (r : ℕ) :
    ∃ U V M_int : ℤ,
      |U| = (v : ℤ) ∧
      (r + 1 : ℤ) ≤ V ∧
      |(U : ℝ)| * |(V : ℝ)| *
        |(U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω - (M_int : ℝ)| ≤
        1 / (4 : ℝ) ^ (r + 2) := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  have hv_le_u : v ≤ u := by
    have hd_int : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
    have hv_int : (1 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
    have hu_int : (2 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    have hlt_sq : (v : ℤ) ^ 2 < (u : ℤ) ^ 2 := by nlinarith
    have hlt : (v : ℤ) < (u : ℤ) := by nlinarith
    exact le_of_lt (by exact_mod_cast hlt)
  let b : ℕ → ℕ := quadCantorPQSeq u ω
  have hb1 : ∀ n, 1 ≤ b n := fun n => (quadCantorPQSeq_bounds hu ω n).1
  have hbM : ∀ n, b n ≤ 2 * u := fun n => (quadCantorPQSeq_bounds hu ω n).2
  let k : ℕ := quadSepPos u r
  have hk_ge1 : 1 ≤ k := (quadSepPos_ge_and_odd u r).1
  have hk_ge_r : r + 1 ≤ k := (quadSepPos_ge_and_odd u r).2.1
  let L : ℕ := quadHalfLen u k r
  have hL_ge4 : 4 ≤ L := by
    dsimp [L, quadHalfLen]
    have : 1 ≤ (u + 1) * (4 * k + 4) := Nat.mul_pos (by omega) (by omega)
    omega
  let p₁ : ℤ := (cfNum b (k + 1) : ℤ)
  let p₀ : ℤ := (cfNum b k : ℤ)
  let q₁ : ℤ := (cfDen b (k + 1) : ℤ)
  let q₀ : ℤ := (cfDen b k : ℤ)
  let U : ℤ := (v : ℤ) * (p₁ * q₀ - p₀ * q₁)
  let V : ℤ := (q₁ - ((u : ℤ) - 1) * q₀) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 * q₀ ^ 2
  let M_int : ℤ :=
    (p₁ - ((u : ℤ) - 1) * p₀) * (q₁ - ((u : ℤ) - 1) * q₀) -
      (d : ℤ) * (v : ℤ) ^ 2 * p₀ * q₀
  have hU_abs : |U| = (v : ℤ) := by
    have hdet : p₁ * q₀ - p₀ * q₁ = (-1 : ℤ) ^ k := cf_det_alternating b k
    dsimp [U]
    rw [hdet, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (Nat.cast_nonneg v)]
  have hdv_eq : (d : ℤ) * (v : ℤ) ^ 2 = (u : ℤ) ^ 2 - 1 := by linarith
  have hV_id : V = q₁ * (q₁ - (2 * (u : ℤ) - 2) * q₀) - (2 * (u : ℤ) - 2) * q₀ ^ 2 := by
    dsimp [V]
    linear_combination -q₀ ^ 2 * hdv_eq
  have hk_pred : (k - 1) + 1 = k := by omega
  let q_prev : ℤ := (cfDen b (k - 1) : ℤ)
  have hq_prev_pos : 1 ≤ q_prev := by
    dsimp [q_prev]; exact_mod_cast (cfDen_pos hb1 (k - 1)).1
  have hq₁_rec : q₁ = (b k : ℤ) * q₀ + q_prev := by
    have hk2 : k + 1 = (k - 1) + 2 := by omega
    dsimp [q₁, q₀, q_prev]
    rw [hk2]
    dsimp [cfDen]
    rw [hk_pred]
  have hq₀_ge_k : (k : ℤ) ≤ q₀ := by
    dsimp [q₀]; exact_mod_cast (cfDen_pos hb1 k).2
  have hq₀_ge1 : (1 : ℤ) ≤ q₀ := le_trans (by omega) hq₀_ge_k
  have hbk_ge : (2 * (u : ℤ) - 1) ≤ (b k : ℤ) := by
    have hbk : b k = if ω r then 2 * u else 2 * u - 1 := quadCantorPQSeq_at_sepPos u ω r
    cases hω : ω r <;> (rw [hω] at hbk; simp at hbk; rw [hbk]; omega)
  have hq₁_ge : (2 * (u : ℤ) - 1) * q₀ ≤ q₁ := by
    rw [hq₁_rec]
    have hmul : (2 * (u : ℤ) - 1) * q₀ ≤ (b k : ℤ) * q₀ :=
      mul_le_mul_of_nonneg_right hbk_ge (by omega)
    linarith
  have hV_lo : q₀ ^ 2 ≤ V := by
    rw [hV_id]
    have hsub_ge : q₀ ≤ q₁ - (2 * (u : ℤ) - 2) * q₀ := by linarith
    have hq₁_ge1 : (1 : ℤ) ≤ q₁ := by
      dsimp [q₁]; exact_mod_cast (cfDen_pos hb1 (k + 1)).1
    have hq₁_nn : 0 ≤ q₁ := by omega
    have hprod_ge : (2 * (u : ℤ) - 1) * q₀ * q₀ ≤ q₁ * (q₁ - (2 * (u : ℤ) - 2) * q₀) := by
      have h1 : (2 * (u : ℤ) - 1) * q₀ * q₀ ≤ q₁ * q₀ :=
        mul_le_mul_of_nonneg_right hq₁_ge (by omega)
      have h2 : q₁ * q₀ ≤ q₁ * (q₁ - (2 * (u : ℤ) - 2) * q₀) :=
        mul_le_mul_of_nonneg_left hsub_ge hq₁_nn
      exact le_trans h1 h2
    have hring : (2 * (u : ℤ) - 1) * q₀ * q₀ - (2 * (u : ℤ) - 2) * q₀ ^ 2 = q₀ ^ 2 := by ring
    linarith
  have hV_ge_r1 : (r + 1 : ℤ) ≤ V := by
    have hsq : q₀ ≤ q₀ ^ 2 := by
      simpa [sq] using le_mul_of_one_le_right (by omega : 0 ≤ q₀) hq₀_ge1
    have hrk : (r + 1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_ge_r
    linarith
  have hq₁_ge1 : (1 : ℤ) ≤ q₁ := by
    dsimp [q₁]; exact_mod_cast (cfDen_pos hb1 (k + 1)).1
  have hV_hi : V ≤ q₁ ^ 2 := by
    rw [hV_id]
    have hu_int : (2 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    have hterm1 : 0 ≤ (2 * (u : ℤ) - 2) * q₁ * q₀ :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hterm2 : 0 ≤ (2 * (u : ℤ) - 2) * q₀ ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg q₀)
    have hexp :
        q₁ * (q₁ - (2 * (u : ℤ) - 2) * q₀) - (2 * (u : ℤ) - 2) * q₀ ^ 2 =
          q₁ ^ 2 - (2 * (u : ℤ) - 2) * q₁ * q₀ - (2 * (u : ℤ) - 2) * q₀ ^ 2 := by ring
    linarith
  let b_star : ℕ → ℕ := fun n => if n ≤ k then b n else pellAltPQ u (n - (k + 1))
  have hb_star1 : ∀ n, 1 ≤ b_star n := by
    intro n; dsimp [b_star]
    split_ifs with hn
    · exact hb1 n
    · exact (pellAltPQ_bounds hu _).1
  have hshift_star : cfShift b_star (k + 1) = pellAltPQ u := by
    funext j
    dsimp [cfShift, b_star]
    have hnot : ¬ (k + 1 + j ≤ k) := by omega
    simp [hnot, show k + 1 + j - (k + 1) = j by omega]
  have hprefix_eq : ∀ n < (k + 1 + 2 * (L - 1)) + 1, b n = b_star n := by
    intro n hn
    dsimp [b_star]
    split_ifs with hle
    · rfl
    ·
      have hj_eq : n = k + 1 + (n - (k + 1)) := by omega
      have hj_lt : n - (k + 1) < 2 * L - 1 := by omega
      conv_lhs => rw [hj_eq]
      exact quadCantorPQSeq_between u ω r hj_lt
  let η : ℝ := 1 - (u : ℝ) + (v : ℝ) * Real.sqrt (d : ℝ)
  have hη_eq : cfReal (pellAltPQ u) = η := cfReal_pellAltPQ hu hv hpell
  have hη_pos : 0 < η := by
    rw [← hη_eq]
    exact (cfReal_pos_and_lt_one (fun n => (pellAltPQ_bounds hu n).1)).1
  let β : ℝ := quadHardCoreCantor u ω
  let β_star : ℝ := cfReal b_star
  have hnum_den_star :
      cfNum b_star k = cfNum b k ∧ cfDen b_star k = cfDen b k ∧
      cfNum b_star (k + 1) = cfNum b (k + 1) ∧ cfDen b_star (k + 1) = cfDen b (k + 1) := by
    have hc0 := cfNum_congr_prefix (b₁ := b_star) (b₂ := b) (n := k)
      (fun j hj => (hprefix_eq j (by omega)).symm)
    have hc1 := cfNum_congr_prefix (b₁ := b_star) (b₂ := b) (n := k + 1)
      (fun j hj => (hprefix_eq j (by omega)).symm)
    exact ⟨hc0.1, hc0.2, hc1.1, hc1.2⟩
  have hβ_star_mob :
      β_star = ((p₁ : ℝ) + η * (p₀ : ℝ)) / ((q₁ : ℝ) + η * (q₀ : ℝ)) := by
    have hm := cfReal_mobius hb_star1 k
    rw [hshift_star, hη_eq, hnum_den_star.1, hnum_den_star.2.1,
      hnum_den_star.2.2.1, hnum_den_star.2.2.2] at hm
    simpa [β_star, p₁, p₀, q₁, q₀] using hm
  have hq₁_pos_real : (0 : ℝ) < (q₁ : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < q₁ by omega)
  have hq₀_pos_real : (0 : ℝ) < (q₀ : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < q₀ by omega)
  have hD_pos : 0 < (q₁ : ℝ) + η * (q₀ : ℝ) := by positivity
  have hV_mul_star :
      (V : ℝ) * β_star = (M_int : ℝ) - (U : ℝ) * Real.sqrt (d : ℝ) := by
    rw [hβ_star_mob, mul_div_assoc', div_eq_iff (ne_of_gt hD_pos)]
    let s : ℝ := Real.sqrt (d : ℝ)
    have hs : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    change (V : ℝ) * ((p₁ : ℝ) + (1 - (u : ℝ) + (v : ℝ) * s) * (p₀ : ℝ)) =
      ((M_int : ℝ) - (U : ℝ) * s) * ((q₁ : ℝ) + (1 - (u : ℝ) + (v : ℝ) * s) * (q₀ : ℝ))
    dsimp [V, M_int, U]
    push_cast
    linear_combination
      ((v : ℝ) ^ 2 * (q₀ : ℝ) *
        (((p₁ : ℝ) - ((u : ℝ) - 1) * (p₀ : ℝ)) * (q₀ : ℝ) -
          (p₀ : ℝ) * ((q₁ : ℝ) - ((u : ℝ) - 1) * (q₀ : ℝ)))) * hs
  have hlin_eq :
      (U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * β - (M_int : ℝ) =
        (V : ℝ) * (β - β_star) := by
    linarith
  have hβ_diff :
      |β - β_star| ≤ 1 / ((q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1)) := by
    let K : ℕ := k + 1 + 2 * (L - 1)
    have hclose := cfReal_prefix_close hb1 hb_star1 (k := K) hprefix_eq
    have hK_eq : cfDen b K = cfDen b_star K ∧ cfDen b (K + 1) = cfDen b_star (K + 1) :=
      ⟨(cfNum_congr_prefix (fun j hj => hprefix_eq j (by omega))).2,
       (cfNum_congr_prefix (fun j hj => hprefix_eq j (by omega))).2⟩
    have hdoub : 2 ^ (L - 1) * cfDen b_star (k + 1) ≤ cfDen b_star K :=
      cfDen_two_step_mul_two hb_star1 (k + 1) (L - 1)
    have hK1_ge : cfDen b_star K ≤ cfDen b_star (K + 1) := cfDen_mono_succ hb_star1 K
    have hden_prod_nat :
        (2 ^ (L - 1) * cfDen b (k + 1)) * (2 ^ (L - 1) * cfDen b (k + 1)) ≤
          cfDen b K * cfDen b (K + 1) := by
      rw [hK_eq.1, hK_eq.2, ← hnum_den_star.2.2.2]
      exact Nat.mul_le_mul hdoub (le_trans hdoub hK1_ge)
    have hden_prod_real :
        (q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1) ≤
          (cfDen b K : ℝ) * (cfDen b (K + 1) : ℝ) := by
      have hcast :
          (((2 ^ (L - 1) * cfDen b (k + 1)) * (2 ^ (L - 1) * cfDen b (k + 1)) : ℕ) : ℝ) ≤
            ((cfDen b K * cfDen b (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast hden_prod_nat
      push_cast at hcast
      have h4 : ((2 : ℝ) ^ (L - 1)) * ((2 : ℝ) ^ (L - 1)) = (4 : ℝ) ^ (L - 1) := by
        rw [← mul_pow]; norm_num
      have hlhs :
          (2 : ℝ) ^ (L - 1) * (cfDen b (k + 1) : ℝ) *
              ((2 : ℝ) ^ (L - 1) * (cfDen b (k + 1) : ℝ)) =
            (q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1) := by
        dsimp [q₁]; push_cast
        calc (2 : ℝ) ^ (L - 1) * (cfDen b (k + 1) : ℝ) *
              ((2 : ℝ) ^ (L - 1) * (cfDen b (k + 1) : ℝ))
            = (cfDen b (k + 1) : ℝ) ^ 2 * ((2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (L - 1)) := by ring
          _ = (cfDen b (k + 1) : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1) := by rw [h4]
      linarith
    have hprod_pos : 0 < (q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1) := by positivity
    exact le_trans hclose (one_div_le_one_div_of_le hprod_pos hden_prod_real)
  have hq₁_pow_le : (q₁ : ℝ) ≤ (4 : ℝ) ^ ((u + 1) * (k + 1)) := by
    have hnat1 : cfDen b (k + 1) ≤ (2 * u + 1) ^ (k + 1) := cfDen_le_pow hbM (k + 1)
    have hnat2 : (2 * u + 1) ^ (k + 1) ≤ (4 ^ (u + 1)) ^ (k + 1) :=
      Nat.pow_le_pow_left (two_mul_add_one_le_four_pow u) (k + 1)
    have hnat3 : cfDen b (k + 1) ≤ 4 ^ ((u + 1) * (k + 1)) := by
      rw [← pow_mul] at hnat2
      exact le_trans hnat1 hnat2
    dsimp [q₁]
    exact_mod_cast hnat3
  have hU_real_le : |(U : ℝ)| ≤ (4 : ℝ) ^ (u + 1) := by
    have hU_eq : |(U : ℝ)| = (v : ℝ) := by exact_mod_cast hU_abs
    have hv_le_pow : v ≤ 4 ^ (u + 1) :=
      le_trans hv_le_u (le_trans (by omega : u ≤ 2 * u + 1) (two_mul_add_one_le_four_pow u))
    rw [hU_eq]
    exact_mod_cast hv_le_pow
  have hV_pos_real : (0 : ℝ) < (V : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < V by omega)
  have hV_real_le : |(V : ℝ)| ≤ (q₁ : ℝ) ^ 2 := by
    rw [abs_of_pos hV_pos_real]
    exact_mod_cast hV_hi
  have hnum_pow : |(U : ℝ)| * (q₁ : ℝ) ^ 2 ≤ (4 : ℝ) ^ ((u + 1) * (4 * k + 4)) := by
    have hq₁_sq : (q₁ : ℝ) ^ 2 ≤ ((4 : ℝ) ^ ((u + 1) * (k + 1))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hq₁_pos_real) hq₁_pow_le 2
    have hexp_le : (u + 1) + (u + 1) * (k + 1) * 2 ≤ (u + 1) * (4 * k + 4) := by
      calc (u + 1) + (u + 1) * (k + 1) * 2
          = (u + 1) * (1 + 2 * k + 2) := by ring
        _ ≤ (u + 1) * (4 * k + 4) := Nat.mul_le_mul_left (u + 1) (by omega)
    calc |(U : ℝ)| * (q₁ : ℝ) ^ 2
        ≤ (4 : ℝ) ^ (u + 1) * ((4 : ℝ) ^ ((u + 1) * (k + 1))) ^ 2 :=
          mul_le_mul hU_real_le hq₁_sq (sq_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ ((u + 1) + (u + 1) * (k + 1) * 2) := by
          rw [← pow_mul, ← pow_add]
      _ ≤ (4 : ℝ) ^ ((u + 1) * (4 * k + 4)) :=
          pow_le_pow_right₀ (by norm_num) hexp_le
  refine ⟨U, V, M_int, hU_abs, hV_ge_r1, ?_⟩
  rw [hlin_eq, abs_mul]
  calc |(U : ℝ)| * |(V : ℝ)| * (|(V : ℝ)| * |β - β_star|)
      = |(U : ℝ)| * |(V : ℝ)| ^ 2 * |β - β_star| := by ring
    _ ≤ |(U : ℝ)| * ((q₁ : ℝ) ^ 2) ^ 2 *
          (1 / ((q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1))) := by
        have hV_sq : |(V : ℝ)| ^ 2 ≤ ((q₁ : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hV_real_le 2
        have hUV_le : |(U : ℝ)| * |(V : ℝ)| ^ 2 ≤ |(U : ℝ)| * ((q₁ : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hV_sq (abs_nonneg _)
        exact mul_le_mul hUV_le hβ_diff (abs_nonneg _) (by positivity)
    _ = (|(U : ℝ)| * (q₁ : ℝ) ^ 2) / (4 : ℝ) ^ (L - 1) := by
        have hq₁_sq_ne : (q₁ : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hq₁_pos_real)
        field_simp [hq₁_sq_ne]
    _ ≤ (4 : ℝ) ^ ((u + 1) * (4 * k + 4)) / (4 : ℝ) ^ (L - 1) :=
        div_le_div_of_nonneg_right hnum_pow (by positivity)
    _ = 1 / (4 : ℝ) ^ (r + 2) := by
        have hL_split : L - 1 = (u + 1) * (4 * k + 4) + (r + 2) := by
          dsimp [L, quadHalfLen]; omega
        rw [hL_split, pow_add]
        have hpow_ne : (4 : ℝ) ^ ((u + 1) * (4 * k + 4)) ≠ 0 := by positivity
        field_simp [hpow_ne]

/-- **`ℚ`-Linear Independence of `{1, √d, quadHardCoreCantor u ω}`** for any Pell unit
`u² - d v² = 1` (`u ≥ 2`, `v ≥ 1`). -/
theorem quadHardCoreCantor_rat_linear_independent {d u v : ℕ}
    (hd : ¬ IsSquare d) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hpell : (u : ℤ) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 = 1)
    (ω : ℕ → Bool) (c₁ c₂ c₃ : ℚ)
    (hrel : (c₁ : ℝ) * Real.sqrt (d : ℝ) +
      (c₂ : ℝ) * quadHardCoreCantor u ω + (c₃ : ℝ) = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    by_cases hc₁ : c₁ = 0
    · subst hc₁
      have hc₃0 : (c₃ : ℝ) = 0 := by simpa using hrel
      exact ⟨rfl, rfl, by exact_mod_cast hc₃0⟩
    · exfalso
      have hc₁_ne : (c₁ : ℝ) ≠ 0 := by exact_mod_cast hc₁
      have hrat : ((-c₃ / c₁ : ℚ) : ℝ) = Real.sqrt (d : ℝ) := by
        rw [Rat.cast_zero, zero_mul, add_zero] at hrel
        push_cast
        rw [div_eq_iff hc₁_ne]
        linarith
      exact irrational_of_isBadlyApproxReal (isBadlyApproxReal_sqrt hd).2 (-c₃ / c₁) hrat
  · exfalso
    let D : ℕ := c₁.den * c₂.den * c₃.den
    have hD_ne_rat : (D : ℚ) ≠ 0 := by
      dsimp [D]; push_cast
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast c₁.den_nz) (by exact_mod_cast c₂.den_nz))
        (by exact_mod_cast c₃.den_nz)
    let A₀ : ℤ := c₁.num * (c₂.den : ℤ) * (c₃.den : ℤ)
    let B₀ : ℤ := c₂.num * (c₁.den : ℤ) * (c₃.den : ℤ)
    let C₀ : ℤ := c₃.num * (c₁.den : ℤ) * (c₂.den : ℤ)
    have hA₀_rat : (A₀ : ℚ) = c₁ * (D : ℚ) := by
      rw [← Rat.num_div_den c₁]; dsimp [A₀, D]; push_cast
      field_simp [show (c₁.den : ℚ) ≠ 0 by exact_mod_cast c₁.den_nz]
    have hB₀_rat : (B₀ : ℚ) = c₂ * (D : ℚ) := by
      rw [← Rat.num_div_den c₂]; dsimp [B₀, D]; push_cast
      field_simp [show (c₂.den : ℚ) ≠ 0 by exact_mod_cast c₂.den_nz]
    have hC₀_rat : (C₀ : ℚ) = c₃ * (D : ℚ) := by
      rw [← Rat.num_div_den c₃]; dsimp [C₀, D]; push_cast
      field_simp [show (c₃.den : ℚ) ≠ 0 by exact_mod_cast c₃.den_nz]
    have hB₀_ne : B₀ ≠ 0 := by
      intro h0
      have : c₂ * (D : ℚ) = 0 := by rw [← hB₀_rat]; exact_mod_cast h0
      exact hc₂ ((mul_eq_zero.mp this).resolve_right hD_ne_rat)
    have hrel_int : (A₀ : ℝ) * Real.sqrt (d : ℝ) +
        (B₀ : ℝ) * quadHardCoreCantor u ω + (C₀ : ℝ) = 0 := by
      have hA_real : (A₀ : ℝ) = (c₁ : ℝ) * (D : ℝ) := by exact_mod_cast hA₀_rat
      have hB_real : (B₀ : ℝ) = (c₂ : ℝ) * (D : ℝ) := by exact_mod_cast hB₀_rat
      have hC_real : (C₀ : ℝ) = (c₃ : ℝ) * (D : ℝ) := by exact_mod_cast hC₀_rat
      rw [hA_real, hB_real, hC_real]
      calc (c₁ : ℝ) * (D : ℝ) * Real.sqrt (d : ℝ) +
            (c₂ : ℝ) * (D : ℝ) * quadHardCoreCantor u ω + (c₃ : ℝ) * (D : ℝ)
          = (D : ℝ) * ((c₁ : ℝ) * Real.sqrt (d : ℝ) +
              (c₂ : ℝ) * quadHardCoreCantor u ω + (c₃ : ℝ)) := by ring
        _ = 0 := by rw [hrel, mul_zero]
    let C_bound : ℝ :=
      ((|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(B₀ : ℝ)|) * (2 * Real.sqrt (d : ℝ) + 1)
    obtain ⟨R, hR_gt⟩ := exists_nat_gt C_bound
    let r : ℕ := max R (B₀.natAbs * v)
    rcases exists_quadCantor_stage_witness hd hu hv hpell ω r with
      ⟨U, V, M_int, hU_abs, hV_ge, hstage⟩
    have hU_ge1_real : (1 : ℝ) ≤ |(U : ℝ)| := by
      have : |(U : ℝ)| = (v : ℝ) := by exact_mod_cast hU_abs
      rw [this]; exact_mod_cast hv
    have hV_pos_int : (1 : ℤ) ≤ V := le_trans (by omega) hV_ge
    have hstage_V :
        |(V : ℝ)| *
          |(U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω - (M_int : ℝ)| ≤
          1 / (4 : ℝ) ^ (r + 2) := by
      have hmul1 :
          |(V : ℝ)| *
            |(U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω - (M_int : ℝ)| ≤
            |(U : ℝ)| * |(V : ℝ)| *
              |(U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω - (M_int : ℝ)| := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hU_ge1_real
      exact le_trans hmul1 hstage
    let Q : ℤ := B₀ * U - A₀ * V
    let P : ℤ := B₀ * M_int + C₀ * V
    have hBU_abs : |B₀ * U| = ((B₀.natAbs * v : ℕ) : ℤ) := by
      rw [abs_mul, hU_abs, Int.abs_eq_natAbs]; push_cast; rfl
    have hV_gt_BU : ((B₀.natAbs * v : ℕ) : ℤ) < V := by
      have hr_ge : B₀.natAbs * v ≤ r := le_max_right R (B₀.natAbs * v)
      have hr_int : ((B₀.natAbs * v : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr_ge
      linarith
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hBU_eq : B₀ * U = A₀ * V := sub_eq_zero.mp hQ0
      by_cases hA0 : A₀ = 0
      · rw [hA0, zero_mul] at hBU_eq
        have : |B₀ * U| = 0 := by rw [hBU_eq, abs_zero]
        rw [hBU_abs] at this
        have hprod0 : B₀.natAbs * v = 0 := by exact_mod_cast this
        rcases Nat.mul_eq_zero.mp hprod0 with hb0 | hv0
        · exact hB₀_ne (Int.natAbs_eq_zero.mp hb0)
        · omega
      · have hA1 : 1 ≤ |A₀| := Int.one_le_abs hA0
        have hAV_ge : V ≤ |A₀ * V| := by
          rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ V)]
          exact le_mul_of_one_le_left (by omega) hA1
        have heq_abs : |B₀ * U| = |A₀ * V| := congrArg abs hBU_eq
        rw [hBU_abs] at heq_abs
        linarith
    have hQ_nat1 : 1 ≤ Q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hQ_ne)
    have hQ_le : |(Q : ℝ)| ≤ (|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(V : ℝ)| := by
      have hV_ge1_real : (1 : ℝ) ≤ |(V : ℝ)| := by
        rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ V by omega))]
        exact_mod_cast hV_pos_int
      have hU_real : |(U : ℝ)| = (v : ℝ) := by exact_mod_cast hU_abs
      dsimp [Q]
      push_cast
      calc |(B₀ : ℝ) * (U : ℝ) - (A₀ : ℝ) * (V : ℝ)|
          ≤ |(B₀ : ℝ) * (U : ℝ)| + |(A₀ : ℝ) * (V : ℝ)| := abs_sub _ _
        _ = |(B₀ : ℝ)| * (v : ℝ) + |(A₀ : ℝ)| * |(V : ℝ)| := by
            rw [abs_mul, hU_real, abs_mul]
        _ ≤ |(B₀ : ℝ)| * (v : ℝ) * |(V : ℝ)| + |(A₀ : ℝ)| * |(V : ℝ)| := by
            have hnn : 0 ≤ |(B₀ : ℝ)| * (v : ℝ) := by positivity
            nlinarith
        _ = (|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(V : ℝ)| := by ring
    let δ : ℝ := (U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω - (M_int : ℝ)
    have hQ_err_eq : (Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ) = (B₀ : ℝ) * δ := by
      have hV_rel : (V : ℝ) * ((A₀ : ℝ) * Real.sqrt (d : ℝ) +
          (B₀ : ℝ) * quadHardCoreCantor u ω + (C₀ : ℝ)) = 0 := by
        rw [hrel_int, mul_zero]
      dsimp [Q, P, δ]
      push_cast
      linarith
    have hbad_d := (isBadlyApproxReal_sqrt hd).1 Q.natAbs hQ_nat1
    have hQ_dist_le :
        (Q.natAbs : ℝ) * nearestIntDist ((Q.natAbs : ℝ) * Real.sqrt (d : ℝ)) ≤
          (|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(B₀ : ℝ)| * (|(V : ℝ)| * |δ|) := by
      have hQ_abs_eq : (Q.natAbs : ℝ) = |(Q : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [nearestIntDist_natAbs_mul, hQ_abs_eq]
      have hle_P : nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ)) ≤
          |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| :=
        nearestIntDist_le_abs_sub_int _ P
      calc |(Q : ℝ)| * nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ))
          ≤ |(Q : ℝ)| * |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| :=
            mul_le_mul_of_nonneg_left hle_P (abs_nonneg _)
        _ = |(Q : ℝ)| * (|(B₀ : ℝ)| * |δ|) := by rw [hQ_err_eq, abs_mul]
        _ ≤ ((|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(V : ℝ)|) * (|(B₀ : ℝ)| * |δ|) :=
            mul_le_mul_of_nonneg_right hQ_le (by positivity)
        _ = (|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(B₀ : ℝ)| * (|(V : ℝ)| * |δ|) := by ring
    have hdenom_pos : 0 < 2 * Real.sqrt (d : ℝ) + 1 := by positivity
    have h1_le : (1 : ℝ) ≤ C_bound / (4 : ℝ) ^ (r + 2) := by
      have hmul_d :
          (1 : ℝ) ≤ (2 * Real.sqrt (d : ℝ) + 1) *
            ((|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(B₀ : ℝ)| * (|(V : ℝ)| * |δ|)) := by
        have hle := le_trans hbad_d hQ_dist_le
        rwa [div_le_iff₀ hdenom_pos, mul_comm] at hle
      calc (1 : ℝ)
          ≤ (2 * Real.sqrt (d : ℝ) + 1) *
              ((|(A₀ : ℝ)| + |(B₀ : ℝ)| * (v : ℝ)) * |(B₀ : ℝ)| * (1 / (4 : ℝ) ^ (r + 2))) :=
            le_trans hmul_d (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hstage_V (by positivity)) (le_of_lt hdenom_pos))
        _ = C_bound / (4 : ℝ) ^ (r + 2) := by dsimp [C_bound]; ring
    have hpow_gt_r : (R : ℝ) < (4 : ℝ) ^ (r + 2) := by
      have hrR : R ≤ r := le_max_left R (B₀.natAbs * v)
      have hnat_lt : R < 4 ^ (r + 2) := by
        have hstep : ∀ t : ℕ, t < 4 ^ (t + 2) := by
          intro t; induction t with
          | zero => norm_num
          | succ s ih => rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]; omega
        exact lt_of_le_of_lt hrR (hstep r)
      exact_mod_cast hnat_lt
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (r + 2) := by positivity
    have hpow_le_C : (4 : ℝ) ^ (r + 2) ≤ C_bound := (one_le_div hpow_pos).mp h1_le
    linarith

/-- **Unconditional Resolution of `LittlewoodPair √d (quadHardCoreCantor u ω)`** for any Pell unit
`u² - d v² = 1` (`u ≥ 2`, `v ≥ 1`): every point of the injective Cantor continuum lies strictly
inside the `ℚ`-independent `Bad(ℝ)²` hard core and satisfies `LittlewoodPair`. -/
theorem quadHardCoreCantor_in_hard_core {d u v : ℕ}
    (hd : ¬ IsSquare d) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hpell : (u : ℤ) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 = 1) :
    Function.Injective (quadHardCoreCantor u) ∧
    (∀ ω : ℕ → Bool,
      IsBadlyApproxReal (Real.sqrt (d : ℝ)) ∧
      IsBadlyApproxReal (quadHardCoreCantor u ω) ∧
      (∀ c₁ c₂ c₃ : ℚ,
        (c₁ : ℝ) * Real.sqrt (d : ℝ) +
          (c₂ : ℝ) * quadHardCoreCantor u ω + (c₃ : ℝ) = 0 →
          c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ∧
      LittlewoodPair (Real.sqrt (d : ℝ)) (quadHardCoreCantor u ω)) := by
  refine ⟨quadHardCoreCantor_injective hu, fun ω => ?_⟩
  refine ⟨(isBadlyApproxReal_sqrt hd).2,
    (isBadlyApproxReal_quadHardCoreCantor hu ω).2,
    quadHardCoreCantor_rat_linear_independent hd hu hv hpell ω, ?_⟩
  rw [littlewoodPair_iff_dualLittlewoodPair]
  intro ε hε N
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / ε)
  let r : ℕ := max N R
  rcases exists_quadCantor_stage_witness hd hu hv hpell ω r with
    ⟨U, V, M_int, hU_abs, hV_ge, hstage⟩
  have hU_ne : U ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hU_abs; omega
  have hV_pos : (1 : ℤ) ≤ V := le_trans (by omega) hV_ge
  have hV_abs_ge_N : N ≤ max U.natAbs V.natAbs := by
    have hNr : N ≤ r := le_max_left N R
    have hV_nat : r + 1 ≤ V.natAbs := by
      have : (r + 1 : ℤ) ≤ (V.natAbs : ℤ) := by
        rw [← Int.abs_eq_natAbs, abs_of_nonneg (by omega)]
        exact hV_ge
      exact_mod_cast this
    exact le_trans (by omega) (le_max_right U.natAbs V.natAbs)
  have hU_ge1 : (1 : ℝ) ≤ |(U : ℝ)| := by
    have : |(U : ℝ)| = (v : ℝ) := by exact_mod_cast hU_abs
    rw [this]; exact_mod_cast hv
  have hV_ge1 : (1 : ℝ) ≤ |(V : ℝ)| := by
    rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ V by omega))]
    exact_mod_cast hV_pos
  refine ⟨U, V, hV_abs_ge_N, Or.inl hU_ne, ?_⟩
  rw [max_eq_left hU_ge1, max_eq_left hV_ge1]
  have hdist :
      nearestIntDist ((U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω) ≤
        |(U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω - (M_int : ℝ)| :=
    nearestIntDist_le_abs_sub_int _ M_int
  have hpow_gt_R : (R : ℝ) < (4 : ℝ) ^ (r + 2) := by
    have hRr : R ≤ r := le_max_right N R
    have hnat_lt : R < 4 ^ (r + 2) := by
      have hstep : ∀ t : ℕ, t < 4 ^ (t + 2) := by
        intro t; induction t with
        | zero => norm_num
        | succ s ih => rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]; omega
      exact lt_of_le_of_lt hRr (hstep r)
    exact_mod_cast hnat_lt
  have h1_div_lt : 1 / (4 : ℝ) ^ (r + 2) < ε := by
    have hR_pos : 0 < (R : ℝ) := lt_trans (div_pos one_pos hε) hR
    calc 1 / (4 : ℝ) ^ (r + 2) < 1 / (R : ℝ) := one_div_lt_one_div_of_lt hR_pos hpow_gt_R
      _ < ε := (one_div_lt hR_pos hε).mpr hR
  calc |(U : ℝ)| * |(V : ℝ)| *
        nearestIntDist ((U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω)
      ≤ |(U : ℝ)| * |(V : ℝ)| *
          |(U : ℝ) * Real.sqrt (d : ℝ) + (V : ℝ) * quadHardCoreCantor u ω - (M_int : ℝ)| :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 1 / (4 : ℝ) ^ (r + 2) := hstage
    _ < ε := h1_div_lt

/-- **Unconditional Hard-Core `Bad(ℝ)²` Cantor Theorem for Every Non-Square `√d`**:
combines `exists_pell_unit_nat` with `quadHardCoreCantor_in_hard_core` so no Pell witness is needed. -/
theorem exists_sqrt_hardCoreBadCantor {d : ℕ} (hd : ¬ IsSquare d) :
    ∃ f : (ℕ → Bool) → ℝ,
      Function.Injective f ∧
      (∀ ω : ℕ → Bool,
        IsBadlyApproxReal (Real.sqrt (d : ℝ)) ∧
        IsBadlyApproxReal (f ω) ∧
        (∀ c₁ c₂ c₃ : ℚ,
          (c₁ : ℝ) * Real.sqrt (d : ℝ) + (c₂ : ℝ) * f ω + (c₃ : ℝ) = 0 →
            c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ∧
        LittlewoodPair (Real.sqrt (d : ℝ)) (f ω)) := by
  obtain ⟨u, v, hu, hv, hpell⟩ := exists_pell_unit_nat hd
  exact ⟨quadHardCoreCantor u, quadHardCoreCantor_in_hard_core hd hu hv hpell⟩

/-- **Concrete Specialization to `√3`** (`2² - 3 · 1² = 1`): explicit injective Cantor continuum
`quadHardCoreCantor 2 : (ℕ → Bool) ↪ ℝ` (`q ‖q β_ω‖ ≥ 1 / 30`) linearly independent of `{1, √3}`
over `ℚ` with unconditional `LittlewoodPair (Real.sqrt 3) (quadHardCoreCantor 2 ω)`. -/
theorem littlewoodPair_sqrt3_hardCoreBadCantor :
    Function.Injective (quadHardCoreCantor 2) ∧
    (∀ ω : ℕ → Bool,
      IsBadlyApproxReal (Real.sqrt 3) ∧
      IsBadlyApproxReal (quadHardCoreCantor 2 ω) ∧
      (∀ c₁ c₂ c₃ : ℚ,
        (c₁ : ℝ) * Real.sqrt 3 + (c₂ : ℝ) * quadHardCoreCantor 2 ω + (c₃ : ℝ) = 0 →
          c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ∧
      LittlewoodPair (Real.sqrt 3) (quadHardCoreCantor 2 ω)) := by
  simpa using quadHardCoreCantor_in_hard_core (d := 3) (u := 2) (v := 1)
    not_isSquare_three (by norm_num) (by norm_num) (by norm_num)

/-- Rational affine invariance of `Bad(ℝ)`: if `x ∈ Bad(ℝ)` and `r ∈ ℚ \ {0}`, `s ∈ ℚ`, then
`r x + s ∈ Bad(ℝ)`. -/
theorem isBadlyApproxReal_rat_affine {x : ℝ} (hx : IsBadlyApproxReal x)
    {r : ℚ} (hr : r ≠ 0) (s : ℚ) :
    IsBadlyApproxReal ((r : ℝ) * x + (s : ℝ)) := by
  rcases hx with ⟨c, hc_pos, hc_bound⟩
  let D : ℕ := r.den * s.den
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.pos_of_ne_zero r.den_nz) (Nat.pos_of_ne_zero s.den_nz)
  have hr_num_ne : r.num ≠ 0 := by
    intro h0
    apply hr
    rw [← Rat.num_div_den r, h0, Int.cast_zero, zero_div]
  let A_nat : ℕ := r.num.natAbs * s.den
  have hA_pos : 1 ≤ A_nat :=
    Nat.mul_pos (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hr_num_ne))
      (Nat.pos_of_ne_zero s.den_nz)
  refine ⟨c / ((D : ℝ) * (A_nat : ℝ)), by positivity, fun q hq => ?_⟩
  let Q : ℕ := q * A_nat
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hq hA_pos
  have hsub_mul :
      nearestIntDist ((Q : ℝ) * x) ≤
        (D : ℝ) * nearestIntDist ((q : ℝ) * ((r : ℝ) * x + (s : ℝ))) := by
    let z : ℝ := (q : ℝ) * ((r : ℝ) * x + (s : ℝ))
    have hD_mul : nearestIntDist ((D : ℝ) * z) ≤ (D : ℝ) * nearestIntDist z := by
      calc nearestIntDist ((D : ℝ) * z)
          ≤ |(D : ℝ) * z - (((D : ℤ) * round z : ℤ) : ℝ)| :=
            nearestIntDist_le_abs_sub_int _ ((D : ℤ) * round z)
        _ = |(D : ℝ) * (z - (round z : ℝ))| := by push_cast; ring_nf
        _ = (D : ℝ) * nearestIntDist z := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]; rfl
    have hDz_eq :
        (D : ℝ) * z =
          (((q : ℤ) * r.num * (s.den : ℤ) : ℤ) : ℝ) * x +
            (((q : ℤ) * s.num * (r.den : ℤ) : ℤ) : ℝ) := by
      have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
        exact_mod_cast (Rat.num_div_den r).symm
      have hs_eq : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := by
        exact_mod_cast (Rat.num_div_den s).symm
      have hr_den_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
      have hs_den_ne : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_nz
      dsimp [D, z]
      rw [hr_eq, hs_eq]
      push_cast
      field_simp [hr_den_ne, hs_den_ne]
    have hshift :
        nearestIntDist ((D : ℝ) * z) = nearestIntDist ((Q : ℝ) * x) := by
      rw [hDz_eq, nearestIntDist_add_int]
      have hQ_natAbs :
          ((q : ℤ) * r.num * (s.den : ℤ)).natAbs = Q := by
        dsimp [Q, A_nat]
        simp [Int.natAbs_mul, mul_assoc]
      rw [← hQ_natAbs, nearestIntDist_natAbs_mul]
    rwa [← hshift]
  have hbad_Q := hc_bound Q hQ_pos
  have hD_pos_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hA_pos_real : (0 : ℝ) < (A_nat : ℝ) := by exact_mod_cast hA_pos
  have hQ_cast : (Q : ℝ) = (q : ℝ) * (A_nat : ℝ) := by dsimp [Q]; push_cast; rfl
  rw [div_le_iff₀ (mul_pos hD_pos_real hA_pos_real)]
  calc c ≤ (Q : ℝ) * nearestIntDist ((Q : ℝ) * x) := hbad_Q
    _ ≤ (Q : ℝ) *
          ((D : ℝ) * nearestIntDist ((q : ℝ) * ((r : ℝ) * x + (s : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsub_mul (Nat.cast_nonneg Q)
    _ = (q : ℝ) * nearestIntDist ((q : ℝ) * ((r : ℝ) * x + (s : ℝ))) *
          ((D : ℝ) * (A_nat : ℝ)) := by rw [hQ_cast]; ring

/-- **Universal Real Quadratic Irrational Hard-Core `Bad(ℝ)²` Cantor Theorem**:
for **every** real quadratic irrational `α ∈ ℝ` (any irrational root of `A α² + B α + C = 0` with
`A, B, C ∈ ℤ` and `A ≠ 0`), `α ∈ Bad(ℝ)` and there exists an explicit injective Cantor continuum
`f : (ℕ → Bool) ↪ Bad(ℝ)` linearly independent of `{1, α}` over `ℚ` such that
`LittlewoodPair α (f ω)` holds unconditionally for all `ω : ℕ → Bool`. -/
theorem exists_quadratic_irrational_hardCoreBadCantor {α : ℝ} {A B C : ℤ}
    (hA : A ≠ 0)
    (hquad : (A : ℝ) * α ^ 2 + (B : ℝ) * α + (C : ℝ) = 0)
    (hirr : ∀ q : ℚ, (q : ℝ) ≠ α) :
    IsBadlyApproxReal α ∧
    ∃ f : (ℕ → Bool) → ℝ,
      Function.Injective f ∧
      (∀ ω : ℕ → Bool,
        IsBadlyApproxReal (f ω) ∧
        (∀ c₁ c₂ c₃ : ℚ,
          (c₁ : ℝ) * α + (c₂ : ℝ) * f ω + (c₃ : ℝ) = 0 →
            c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ∧
        LittlewoodPair α (f ω)) := by
  let Δ : ℤ := B ^ 2 - 4 * A * C
  have hcomp : (2 * (A : ℝ) * α + (B : ℝ)) ^ 2 = (Δ : ℝ) := by
    dsimp [Δ]; push_cast
    linear_combination 4 * (A : ℝ) * hquad
  have hΔ_nn_real : (0 : ℝ) ≤ (Δ : ℝ) := by
    rw [← hcomp]; exact sq_nonneg _
  have hΔ_nn : 0 ≤ Δ := by exact_mod_cast hΔ_nn_real
  let d : ℕ := Δ.toNat
  have hd_cast : (d : ℤ) = Δ := Int.toNat_of_nonneg hΔ_nn
  have hd_real : (d : ℝ) = (Δ : ℝ) := by exact_mod_cast hd_cast
  have hd_nsq : ¬ IsSquare d := by
    rintro ⟨m, hm⟩
    have hm_sq : (2 * (A : ℝ) * α + (B : ℝ)) ^ 2 = ((m : ℕ) : ℝ) ^ 2 := by
      rw [hcomp, ← hd_real, hm]; push_cast; ring
    have hA_ne_real : (2 * (A : ℝ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast hA)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm_sq with hpos | hneg
    · apply hirr (((m : ℚ) - (B : ℚ)) / (2 * (A : ℚ)))
      push_cast
      rw [div_eq_iff hA_ne_real]
      linarith
    · apply hirr ((-((m : ℚ)) - (B : ℚ)) / (2 * (A : ℚ)))
      push_cast
      rw [div_eq_iff hA_ne_real]
      linarith
  have hsqrt_sq : (2 * (A : ℝ) * α + (B : ℝ)) ^ 2 = Real.sqrt (d : ℝ) ^ 2 := by
    rw [hcomp, ← hd_real, Real.sq_sqrt (Nat.cast_nonneg d)]
  have h2A_rat_ne : (2 * (A : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hA)
  have h2A_real_ne : (2 * (A : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hA)
  obtain ⟨r, s, hr_ne, hα_eq⟩ :
      ∃ r s : ℚ, r ≠ 0 ∧ α = (r : ℝ) * Real.sqrt (d : ℝ) + (s : ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt_sq with hpos | hneg
    · refine ⟨1 / (2 * (A : ℚ)), -(B : ℚ) / (2 * (A : ℚ)), one_div_ne_zero h2A_rat_ne, ?_⟩
      push_cast
      field_simp [h2A_real_ne]
      linarith
    · refine ⟨-1 / (2 * (A : ℚ)), -(B : ℚ) / (2 * (A : ℚ)), div_ne_zero (by norm_num) h2A_rat_ne, ?_⟩
      push_cast
      field_simp [h2A_real_ne]
      linarith
  have hα_bad : IsBadlyApproxReal α := by
    rw [hα_eq]
    exact isBadlyApproxReal_rat_affine (isBadlyApproxReal_sqrt hd_nsq).2 hr_ne s
  obtain ⟨f, hf_inj, hf_spec⟩ := exists_sqrt_hardCoreBadCantor hd_nsq
  refine ⟨hα_bad, f, hf_inj, fun ω => ?_⟩
  rcases hf_spec ω with ⟨_, hf_bad, hf_indep, hf_lw⟩
  refine ⟨hf_bad, ?_, ?_⟩
  · intro c₁ c₂ c₃ hrel
    rw [hα_eq] at hrel
    have hrel' :
        ((c₁ * r : ℚ) : ℝ) * Real.sqrt (d : ℝ) +
          (c₂ : ℝ) * f ω + ((c₁ * s + c₃ : ℚ) : ℝ) = 0 := by
      push_cast; linarith
    rcases hf_indep (c₁ * r) c₂ (c₁ * s + c₃) hrel' with ⟨h1, h2, h3⟩
    have hc₁0 : c₁ = 0 := (mul_eq_zero.mp h1).resolve_right hr_ne
    subst hc₁0
    simp at h3
    exact ⟨rfl, h2, h3⟩
  · rw [hα_eq]
    exact littlewoodPair_rat_affine_left hf_lw hr_ne s

/-! ## Section 3: Exact Uncapped Parry–Pisot β-Transformation on `[0, 1)` & Uniform Exponential Cylinder Occupation -/

/-- On `[0, 1)`, `pellPisotDigit d u v ρ` equals the uncapped Parry digit `⌊λ ρ⌋₊`, and
`pellPisotStep d u v` preserves `[0, 1)`. -/
theorem pellPisotStep_mem_Ico_one_and_digit_eq {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    pellPisotDigit d u v ρ = ⌊pellEigen d u v * ρ⌋₊ ∧
    0 ≤ pellPisotStep d u v ρ ∧
    pellPisotStep d u v ρ < 1 := by
  have hlam2 : 2 < pellEigen d u v := two_lt_pellEigen hd hu hv
  have hlam_pos : 0 < pellEigen d u v := by linarith
  have hprod_nn : 0 ≤ pellEigen d u v * ρ := mul_nonneg (le_of_lt hlam_pos) hρ0
  have hprod_lt : pellEigen d u v * ρ < pellEigen d u v := by
    calc pellEigen d u v * ρ < pellEigen d u v * 1 :=
          mul_lt_mul_of_pos_left hρ1 hlam_pos
      _ = pellEigen d u v := mul_one _
  have hfloor_le : ⌊pellEigen d u v * ρ⌋₊ ≤ pellPisotMaxDigit d u v :=
    Nat.floor_mono (le_of_lt hprod_lt)
  have hdig : pellPisotDigit d u v ρ = ⌊pellEigen d u v * ρ⌋₊ :=
    min_eq_right hfloor_le
  refine ⟨hdig, ?_, ?_⟩
  · dsimp [pellPisotStep]
    rw [hdig]
    linarith [Nat.floor_le hprod_nn]
  · dsimp [pellPisotStep]
    rw [hdig]
    have hlt : pellEigen d u v * ρ < (⌊pellEigen d u v * ρ⌋₊ : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (pellEigen d u v * ρ)
    linarith

/-- For every `γ ∈ [0, 1)` and every `k ∈ ℕ`, `pellPisotRem d u v γ k ∈ [0, 1)` and its greedy
digit coincides with Parry's uncapped β-transformation digit `⌊λ T_λ^k(γ)⌋₊`. -/
theorem pellPisotRem_mem_Ico_one {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : ℕ) :
    0 ≤ pellPisotRem d u v γ k ∧
    pellPisotRem d u v γ k < 1 ∧
    pellPisotDigit d u v (pellPisotRem d u v γ k) =
      ⌊pellEigen d u v * pellPisotRem d u v γ k⌋₊ := by
  induction k with
  | zero =>
      dsimp [pellPisotRem]
      exact ⟨hγ0, hγ1, (pellPisotStep_mem_Ico_one_and_digit_eq hd hu hv hγ0 hγ1).1⟩
  | succ m ih =>
      dsimp [pellPisotRem]
      have hstep := pellPisotStep_mem_Ico_one_and_digit_eq hd hu hv ih.1 ih.2.1
      have hnext := pellPisotStep_mem_Ico_one_and_digit_eq hd hu hv hstep.2.1 hstep.2.2
      exact ⟨hstep.2.1, hstep.2.2, hnext.1⟩

/-- Length-`L` Parry–Pisot digit word `(d_k, d_{k+1}, …, d_{k+L-1}) : Fin L → ℕ` of `γ` at step `k`. -/
noncomputable def pellPisotWord (d : ℕ) (u v : ℤ) (γ : ℝ) (k L : ℕ) : Fin L → ℕ :=
  fun j => pellPisotDigit d u v (pellPisotRem d u v γ (k + j.val))

/-- Exact `λ^L` affine expansion along any shared length-`L` Parry–Pisot digit block. -/
theorem pellPisotRem_same_word_sub_eq (d : ℕ) (u v : ℤ) (γ₁ γ₂ : ℝ) (k L : ℕ)
    (hword : pellPisotWord d u v γ₁ k L = pellPisotWord d u v γ₂ k L) :
    pellPisotRem d u v γ₁ (k + L) - pellPisotRem d u v γ₂ (k + L) =
      (pellEigen d u v) ^ L * (pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k) := by
  induction L with
  | zero => simp
  | succ m ih =>
      have hprev : pellPisotWord d u v γ₁ k m = pellPisotWord d u v γ₂ k m := by
        funext j
        exact congrFun hword ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hdig :
          pellPisotDigit d u v (pellPisotRem d u v γ₁ (k + m)) =
            pellPisotDigit d u v (pellPisotRem d u v γ₂ (k + m)) :=
        congrFun hword ⟨m, Nat.lt_succ_self m⟩
      have hidx : k + (m + 1) = (k + m) + 1 := by omega
      rw [hidx]
      dsimp [pellPisotRem, pellPisotStep]
      rw [hdig]
      have hsub :
          (pellEigen d u v * pellPisotRem d u v γ₁ (k + m) -
              (pellPisotDigit d u v (pellPisotRem d u v γ₂ (k + m)) : ℝ)) -
            (pellEigen d u v * pellPisotRem d u v γ₂ (k + m) -
              (pellPisotDigit d u v (pellPisotRem d u v γ₂ (k + m)) : ℝ)) =
            pellEigen d u v *
              (pellPisotRem d u v γ₁ (k + m) - pellPisotRem d u v γ₂ (k + m)) := by ring
      rw [hsub, ih hprev, pow_succ']
      ring

/-- **Strict `< λ̄^L` Contraction on Any Shared Length-`L` Parry–Pisot Digit Cylinder on `[0, 1)`**. -/
theorem pellPisotRem_same_word_sub_lt {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {γ₁ γ₂ : ℝ} (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ < 1)
    (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ < 1) (k L : ℕ)
    (hword : pellPisotWord d u v γ₁ k L = pellPisotWord d u v γ₂ k L) :
    |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| < (pellConj d u v) ^ L := by
  have hr₁ := pellPisotRem_mem_Ico_one hd hu hv hγ₁0 hγ₁1 (k + L)
  have hr₂ := pellPisotRem_mem_Ico_one hd hu hv hγ₂0 hγ₂1 (k + L)
  have hdiff_lt1 :
      |pellPisotRem d u v γ₁ (k + L) - pellPisotRem d u v γ₂ (k + L)| < 1 :=
    abs_lt.mpr ⟨by linarith [hr₁.1, hr₂.2.1], by linarith [hr₁.2.1, hr₂.1]⟩
  have hexp := pellPisotRem_same_word_sub_eq d u v γ₁ γ₂ k L hword
  have hlam_pos : 0 < pellEigen d u v := lt_trans (by norm_num) (two_lt_pellEigen hd hu hv)
  have hconj_pos : 0 < pellConj d u v := (pellConj_pos_and_lt_half hd hu hv hpell).1
  have hinv_pow : (pellConj d u v) ^ L * (pellEigen d u v) ^ L = 1 := by
    rw [← mul_pow, mul_comm, pellEigen_mul_pellConj hpell, one_pow]
  have habs_eq :
      |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| =
        (pellConj d u v) ^ L *
          |pellPisotRem d u v γ₁ (k + L) - pellPisotRem d u v γ₂ (k + L)| := by
    rw [hexp, abs_mul, abs_of_pos (pow_pos hlam_pos L), ← mul_assoc, hinv_pow, one_mul]
  rw [habs_eq]
  simpa using mul_lt_mul_of_pos_left hdiff_lt1 (pow_pos hconj_pos L)

/-- **Common Parry–Pisot Block Criterion for `LittlewoodPair √d β`**:
if `{w₁ β}` and `{w₂ β}` share length-`L` base-`λ` Parry–Pisot digit blocks at arbitrary steps `k`
with `|w₁ - w₂| · λ̄^L → 0`, then `LittlewoodPair √d β` holds unconditionally. -/
theorem littlewoodPair_sqrt_of_pisot_common_blocks {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - (d : ℤ) * v ^ 2 = 1) {β : ℝ}
    (hblocks : ∀ δ > 0, ∃ w₁ w₂ : ℤ, ∃ k L : ℕ,
      w₁ ≠ w₂ ∧
      pellPisotWord d u v (Int.fract ((w₁ : ℝ) * β)) k L =
        pellPisotWord d u v (Int.fract ((w₂ : ℝ) * β)) k L ∧
      |(w₁ : ℝ) - (w₂ : ℝ)| * (pellConj d u v) ^ L ≤ δ) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  refine littlewoodPair_sqrt_of_pisot_weighted_gap hd hu hv hpell (fun δ hδ => ?_)
  obtain ⟨w₁, w₂, k, L, hw_ne, hword, hbound⟩ := hblocks δ hδ
  have hw_pos : 0 < |(w₁ : ℝ) - (w₂ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hw_ne))
  have hlt := pellPisotRem_same_word_sub_lt hd hu hv hpell
    (Int.fract_nonneg ((w₁ : ℝ) * β)) (Int.fract_lt_one ((w₁ : ℝ) * β))
    (Int.fract_nonneg ((w₂ : ℝ) * β)) (Int.fract_lt_one ((w₂ : ℝ) * β)) k L hword
  exact ⟨w₁, w₂, k, hw_ne, lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hw_pos) hbound⟩

/-- **Uniform Logarithmic Common-Block Obstruction for Putative Counterexamples `(√d, β)`**:
if `¬ LittlewoodPair √d β`, there exists `η₀ > 0` such that `{w₁ β}` and `{w₂ β}` (`w₁ ≠ w₂`) can
never share `L` consecutive Parry–Pisot digits starting at any step `k` unless
`η₀ · λ^L < |w₁ - w₂|`. -/
theorem pisot_forbidden_common_blocks_of_not_littlewoodPair {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - (d : ℤ) * v ^ 2 = 1) {β : ℝ}
    (hnot : ¬ LittlewoodPair (Real.sqrt (d : ℝ)) β) :
    ∃ η₀ > 0, ∀ w₁ w₂ : ℤ, ∀ k L : ℕ,
      w₁ ≠ w₂ →
      pellPisotWord d u v (Int.fract ((w₁ : ℝ) * β)) k L =
        pellPisotWord d u v (Int.fract ((w₂ : ℝ) * β)) k L →
      η₀ * (pellEigen d u v) ^ L < |(w₁ : ℝ) - (w₂ : ℝ)| := by
  obtain ⟨η₀, hη₀_pos, hsep⟩ :=
    pisot_multiples_uniform_separation_of_not_littlewoodPair hd hu hv hpell hnot
  refine ⟨η₀, hη₀_pos, fun w₁ w₂ k L hw_ne hword => ?_⟩
  have hw_pos : 0 < |(w₁ : ℝ) - (w₂ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hw_ne))
  have hlo := hsep w₁ w₂ k hw_ne
  have hhi := pellPisotRem_same_word_sub_lt hd hu hv hpell
    (Int.fract_nonneg ((w₁ : ℝ) * β)) (Int.fract_lt_one ((w₁ : ℝ) * β))
    (Int.fract_nonneg ((w₂ : ℝ) * β)) (Int.fract_lt_one ((w₂ : ℝ) * β)) k L hword
  have hdiv_lt : η₀ / |(w₁ : ℝ) - (w₂ : ℝ)| < (pellConj d u v) ^ L := lt_of_le_of_lt hlo hhi
  have hmul1 : η₀ < (pellConj d u v) ^ L * |(w₁ : ℝ) - (w₂ : ℝ)| :=
    (div_lt_iff₀ hw_pos).mp hdiv_lt
  have hlam_pos : 0 < (pellEigen d u v) ^ L :=
    pow_pos (lt_trans (by norm_num) (two_lt_pellEigen hd hu hv)) L
  have hinv_pow : (pellEigen d u v) ^ L * (pellConj d u v) ^ L = 1 := by
    rw [← mul_pow, pellEigen_mul_pellConj hpell, one_pow]
  calc η₀ * (pellEigen d u v) ^ L
      = (pellEigen d u v) ^ L * η₀ := mul_comm _ _
    _ < (pellEigen d u v) ^ L * ((pellConj d u v) ^ L * |(w₁ : ℝ) - (w₂ : ℝ)|) :=
        mul_lt_mul_of_pos_left hmul1 hlam_pos
    _ = ((pellEigen d u v) ^ L * (pellConj d u v) ^ L) * |(w₁ : ℝ) - (w₂ : ℝ)| := by ring
    _ = |(w₁ : ℝ) - (w₂ : ℝ)| := by rw [hinv_pow, one_mul]

/-- **Uniform Maximal-Rate Exponential Cylinder Occupation (`⌊η₀ λ^L⌋₊ + 1 > η₀ λ^L`)**:
for any putative counterexample `(√d, β)`, at **every** iterate `k ∈ ℕ` and **every** block length
`L ∈ ℕ`, the first `⌊η₀ λ^L⌋₊ + 1` multiples `{0, {β}, {2 β}, …, {⌊η₀ λ^L⌋₊ β}}` realize pairwise
distinct length-`L` Parry–Pisot digit words (occupying `> η₀ λ^L` distinct cylinders). -/
theorem pisot_distinct_word_card_lower_bound_of_not_littlewoodPair {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - (d : ℤ) * v ^ 2 = 1) {β : ℝ}
    (hnot : ¬ LittlewoodPair (Real.sqrt (d : ℝ)) β) :
    ∃ η₀ > 0, ∀ k L : ℕ,
      let W : ℕ := ⌊η₀ * (pellEigen d u v) ^ L⌋₊
      let words : Finset (Fin L → ℕ) :=
        (Finset.range (W + 1)).image
          (fun w : ℕ => pellPisotWord d u v (Int.fract ((w : ℝ) * β)) k L)
      words.card = W + 1 ∧
      η₀ * (pellEigen d u v) ^ L < (words.card : ℝ) := by
  obtain ⟨η₀, hη₀_pos, hforbid⟩ :=
    pisot_forbidden_common_blocks_of_not_littlewoodPair hd hu hv hpell hnot
  refine ⟨η₀, hη₀_pos, fun k L => ?_⟩
  let W : ℕ := ⌊η₀ * (pellEigen d u v) ^ L⌋₊
  have hlam_pow_pos : 0 < (pellEigen d u v) ^ L :=
    pow_pos (lt_trans (by norm_num) (two_lt_pellEigen hd hu hv)) L
  have hW_le : (W : ℝ) ≤ η₀ * (pellEigen d u v) ^ L :=
    Nat.floor_le (le_of_lt (mul_pos hη₀_pos hlam_pow_pos))
  let wordOf : ℕ → (Fin L → ℕ) :=
    fun w => pellPisotWord d u v (Int.fract ((w : ℝ) * β)) k L
  have hinj : Set.InjOn wordOf ↑(Finset.range (W + 1)) := by
    intro w₁ hw₁ w₂ hw₂ hweq
    by_contra hne
    have hw₁_le : w₁ ≤ W := by
      have : w₁ < W + 1 := Finset.mem_range.mp hw₁
      omega
    have hw₂_le : w₂ ≤ W := by
      have : w₂ < W + 1 := Finset.mem_range.mp hw₂
      omega
    have hint_ne : (w₁ : ℤ) ≠ (w₂ : ℤ) := by exact_mod_cast hne
    have hword_int :
        pellPisotWord d u v (Int.fract (((w₁ : ℤ) : ℝ) * β)) k L =
          pellPisotWord d u v (Int.fract (((w₂ : ℤ) : ℝ) * β)) k L := by
      simpa [wordOf] using hweq
    have hgt := hforbid (w₁ : ℤ) (w₂ : ℤ) k L hint_ne hword_int
    have hdiff_le : |((w₁ : ℤ) : ℝ) - ((w₂ : ℤ) : ℝ)| ≤ (W : ℝ) := by
      have hw₁_r : (w₁ : ℝ) ≤ (W : ℝ) := by exact_mod_cast hw₁_le
      have hw₂_r : (w₂ : ℝ) ≤ (W : ℝ) := by exact_mod_cast hw₂_le
      have hw₁_nn : (0 : ℝ) ≤ (w₁ : ℝ) := Nat.cast_nonneg w₁
      have hw₂_nn : (0 : ℝ) ≤ (w₂ : ℝ) := Nat.cast_nonneg w₂
      push_cast
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcard : ((Finset.range (W + 1)).image wordOf).card = W + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hcard, ?_⟩
  rw [hcard]
  simpa [W, Nat.cast_add, Nat.cast_one] using
    Nat.lt_floor_add_one (η₀ * (pellEigen d u v) ^ L)

/-- **Unconditional `(u, v)`-Free Parry–Pisot Exponential Cylinder Growth Theorem**:
uses `exists_pell_unit` so only `¬ IsSquare d` and `¬ LittlewoodPair √d β` are assumed. -/
theorem exists_pell_parry_cylinder_growth_of_not_littlewoodPair {d : ℕ} (hd : ¬ IsSquare d)
    {β : ℝ} (hnot : ¬ LittlewoodPair (Real.sqrt (d : ℝ)) β) :
    ∃ u v : ℤ, ∃ η₀ : ℝ,
      2 ≤ u ∧ 1 ≤ v ∧ u ^ 2 - (d : ℤ) * v ^ 2 = 1 ∧ 0 < η₀ ∧
      ∀ k L : ℕ,
        η₀ * (pellEigen d u v) ^ L <
          (((Finset.range (⌊η₀ * (pellEigen d u v) ^ L⌋₊ + 1)).image
            (fun w : ℕ => pellPisotWord d u v (Int.fract ((w : ℝ) * β)) k L)).card : ℝ) := by
  obtain ⟨u, v, hu2, hv1, hpell⟩ := exists_pell_unit hd
  obtain ⟨η₀, hη₀_pos, hgrowth⟩ :=
    pisot_distinct_word_card_lower_bound_of_not_littlewoodPair hd (by omega) hv1 hpell hnot
  exact ⟨u, v, η₀, hu2, hv1, hpell, hη₀_pos, fun k L => (hgrowth k L).2⟩

/-- **Concrete `(√2, √3)` Base-`(3 + 2 √2)` Parry–Pisot Exponential Cylinder Growth Obstruction**:
if `¬ LittlewoodPair √2 √3`, there exists `η₀ > 0` such that at **every** iterate `k ∈ ℕ` and
**every** block length `L ∈ ℕ`, `{0, {√3}, {2 √3}, …, {⌊η₀ (3 + 2 √2)^L⌋₊ √3}}` occupy strictly
more than `η₀ (3 + 2 √2)^L` pairwise distinct length-`L` Parry–Pisot digit cylinders. -/
theorem sqrt2_sqrt3_parry_cylinder_growth_of_not_littlewoodPair
    (hnot : ¬ LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)) :
    ∃ η₀ > 0, ∀ k L : ℕ,
      let W : ℕ := ⌊η₀ * (pellEigen 2 3 2) ^ L⌋₊
      let words : Finset (Fin L → ℕ) :=
        (Finset.range (W + 1)).image
          (fun w : ℕ => pellPisotWord 2 3 2 (Int.fract ((w : ℝ) * Real.sqrt 3)) k L)
      words.card = W + 1 ∧
      η₀ * (pellEigen 2 3 2) ^ L < (words.card : ℝ) := by
  simpa using pisot_distinct_word_card_lower_bound_of_not_littlewoodPair
    (d := 2) (u := 3) (v := 2) (β := Real.sqrt 3)
    not_isSquare_two (by norm_num) (by norm_num) (by norm_num) hnot

end TruthMines.LittlewoodConjecture
