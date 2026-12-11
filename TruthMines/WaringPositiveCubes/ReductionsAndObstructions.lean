import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import TruthMines.WaringPositiveCubes.PolynomialDigitEngine

/-!
# Strict Non-Weakening Reductions and Machine-Checked Literature Obstructions for Six Positive Cubes

This module advances Waring's problem for six positive cubes (`G(3) ≤ 6`) and Jacobi's 1851
six-cubes conjecture (`∀ N > 8042, IsSumOfCubes 6 N`) along two complementary directions:

1. **Strict Non-Weakening Reductions**:
   * `jacobi_six_cubes_iff_not_dvd_cube` and unconditional **`jacobi_six_cubes_iff_not_dvd_eight`**:
     combining multiplicative cube scaling with our pure-kernel base window `[8043, 64336]`
     (`64336 = 8 * 8042`), `JacobiSixCubesConjecture` is unconditionally equivalent (`↔`) to
     proving six-cube representability strictly on integers `u > 8042` not divisible by `8`.
   * `isCubeSurjectiveMod_prime_of_mod_three_eq_two`, `isCubeSurjectiveMod_mul_of_coprime`, and
     **`waring_six_cubes_of_five_cubes_on_multiples`**: cubes surject onto `ℤ/Mℤ` for every
     modulus `M` built from `2`, `3`, and arbitrary coprime products of primes `p ≡ 2 (mod 3)`,
     reducing `WaringSixCubesConjecture` (`G(3) ≤ 6`) to five-cube representability on multiples of
     `M` of arbitrarily small positive density `1/M` (with explicit threshold `N₁ + (M - 1)^3`).

2. **Four Machine-Checked Literature Obstructions**:
   * **Paired-Cube Common-Divisor Collapse Obstruction (`symmetric_paired_six_cube_prime_obstruction`)**:
     any three-pair six-cube decomposition `N = ∑_{j=0}^2 (aⱼ^3 + bⱼ^3)` whose pair sums `aⱼ + bⱼ`
     share a common divisor `m ≥ 2` forces `m ∣ N`, excluding every prime `N > m`. In Siksek's
     Lemma 2.1 (`arXiv:1505.00647`, eq. (4)), `N = (2t)^3 + ∑ ((r + 1 + xⱼ)^3 + (r - xⱼ)^3)` has odd
     pair sums `2r + 1` (and `N ≡ 8 t^3 (mod 6r + 3)`), so dropping `(2t)^3` forces `m = 2r + 1`
     (indeed `6r + 3`) to divide `N`, excluding primes `N > 2r + 1` (and `N > 6r + 3`); the parity
     specialization `m = 2` (excluding odd primes `N ≥ 3`) applies specifically to decompositions
     that require even pair sums `aⱼ + bⱼ = 2 uⱼ` (such as `(uⱼ + vⱼ)^3 + (uⱼ - vⱼ)^3`).
   * **Bertault–Ramaré–Zimmermann / DHL Equal-Sum Two-Pair Quadratic Obstruction
     (`two_pair_common_sum_quadratic_obstruction`)**: in the equal-sum two-pair identity
     `4 (a₁^3 + b₁^3 + a₂^3 + b₂^3) = s (2 s^2 + 3 ((a₁ - b₁)^2 + (a₂ - b₂)^2))`, every prime
     `q ≡ 3 (mod 4)` dividing `(a₁ - b₁)^2 + (a₂ - b₂)^2` divides both differences and hence enters
     to square `q^2`, strictly blocking every candidate `(a₃, b₃, s)` whose reduced cofactor carries
     a first-power prime factor `q ≡ 3 (mod 4)`.
   * **Deshouillers–Hennecart–Landreau 24-Digit Ascent and `dhlFiveCubeUpper` Window Ceiling
     (`deshouillers_seeded_six_cubes_to_227062667137579367113368` and
     `deshouillers_modular_ascent_ceiling_obstruction`)**: derives from the rounded four- and
     five-cube sub-intervals in `DeshouillersPublishedTables` (with class-0 lower cutoff
     `400000005`) the nine five-cube windows `[1290741, dhlFiveCubeUpper r]`, contiguous six-cube
     coverage across `[1290741, 227062667137579367113368]`, and the exact universal `∀ k : ℕ`
     single-cube shift failure relative to those nine `dhlFiveCubeUpper` windows at
     `N_* = 227062667137579367113369 ≡ 1 (mod 9)`.
   * **Wooley Circle-Method Exceptional-Set Pigeonhole Obstruction
     (`wooley_exceptional_set_counting_obstruction`)**: proves exact rational barriers showing that
     both at Wooley's world-record saving (`Acta Arith.` 170 (2015), `arXiv:1502.01944`,
     `τ = (2/7)(1/4 - 0.24871567)`) and uniformly across all `τ ≤ 1/14`, the 6-, 5-, and 4-cube
     exceptional-set exponents `3/7 - 2τ`, `5/7 - τ`, and `37/42 - τ` strictly exceed the 0-, 1-,
     and 2-cube pigeonhole shift thresholds `0`, `1/3`, and `2/3`.
-/

set_option autoImplicit false

namespace TruthMines.WaringPositiveCubes

/-! ## 1. Strict Non-Weakening Cube-Scaling Reductions for Jacobi's Six-Cubes Conjecture -/

/-- General `c^3`-descent equivalence: once `(8042, 8042 * c^3]` is covered by six cubes for some
`c ≥ 2`, `JacobiSixCubesConjecture` holds if and only if it holds on integers `u > 8042` not
divisible by `c^3`. -/
theorem jacobi_six_cubes_iff_not_dvd_cube {c : ℕ} (hc : 2 ≤ c)
    (hbase : ∀ n : ℕ, 8042 < n → n ≤ 8042 * c ^ 3 → IsSumOfCubes 6 n) :
    JacobiSixCubesConjecture ↔ ∀ u : ℕ, 8042 < u → ¬ (c ^ 3 ∣ u) → IsSumOfCubes 6 u := by
  constructor
  · intro h u hu _hndvd
    exact h u hu
  · intro hprim N
    induction N using Nat.strong_induction_on with
    | h N ih =>
        intro hN
        rcases le_or_gt N (8042 * c ^ 3) with hle | hgt
        · exact hbase N hN hle
        · by_cases hdvd : c ^ 3 ∣ N
          · rcases hdvd with ⟨m, rfl⟩
            have hc3 : 8 ≤ c ^ 3 := by
              have := Nat.pow_le_pow_left hc 3
              omega
            have hm_gt : 8042 < m := by
              by_contra hle_m
              have hmul : c ^ 3 * m ≤ c ^ 3 * 8042 := Nat.mul_le_mul_left (c ^ 3) (by omega)
              omega
            have hm_lt : m < c ^ 3 * m := by
              have h1 : 1 * m < 8 * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              have h2 : 8 * m ≤ c ^ 3 * m := Nat.mul_le_mul_right m hc3
              omega
            exact isSumOfCubes_mul_cube (ih m hm_lt hm_gt) c
          · exact hprim N hN hdvd

/-- **Unconditional Non-Multiple-of-8 Equivalence for Jacobi's Six-Cubes Conjecture**:
By pure-kernel certification of `[8043, 64336]` (`64336 = 8042 * 2^3`), every integer `N > 8042`
is a sum of at most six positive cubes if and only if every integer `u > 8042` with `8 ∤ u` is a
sum of at most six positive cubes. -/
theorem jacobi_six_cubes_iff_not_dvd_eight :
    JacobiSixCubesConjecture ↔ ∀ u : ℕ, 8042 < u → ¬ (8 ∣ u) → IsSumOfCubes 6 u := by
  simpa using jacobi_six_cubes_iff_not_dvd_cube (c := 2) (by norm_num)
    (fun n hlo hhi => isSumOfCubes_six_8043_to_64336 n (by omega) (by norm_num at hhi; exact hhi))

/-! ## 2. Cube-Surjective Moduli and Sparse Five-Cube Multiples Reduction for `G(3) ≤ 6` -/

/-- `IsCubeSurjectiveMod M` means `M ≥ 1` and cubes `r^3` (`0 ≤ r < M`) hit every residue class
modulo `M`. -/
def IsCubeSurjectiveMod (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ a : ℕ, ∃ r < M, r ^ 3 % M = a % M

theorem isCubeSurjectiveMod_one : IsCubeSurjectiveMod 1 :=
  ⟨le_rfl, fun _a => ⟨0, Nat.zero_lt_one, by omega⟩⟩

theorem isCubeSurjectiveMod_two : IsCubeSurjectiveMod 2 := by
  refine ⟨by norm_num, fun a => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · exact ⟨0, by norm_num, by omega⟩
  · exact ⟨1, by norm_num, by omega⟩

theorem isCubeSurjectiveMod_three : IsCubeSurjectiveMod 3 := by
  refine ⟨by norm_num, fun a => ?_⟩
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · exact ⟨0, by norm_num, by omega⟩
  · exact ⟨1, by norm_num, by omega⟩
  · exact ⟨2, by norm_num, by omega⟩

/-- Every prime `p ≡ 2 (mod 3)` (including `p = 2, 5, 11, 17, 23, 29, …`) is cube-surjective
modulo `p`, witnessed explicitly by `r = (a % p)^((2p - 1)/3) mod p`. -/
theorem isCubeSurjectiveMod_prime_of_mod_three_eq_two {p : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 3 = 2) :
    IsCubeSurjectiveMod p := by
  have hp_pos : 1 ≤ p := Nat.one_le_of_lt hp.one_lt
  refine ⟨hp_pos, fun a => ?_⟩
  let e : ℕ := (2 * p - 1) / 3
  have he : e * 3 = (p - 1) * 2 + 1 := by dsimp [e]; omega
  let b : ℕ := a % p
  let r : ℕ := (b ^ e) % p
  refine ⟨r, Nat.mod_lt _ (by omega), ?_⟩
  have hr_cube : r ^ 3 ≡ b ^ (e * 3) [MOD p] := by
    have h1 : r ≡ b ^ e [MOD p] := Nat.mod_modEq (b ^ e) p
    simpa [← pow_mul] using h1.pow 3
  by_cases hb0 : b = 0
  · have hexp_ne : e * 3 ≠ 0 := by omega
    have hzero : b ^ (e * 3) = 0 := by rw [hb0, zero_pow hexp_ne]
    rw [hzero] at hr_cube
    change r ^ 3 % p = 0 % p at hr_cube
    rw [Nat.zero_mod] at hr_cube
    dsimp [b] at hb0
    omega
  · have hb_lt : b < p := Nat.mod_lt a (by omega)
    have hndvd : ¬ (p ∣ b) := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb_lt
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hflt : b ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    have hflt2 : b ^ ((p - 1) * 2) ≡ 1 [MOD p] := by
      simpa [← pow_mul] using hflt.pow 2
    have hflt3 : b ^ ((p - 1) * 2 + 1) ≡ b [MOD p] := by
      rw [pow_succ]
      simpa using hflt2.mul_right b
    rw [← he] at hflt3
    have hfin : r ^ 3 ≡ b [MOD p] := hr_cube.trans hflt3
    change r ^ 3 % p = b % p at hfin
    rw [hfin]
    dsimp [b]
    exact Nat.mod_mod a p

/-- Chinese Remainder Theorem closure: coprime cube-surjective moduli multiply to a
cube-surjective modulus. -/
theorem isCubeSurjectiveMod_mul_of_coprime {M₁ M₂ : ℕ}
    (h1 : IsCubeSurjectiveMod M₁) (h2 : IsCubeSurjectiveMod M₂) (hcop : Nat.Coprime M₁ M₂) :
    IsCubeSurjectiveMod (M₁ * M₂) := by
  have hM1_ne : M₁ ≠ 0 := by have := h1.1; omega
  have hM2_ne : M₂ ≠ 0 := by have := h2.1; omega
  refine ⟨Nat.mul_pos h1.1 h2.1, fun a => ?_⟩
  rcases h1.2 a with ⟨r₁, _hr₁_lt, hr₁_eq⟩
  rcases h2.2 a with ⟨r₂, _hr₂_lt, hr₂_eq⟩
  let cr := Nat.chineseRemainder hcop r₁ r₂
  refine ⟨cr.val, Nat.chineseRemainder_lt_mul hcop r₁ r₂ hM1_ne hM2_ne, ?_⟩
  have hc1 : cr.val ^ 3 ≡ a [MOD M₁] := (cr.prop.1.pow 3).trans hr₁_eq
  have hc2 : cr.val ^ 3 ≡ a [MOD M₂] := (cr.prop.2.pow 3).trans hr₂_eq
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc1, hc2⟩

theorem isCubeSurjectiveMod_six : IsCubeSurjectiveMod 6 :=
  isCubeSurjectiveMod_mul_of_coprime isCubeSurjectiveMod_two isCubeSurjectiveMod_three (by norm_num)

/-- **Sparse Positive-Density Five-Cube Multiples Reduction for `G(3) ≤ 6`**:
For any cube-surjective modulus `M` (for instance `M = 6 ∏ᵢ pᵢ` over arbitrarily many distinct
primes `pᵢ ≡ 2 (mod 3)`, making `1/M > 0` arbitrarily small), if every multiple `m` of `M` with
`m ≥ N₁` is a sum of **five** nonnegative cubes, then `WaringSixCubesConjecture` (`G(3) ≤ 6`) holds
with explicit threshold `N₀ = N₁ + (M - 1)^3`. -/
theorem waring_six_cubes_of_five_cubes_on_multiples {M N₁ : ℕ}
    (hM : IsCubeSurjectiveMod M)
    (h5 : ∀ m : ℕ, N₁ ≤ m → M ∣ m → IsSumOfCubes 5 m) :
    ∀ N : ℕ, N₁ + (M - 1) ^ 3 ≤ N → IsSumOfCubes 6 N := by
  intro N hN
  have hM1 : 1 ≤ M := hM.1
  rcases hM.2 N with ⟨r, hr_lt, hr_mod⟩
  have hr_le : r ≤ M - 1 := by omega
  have hr3_le : r ^ 3 ≤ (M - 1) ^ 3 := Nat.pow_le_pow_left hr_le 3
  let m : ℕ := N - r ^ 3
  have hm_add : m + r ^ 3 = N := by dsimp [m]; omega
  have hm_ge : N₁ ≤ m := by dsimp [m]; omega
  have hm_dvd : M ∣ m := by
    have hmod_eq : (m + r ^ 3) % M = r ^ 3 % M := by rw [hm_add, hr_mod]
    have hd1 := Nat.div_add_mod (m + r ^ 3) M
    have hd2 := Nat.div_add_mod (r ^ 3) M
    have hq_le : r ^ 3 / M ≤ (m + r ^ 3) / M := Nat.div_le_div_right (Nat.le_add_left _ _)
    refine ⟨(m + r ^ 3) / M - r ^ 3 / M, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  simpa [hm_add] using isSumOfCubes_add_one (h5 m hm_ge hm_dvd) r

theorem waringSixCubesConjecture_of_five_cubes_on_multiples {M N₁ : ℕ}
    (hM : IsCubeSurjectiveMod M)
    (h5 : ∀ m : ℕ, N₁ ≤ m → M ∣ m → IsSumOfCubes 5 m) :
    WaringSixCubesConjecture :=
  ⟨N₁ + (M - 1) ^ 3, waring_six_cubes_of_five_cubes_on_multiples hM h5⟩

/-! ## 3. Literature Obstruction I: Siksek Paired-Cube Collapse Obstruction -/

lemma add_dvd_cube_add_cube (a b : ℕ) : (a + b) ∣ a ^ 3 + b ^ 3 := by
  apply Int.ofNat_dvd.mp
  refine ⟨(a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2, ?_⟩
  push_cast
  ring

theorem symmetric_paired_six_cube_common_divisor_obstruction
    {N m a₀ b₀ a₁ b₁ a₂ b₂ : ℕ}
    (hN : N = (a₀ ^ 3 + b₀ ^ 3) + (a₁ ^ 3 + b₁ ^ 3) + (a₂ ^ 3 + b₂ ^ 3))
    (hm₀ : m ∣ a₀ + b₀) (hm₁ : m ∣ a₁ + b₁) (hm₂ : m ∣ a₂ + b₂) :
    m ∣ N := by
  have hd₀ : m ∣ a₀ ^ 3 + b₀ ^ 3 := dvd_trans hm₀ (add_dvd_cube_add_cube a₀ b₀)
  have hd₁ : m ∣ a₁ ^ 3 + b₁ ^ 3 := dvd_trans hm₁ (add_dvd_cube_add_cube a₁ b₁)
  have hd₂ : m ∣ a₂ ^ 3 + b₂ ^ 3 := dvd_trans hm₂ (add_dvd_cube_add_cube a₂ b₂)
  rw [hN]
  exact dvd_add (dvd_add hd₀ hd₁) hd₂

/-- **Paired-Cube Common-Divisor Collapse Obstruction (`arXiv:1505.00647`, Lemma 2.1)**:
Whenever three cube pairs `∑_{j=0}^2 (aⱼ^3 + bⱼ^3)` have pair sums `aⱼ + bⱼ` sharing a common
divisor `m ≥ 2`, `m` divides `N`, unconditionally excluding every prime `N > m`.
* In Siksek's Lemma 2.1 (`arXiv:1505.00647`, eq. (4)), `N = (2t)^3 + ∑ ((r + 1 + xⱼ)^3 + (r - xⱼ)^3)`
  has odd pair sums `aⱼ + bⱼ = 2r + 1` (`r ≥ 1`, with `N ≡ 8 t^3 (mod 6r + 3)`), so dropping the
  shift `(2t)^3` (`t = 0`) forces `m = 2r + 1` (and `6r + 3`) to divide `N`, excluding primes
  larger than that modulus (while odd integers such as `9315 = 13^3 + 10^3 + 2(12^3 + 11^3)` at
  `r = 11, t = 0` remain representable).
* The parity specialization `m = 2` (excluding every odd prime `N ≥ 3`) applies specifically to
  three-pair decompositions that explicitly require even pair sums `2 ∣ (aⱼ + bⱼ)`, such as
  integer-centered pairs `(uⱼ + vⱼ)^3 + (uⱼ - vⱼ)^3`. -/
theorem symmetric_paired_six_cube_prime_obstruction {N m : ℕ}
    (hm : 2 ≤ m) (hprime : Nat.Prime N) (hgt : m < N) :
    ¬ ∃ a₀ b₀ a₁ b₁ a₂ b₂ : ℕ,
        N = (a₀ ^ 3 + b₀ ^ 3) + (a₁ ^ 3 + b₁ ^ 3) + (a₂ ^ 3 + b₂ ^ 3) ∧
        m ∣ a₀ + b₀ ∧ m ∣ a₁ + b₁ ∧ m ∣ a₂ + b₂ := by
  rintro ⟨a₀, b₀, a₁, b₁, a₂, b₂, hN, hm₀, hm₁, hm₂⟩
  have hmN : m ∣ N :=
    symmetric_paired_six_cube_common_divisor_obstruction hN hm₀ hm₁ hm₂
  rcases hprime.eq_one_or_self_of_dvd m hmN with rfl | rfl <;> omega

/-! ## 4. Literature Obstruction II: Equal-Sum Two-Pair Quadratic Obstruction -/

private lemma add_dvd_pow_odd_add (A B : ℤ) :
    ∀ k : ℕ, (A + B) ∣ A ^ (2 * k + 1) + B ^ (2 * k + 1)
  | 0 => ⟨1, by ring⟩
  | k + 1 => by
      rcases add_dvd_pow_odd_add A B k with ⟨c, hc⟩
      refine ⟨A ^ 2 * c + B ^ (2 * k + 1) * (B - A), ?_⟩
      calc
        A ^ (2 * (k + 1) + 1) + B ^ (2 * (k + 1) + 1)
            = A ^ 2 * (A ^ (2 * k + 1) + B ^ (2 * k + 1)) +
                (A + B) * (B ^ (2 * k + 1) * (B - A)) := by ring
        _ = A ^ 2 * ((A + B) * c) + (A + B) * (B ^ (2 * k + 1) * (B - A)) := by rw [hc]
        _ = (A + B) * (A ^ 2 * c + B ^ (2 * k + 1) * (B - A)) := by ring

theorem prime_mod_four_eq_three_dvd_add_sq_nat {q u v : ℕ}
    (hq : Nat.Prime q) (hq4 : q % 4 = 3) (hdvd : q ∣ u ^ 2 + v ^ 2) :
    q ∣ u ∧ q ∣ v := by
  by_cases hu : q ∣ u
  · have hu2 : q ∣ u ^ 2 := by
      rcases hu with ⟨r, rfl⟩
      exact ⟨q * r ^ 2, by ring⟩
    have hv2 : q ∣ v ^ 2 := (Nat.dvd_add_right hu2).mp hdvd
    exact ⟨hu, hq.dvd_of_dvd_pow hv2⟩
  · exfalso
    have hv : ¬ (q ∣ v) := by
      intro hv_dvd
      have hv2 : q ∣ v ^ 2 := by
        rcases hv_dvd with ⟨r, rfl⟩
        exact ⟨q * r ^ 2, by ring⟩
      have hu2 : q ∣ u ^ 2 := (Nat.dvd_add_left hv2).mp hdvd
      exact hu (hq.dvd_of_dvd_pow hu2)
    have hcop_u : Nat.Coprime u q := (hq.coprime_iff_not_dvd.mpr hu).symm
    have hcop_v : Nat.Coprime v q := (hq.coprime_iff_not_dvd.mpr hv).symm
    have hflt_u : u ^ (q - 1) ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hq hcop_u
    have hflt_v : v ^ (q - 1) ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hq hcop_v
    have hmod2 : (u ^ (q - 1) + v ^ (q - 1)) % q = 2 % q := hflt_u.add hflt_v
    let k : ℕ := (q - 3) / 4
    have hq_exp : q - 1 = 2 * (2 * k + 1) := by dsimp [k]; omega
    have hdvd_pow : q ∣ u ^ (q - 1) + v ^ (q - 1) := by
      apply Int.ofNat_dvd.mp
      have h1 : (q : ℤ) ∣ (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by
        exact_mod_cast hdvd
      have h2 := add_dvd_pow_odd_add ((u : ℤ) ^ 2) ((v : ℤ) ^ 2) k
      have h3 : (q : ℤ) ∣ ((u : ℤ) ^ 2) ^ (2 * k + 1) + ((v : ℤ) ^ 2) ^ (2 * k + 1) :=
        dvd_trans h1 h2
      rw [← pow_mul, ← pow_mul, ← hq_exp] at h3
      exact_mod_cast h3
    have hmod0 : (u ^ (q - 1) + v ^ (q - 1)) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd_pow
    have h2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
    omega

theorem prime_mod_four_eq_three_sq_dvd_int {q : ℕ} {d₁ d₂ : ℤ}
    (hq : Nat.Prime q) (hq4 : q % 4 = 3) (hdvd : (q : ℤ) ∣ d₁ ^ 2 + d₂ ^ 2) :
    (q : ℤ) ∣ d₁ ∧ (q : ℤ) ∣ d₂ ∧ ((q : ℤ) ^ 2) ∣ d₁ ^ 2 + d₂ ^ 2 := by
  have hnat : q ∣ d₁.natAbs ^ 2 + d₂.natAbs ^ 2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
    exact hdvd
  rcases prime_mod_four_eq_three_dvd_add_sq_nat hq hq4 hnat with ⟨h1, h2⟩
  have hd₁ : (q : ℤ) ∣ d₁ := Int.ofNat_dvd_left.mpr h1
  have hd₂ : (q : ℤ) ∣ d₂ := Int.ofNat_dvd_left.mpr h2
  refine ⟨hd₁, hd₂, ?_⟩
  rcases hd₁ with ⟨c₁, rfl⟩
  rcases hd₂ with ⟨c₂, rfl⟩
  exact ⟨c₁ ^ 2 + c₂ ^ 2, by ring⟩

theorem two_pair_common_sum_identity (a₁ b₁ a₂ b₂ s : ℤ)
    (h₁ : a₁ + b₁ = s) (h₂ : a₂ + b₂ = s) :
    4 * (a₁ ^ 3 + b₁ ^ 3 + a₂ ^ 3 + b₂ ^ 3) =
      s * (2 * s ^ 2 + 3 * ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2)) := by
  have hb₁ : b₁ = s - a₁ := by omega
  have hb₂ : b₂ = s - a₂ := by omega
  rw [hb₁, hb₂]
  ring

/-- **Bertault–Ramaré–Zimmermann / DHL Equal-Sum Two-Pair Quadratic Obstruction**:
In six-cube decompositions imposing the equal-sum two-pair ansatz `a₁ + b₁ = a₂ + b₂ = s` (`s ≠ 0`)
on the residual `N - a₃^3 - b₃^3`, whenever `4 (N - a₃^3 - b₃^3) = s (2 s^2 + 3 Q)` has a prime
`q ≡ 3 (mod 4)` dividing `Q` to first power (`q ∣ Q` and `q^2 ∤ Q`), no integer solution exists. -/
theorem two_pair_common_sum_quadratic_obstruction
    {N a₃ b₃ s Q : ℤ} {q : ℕ}
    (hq : Nat.Prime q) (hq4 : q % 4 = 3) (hs : s ≠ 0)
    (hres : 4 * (N - a₃ ^ 3 - b₃ ^ 3) = s * (2 * s ^ 2 + 3 * Q))
    (hq_dvd : (q : ℤ) ∣ Q) (hq2_ndvd : ¬ (((q : ℤ) ^ 2) ∣ Q)) :
    ¬ ∃ a₁ b₁ a₂ b₂ : ℤ,
        a₁ + b₁ = s ∧ a₂ + b₂ = s ∧
        N = a₁ ^ 3 + b₁ ^ 3 + a₂ ^ 3 + b₂ ^ 3 + a₃ ^ 3 + b₃ ^ 3 := by
  rintro ⟨a₁, b₁, a₂, b₂, h₁, h₂, hN⟩
  have hid := two_pair_common_sum_identity a₁ b₁ a₂ b₂ s h₁ h₂
  have hsub : N - a₃ ^ 3 - b₃ ^ 3 = a₁ ^ 3 + b₁ ^ 3 + a₂ ^ 3 + b₂ ^ 3 := by omega
  rw [hsub] at hres
  have hzero : s * ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 - Q) = 0 := by linarith
  have hQ_eq : (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 = Q := by
    have := (mul_eq_zero.mp hzero).resolve_left hs
    linarith
  rw [← hQ_eq] at hq_dvd
  have hsq := (prime_mod_four_eq_three_sq_dvd_int hq hq4 hq_dvd).2.2
  rw [hQ_eq] at hsq
  exact hq2_ndvd hsq

/-! ## 5. Literature Obstruction III: `dhlFiveCubeUpper` 24-Digit Window Ceiling -/

/-- Nine residue-class five-cube upper bounds `U_R` (`R = n % 9`) reached by single-cube mod-9
Dickson ascent from the rounded four-cube sub-intervals in `DeshouillersPublishedTables`
(cf. Deshouillers–Hennecart–Landreau, *Math. Comp.* 69 (2000), 421–439, §4 and Table 1). -/
def dhlFiveCubeUpper : ℕ → ℕ
  | 0 => 11165677039638216
  | 1 => 11165826905104843
  | 2 => 12510156058101614
  | 3 => 12510317724343995
  | 4 => 12510479391979216
  | 5 => 26701215513930455
  | 6 => 26701483513350102
  | 7 => 26701751514563071
  | _ => 11165976771912512

/-- Rounded four- and five-cube sub-interval hypotheses taken from Deshouillers, Hennecart, and
Landreau (*Math. Comp.* 69 (2000), 421–439, §4 and Table 1, using rounded class-0 lower cutoff
`400000005` above DHL Table 1's last class-0 four-cube exception `396953532`). -/
structure DeshouillersPublishedTables : Prop where
  four_mod9_zero :
    ∀ n : ℕ, 400000005 ≤ n → n ≤ 450000000000 → n % 9 = 0 → IsSumOfCubes 4 n
  four_mod9_three :
    ∀ n : ℕ, 45000000003 ≤ n → n ≤ 529999999995 → n % 9 = 3 → IsSumOfCubes 4 n
  four_mod9_six :
    ∀ n : ℕ, 76000000002 ≤ n → n ≤ 879999999999 → n % 9 = 6 → IsSumOfCubes 4 n
  five_base :
    ∀ n : ℕ, 1290741 ≤ n → n ≤ 10000000000000000 → IsSumOfCubes 5 n

private lemma dhl_mod9_class_ascent {r₀ δ R A B K : ℕ}
    (hr₀ : r₀ = 0 ∨ r₀ = 3 ∨ r₀ = 6) (hδ : δ = 0 ∨ δ = 1 ∨ δ = 2)
    (hB_mod0 : B % 9 = r₀) (hR : (r₀ + δ ^ 3) % 9 = R)
    (hK_lo : 33333 ≤ K)
    (hstep_max :
      A + (81 * ((K - 1) * (K - 1)) + (81 + 54 * δ) * (K - 1) +
        (27 + 27 * δ + 9 * δ ^ 2)) ≤ B + 9)
    (hentry : A + (3 * 33333 + δ) ^ 3 ≤ 10000000000000000)
    (hbase4 : ∀ n : ℕ, A ≤ n → n ≤ B → n % 9 = r₀ → IsSumOfCubes 4 n)
    (hbase5 : ∀ n : ℕ, 1290741 ≤ n → n ≤ 10000000000000000 → IsSumOfCubes 5 n) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ B + (3 * K + δ) ^ 3 → N % 9 = R → IsSumOfCubes 5 N := by
  intro N hN_lo hN_hi hN_mod
  rcases le_or_gt N 10000000000000000 with hle | hgt
  · exact hbase5 N hN_lo hle
  · refine dickson_modular_cube_ascent (s := 4) (M := 9) (r₀ := r₀) (R := R) (A := A) (B := B)
      (by norm_num) (fun j => 3 * j + δ) hbase4 ?_ ?_ 33333 K hK_lo ?_
      N (by omega) hN_hi hN_mod
    · intro j n hmod
      have hcube : (3 * j + δ) ^ 3 = 9 * (3 * j ^ 3 + 3 * j ^ 2 * δ + j * δ ^ 2) + δ ^ 3 := by
        ring
      rw [hcube] at hmod
      rcases hr₀ with rfl | rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> omega
    · intro j
      have hcube : (3 * j + δ) ^ 3 = 9 * (3 * j ^ 3 + 3 * j ^ 2 * δ + j * δ ^ 2) + δ ^ 3 := by
        ring
      rw [hcube]
      rcases hr₀ with rfl | rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> omega
    · intro j _hj_lo hj_lt
      have hj_le : j ≤ K - 1 := by omega
      have hj2 : j * j ≤ (K - 1) * (K - 1) := Nat.mul_le_mul hj_le hj_le
      have hj1 : (81 + 54 * δ) * j ≤ (81 + 54 * δ) * (K - 1) :=
        Nat.mul_le_mul_left _ hj_le
      have hid :
          (3 * (j + 1) + δ) ^ 3 =
            (3 * j + δ) ^ 3 +
              (81 * (j * j) + (81 + 54 * δ) * j + (27 + 27 * δ + 9 * δ ^ 2)) := by
        ring
      rw [hid]
      omega

/-- Every residue class `R ∈ {0, …, 8}` modulo `9` is covered by five cubes up to
`dhlFiveCubeUpper R` from `DeshouillersPublishedTables`. -/
theorem deshouillers_five_cubes_all_nine_classes (h : DeshouillersPublishedTables) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ dhlFiveCubeUpper (N % 9) → IsSumOfCubes 5 N := by
  intro N hlo hhi
  have hmod :
      N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 2 ∨ N % 9 = 3 ∨ N % 9 = 4 ∨
      N % 9 = 5 ∨ N % 9 = 6 ∨ N % 9 = 7 ∨ N % 9 = 8 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rw [h0] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 0) (δ := 0) (R := 0) (A := 400000005) (B := 450000000000)
      (K := 74502) (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h.four_mod9_zero h.five_base N hlo (by norm_num; exact hhi) h0
  · rw [h1] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 0) (δ := 1) (R := 1) (A := 400000005) (B := 450000000000)
      (K := 74502) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h.four_mod9_zero h.five_base N hlo (by norm_num; exact hhi) h1
  · rw [h2] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 3) (δ := 2) (R := 2) (A := 45000000003) (B := 529999999995)
      (K := 77379) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_three h.five_base
      N hlo (by norm_num; exact hhi) h2
  · rw [h3] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 3) (δ := 0) (R := 3) (A := 45000000003) (B := 529999999995)
      (K := 77380) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_three h.five_base
      N hlo (by norm_num; exact hhi) h3
  · rw [h4] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 3) (δ := 1) (R := 4) (A := 45000000003) (B := 529999999995)
      (K := 77380) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_three h.five_base
      N hlo (by norm_num; exact hhi) h4
  · rw [h5] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 6) (δ := 2) (R := 5) (A := 76000000002) (B := 879999999999)
      (K := 99628) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_six h.five_base
      N hlo (by norm_num; exact hhi) h5
  · rw [h6] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 6) (δ := 0) (R := 6) (A := 76000000002) (B := 879999999999)
      (K := 99629) (Or.inr (Or.inr rfl)) (Or.inl rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_six h.five_base
      N hlo (by norm_num; exact hhi) h6
  · rw [h7] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 6) (δ := 1) (R := 7) (A := 76000000002) (B := 879999999999)
      (K := 99629) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_six h.five_base
      N hlo (by norm_num; exact hhi) h7
  · rw [h8] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_mod9_class_ascent (r₀ := 0) (δ := 2) (R := 8) (A := 400000005) (B := 450000000000)
      (K := 74502) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h.four_mod9_zero h.five_base N hlo (by norm_num; exact hhi) h8

/-- Contiguous five-cube interval `[1290741, 11165677039638224]` derived from
`DeshouillersPublishedTables`. -/
theorem deshouillers_five_cubes_to_11165677039638224 (h : DeshouillersPublishedTables) :
    ∀ n : ℕ, 1290741 ≤ n → n ≤ 11165677039638224 → IsSumOfCubes 5 n := by
  intro n hlo hhi
  refine deshouillers_five_cubes_all_nine_classes h n hlo ?_
  have hmod :
      n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
      n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rw [h0]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h1]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h2]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h3]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h4]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h5]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h6]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h7]; norm_num [dhlFiveCubeUpper]; omega
  · rw [h8]; norm_num [dhlFiveCubeUpper]; omega

/-- **Deshouillers–Hennecart–Landreau Seeded 24-Digit Six-Cube Ascent**:
From `DeshouillersPublishedTables`, every integer `N ∈ [1290741, 227062667137579367113368]`
(`2.2706 × 10^23`) is a sum of at most six positive cubes. -/
theorem deshouillers_seeded_six_cubes_to_227062667137579367113368
    (h : DeshouillersPublishedTables) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ 227062667137579367113368 → IsSumOfCubes 6 N := by
  intro N hlo hhi
  have hasc := dickson_cube_ascent (s := 5) (A := 1290741) (B := 11165677039638224)
    (k₀ := 0) (K := 61007314) (by norm_num)
    (deshouillers_five_cubes_to_11165677039638224 h)
    (fun j _hj0 hj_lt => by
      have hj_le : j ≤ 61007313 := by omega
      have hj2 : j * j ≤ 61007313 * 61007313 := Nat.mul_le_mul hj_le hj_le
      have hid : (j + 1) ^ 3 = j ^ 3 + (3 * (j * j) + 3 * j + 1) := by ring
      rw [hid]
      omega)
  exact hasc N (by simpa using hlo) (by norm_num; exact hhi)

private lemma dhlFiveCubeUpper_le_max (r : ℕ) :
    dhlFiveCubeUpper r ≤ 26701751514563071 := by
  match r with
  | 0 => norm_num [dhlFiveCubeUpper]
  | 1 => norm_num [dhlFiveCubeUpper]
  | 2 => norm_num [dhlFiveCubeUpper]
  | 3 => norm_num [dhlFiveCubeUpper]
  | 4 => norm_num [dhlFiveCubeUpper]
  | 5 => norm_num [dhlFiveCubeUpper]
  | 6 => norm_num [dhlFiveCubeUpper]
  | 7 => norm_num [dhlFiveCubeUpper]
  | _ + 8 => norm_num [dhlFiveCubeUpper]

/-- **Exact 24-Digit Single-Cube Shift Ceiling for the Nine `dhlFiveCubeUpper` Windows
(`N_* = 227062667137579367113369 ≡ 1 (mod 9)`)**:
At the immediate next integer `N_* = 227062667137579367113369` above
`[1290741, 227062667137579367113368]`, no nonnegative cube shift `N_* - k^3` (`k : ℕ`) lands in
any of the nine residue-class five-cube windows
`[1290741, dhlFiveCubeUpper ((N_* - k^3) % 9)]` defined by `dhlFiveCubeUpper`. This ceiling is
scoped strictly to the nine `dhlFiveCubeUpper` windows (built from the rounded class-0 lower
cutoff `400000005` in `DeshouillersPublishedTables`); using DHL Table 1's sharper last class-0
four-cube exception `396953532` instead reaches `N_*` by single-cube steps via
`227062667137579367113369 - 61007314^3 - 223509^3 = 399576996 ≡ 0 (mod 9)`. -/
theorem deshouillers_modular_ascent_ceiling_obstruction (k : ℕ) :
    ¬ (k ^ 3 ≤ 227062667137579367113369 ∧
        1290741 ≤ 227062667137579367113369 - k ^ 3 ∧
        227062667137579367113369 - k ^ 3 ≤
          dhlFiveCubeUpper ((227062667137579367113369 - k ^ 3) % 9)) := by
  rintro ⟨hk_cube, _hlo, hhi⟩
  rcases le_or_gt 61007315 k with hk_ge | hk_lt
  · have hpow : 61007315 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk_ge 3
    norm_num at hpow
    omega
  · rcases eq_or_lt_of_le (show k ≤ 61007314 by omega) with rfl | hk_lt2
    · norm_num [dhlFiveCubeUpper] at hhi
    · rcases eq_or_lt_of_le (show k ≤ 61007313 by omega) with rfl | hk_lt3
      · norm_num [dhlFiveCubeUpper] at hhi
      · have hk_le : k ≤ 61007312 := by omega
        have hpow : k ^ 3 ≤ 61007312 ^ 3 := Nat.pow_le_pow_left hk_le 3
        have hmax := dhlFiveCubeUpper_le_max ((227062667137579367113369 - k ^ 3) % 9)
        norm_num at hpow
        omega

/-! ## 6. Literature Obstruction IV: Wooley Circle-Method Exceptional-Set Pigeonhole Barrier -/

/-- Exact rational saving parameter `τ = (2/7) * (1/4 - 24871567 / 100000000)` in Wooley's
world-record four-, five-, and six-cube exceptional-set bounds (*Acta Arith.* 170 (2015), 73–100,
`arXiv:1502.01944`, Theorems 1.1–1.3). -/
def wooleySavingTau : ℚ :=
  (2 / 7 : ℚ) * ((1 / 4 : ℚ) - (24871567 / 100000000 : ℚ))

/-- **Wooley Circle-Method Exceptional-Set Pigeonhole Obstruction (`arXiv:1502.01944`)**:
1. At Wooley's published saving `τ = wooleySavingTau`, the 6-cube exceptional-set exponent
   `3/7 - 2τ`, 5-cube exponent `5/7 - τ`, and 4-cube exponent `37/42 - τ` exceed the 0-cube (`0`),
   1-cube (`1/3`), and 2-cube (`2/3`) pigeonhole shift thresholds by margins `> 2/5`, `> 3/8`, and
   `> 1/5` respectively.
2. Uniformly for every `τ ≤ 1/14` (the full structural range `τ = (2/7)(1/4 - σ)` with `σ ≥ 0`),
   all three exceptional-set exponents remain bounded away from the pigeonhole thresholds by at
   least `2/7`, `13/42`, and `1/7`. -/
theorem wooley_exceptional_set_counting_obstruction :
    ((2 / 5 : ℚ) < (3 / 7 : ℚ) - 2 * wooleySavingTau ∧
      (1 / 3 : ℚ) + (3 / 8 : ℚ) < (5 / 7 : ℚ) - wooleySavingTau ∧
      (2 / 3 : ℚ) + (1 / 5 : ℚ) < (37 / 42 : ℚ) - wooleySavingTau) ∧
    (∀ τ : ℚ, τ ≤ (1 / 14 : ℚ) →
      (2 / 7 : ℚ) ≤ (3 / 7 : ℚ) - 2 * τ ∧
      (1 / 3 : ℚ) + (13 / 42 : ℚ) ≤ (5 / 7 : ℚ) - τ ∧
      (2 / 3 : ℚ) + (1 / 7 : ℚ) ≤ (37 / 42 : ℚ) - τ) := by
  refine ⟨?_, ?_⟩
  · unfold wooleySavingTau
    norm_num
  · intro τ hτ
    refine ⟨by linarith, by linarith, by linarith⟩

end TruthMines.WaringPositiveCubes
