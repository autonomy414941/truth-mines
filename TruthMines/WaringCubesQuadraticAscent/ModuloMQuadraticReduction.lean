import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.SumFourSquares
import TruthMines.WaringCubesQuadraticAscent.HigherOrderDicksonAscent

/-!
# Modulo-`6u` Positive-Definite Quadratic-Form Reductions and Obstructions for Waring Cubes

Following Linnik (1943), Watson (1951), Ramaré (2007), and Siksek (2016), pairing cubes around a
half-sum scale `u ≥ 1` via `(u + v)^3 + (u - v)^3 = 2 u^3 + 6 u v^2` converts Waring's problem for
positive cubes inside dyadic bands modulo `M = 6 u` into bounded representation by positive-definite
diagonal quadratic forms—with **automatic nonnegativity `vⱼ ≤ u`** whenever the reduced quotient
`Q` satisfies `Q ≤ u^2`.

This module establishes:
1. **Weighted Modulo-`6u` Ternary Diagonal Quadratic Six-Cube Reduction
   (`six_cubes_of_weighted_ternary_quadratic` and `six_cubes_of_mod_six_u_three_squares_band`)**:
   every integer `m = 2 (c₁^3 + c₂^3 + c₃^3) u^3 + 6 u (c₁ v₁^2 + c₂ v₂^2 + c₃ v₃^2)` with
   `vⱼ ≤ cⱼ u` is a sum of six nonnegative cubes; in particular, every multiple of `6 u` in
   `[6 u^3, 12 u^3]` whose quotient `(m - 6 u^3) / (6 u)` is a sum of three squares is
   automatically a sum of six nonnegative cubes.
2. **Infinitude of Arbitrarily Large Cube-Surjective Moduli `M = 6 p` (`exists_prime_mod_three_eq_two_gt`
   and `exists_cubeSurjectiveMod_six_mul_prime_gt`)** and **Modulo-`6u` Sum-of-Two-Squares +
   Two-Cube Shift Reduction for `G(3) ≤ 6` (`six_cubes_of_mod_six_u_two_squares_band` and
   `exists_mod_six_u_cube_partner`)**:
   reduces six-cube representability of `N` to finding `u ≥ 1` and `z₁, z₂` placing
   `N - z₁^3 - z₂^3 ∈ [4 u^3, 10 u^3]` with `6 u ∣ (N - z₁^3 - z₂^3 - 4 u^3)` and quotient a sum
   of two squares, while proving universal modular solvability for `z₁ mod 6 u` whenever `u` is
   coprime to `6` and cube-surjective.
3. **Watson–Legendre Seven-Cube Three-Square Reduction (`seven_cubes_of_mod_six_u_three_squares_band`)
   and Unconditional Lagrange Four-Square Eight- and Nine-Cube Dyadic Band Theorems
   (`eight_cubes_of_mod_six_u_dyadic_band`, `nine_cubes_of_mod_six_u_shift_band`)**:
   using `Nat.sum_four_squares`, every `m ∈ [8 u^3, 14 u^3]` with `6 u ∣ (m - 8 u^3)` is
   **unconditionally** a sum of eight nonnegative cubes.
4. **Two Modulo-`6u` Quadratic Obstructions**:
   * **Legendre Modulo-8 Obstruction (`equal_half_sum_three_pair_mod_eight_obstruction`)**: blocks
     every equal-half-sum three-pair representation `6 u^3 + 6 u Q` when `Q ≡ 7 (mod 8)`.
   * **Single-Cube `216 u^3 > 12 u^3` Scale-Ratio Obstruction
     (`single_cube_mod_six_u_scale_obstruction`)**: proves `(6 u - 1)^3 > 12 u^3` for all `u ≥ 1`
     (and `> 14 u^3` for `u ≥ 2`), showing why naive least-residue congruence reduction `r < 6 u`
     overflows the automatic-positivity quadratic band without prime-divisor selection or
     multi-scale telescoping.
-/

set_option autoImplicit false

namespace TruthMines.WaringCubesQuadraticAscent

private lemma le_of_sq_le_sq {v u : ℕ} (h : v ^ 2 ≤ u ^ 2) : v ≤ u := by
  by_contra hgt
  have h1 : u + 1 ≤ v := by omega
  have h2 : (u + 1) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : u ^ 2 + 2 * u + 1 ≤ v ^ 2 := by linarith [show (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 by ring]
  omega

/-! ## 1. Weighted Modulo-`6u` Ternary Diagonal Quadratic Six-Cube Reduction -/

/-- **Weighted Three-Pair Ternary Diagonal Quadratic Six-Cube Reduction**:
Whenever `v₁ ≤ c₁ u`, `v₂ ≤ c₂ u`, and `v₃ ≤ c₃ u`, the integer
`2 (c₁^3 + c₂^3 + c₃^3) u^3 + 6 u (c₁ v₁^2 + c₂ v₂^2 + c₃ v₃^2)` is a sum of six nonnegative cubes. -/
theorem six_cubes_of_weighted_ternary_quadratic
    {u c₁ c₂ c₃ v₁ v₂ v₃ m : ℕ}
    (hv₁ : v₁ ≤ c₁ * u) (hv₂ : v₂ ≤ c₂ * u) (hv₃ : v₃ ≤ c₃ * u)
    (hm : m = 2 * (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3) * u ^ 3 +
      6 * u * (c₁ * v₁ ^ 2 + c₂ * v₂ ^ 2 + c₃ * v₃ ^ 2)) :
    IsSumOfCubes 6 m := by
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 := isSumOfCubes_add_two h0 (c₁ * u + v₁) (c₁ * u - v₁)
  have h4 := isSumOfCubes_add_two h2 (c₂ * u + v₂) (c₂ * u - v₂)
  have h6 := isSumOfCubes_add_two h4 (c₃ * u + v₃) (c₃ * u - v₃)
  have p1 := paired_cubes_eq_quadratic hv₁
  have p2 := paired_cubes_eq_quadratic hv₂
  have p3 := paired_cubes_eq_quadratic hv₃
  have hsum :
      0 + (c₁ * u + v₁) ^ 3 + (c₁ * u - v₁) ^ 3 +
        (c₂ * u + v₂) ^ 3 + (c₂ * u - v₂) ^ 3 +
        (c₃ * u + v₃) ^ 3 + (c₃ * u - v₃) ^ 3 = m := by
    have hassoc :
        0 + (c₁ * u + v₁) ^ 3 + (c₁ * u - v₁) ^ 3 +
          (c₂ * u + v₂) ^ 3 + (c₂ * u - v₂) ^ 3 +
          (c₃ * u + v₃) ^ 3 + (c₃ * u - v₃) ^ 3 =
        ((c₁ * u + v₁) ^ 3 + (c₁ * u - v₁) ^ 3) +
          ((c₂ * u + v₂) ^ 3 + (c₂ * u - v₂) ^ 3) +
          ((c₃ * u + v₃) ^ 3 + (c₃ * u - v₃) ^ 3) := by ring
    rw [hassoc, p1, p2, p3, hm]
    ring
  rwa [hsum] at h6

/-- **Equal-Half-Sum Modulo-`6u` Three-Squares Dyadic Band Reduction (`[6 u^3, 12 u^3]`)**:
For any `u ≥ 1` and `m ∈ [6 u^3, 12 u^3]` with `6 u ∣ (m - 6 u^3)`, if `Q = (m - 6 u^3) / (6 u)` is
a sum of three squares, then nonnegativity `vⱼ ≤ u` holds automatically and `IsSumOfCubes 6 m`. -/
theorem six_cubes_of_mod_six_u_three_squares_band {u m : ℕ}
    (hu : 1 ≤ u) (hlo : 6 * u ^ 3 ≤ m) (hhi : m ≤ 12 * u ^ 3)
    (hdvd : 6 * u ∣ m - 6 * u ^ 3)
    (h3sq : ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = (m - 6 * u ^ 3) / (6 * u)) :
    IsSumOfCubes 6 m := by
  rcases h3sq with ⟨v₁, v₂, v₃, hv⟩
  let Q := (m - 6 * u ^ 3) / (6 * u)
  change v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = Q at hv
  have hQ_mul : 6 * u * Q = m - 6 * u ^ 3 := Nat.mul_div_cancel' hdvd
  have hm_eq : m = 6 * u ^ 3 + 6 * u * Q := by omega
  have hQ_le : Q ≤ u ^ 2 := by
    have h1 : 6 * u * Q ≤ 6 * u * u ^ 2 := by
      have : 6 * u * u ^ 2 = 6 * u ^ 3 := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hv₁ : v₁ ≤ 1 * u := by simpa using le_of_sq_le_sq (by omega)
  have hv₂ : v₂ ≤ 1 * u := by simpa using le_of_sq_le_sq (by omega)
  have hv₃ : v₃ ≤ 1 * u := by simpa using le_of_sq_le_sq (by omega)
  refine six_cubes_of_weighted_ternary_quadratic hv₁ hv₂ hv₃ ?_
  rw [hm_eq, ← hv]
  ring

/-! ## 2. Infinitude of Cube-Surjective Moduli `6 p` and Two-Squares Reduction for `G(3) ≤ 6` -/

/-- `IsCubeSurjectiveMod M` means `M ≥ 1` and cubes `r^3` (`0 ≤ r < M`) hit every residue class
modulo `M`. -/
def IsCubeSurjectiveMod (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ a : ℕ, ∃ r < M, r ^ 3 % M = a % M

theorem isCubeSurjectiveMod_six : IsCubeSurjectiveMod 6 := by
  refine ⟨by norm_num, fun a => ?_⟩
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact ⟨0, by norm_num, by omega⟩
  · exact ⟨1, by norm_num, by omega⟩
  · exact ⟨2, by norm_num, by omega⟩
  · exact ⟨3, by norm_num, by omega⟩
  · exact ⟨4, by norm_num, by omega⟩
  · exact ⟨5, by norm_num, by omega⟩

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
    dsimp [b] at hb0; omega
  · have hb_lt : b < p := Nat.mod_lt a (by omega)
    have hndvd : ¬ (p ∣ b) := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb_lt
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hflt : b ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    have hflt2 : b ^ ((p - 1) * 2) ≡ 1 [MOD p] := by simpa [← pow_mul] using hflt.pow 2
    have hflt3 : b ^ ((p - 1) * 2 + 1) ≡ b [MOD p] := by
      rw [pow_succ]; simpa using hflt2.mul_right b
    rw [← he] at hflt3
    have hfin : r ^ 3 ≡ b [MOD p] := hr_cube.trans hflt3
    change r ^ 3 % p = b % p at hfin
    rw [hfin]; dsimp [b]; exact Nat.mod_mod a p

theorem isCubeSurjectiveMod_mul_of_coprime {M₁ M₂ : ℕ}
    (h1 : IsCubeSurjectiveMod M₁) (h2 : IsCubeSurjectiveMod M₂) (hcop : Nat.Coprime M₁ M₂) :
    IsCubeSurjectiveMod (M₁ * M₂) := by
  have hM1_ne : M₁ ≠ 0 := by have := h1.1; omega
  have hM2_ne : M₂ ≠ 0 := by have := h2.1; omega
  refine ⟨Nat.mul_pos h1.1 h2.1, fun a => ?_⟩
  rcases h1.2 a with ⟨r₁, _, hr₁_eq⟩
  rcases h2.2 a with ⟨r₂, _, hr₂_eq⟩
  let cr := Nat.chineseRemainder hcop r₁ r₂
  refine ⟨cr.val, Nat.chineseRemainder_lt_mul hcop r₁ r₂ hM1_ne hM2_ne, ?_⟩
  have hc1 : cr.val ^ 3 ≡ a [MOD M₁] := (cr.prop.1.pow 3).trans hr₁_eq
  have hc2 : cr.val ^ 3 ≡ a [MOD M₂] := (cr.prop.2.pow 3).trans hr₂_eq
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc1, hc2⟩

private lemma exists_prime_factor_mod_three_eq_two :
    ∀ n : ℕ, n % 3 = 2 → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn3
      have hn1 : n ≠ 1 := by omega
      let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hdvd : p ∣ n := Nat.minFac_dvd n
      rcases hdvd with ⟨m, hm⟩
      have hp_mod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hp_mod with hp0 | hp1 | hp2
      · exfalso
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp0
        have h3n : 3 ∣ n := dvd_trans h3p ⟨m, hm⟩
        have := Nat.mod_eq_zero_of_dvd h3n
        omega
      · have hm3 : m % 3 = 2 := by
          have hmul : (p * m) % 3 = 2 := by rw [← hm]; exact hn3
          rw [Nat.mul_mod, hp1] at hmul
          omega
        have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by
          have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm_pos
          omega
        rcases ih m hm_lt hm3 with ⟨q, hq_prime, hqm, hq3⟩
        exact ⟨q, hq_prime, dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩, hq3⟩
      · exact ⟨p, hp, ⟨m, hm⟩, hp2⟩

/-- **Euclid–Dirichlet Infinitude of Primes `p ≡ 2 (mod 3)`**:
For every bound `B`, there exists a prime `p > B` with `p % 3 = 2`. -/
theorem exists_prime_mod_three_eq_two_gt (B : ℕ) :
    ∃ p : ℕ, B < p ∧ Nat.Prime p ∧ p % 3 = 2 := by
  let F := Nat.factorial (B + 1)
  have hF_pos : 1 ≤ F := Nat.factorial_pos (B + 1)
  let X := 3 * F - 1
  have hX3 : X % 3 = 2 := by dsimp [X]; omega
  rcases exists_prime_factor_mod_three_eq_two X hX3 with ⟨p, hp, hpX, hp3⟩
  refine ⟨p, ?_, hp, hp3⟩
  by_contra hle
  have hp_le : p ≤ B + 1 := by omega
  have hpF : p ∣ F := Nat.dvd_factorial hp.pos hp_le
  have hp3F : p ∣ 3 * F := dvd_mul_of_dvd_right hpF 3
  have hX1 : 3 * F = X + 1 := by dsimp [X]; omega
  rw [hX1] at hp3F
  have hp1 : p ∣ 1 := (Nat.dvd_add_right hpX).mp hp3F
  have := Nat.le_of_dvd Nat.zero_lt_one hp1
  have := hp.two_le
  omega

/-- Arbitrarily large cube-surjective moduli of the form `M = 6 p` (`p > B` prime, `p ≡ 2 (mod 3)`). -/
theorem exists_cubeSurjectiveMod_six_mul_prime_gt (B : ℕ) :
    ∃ p : ℕ, B < p ∧ Nat.Prime p ∧ p % 3 = 2 ∧ Nat.Coprime 6 p ∧
      IsCubeSurjectiveMod (6 * p) := by
  rcases exists_prime_mod_three_eq_two_gt (max B 3) with ⟨p, hgt, hp, hp3⟩
  have hBp : B < p := lt_of_le_of_lt (le_max_left B 3) hgt
  have h3p : 3 < p := lt_of_le_of_lt (le_max_right B 3) hgt
  have hcop2 : Nat.Coprime 2 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h2p => by
      rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega
  have hcop3 : Nat.Coprime 3 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr fun h3dvd => by
      rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  have hcop6 : Nat.Coprime 6 p := by
    simpa using Nat.Coprime.mul_left hcop2 hcop3
  exact ⟨p, hBp, hp, hp3, hcop6,
    isCubeSurjectiveMod_mul_of_coprime isCubeSurjectiveMod_six
      (isCubeSurjectiveMod_prime_of_mod_three_eq_two hp hp3) hcop6⟩

/-- **Modulo-`6u` Sum-of-Two-Squares + Two-Cube Shift Reduction for Six Cubes**:
If `z₁^3 + z₂^3 ≤ N`, `4 u^3 ≤ N - z₁^3 - z₂^3 ≤ 10 u^3`, `6 u ∣ (N - z₁^3 - z₂^3 - 4 u^3)`, and
`Q = (N - z₁^3 - z₂^3 - 4 u^3) / (6 u)` is a sum of two squares, then nonnegativity `v₁, v₂ ≤ u`
holds automatically and `IsSumOfCubes 6 N`. -/
theorem six_cubes_of_mod_six_u_two_squares_band {u z₁ z₂ N : ℕ}
    (hu : 1 ≤ u)
    (hz : z₁ ^ 3 + z₂ ^ 3 ≤ N)
    (hlo : 4 * u ^ 3 ≤ N - (z₁ ^ 3 + z₂ ^ 3))
    (hhi : N - (z₁ ^ 3 + z₂ ^ 3) ≤ 10 * u ^ 3)
    (hdvd : 6 * u ∣ N - (z₁ ^ 3 + z₂ ^ 3) - 4 * u ^ 3)
    (h2sq : ∃ v₁ v₂ : ℕ, v₁ ^ 2 + v₂ ^ 2 = (N - (z₁ ^ 3 + z₂ ^ 3) - 4 * u ^ 3) / (6 * u)) :
    IsSumOfCubes 6 N := by
  rcases h2sq with ⟨v₁, v₂, hv⟩
  let R := N - (z₁ ^ 3 + z₂ ^ 3)
  let Q := (R - 4 * u ^ 3) / (6 * u)
  change v₁ ^ 2 + v₂ ^ 2 = Q at hv
  have hQ_mul : 6 * u * Q = R - 4 * u ^ 3 := Nat.mul_div_cancel' hdvd
  have hR_eq : R = 4 * u ^ 3 + 6 * u * Q := by dsimp [R] at *; omega
  have hQ_le : Q ≤ u ^ 2 := by
    have h1 : 6 * u * Q ≤ 6 * u * u ^ 2 := by
      have : 6 * u * u ^ 2 = 6 * u ^ 3 := by ring
      dsimp [R] at *; omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hv₁ : v₁ ≤ u := le_of_sq_le_sq (by omega)
  have hv₂ : v₂ ≤ u := le_of_sq_le_sq (by omega)
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 := isSumOfCubes_add_two h0 z₁ z₂
  have h4 := isSumOfCubes_add_two h2 (u + v₁) (u - v₁)
  have h6 := isSumOfCubes_add_two h4 (u + v₂) (u - v₂)
  have p1 := paired_cubes_eq_quadratic hv₁
  have p2 := paired_cubes_eq_quadratic hv₂
  have hN_eq :
      0 + z₁ ^ 3 + z₂ ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
        (u + v₂) ^ 3 + (u - v₂) ^ 3 = N := by
    have hassoc :
        0 + z₁ ^ 3 + z₂ ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
          (u + v₂) ^ 3 + (u - v₂) ^ 3 =
        (z₁ ^ 3 + z₂ ^ 3) + ((u + v₁) ^ 3 + (u - v₁) ^ 3) +
          ((u + v₂) ^ 3 + (u - v₂) ^ 3) := by ring
    have hR_sum : (z₁ ^ 3 + z₂ ^ 3) + R = N := by dsimp [R]; omega
    rw [hassoc, p1, p2, ← hR_sum, hR_eq, ← hv]
    ring
  rwa [hN_eq] at h6

/-- Universal modular solvability of `(r^3 + z₂^3 + 4 u^3) ≡ N (mod 6 u)` for every `(N, z₂)`
whenever `Nat.Coprime 6 u` and `IsCubeSurjectiveMod u`. -/
theorem exists_mod_six_u_cube_partner {u : ℕ}
    (hcop : Nat.Coprime 6 u) (hu : IsCubeSurjectiveMod u) (N z₂ : ℕ) :
    ∃ r < 6 * u, (r ^ 3 + z₂ ^ 3 + 4 * u ^ 3) % (6 * u) = N % (6 * u) := by
  have h6u : IsCubeSurjectiveMod (6 * u) :=
    isCubeSurjectiveMod_mul_of_coprime isCubeSurjectiveMod_six hu hcop
  let M := 6 * u
  have hM1 : 1 ≤ M := h6u.1
  let S := z₂ ^ 3 + 4 * u ^ 3
  let target := N % M + M - S % M
  rcases h6u.2 target with ⟨r, hr_lt, hr_mod⟩
  refine ⟨r, hr_lt, ?_⟩
  have hS_lt : S % M < M := Nat.mod_lt _ (by omega)
  have hadd_eq : target + S % M = N % M + M := by dsimp [target]; omega
  calc
    (r ^ 3 + z₂ ^ 3 + 4 * u ^ 3) % M
        = (r ^ 3 + S) % M := by dsimp [S]; rw [Nat.add_assoc]
    _ = (r ^ 3 % M + S % M) % M := Nat.add_mod _ _ _
    _ = (target % M + S % M) % M := by rw [hr_mod]
    _ = (target + S % M) % M := Nat.mod_add_mod _ _ _
    _ = (N % M + M) % M := by rw [hadd_eq]
    _ = N % M := by rw [Nat.add_mod_right, Nat.mod_mod]

/-! ## 3. Watson–Legendre Seven-Cube Reduction and Unconditional Lagrange Eight- and Nine-Cube Bands -/

/-- **Watson–Legendre Modulo-`6u` Seven-Cube Three-Squares Band Reduction**:
If `z^3 ≤ N`, `6 u^3 ≤ N - z^3 ≤ 12 u^3`, `6 u ∣ (N - z^3 - 6 u^3)`, and
`(N - z^3 - 6 u^3) / (6 u)` is a sum of three squares, then `IsSumOfCubes 7 N`. -/
theorem seven_cubes_of_mod_six_u_three_squares_band {u z N : ℕ}
    (hu : 1 ≤ u) (hz : z ^ 3 ≤ N)
    (hlo : 6 * u ^ 3 ≤ N - z ^ 3) (hhi : N - z ^ 3 ≤ 12 * u ^ 3)
    (hdvd : 6 * u ∣ N - z ^ 3 - 6 * u ^ 3)
    (h3sq : ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = (N - z ^ 3 - 6 * u ^ 3) / (6 * u)) :
    IsSumOfCubes 7 N := by
  have h6 := six_cubes_of_mod_six_u_three_squares_band hu hlo hhi hdvd h3sq
  have hadd : (N - z ^ 3) + z ^ 3 = N := by omega
  simpa [hadd] using isSumOfCubes_add_one h6 z

/-- **Unconditional Lagrange Four-Square Modulo-`6u` Eight-Cube Dyadic Band Theorem**:
For **every** `u ≥ 1` and **every** integer `m ∈ [8 u^3, 14 u^3]` satisfying `6 u ∣ (m - 8 u^3)`
(with zero quadratic-representation side hypotheses!), `m` is unconditionally a sum of eight
nonnegative cubes by Lagrange's four-square theorem (`Nat.sum_four_squares`). -/
theorem eight_cubes_of_mod_six_u_dyadic_band {u m : ℕ}
    (hu : 1 ≤ u) (hlo : 8 * u ^ 3 ≤ m) (hhi : m ≤ 14 * u ^ 3)
    (hdvd : 6 * u ∣ m - 8 * u ^ 3) :
    IsSumOfCubes 8 m := by
  let Q := (m - 8 * u ^ 3) / (6 * u)
  rcases Nat.sum_four_squares Q with ⟨v₁, v₂, v₃, v₄, hv⟩
  have hQ_mul : 6 * u * Q = m - 8 * u ^ 3 := Nat.mul_div_cancel' hdvd
  have hm_eq : m = 8 * u ^ 3 + 6 * u * Q := by omega
  have hQ_le : Q ≤ u ^ 2 := by
    have h1 : 6 * u * Q ≤ 6 * u * u ^ 2 := by
      have : 6 * u * u ^ 2 = 6 * u ^ 3 := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hv₁ : v₁ ≤ u := le_of_sq_le_sq (by omega)
  have hv₂ : v₂ ≤ u := le_of_sq_le_sq (by omega)
  have hv₃ : v₃ ≤ u := le_of_sq_le_sq (by omega)
  have hv₄ : v₄ ≤ u := le_of_sq_le_sq (by omega)
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 := isSumOfCubes_add_two h0 (u + v₁) (u - v₁)
  have h4 := isSumOfCubes_add_two h2 (u + v₂) (u - v₂)
  have h6 := isSumOfCubes_add_two h4 (u + v₃) (u - v₃)
  have h8 := isSumOfCubes_add_two h6 (u + v₄) (u - v₄)
  have p1 := paired_cubes_eq_quadratic hv₁
  have p2 := paired_cubes_eq_quadratic hv₂
  have p3 := paired_cubes_eq_quadratic hv₃
  have p4 := paired_cubes_eq_quadratic hv₄
  have hsum :
      0 + (u + v₁) ^ 3 + (u - v₁) ^ 3 + (u + v₂) ^ 3 + (u - v₂) ^ 3 +
        (u + v₃) ^ 3 + (u - v₃) ^ 3 + (u + v₄) ^ 3 + (u - v₄) ^ 3 = m := by
    have hassoc :
        0 + (u + v₁) ^ 3 + (u - v₁) ^ 3 + (u + v₂) ^ 3 + (u - v₂) ^ 3 +
          (u + v₃) ^ 3 + (u - v₃) ^ 3 + (u + v₄) ^ 3 + (u - v₄) ^ 3 =
        ((u + v₁) ^ 3 + (u - v₁) ^ 3) + ((u + v₂) ^ 3 + (u - v₂) ^ 3) +
          ((u + v₃) ^ 3 + (u - v₃) ^ 3) + ((u + v₄) ^ 3 + (u - v₄) ^ 3) := by ring
    rw [hassoc, p1, p2, p3, p4, hm_eq, ← hv]
    ring
  rwa [hsum] at h8

/-- Unconditional nine-cube shift corollary: any `N` admitting `z^3 ≤ N` with
`N - z^3 ∈ [8 u^3, 14 u^3]` and `6 u ∣ (N - z^3 - 8 u^3)` is a sum of nine nonnegative cubes. -/
theorem nine_cubes_of_mod_six_u_shift_band {u z N : ℕ}
    (hu : 1 ≤ u) (hz : z ^ 3 ≤ N)
    (hlo : 8 * u ^ 3 ≤ N - z ^ 3) (hhi : N - z ^ 3 ≤ 14 * u ^ 3)
    (hdvd : 6 * u ∣ N - z ^ 3 - 8 * u ^ 3) :
    IsSumOfCubes 9 N := by
  have h8 := eight_cubes_of_mod_six_u_dyadic_band hu hlo hhi hdvd
  have hadd : (N - z ^ 3) + z ^ 3 = N := by omega
  simpa [hadd] using isSumOfCubes_add_one h8 z

/-! ## 4. Modulo-`6u` Quadratic Obstructions: Legendre Mod-8 and `216 u^3 > 12 u^3` Scale Overflow -/

lemma nat_sq_mod_eight (v : ℕ) :
    v ^ 2 % 8 = 0 ∨ v ^ 2 % 8 = 1 ∨ v ^ 2 % 8 = 4 := by
  have hv : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
  have hr : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3
  · left
    have hsq : v ^ 2 = 8 * (2 * (v / 4) ^ 2) := by (conv_lhs => rw [hv, hr0]); ring
    omega
  · right; left
    have hsq : v ^ 2 = 8 * (2 * (v / 4) ^ 2 + (v / 4)) + 1 := by
      (conv_lhs => rw [hv, hr1]); ring
    omega
  · right; right
    have hsq : v ^ 2 = 8 * (2 * (v / 4) ^ 2 + 2 * (v / 4)) + 4 := by
      (conv_lhs => rw [hv, hr2]); ring
    omega
  · right; left
    have hsq : v ^ 2 = 8 * (2 * (v / 4) ^ 2 + 3 * (v / 4) + 1) + 1 := by
      (conv_lhs => rw [hv, hr3]); ring
    omega

/-- No natural number `Q ≡ 7 (mod 8)` is a sum of three squares. -/
theorem not_isSumOfThreeSquares_of_mod_eight_eq_seven {Q : ℕ} (hQ : Q % 8 = 7) :
    ¬ ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = Q := by
  rintro ⟨v₁, v₂, v₃, hv⟩
  rcases nat_sq_mod_eight v₁ with c₁ | c₁ | c₁ <;>
    rcases nat_sq_mod_eight v₂ with c₂ | c₂ | c₂ <;>
    rcases nat_sq_mod_eight v₃ with c₃ | c₃ | c₃ <;>
    omega

/-- **Equal-Half-Sum Modulo-`6u` Mod-8 Obstruction**:
For every `u ≥ 1` and every `Q ≡ 7 (mod 8)`, the multiple `m = 6 u^3 + 6 u Q` of `6 u` cannot be
represented by any equal-half-sum three-pair decomposition `∑_{j=1}^3 ((u + vⱼ)^3 + (u - vⱼ)^3)`
with `vⱼ ≤ u` (forcing Watson's 2-adic shift-avoidance or asymmetric weights `(c₁, c₂, c₃)`). -/
theorem equal_half_sum_three_pair_mod_eight_obstruction {u Q : ℕ}
    (hu : 1 ≤ u) (hQ : Q % 8 = 7) :
    ¬ ∃ v₁ v₂ v₃ : ℕ,
        v₁ ≤ u ∧ v₂ ≤ u ∧ v₃ ≤ u ∧
        ((u + v₁) ^ 3 + (u - v₁) ^ 3) +
          ((u + v₂) ^ 3 + (u - v₂) ^ 3) +
          ((u + v₃) ^ 3 + (u - v₃) ^ 3) = 6 * u ^ 3 + 6 * u * Q := by
  rintro ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hsum⟩
  rw [paired_cubes_eq_quadratic hv₁, paired_cubes_eq_quadratic hv₂,
    paired_cubes_eq_quadratic hv₃] at hsum
  have hmul : 6 * u * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) = 6 * u * Q := by linarith
  have hQ_eq : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = Q :=
    Nat.eq_of_mul_eq_mul_left (by omega) hmul
  exact not_isSumOfThreeSquares_of_mod_eight_eq_seven hQ ⟨v₁, v₂, v₃, hQ_eq⟩

/-- **Single-Cube Least-Residue Scale-Ratio Obstruction (`(6u - 1)^3 > 12 u^3` and `> 14 u^3`)**:
For every `u ≥ 1`, the worst-case least positive congruence representative `r = 6 u - 1` modulo
`6 u` satisfies `r^3 > 12 u^3` (overflowing the entire six-cube automatic-positivity band
`[6 u^3, 12 u^3]`), and for `u ≥ 2` satisfies `r^3 > 14 u^3` (overflowing the eight-cube band
`[8 u^3, 14 u^3]` as well). -/
theorem single_cube_mod_six_u_scale_obstruction {u : ℕ} (hu : 1 ≤ u) :
    12 * u ^ 3 < (6 * u - 1) ^ 3 ∧ (2 ≤ u → 14 * u ^ 3 < (6 * u - 1) ^ 3) := by
  have hu3_pos : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u hu
  refine ⟨?_, fun _hu2 => ?_⟩
  · have h5u : 5 * u ≤ 6 * u - 1 := by omega
    have hpow : (5 * u) ^ 3 ≤ (6 * u - 1) ^ 3 := Nat.pow_le_pow_left h5u 3
    have h125 : (5 * u) ^ 3 = 125 * u ^ 3 := by ring
    omega
  · have h5u : 5 * u ≤ 6 * u - 1 := by omega
    have hpow : (5 * u) ^ 3 ≤ (6 * u - 1) ^ 3 := Nat.pow_le_pow_left h5u 3
    have h125 : (5 * u) ^ 3 = 125 * u ^ 3 := by ring
    omega

end TruthMines.WaringCubesQuadraticAscent
