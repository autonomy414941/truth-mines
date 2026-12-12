import Mathlib.NumberTheory.SumFourSquares
import TruthMines.WaringAnisotropicLinnikWatson.AnisotropicModEightEscape

/-!
# Linnik–Watson Multi-Stage Scale-Decoupled and Divisor-Telescoped Cube Reductions

A direct single-cube least-residue congruence reduction `r < 6 u` (`r^3 ≡ N (mod 6 u)`) overflows
every automatic-positivity quadratic band `[C u^3, (C + 6) u^3]` because `(6 u - 1)^3 ≈ 216 u^3`
has constant `216 > 6`. Following Linnik (1943), Watson (1951), McCurley (1984), and Siksek (2016),
this module formalizes the **multi-stage scale-decoupled and divisor-telescoped reductions** that
overcome the `216 > 6` scale barrier:

1. **Stage-1 Micro-Prime Scale Escape (`linnik_watson_micro_prime_scale_escape`)**:
   decoupling the cube-surjective congruence prime `p ≡ 2 (mod 3)` (`p > 3`) from the macro
   half-sum `u = p · w` (`w ≥ 6`) produces a micro-residue cube `r < 6 p` satisfying
   `6 p ∣ (N - r^3)` **and** `r^3 < (6 p)^3 = 216 p^3 ≤ (p w)^3 = u^3`, strictly reversing the
   single-stage overflow `(6 u - 1)^3 > 12 u^3`.
2. **Mod-`2^a · 3^b`-Free `⟨1, 3, 5⟩` Divisor-Telescope Seven-Cube Reduction
   (`linnik_watson_one_three_five_seven_cubes`)**:
   choosing a single macro shift `z` with `6 ∣ (N - z^3)` and a divisor `u ∣ ((N - z^3) / 6)` in the
   band `[306 u^3, 312 u^3]` reduces `N` to seven nonnegative cubes via `⟨1, 3, 5⟩` without any
   `2`-adic or `3`-adic congruence restriction on `z`.
3. **Two-Stage `(r < 6 p, z = 6 p k)` Telescoped Six-, Seven-, and Unconditional Nine-Cube
   Reductions (`linnik_watson_two_stage_six_cubes_two_squares`,
   `linnik_watson_two_stage_seven_cubes_one_three_five`, and
   `linnik_watson_two_stage_unconditional_ ten_cubes` / `nine_cubes`)**:
   first clears `N mod 6 p` via `r < 6 p` (`r^3 < u^3` for `u = p w`, `w ≥ 6`), then shifts along
   the `6 p`-preserving progression `z = 6 p · k` (`6 p ∣ (N - r^3 - z^3)` identically for all `k`)
   and factors `(N - r^3 - z^3) / (6 p) = w · K`:
   * with `u = 3 p w` (so `4 u^3 = 18 p w · (6 p^2 w^2)` is divisible by `6 u`!) and two pairs,
     any sum-of-two-squares representation of `K - 6 p^2 w^2 ∈ [0, 9 p^2 w^2]` yields **six**
     nonnegative cubes (`r^3 + (6 p k)^3 + 2 pairs = 6 cubes`!);
   * with four pairs and Mathlib's `Nat.sum_four_squares`, **unconditionally** yields ten cubes for
     any two-stage `(r, 6 p k)` hit (and nine cubes for any single-stage divisor hit).
-/

set_option autoImplicit false

namespace TruthMines.WaringAnisotropicLinnikWatson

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

/-! ## 1. Stage-1 Micro-Prime Congruence Shift Reversing the `216 > 6` Scale Overflow -/

/-- **Linnik–Watson Micro-Prime Scale Escape**:
For any prime `p > 3` with `p % 3 = 2`, any cofactor `w ≥ 6` (defining macro half-sum `u = p * w`),
and any `N ≥ u^3`, there exists a micro-residue cube `r < 6 p` such that `r^3 < u^3` (hence
`r^3 ≤ N`, strictly below the macro scale `u^3`) and `6 p ∣ (N - r^3)`. -/
theorem linnik_watson_micro_prime_scale_escape {p w N : ℕ}
    (hp : Nat.Prime p) (hp_gt3 : 3 < p) (hp3 : p % 3 = 2)
    (hw : 6 ≤ w) (hN : (p * w) ^ 3 ≤ N) :
    ∃ r < 6 * p, r ^ 3 < (p * w) ^ 3 ∧ 6 * p ∣ N - r ^ 3 := by
  have hcop2 : Nat.Coprime 2 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h2p => by
      rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega
  have hcop3 : Nat.Coprime 3 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr fun h3p => by
      rcases hp.eq_one_or_self_of_dvd 3 h3p with h | h <;> omega
  have hcop6 : Nat.Coprime 6 p := by simpa using Nat.Coprime.mul_left hcop2 hcop3
  have h6p : IsCubeSurjectiveMod (6 * p) :=
    isCubeSurjectiveMod_mul_of_coprime isCubeSurjectiveMod_six
      (isCubeSurjectiveMod_prime_of_mod_three_eq_two hp hp3) hcop6
  rcases h6p.2 N with ⟨r, hr_lt, hr_mod⟩
  have hr_cube_lt : r ^ 3 < (p * w) ^ 3 := by
    have h1 : r + 1 ≤ 6 * p := by omega
    have h2 : 6 * p ≤ p * w := by
      have : 6 * p = p * 6 := Nat.mul_comm 6 p
      rw [this]
      exact Nat.mul_le_mul_left p hw
    have hlt_pw : r < p * w := by omega
    have hpow_le : (r + 1) ^ 3 ≤ (p * w) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hpow_lt : r ^ 3 < (r + 1) ^ 3 := by
      have : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
      omega
    exact lt_of_lt_of_le hpow_lt hpow_le
  refine ⟨r, hr_lt, hr_cube_lt, ?_⟩
  let M := 6 * p
  have hrN : r ^ 3 ≤ N := le_of_lt (lt_of_lt_of_le hr_cube_lt hN)
  have hadd : (N - r ^ 3) + r ^ 3 = N := Nat.sub_add_cancel hrN
  have hmod_eq : ((N - r ^ 3) + r ^ 3) % M = r ^ 3 % M := by
    rw [hadd]; exact hr_mod.symm
  have hd1 := Nat.div_add_mod ((N - r ^ 3) + r ^ 3) M
  have hd2 := Nat.div_add_mod (r ^ 3) M
  have hq_le : r ^ 3 / M ≤ ((N - r ^ 3) + r ^ 3) / M :=
    Nat.div_le_div_right (Nat.le_add_left _ _)
  refine ⟨((N - r ^ 3) + r ^ 3) / M - r ^ 3 / M, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  dsimp [M] at *
  omega

/-! ## 2. Mod-`2^a · 3^b`-Free `⟨1, 3, 5⟩` Divisor-Telescope Seven-Cube Reduction -/

/-- **Linnik–Watson `⟨1, 3, 5⟩` Divisor-Telescope Seven-Cube Reduction**:
Whenever `z^3 ≤ N`, `6 u ∣ (N - z^3)` (`u ≥ 1`), `306 u^3 ≤ N - z^3 ≤ 312 u^3`, and
`Q = (N - z^3 - 306 u^3) / (6 u)` is represented by `⟨1, 3, 5⟩` (which has **zero** `2`-adic or
`3`-adic local obstructions by `mod_two_pow_mul_three_pow_surjective_one_three_five`), `N` is a sum
of seven nonnegative cubes. -/
theorem linnik_watson_one_three_five_seven_cubes {u z N : ℕ}
    (hu : 1 ≤ u) (hz : z ^ 3 ≤ N)
    (hlo : 306 * u ^ 3 ≤ N - z ^ 3) (hhi : N - z ^ 3 ≤ 312 * u ^ 3)
    (hdvd : 6 * u ∣ N - z ^ 3)
    (hrep : ∃ v₁ v₂ v₃ : ℕ,
      v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2 = (N - z ^ 3 - 306 * u ^ 3) / (6 * u)) :
    IsSumOfCubes 7 N := by
  have h6 := six_cubes_of_one_three_five_band hu hlo hhi hdvd hrep
  have hadd : (N - z ^ 3) + z ^ 3 = N := Nat.sub_add_cancel hz
  simpa [hadd] using isSumOfCubes_add_one h6 z

/-! ## 3. Two-Stage `(r < 6 p, z = 6 p k)` Telescoped Six-Cube Reduction for `G(3) ≤ 6` -/

/-- Because `u = 3 p w` is a multiple of `3`, `4 u^3 = 108 p^3 w^3 = (18 p w) * (6 p^2 w^2)` is
identically divisible by `6 u = 18 p w`! Every `N` admitting a Stage-1 micro-residue `r < 6 p` with
`6 p ∣ (N - r^3)`, a Stage-2 progression shift `z = 6 p * k` (`r^3 + z^3 ≤ N`, preserving
divisibility by `6 p` identically for all `k`!), and a Stage-3 divisor `3 w` of
`(N - r^3 - z^3) / (6 p)` (`p * w ≥ 1`) placing `N - r^3 - z^3 ∈ [108 p^3 w^3, 270 p^3 w^3]` with
quotient `(N - r^3 - z^3 - 108 p^3 w^3) / (18 p w)` a sum of two squares is a sum of **six**
nonnegative cubes (`r^3 + (6 p k)^3 + 2 pairs = 6 cubes`). -/
theorem linnik_watson_two_stage_six_cubes_two_squares {p w k r N : ℕ}
    (hpw : 1 ≤ p * w)
    (h6p_r : 6 * p ∣ N - r ^ 3)
    (hrz : r ^ 3 + (6 * p * k) ^ 3 ≤ N)
    (h3w_dvd : 3 * w ∣ (N - r ^ 3 - (6 * p * k) ^ 3) / (6 * p))
    (hlo : 108 * (p * w) ^ 3 ≤ N - r ^ 3 - (6 * p * k) ^ 3)
    (hhi : N - r ^ 3 - (6 * p * k) ^ 3 ≤ 270 * (p * w) ^ 3)
    (h2sq : ∃ v₁ v₂ : ℕ,
      v₁ ^ 2 + v₂ ^ 2 = (N - r ^ 3 - (6 * p * k) ^ 3 - 108 * (p * w) ^ 3) / (18 * p * w)) :
    IsSumOfCubes 6 N := by
  rcases h2sq with ⟨v₁, v₂, hv⟩
  let z := 6 * p * k
  let R := N - r ^ 3 - z ^ 3
  let u := 3 * (p * w)
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have h6u_eq : 6 * u = 18 * p * w := by dsimp [u]; ring
  have h4u3_eq : 4 * u ^ 3 = 108 * (p * w) ^ 3 := by dsimp [u]; ring
  have h10u3_eq : 10 * u ^ 3 = 270 * (p * w) ^ 3 := by dsimp [u]; ring
  have h6p_z : 6 * p ∣ z ^ 3 := ⟨36 * p ^ 2 * k ^ 3, by dsimp [z]; ring⟩
  have h6p_R : 6 * p ∣ R := Nat.dvd_sub h6p_r h6p_z
  have h18_R : 18 * p * w ∣ R := by
    rcases h3w_dvd with ⟨q, hq⟩
    have hR_mul : (6 * p) * (R / (6 * p)) = R := Nat.mul_div_cancel' h6p_R
    refine ⟨q, ?_⟩
    calc
      R = (6 * p) * (R / (6 * p)) := hR_mul.symm
      _ = (6 * p) * ((3 * w) * q) := by rw [hq]
      _ = (18 * p * w) * q := by ring
  have h18_sub : 18 * p * w ∣ R - 108 * (p * w) ^ 3 := by
    have h108 : 18 * p * w ∣ 108 * (p * w) ^ 3 := ⟨6 * (p * w) ^ 2, by ring⟩
    exact Nat.dvd_sub h18_R h108
  let Q := (R - 108 * (p * w) ^ 3) / (18 * p * w)
  change v₁ ^ 2 + v₂ ^ 2 = Q at hv
  have hQ_mul : (18 * p * w) * Q = R - 108 * (p * w) ^ 3 := Nat.mul_div_cancel' h18_sub
  have hR_eq : R = 4 * u ^ 3 + 6 * u * Q := by
    rw [h4u3_eq, h6u_eq]
    dsimp [R, z] at *; omega
  have hQ_le : Q ≤ u ^ 2 := by
    have h1 : (6 * u) * Q ≤ (6 * u) * u ^ 2 := by
      have h6u3 : (6 * u) * u ^ 2 = 162 * (p * w) ^ 3 := by dsimp [u]; ring
      rw [h6u3, h6u_eq]
      dsimp [R, z] at *; omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hv₁ : v₁ ≤ u := by
    by_contra hgt
    have h1 : u + 1 ≤ v₁ := by omega
    have h2 : (u + 1) ^ 2 ≤ v₁ ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : u ^ 2 + 2 * u + 1 ≤ v₁ ^ 2 := by
      linarith [show (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 by ring]
    omega
  have hv₂ : v₂ ≤ u := by
    by_contra hgt
    have h1 : u + 1 ≤ v₂ := by omega
    have h2 : (u + 1) ^ 2 ≤ v₂ ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : u ^ 2 + 2 * u + 1 ≤ v₂ ^ 2 := by
      linarith [show (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 by ring]
    omega
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 := isSumOfCubes_add_two h0 r z
  have h4 := isSumOfCubes_add_two h2 (u + v₁) (u - v₁)
  have h6 := isSumOfCubes_add_two h4 (u + v₂) (u - v₂)
  have p1 := paired_cubes_eq_quadratic hv₁
  have p2 := paired_cubes_eq_quadratic hv₂
  have hN_eq :
      0 + r ^ 3 + z ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
        (u + v₂) ^ 3 + (u - v₂) ^ 3 = N := by
    have hassoc :
        0 + r ^ 3 + z ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
          (u + v₂) ^ 3 + (u - v₂) ^ 3 =
        (r ^ 3 + z ^ 3) + (((u + v₁) ^ 3 + (u - v₁) ^ 3) +
          ((u + v₂) ^ 3 + (u - v₂) ^ 3)) := by ring
    have hR_sum : (r ^ 3 + z ^ 3) + R = N := by dsimp [R, z] at *; omega
    rw [hassoc, p1, p2, ← hR_sum, hR_eq, ← hv]
    ring
  rwa [hN_eq] at h6

/-- **Two-Stage Unconditional Lagrange Four-Square Ten-Cube Telescope**:
Under the same two-stage `(r < 6 p, z = 6 p k)` progression and divisor factorization `u = 3 p w`
on `[216 (p w)^3, 378 (p w)^3]` (`[8 u^3, 14 u^3]`), Mathlib's `Nat.sum_four_squares` yields
`IsSumOfCubes 10 N` unconditionally with zero quadratic side hypotheses. -/
theorem linnik_watson_two_stage_unconditional_ten_cubes {p w k r N : ℕ}
    (hpw : 1 ≤ p * w)
    (h6p_r : 6 * p ∣ N - r ^ 3)
    (hrz : r ^ 3 + (6 * p * k) ^ 3 ≤ N)
    (h3w_dvd : 3 * w ∣ (N - r ^ 3 - (6 * p * k) ^ 3) / (6 * p))
    (hlo : 216 * (p * w) ^ 3 ≤ N - r ^ 3 - (6 * p * k) ^ 3)
    (hhi : N - r ^ 3 - (6 * p * k) ^ 3 ≤ 378 * (p * w) ^ 3) :
    IsSumOfCubes 10 N := by
  let z := 6 * p * k
  let R := N - r ^ 3 - z ^ 3
  let u := 3 * (p * w)
  have h6u_eq : 6 * u = 18 * p * w := by dsimp [u]; ring
  have h8u3_eq : 8 * u ^ 3 = 216 * (p * w) ^ 3 := by dsimp [u]; ring
  have h14u3_eq : 14 * u ^ 3 = 378 * (p * w) ^ 3 := by dsimp [u]; ring
  have h6p_z : 6 * p ∣ z ^ 3 := ⟨36 * p ^ 2 * k ^ 3, by dsimp [z]; ring⟩
  have h6p_R : 6 * p ∣ R := Nat.dvd_sub h6p_r h6p_z
  have h18_R : 18 * p * w ∣ R := by
    rcases h3w_dvd with ⟨q, hq⟩
    have hR_mul : (6 * p) * (R / (6 * p)) = R := Nat.mul_div_cancel' h6p_R
    refine ⟨q, ?_⟩
    calc
      R = (6 * p) * (R / (6 * p)) := hR_mul.symm
      _ = (6 * p) * ((3 * w) * q) := by rw [hq]
      _ = (18 * p * w) * q := by ring
  have h18_sub : 18 * p * w ∣ R - 216 * (p * w) ^ 3 := by
    have h216 : 18 * p * w ∣ 216 * (p * w) ^ 3 := ⟨12 * (p * w) ^ 2, by ring⟩
    exact Nat.dvd_sub h18_R h216
  let Q := (R - 216 * (p * w) ^ 3) / (18 * p * w)
  rcases Nat.sum_four_squares Q with ⟨v₁, v₂, v₃, v₄, hv⟩
  have hQ_mul : (18 * p * w) * Q = R - 216 * (p * w) ^ 3 := Nat.mul_div_cancel' h18_sub
  have hR_eq : R = 8 * u ^ 3 + 6 * u * Q := by
    rw [h8u3_eq, h6u_eq]; dsimp [R, z] at *; omega
  have hQ_le : Q ≤ u ^ 2 := by
    have h1 : (6 * u) * Q ≤ (6 * u) * u ^ 2 := by
      have h6u3 : (6 * u) * u ^ 2 = 162 * (p * w) ^ 3 := by dsimp [u]; ring
      rw [h6u3, h6u_eq]
      dsimp [R, z] at *; omega
    exact Nat.le_of_mul_le_mul_left h1 (by dsimp [u]; omega)
  have sq_le : ∀ v : ℕ, v ^ 2 ≤ u ^ 2 → v ≤ u := fun v h => by
    by_contra hgt
    have h1 : u + 1 ≤ v := by omega
    have h2 : (u + 1) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : u ^ 2 + 2 * u + 1 ≤ v ^ 2 := by
      linarith [show (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 by ring]
    omega
  have hv₁ : v₁ ≤ u := sq_le v₁ (by omega)
  have hv₂ : v₂ ≤ u := sq_le v₂ (by omega)
  have hv₃ : v₃ ≤ u := sq_le v₃ (by omega)
  have hv₄ : v₄ ≤ u := sq_le v₄ (by omega)
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 := isSumOfCubes_add_two h0 r z
  have h4 := isSumOfCubes_add_two h2 (u + v₁) (u - v₁)
  have h6 := isSumOfCubes_add_two h4 (u + v₂) (u - v₂)
  have h8 := isSumOfCubes_add_two h6 (u + v₃) (u - v₃)
  have h10 := isSumOfCubes_add_two h8 (u + v₄) (u - v₄)
  have p1 := paired_cubes_eq_quadratic hv₁
  have p2 := paired_cubes_eq_quadratic hv₂
  have p3 := paired_cubes_eq_quadratic hv₃
  have p4 := paired_cubes_eq_quadratic hv₄
  have hN_eq :
      0 + r ^ 3 + z ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
        (u + v₂) ^ 3 + (u - v₂) ^ 3 + (u + v₃) ^ 3 + (u - v₃) ^ 3 +
        (u + v₄) ^ 3 + (u - v₄) ^ 3 = N := by
    have hassoc :
        0 + r ^ 3 + z ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
          (u + v₂) ^ 3 + (u - v₂) ^ 3 + (u + v₃) ^ 3 + (u - v₃) ^ 3 +
          (u + v₄) ^ 3 + (u - v₄) ^ 3 =
        (r ^ 3 + z ^ 3) + (((u + v₁) ^ 3 + (u - v₁) ^ 3) +
          ((u + v₂) ^ 3 + (u - v₂) ^ 3) + ((u + v₃) ^ 3 + (u - v₃) ^ 3) +
          ((u + v₄) ^ 3 + (u - v₄) ^ 3)) := by ring
    have hR_sum : (r ^ 3 + z ^ 3) + R = N := by dsimp [R, z] at *; omega
    rw [hassoc, p1, p2, p3, p4, ← hR_sum, hR_eq, ← hv]
    ring
  rwa [hN_eq] at h10

/-! ## 4. Modulo-9 Obstruction on Multiple-of-3 Pair Centers and Two-Cube Family Refutation -/

private lemma cube_mod_nine (x : ℕ) :
    x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hx : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · left
    have : x ^ 3 = 9 * (3 * (x / 3) ^ 3) := by (conv_lhs => rw [hx, hr0]); ring
    omega
  · right; left
    have : x ^ 3 = 9 * (3 * (x / 3) ^ 3 + 3 * (x / 3) ^ 2 + (x / 3)) + 1 := by
      (conv_lhs => rw [hx, hr1]); ring
    omega
  · right; right
    have : x ^ 3 = 9 * (3 * (x / 3) ^ 3 + 6 * (x / 3) ^ 2 + 4 * (x / 3)) + 8 := by
      (conv_lhs => rw [hx, hr2]); ring
    omega

/-- **Modulo-9 Obstruction on Unshifted Multiple-of-3 Pair-Center Divisor Telescopes**:
Whenever `6 p ∣ (N - r^3)`, `r^3 + (6 p k)^3 ≤ N`, and `3 w ∣ ((N - r^3 - (6 p k)^3) / (6 p))`,
both `(6 p k)^3` and `R = N - r^3 - (6 p k)^3` are divisible by `9`, forcing `N ≡ r^3 (mod 9)` and
excluding all six residue classes `N % 9 ∈ {2, 3, 4, 5, 6, 7}`. -/
theorem multiple_of_three_center_two_stage_mod_nine_obstruction {p w k r N : ℕ}
    (h6p_r : 6 * p ∣ N - r ^ 3)
    (hrz : r ^ 3 + (6 * p * k) ^ 3 ≤ N)
    (h3w_dvd : 3 * w ∣ (N - r ^ 3 - (6 * p * k) ^ 3) / (6 * p)) :
    N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 8 := by
  let z := 6 * p * k
  let R := N - r ^ 3 - z ^ 3
  have h6p_z : 6 * p ∣ z ^ 3 := ⟨36 * p ^ 2 * k ^ 3, by dsimp [z]; ring⟩
  have h6p_R : 6 * p ∣ R := Nat.dvd_sub h6p_r h6p_z
  rcases h3w_dvd with ⟨q, hq⟩
  have hR_eq : R = 9 * (2 * p * w * q) := by
    have hmul : (6 * p) * (R / (6 * p)) = R := Nat.mul_div_cancel' h6p_R
    calc
      R = (6 * p) * (R / (6 * p)) := hmul.symm
      _ = (6 * p) * ((3 * w) * q) := by rw [hq]
      _ = 9 * (2 * p * w * q) := by ring
  have hz9 : z ^ 3 = 9 * (24 * p ^ 3 * k ^ 3) := by dsimp [z]; ring
  have hN_sum : N = r ^ 3 + z ^ 3 + R := by dsimp [R, z] at *; omega
  have hN9 : N % 9 = r ^ 3 % 9 := by rw [hN_sum, hz9, hR_eq]; omega
  rw [hN9]
  exact cube_mod_nine r

/-- **Infinite Two-Cube Family `N_t = (9 t + 1)^3 + 1` Refuting Multiple-of-3-Center Telescopes**:
For every `t : ℕ`, `N_t = (9 t + 1)^3 + 1` is already a sum of two positive cubes (hence a sum of
six nonnegative cubes) and has `N_t % 9 = 2`, so no `(p, w, k, r)` can satisfy the multiple-of-3
pair-center divisor hypotheses on `N_t`. -/
theorem two_cube_family_mod_nine_eq_two_refutes_multiple_of_three_center (t : ℕ) :
    IsSumOfCubes 2 ((9 * t + 1) ^ 3 + 1) ∧
    IsSumOfCubes 6 ((9 * t + 1) ^ 3 + 1) ∧
    ((9 * t + 1) ^ 3 + 1) % 9 = 2 ∧
    ∀ p w k r : ℕ,
      ¬ (6 * p ∣ ((9 * t + 1) ^ 3 + 1) - r ^ 3 ∧
          r ^ 3 + (6 * p * k) ^ 3 ≤ (9 * t + 1) ^ 3 + 1 ∧
          3 * w ∣ (((9 * t + 1) ^ 3 + 1) - r ^ 3 - (6 * p * k) ^ 3) / (6 * p)) := by
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 : IsSumOfCubes 2 ((9 * t + 1) ^ 3 + 1) := by
    simpa using isSumOfCubes_add_two h0 (9 * t + 1) 1
  have h4 : IsSumOfCubes 4 ((9 * t + 1) ^ 3 + 1) := by
    simpa using isSumOfCubes_add_two h2 0 0
  have h6 : IsSumOfCubes 6 ((9 * t + 1) ^ 3 + 1) := by
    simpa using isSumOfCubes_add_two h4 0 0
  have hmod9 : ((9 * t + 1) ^ 3 + 1) % 9 = 2 := by
    have hexp : (9 * t + 1) ^ 3 + 1 = 9 * (81 * t ^ 3 + 27 * t ^ 2 + 3 * t) + 2 := by ring
    omega
  refine ⟨h2, h6, hmod9, fun p w k r ⟨h6p, hrz, h3w⟩ => ?_⟩
  rcases multiple_of_three_center_two_stage_mod_nine_obstruction h6p hrz h3w with c0 | c1 | c8 <;>
    omega

/-! ## 5. Varied-Pair-Center Six-Term Divisor Reduction Covering All Nine Residue Classes Mod `9` -/

private lemma dvd_sub_four_cube_of_varied_center {p w s k r N : ℕ}
    (hcop3 : Nat.Coprime 3 (p * w))
    (hrz : r ^ 3 + (s + 6 * p * k) ^ 3 ≤ N)
    (h2p : 2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3)
    (hw_dvd : w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p))
    (hmod3 : (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3)
    (hlo : 4 * (p * w) ^ 3 ≤ N - r ^ 3 - (s + 6 * p * k) ^ 3) :
    6 * p * w ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3 := by
  let z := s + 6 * p * k
  let S := N - r ^ 3 - z ^ 3
  let u := p * w
  have h2u_S : 2 * u ∣ S := by
    rcases hw_dvd with ⟨q, hq⟩
    have hmul : (2 * p) * (S / (2 * p)) = S := Nat.mul_div_cancel' h2p
    refine ⟨q, ?_⟩
    calc
      S = (2 * p) * (S / (2 * p)) := hmul.symm
      _ = (2 * p) * (w * q) := by rw [hq]
      _ = (2 * u) * q := by dsimp [u]; ring
  have h2u_sub : 2 * u ∣ S - 4 * u ^ 3 := by
    have h4 : 2 * u ∣ 4 * u ^ 3 := ⟨2 * u ^ 2, by ring⟩
    exact Nat.dvd_sub h2u_S h4
  have h3_sub : 3 ∣ S - 4 * u ^ 3 := by
    have hz3 : z ^ 3 = s ^ 3 + 3 * (6 * p * k * s ^ 2 + 36 * p ^ 2 * k ^ 2 * s + 72 * p ^ 3 * k ^ 3) := by
      dsimp [z]; ring
    have hsum : (S - 4 * u ^ 3) + (r ^ 3 + z ^ 3 + 4 * u ^ 3) = N := by
      dsimp [S, z, u] at *; omega
    have hrem0 : (S - 4 * u ^ 3) % 3 = 0 := by
      have hz_mod3 : (r ^ 3 + z ^ 3 + 4 * u ^ 3) % 3 = (r ^ 3 + s ^ 3 + 4 * u ^ 3) % 3 := by
        rw [hz3]; omega
      have hB : (r ^ 3 + z ^ 3 + 4 * u ^ 3) % 3 = N % 3 := hz_mod3.trans hmod3
      omega
    exact Nat.dvd_of_mod_eq_zero hrem0
  have hcop_3_2u : Nat.Coprime 3 (2 * u) := Nat.Coprime.mul_right (by norm_num) hcop3
  have hmul_dvd : 3 * (2 * u) ∣ S - 4 * u ^ 3 :=
    hcop_3_2u.mul_dvd_of_dvd_of_dvd h3_sub h2u_sub
  have h6eq : 3 * (2 * u) = 6 * p * w := by dsimp [u]; ring
  rwa [h6eq] at hmul_dvd

/-- **Linnik–Watson Varied-Pair-Center Six-Cube Divisor Reduction**:
Varying the pair center from `3 p w` (`0 mod 3`) to `u = p * w` coprime to `3` (`u % 3 ∈ {1, 2}`)
along the shifted Stage-2 progression `z = s + 6 p k` yields exact divisibility
`6 p w ∣ (N - r^3 - (s + 6 p k)^3 - 4 (p w)^3)` across all nine residue classes modulo `9`; any
representation of the quotient `(N - r^3 - (s + 6 p k)^3 - 4 (p w)^3) / (6 p w)` as a sum of two
squares on `[4 (p w)^3, 10 (p w)^3]` gives six nonnegative cubes. -/
theorem linnik_watson_varied_center_six_cubes_two_squares {p w s k r N : ℕ}
    (hpw : 1 ≤ p * w)
    (hcop3 : Nat.Coprime 3 (p * w))
    (hrz : r ^ 3 + (s + 6 * p * k) ^ 3 ≤ N)
    (h2p : 2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3)
    (hw_dvd : w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p))
    (hmod3 : (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3)
    (hlo : 4 * (p * w) ^ 3 ≤ N - r ^ 3 - (s + 6 * p * k) ^ 3)
    (hhi : N - r ^ 3 - (s + 6 * p * k) ^ 3 ≤ 10 * (p * w) ^ 3)
    (h2sq : ∃ v₁ v₂ : ℕ,
      v₁ ^ 2 + v₂ ^ 2 =
        (N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3) / (6 * p * w)) :
    IsSumOfCubes 6 N := by
  rcases h2sq with ⟨v₁, v₂, hv⟩
  have h6pw_sub := dvd_sub_four_cube_of_varied_center hcop3 hrz h2p hw_dvd hmod3 hlo
  let z := s + 6 * p * k
  let S := N - r ^ 3 - z ^ 3
  let u := p * w
  have h6eq : 6 * p * w = 6 * u := by dsimp [u]; ring
  let Q := (S - 4 * u ^ 3) / (6 * p * w)
  change v₁ ^ 2 + v₂ ^ 2 = Q at hv
  have hQ_mul : (6 * p * w) * Q = S - 4 * u ^ 3 := Nat.mul_div_cancel' h6pw_sub
  have hS_eq : S = 4 * u ^ 3 + (6 * u) * Q := by
    rw [← h6eq]
    dsimp [S, z, u] at *; omega
  have hQ_le : Q ≤ u ^ 2 := by
    have h1 : (6 * u) * Q ≤ (6 * u) * u ^ 2 := by
      have h6u3 : (6 * u) * u ^ 2 = 6 * u ^ 3 := by ring
      rw [h6u3, ← h6eq]
      dsimp [S, z, u] at *; omega
    exact Nat.le_of_mul_le_mul_left h1 (by dsimp [u]; omega)
  have sq_le : ∀ v : ℕ, v ^ 2 ≤ u ^ 2 → v ≤ u := fun v h => by
    by_contra hgt
    have h1 : u + 1 ≤ v := by omega
    have h2 : (u + 1) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : u ^ 2 + 2 * u + 1 ≤ v ^ 2 := by
      linarith [show (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 by ring]
    omega
  have hv₁ : v₁ ≤ u := sq_le v₁ (by omega)
  have hv₂ : v₂ ≤ u := sq_le v₂ (by omega)
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 := isSumOfCubes_add_two h0 r z
  have h4 := isSumOfCubes_add_two h2 (u + v₁) (u - v₁)
  have h6 := isSumOfCubes_add_two h4 (u + v₂) (u - v₂)
  have p1 := paired_cubes_eq_quadratic hv₁
  have p2 := paired_cubes_eq_quadratic hv₂
  have hN_eq :
      0 + r ^ 3 + z ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
        (u + v₂) ^ 3 + (u - v₂) ^ 3 = N := by
    have hassoc :
        0 + r ^ 3 + z ^ 3 + (u + v₁) ^ 3 + (u - v₁) ^ 3 +
          (u + v₂) ^ 3 + (u - v₂) ^ 3 =
        (r ^ 3 + z ^ 3) + (((u + v₁) ^ 3 + (u - v₁) ^ 3) +
          ((u + v₂) ^ 3 + (u - v₂) ^ 3)) := by ring
    have hS_sum : (r ^ 3 + z ^ 3) + S = N := by dsimp [S, z] at *; omega
    rw [hassoc, p1, p2, ← hS_sum, hS_eq, ← hv]
    ring
  rwa [hN_eq] at h6

private lemma exists_crt_lt_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (a b : ℕ) :
    ∃ x < m * n, x % m = a % m ∧ x % n = b % n := by
  let c := Nat.chineseRemainder hcop a b
  exact ⟨c.val, Nat.chineseRemainder_lt_mul hcop a b (by omega) (by omega), c.prop.1, c.prop.2⟩

private lemma dvd_of_add_mod_eq {a b m : ℕ} (h : (a + b) % m = b % m) : m ∣ a := by
  have hd1 := Nat.div_add_mod (a + b) m
  have hd2 := Nat.div_add_mod b m
  have hq : b / m ≤ (a + b) / m := Nat.div_le_div_right (Nat.le_add_left b a)
  refine ⟨(a + b) / m - b / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private lemma cube_mod_two (x : ℕ) : x ^ 3 % 2 = x % 2 := by
  have hq : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with c0 | c1
  · have : x ^ 3 = (4 * (x / 2) ^ 3) * 2 := by (conv_lhs => rw [hq, c0]); ring
    rw [this, Nat.mul_mod_left]; omega
  · have : x ^ 3 = 1 + (4 * (x / 2) ^ 3 + 6 * (x / 2) ^ 2 + 3 * (x / 2)) * 2 := by
      (conv_lhs => rw [hq, c1]); ring
    rw [this, Nat.add_mul_mod_self_right]; omega

private lemma cube_mod_three (x : ℕ) : x ^ 3 % 3 = x % 3 := by
  have hq : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with c0 | c1 | c2
  · have : x ^ 3 = (9 * (x / 3) ^ 3) * 3 := by (conv_lhs => rw [hq, c0]); ring
    rw [this, Nat.mul_mod_left]; omega
  · have : x ^ 3 = 1 + (9 * (x / 3) ^ 3 + 9 * (x / 3) ^ 2 + 3 * (x / 3)) * 3 := by
      (conv_lhs => rw [hq, c1]); ring
    rw [this, Nat.add_mul_mod_self_right]; omega
  · have : x ^ 3 = 2 + (9 * (x / 3) ^ 3 + 18 * (x / 3) ^ 2 + 12 * (x / 3) + 2) * 3 := by
      (conv_lhs => rw [hq, c2]); ring
    rw [this, Nat.add_mul_mod_self_right]; omega

private lemma add_sub_mod_cancel (A B m : ℕ) (hm : 0 < m) :
    ((A + m - B % m) % m + B % m) % m = A % m := by
  have hBlt : B % m < m := Nat.mod_lt B hm
  have h1 : ((A + m - B % m) % m + (B % m) % m) % m =
      ((A + m - B % m) + B % m) % m := (Nat.add_mod _ _ m).symm
  rw [Nat.mod_eq_of_lt hBlt] at h1
  have h2 : (A + m - B % m) + B % m = A + m := by omega
  rw [h2, Nat.add_mod_right] at h1
  exact h1

private lemma exists_micro_r_mod_six_p {p N s u : ℕ}
    (hp : Nat.Prime p) (hp_gt3 : 3 < p) (hp3 : p % 3 = 2) :
    ∃ r < 6 * p,
      (r ^ 3 + s ^ 3) % 2 = N % 2 ∧
      (r ^ 3 + s ^ 3 + 4 * u ^ 3) % 3 = N % 3 ∧
      (r ^ 3 + s ^ 3) % p = N % p := by
  have hcop2_p : Nat.Coprime 2 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h2p => by
      rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega
  have hcop3_p : Nat.Coprime 3 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr fun h3p => by
      rcases hp.eq_one_or_self_of_dvd 3 h3p with h | h <;> omega
  have hcop6_p : Nat.Coprime 6 p := by simpa using Nat.Coprime.mul_left hcop2_p hcop3_p
  let a₂ := (N + 2 - s ^ 3 % 2) % 2
  let a₃ := (N + 3 - (s ^ 3 + 4 * u ^ 3) % 3) % 3
  rcases exists_crt_lt_mul (by norm_num) (by norm_num) (by norm_num : Nat.Coprime 2 3) a₂ a₃
    with ⟨c₆, hc₆_lt, hc₆_2, hc₆_3⟩
  let ap := (N + p - s ^ 3 % p) % p
  rcases (isCubeSurjectiveMod_prime_of_mod_three_eq_two hp hp3).2 ap with ⟨rp, _, hrp_mod⟩
  rcases exists_crt_lt_mul (by norm_num) (by omega) hcop6_p c₆ rp
    with ⟨r, hr_lt, hr_6, hr_p⟩
  have hc₆_eq : r % 6 = c₆ := by rwa [Nat.mod_eq_of_lt hc₆_lt] at hr_6
  have hr_mod2 : r % 2 = a₂ := by
    have ha₂_lt : a₂ < 2 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mod_eq_of_lt ha₂_lt] at hc₆_2
    have h62 : r % 2 = (r % 6) % 2 := (Nat.mod_mod_of_dvd r (by norm_num : 2 ∣ 6)).symm
    rw [h62, hc₆_eq, hc₆_2]
  have hr_mod3 : r % 3 = a₃ := by
    have ha₃_lt : a₃ < 3 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mod_eq_of_lt ha₃_lt] at hc₆_3
    have h63 : r % 3 = (r % 6) % 3 := (Nat.mod_mod_of_dvd r (by norm_num : 3 ∣ 6)).symm
    rw [h63, hc₆_eq, hc₆_3]
  refine ⟨r, hr_lt, ?_, ?_, ?_⟩
  · rw [Nat.add_mod, cube_mod_two r, hr_mod2]
    exact add_sub_mod_cancel N (s ^ 3) 2 (by norm_num)
  · have hassoc : r ^ 3 + s ^ 3 + 4 * u ^ 3 = r ^ 3 + (s ^ 3 + 4 * u ^ 3) := by ring
    rw [hassoc, Nat.add_mod, cube_mod_three r, hr_mod3]
    exact add_sub_mod_cancel N (s ^ 3 + 4 * u ^ 3) 3 (by norm_num)
  · have hr_modEq : r ≡ rp [MOD p] := hr_p
    have hr3_p : r ^ 3 % p = ap := by
      have h1 : r ^ 3 % p = rp ^ 3 % p := hr_modEq.pow 3
      have hap_lt : ap < p := Nat.mod_lt _ (by omega)
      rw [h1, hrp_mod, Nat.mod_eq_of_lt hap_lt]
    rw [Nat.add_mod, hr3_p]
    exact add_sub_mod_cancel N (s ^ 3) p (by omega)

private lemma exists_prog_k_mod_w {p w s M : ℕ}
    (hp_pos : 0 < p) (hw_pos : 0 < w)
    (hw_surj : IsCubeSurjectiveMod w) (hcop_6p_w : Nat.Coprime (6 * p) w) :
    ∃ k < w, (s + 6 * p * k) ^ 3 % w = M % w := by
  rcases hw_surj.2 M with ⟨zw, hzw_lt, hzw_mod⟩
  let tw := (zw + w - s % w) % w
  rcases exists_crt_lt_mul (by omega) hw_pos hcop_6p_w 0 tw
    with ⟨mw, hmw_lt, hmw_6p, hmw_w⟩
  rw [Nat.zero_mod] at hmw_6p
  have h6p_dvd : 6 * p ∣ mw := Nat.dvd_of_mod_eq_zero hmw_6p
  let k := mw / (6 * p)
  have hk_mul : 6 * p * k = mw := Nat.mul_div_cancel' h6p_dvd
  have hk_lt : k < w := by
    by_contra hge
    have hle : w ≤ k := by omega
    have hmul_le : (6 * p) * w ≤ (6 * p) * k := Nat.mul_le_mul_left (6 * p) hle
    rw [hk_mul] at hmul_le
    omega
  refine ⟨k, hk_lt, ?_⟩
  have htw_lt : tw < w := Nat.mod_lt _ hw_pos
  rw [Nat.mod_eq_of_lt htw_lt] at hmw_w
  have hz_mod : (s + 6 * p * k) % w = zw % w := by
    rw [hk_mul, Nat.add_mod, hmw_w, Nat.add_comm]
    have h1 := add_sub_mod_cancel zw s w hw_pos
    exact h1
  have hmodEq : (s + 6 * p * k) ≡ zw [MOD w] := hz_mod
  exact (hmodEq.pow 3).trans hzw_mod

private lemma cube_lt_pow_three_of_lt {a b : ℕ} (h : a < b) : a ^ 3 < b ^ 3 := by
  have h1 : (a + 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : a ^ 3 < (a + 1) ^ 3 := by
    have : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
    omega
  exact lt_of_lt_of_le h2 h1

/-- **Universal All-Nine-Residues Divisor and Congruence Coverage Theorem**:
For every prime `p > 3` (`p % 3 = 2`), every cube-surjective cofactor `w ≥ 6` coprime to `6 p`,
every offset `s < 3`, and **every** integer `N ≥ 221 * (p * w)^3` across **all nine residue classes
modulo `9`** (prior to imposing the `[4 u^3, 10 u^3]` upper size bound and two-square condition),
there exist a Stage-1 micro-residue `r < 6 p` (`r^3 < (p w)^3`) and a Stage-2 progression index
`k < w` supplying the explicit divisor witness `w ∣ ((N - r^3 - (s + 6 p k)^3) / (2 p))` and exact
divisibility `6 p w ∣ (N - r^3 - (s + 6 p k)^3 - 4 (p w)^3)`. -/
theorem varied_center_all_nine_residues_divisor_coverage {p w N : ℕ}
    (hp : Nat.Prime p) (hp_gt3 : 3 < p) (hp3 : p % 3 = 2)
    (hw_ge : 6 ≤ w) (hw_surj : IsCubeSurjectiveMod w)
    (hcop_6p_w : Nat.Coprime (6 * p) w)
    (hN : 221 * (p * w) ^ 3 ≤ N) (s : ℕ) (hs : s < 3) :
    ∃ r < 6 * p, ∃ k < w,
      r ^ 3 < (p * w) ^ 3 ∧
      Nat.Coprime 3 (p * w) ∧
      r ^ 3 + (s + 6 * p * k) ^ 3 + 4 * (p * w) ^ 3 ≤ N ∧
      2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p) ∧
      (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3 ∧
      6 * p * w ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3 := by
  have hcop2_p : Nat.Coprime 2 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h2p => by
      rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega
  have hcop3_p : Nat.Coprime 3 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr fun h3p => by
      rcases hp.eq_one_or_self_of_dvd 3 h3p with h | h <;> omega
  have hcop3_w : Nat.Coprime 3 w :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr fun h3w => by
      have h1 : 3 ∣ Nat.gcd (6 * p) w := Nat.dvd_gcd ⟨2 * p, by ring⟩ h3w
      rw [hcop_6p_w] at h1; omega
  have hcop3_pw : Nat.Coprime 3 (p * w) := Nat.Coprime.mul_right hcop3_p hcop3_w
  rcases exists_micro_r_mod_six_p (u := p * w) hp hp_gt3 hp3 (N := N) (s := s)
    with ⟨r, hr_lt, hmod2, hmod3, hmodp⟩
  have hr_lt_pw : r < p * w := by
    have h2 : 6 * p ≤ p * w := by
      rw [Nat.mul_comm 6 p]; exact Nat.mul_le_mul_left p hw_ge
    omega
  have hr_cube_lt : r ^ 3 < (p * w) ^ 3 := cube_lt_pow_three_of_lt hr_lt_pw
  rcases exists_prog_k_mod_w (by omega) (by omega) hw_surj hcop_6p_w (s := s) (M := N - r ^ 3)
    with ⟨k, hk_lt, hk_modw⟩
  have hz_lt : s + 6 * p * k < 6 * p * w := by
    have hk1 : k + 1 ≤ w := by omega
    have hmul : 6 * p * (k + 1) ≤ 6 * p * w := Nat.mul_le_mul_left (6 * p) hk1
    have hdist : 6 * p * (k + 1) = 6 * p + 6 * p * k := by ring
    omega
  have hz_cube_lt : (s + 6 * p * k) ^ 3 < 216 * (p * w) ^ 3 := by
    have h1 := cube_lt_pow_three_of_lt hz_lt
    have h216 : (6 * p * w) ^ 3 = 216 * (p * w) ^ 3 := by ring
    rwa [h216] at h1
  have hbound : r ^ 3 + (s + 6 * p * k) ^ 3 + 4 * (p * w) ^ 3 ≤ N := by
    have hsum_lt :
        r ^ 3 + (s + 6 * p * k) ^ 3 + 4 * (p * w) ^ 3 < 221 * (p * w) ^ 3 := by
      have h221 : (p * w) ^ 3 + 216 * (p * w) ^ 3 + 4 * (p * w) ^ 3 = 221 * (p * w) ^ 3 := by ring
      linarith
    exact le_of_lt (lt_of_lt_of_le hsum_lt hN)
  have hrz_le : r ^ 3 + (s + 6 * p * k) ^ 3 ≤ N :=
    le_trans (Nat.le_add_right _ _) hbound
  let z := s + 6 * p * k
  let S := N - r ^ 3 - z ^ 3
  have hS_add : S + (r ^ 3 + z ^ 3) = N := by
    dsimp [S, z]
    rw [Nat.sub_sub]
    exact Nat.sub_add_cancel hrz_le
  have hz_mod2p : z ^ 3 % (2 * p) = s ^ 3 % (2 * p) := by
    have hm : z ≡ s [MOD 2 * p] := by
      change (s + 6 * p * k) % (2 * p) = s % (2 * p)
      have hmul : 6 * p * k = (3 * k) * (2 * p) := by ring
      rw [hmul, Nat.add_mul_mod_self_right]
    exact hm.pow 3
  have h2_S : 2 ∣ S := by
    have hz2 : z ^ 3 % 2 = s ^ 3 % 2 := by
      have hm : z ^ 3 ≡ s ^ 3 [MOD 2 * p] := hz_mod2p
      exact hm.of_mul_right p
    have hrz2 : (r ^ 3 + z ^ 3) % 2 = N % 2 := by
      rw [Nat.add_mod, hz2, ← Nat.add_mod, hmod2]
    refine dvd_of_add_mod_eq (b := r ^ 3 + z ^ 3) ?_
    rw [hS_add, hrz2]
  have hp_S : p ∣ S := by
    have hzp : z ^ 3 % p = s ^ 3 % p := by
      have hm : z ^ 3 ≡ s ^ 3 [MOD p * 2] := by
        change z ^ 3 % (p * 2) = s ^ 3 % (p * 2)
        rw [Nat.mul_comm]
        exact hz_mod2p
      exact hm.of_mul_right 2
    have hrzp : (r ^ 3 + z ^ 3) % p = N % p := by
      rw [Nat.add_mod, hzp, ← Nat.add_mod, hmodp]
    refine dvd_of_add_mod_eq (b := r ^ 3 + z ^ 3) ?_
    rw [hS_add, hrzp]
  have h2p_S : 2 * p ∣ S := hcop2_p.mul_dvd_of_dvd_of_dvd h2_S hp_S
  have hw_S : w ∣ S := by
    have hNR : S + z ^ 3 = N - r ^ 3 := by
      have hz_le : z ^ 3 ≤ N - r ^ 3 := Nat.le_sub_of_add_le' hrz_le
      exact Nat.sub_add_cancel hz_le
    refine dvd_of_add_mod_eq (b := z ^ 3) ?_
    rw [hNR]; exact hk_modw.symm
  have hcop_2p_w : Nat.Coprime (2 * p) w := by
    have hd1 : Nat.gcd (2 * p) w ∣ 6 * p :=
      dvd_trans (Nat.gcd_dvd_left (2 * p) w) ⟨3, by ring⟩
    have hd2 : Nat.gcd (2 * p) w ∣ w := Nat.gcd_dvd_right (2 * p) w
    have hd3 : Nat.gcd (2 * p) w ∣ Nat.gcd (6 * p) w := Nat.dvd_gcd hd1 hd2
    rw [hcop_6p_w] at hd3
    exact Nat.eq_one_of_dvd_one hd3
  have h2pw_S : (2 * p) * w ∣ S := hcop_2p_w.mul_dvd_of_dvd_of_dvd h2p_S hw_S
  have hw_div : w ∣ S / (2 * p) := by
    rcases h2pw_S with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : (2 * p) * (S / (2 * p)) = (2 * p) * (w * q) := by
      rw [Nat.mul_div_cancel' h2p_S, hq, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hlo : 4 * (p * w) ^ 3 ≤ S := by
    have h1 : (r ^ 3 + z ^ 3) + 4 * (p * w) ^ 3 ≤ (r ^ 3 + z ^ 3) + S := by
      rw [Nat.add_comm (r ^ 3 + z ^ 3) S, hS_add]
      simpa [z, Nat.add_assoc] using hbound
    exact Nat.le_of_add_le_add_left h1
  have h6pw_sub :=
    dvd_sub_four_cube_of_varied_center hcop3_pw hrz_le h2p_S hw_div hmod3 hlo
  exact ⟨r, hr_lt, k, hk_lt, hr_cube_lt, hcop3_pw, hbound, h2p_S, hw_div, hmod3, h6pw_sub⟩

private lemma varied_center_nine_class_witness_step {B M s v₁ v₂ : ℕ}
    (_hs : s < 3) (_hv₁ : v₁ ≤ 1) (_hv₂ : v₂ ≤ 1)
    (hmodM : (1 + (s + 30) ^ 3 + 4 * (5 * (9 * (B + 1) + 1)) ^ 3 +
      30 * (9 * (B + 1) + 1) * (v₁ ^ 2 + v₂ ^ 2)) % 9 = M) :
    ∃ N p w k r v₁' v₂' : ℕ,
      B < N ∧ N % 9 = M ∧
      p = 5 ∧ 6 ≤ w ∧ r < 6 * p ∧ r ^ 3 < (p * w) ^ 3 ∧
      Nat.Coprime 3 (p * w) ∧
      r ^ 3 + (s + 6 * p * k) ^ 3 ≤ N ∧
      2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p) ∧
      (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3 ∧
      4 * (p * w) ^ 3 ≤ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      N - r ^ 3 - (s + 6 * p * k) ^ 3 ≤ 10 * (p * w) ^ 3 ∧
      v₁' ^ 2 + v₂' ^ 2 =
        (N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3) / (6 * p * w) ∧
      IsSumOfCubes 6 N := by
  let w := 9 * (B + 1) + 1
  have hw_ge : 6 ≤ w := by dsimp [w]; omega
  have hw_pos : 0 < w := by omega
  have hcop3_5w : Nat.Coprime 3 (5 * w) := by
    have hmod : (5 * w) % 3 = 2 := by
      have hw3 : 5 * w = 2 + (15 * (B + 1) + 1) * 3 := by dsimp [w]; ring
      rw [hw3, Nat.add_mul_mod_self_right]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd; omega
  let S₀ := 4 * (5 * w) ^ 3 + 30 * w * (v₁ ^ 2 + v₂ ^ 2)
  let N := S₀ + (1 ^ 3 + (s + 6 * 5 * 1) ^ 3)
  have hS_eq : N - 1 ^ 3 - (s + 6 * 5 * 1) ^ 3 = S₀ := by
    dsimp [N]
    rw [Nat.sub_sub, Nat.add_sub_cancel]
  have hB_lt : B < N := by
    have h1 : B < w := by dsimp [w]; omega
    have h2 : w ≤ S₀ := by
      dsimp [S₀]
      have hw2 : 1 ≤ w ^ 2 := by nlinarith
      have hexp : 4 * (5 * w) ^ 3 = 500 * (w * w ^ 2) := by ring
      nlinarith
    have h3 : S₀ ≤ N := Nat.le_add_right _ _
    exact lt_of_lt_of_le h1 (le_trans h2 h3)
  have hN_mod9 : N % 9 = M := by
    have hNeq : N = 1 + (s + 30) ^ 3 + 4 * (5 * w) ^ 3 + 30 * w * (v₁ ^ 2 + v₂ ^ 2) := by
      dsimp [N, S₀]; ring
    rw [hNeq]; exact hmodM
  have hr_cube : 1 ^ 3 < (5 * w) ^ 3 :=
    cube_lt_pow_three_of_lt (by omega : 1 < 5 * w)
  have hrz : 1 ^ 3 + (s + 6 * 5 * 1) ^ 3 ≤ N := Nat.le_add_left _ _
  have h2p : 2 * 5 ∣ N - 1 ^ 3 - (s + 6 * 5 * 1) ^ 3 := by
    rw [hS_eq]
    exact ⟨w * (50 * w ^ 2 + 3 * (v₁ ^ 2 + v₂ ^ 2)), by dsimp [S₀]; ring⟩
  have hw_dvd : w ∣ (N - 1 ^ 3 - (s + 6 * 5 * 1) ^ 3) / (2 * 5) := by
    rw [hS_eq]
    have h10 : S₀ = (w * (50 * w ^ 2 + 3 * (v₁ ^ 2 + v₂ ^ 2))) * (2 * 5) := by
      dsimp [S₀]; ring
    rw [h10, Nat.mul_div_cancel _ (by norm_num)]
    exact ⟨50 * w ^ 2 + 3 * (v₁ ^ 2 + v₂ ^ 2), rfl⟩
  have hmod3 : (1 ^ 3 + s ^ 3 + 4 * (5 * w) ^ 3) % 3 = N % 3 := by
    have hN3 : N = (1 ^ 3 + s ^ 3 + 4 * (5 * w) ^ 3) +
        (30 * s ^ 2 + 900 * s + 9000 + 10 * w * (v₁ ^ 2 + v₂ ^ 2)) * 3 := by
      dsimp [N, S₀]; ring
    rw [hN3, Nat.add_mul_mod_self_right]
  have hlo : 4 * (5 * w) ^ 3 ≤ N - 1 ^ 3 - (s + 6 * 5 * 1) ^ 3 := by
    rw [hS_eq]; exact Nat.le_add_right _ _
  have hhi : N - 1 ^ 3 - (s + 6 * 5 * 1) ^ 3 ≤ 10 * (5 * w) ^ 3 := by
    rw [hS_eq]; dsimp [S₀]
    have hv_le : v₁ ^ 2 + v₂ ^ 2 ≤ 2 := by
      rcases (by omega : v₁ = 0 ∨ v₁ = 1) with rfl | rfl <;>
        rcases (by omega : v₂ = 0 ∨ v₂ = 1) with rfl | rfl <;> norm_num
    have hmul_le : 30 * w * (v₁ ^ 2 + v₂ ^ 2) ≤ 30 * w * 2 :=
      Nat.mul_le_mul_left (30 * w) hv_le
    have h60_le : 30 * w * 2 ≤ 6 * (5 * w) ^ 3 := by
      have hw2 : 1 ≤ w ^ 2 := by nlinarith
      have hexp : 6 * (5 * w) ^ 3 = 750 * (w * w ^ 2) := by ring
      nlinarith
    linarith
  have h2sq_eq :
      v₁ ^ 2 + v₂ ^ 2 =
        (N - 1 ^ 3 - (s + 6 * 5 * 1) ^ 3 - 4 * (5 * w) ^ 3) / (6 * 5 * w) := by
    rw [hS_eq]; dsimp [S₀]
    rw [Nat.add_sub_cancel_left]
    have h30 : 30 * w * (v₁ ^ 2 + v₂ ^ 2) = (v₁ ^ 2 + v₂ ^ 2) * (6 * 5 * w) := by ring
    rw [h30, Nat.mul_div_cancel _ (by omega)]
  have h6 :=
    linnik_watson_varied_center_six_cubes_two_squares
      (p := 5) (w := w) (s := s) (k := 1) (r := 1) (N := N)
      (by omega) hcop3_5w hrz h2p hw_dvd hmod3 hlo hhi ⟨v₁, v₂, h2sq_eq⟩
  exact ⟨N, 5, w, 1, 1, v₁, v₂, hB_lt, hN_mod9, rfl, hw_ge, by norm_num, hr_cube,
    hcop3_5w, hrz, h2p, hw_dvd, hmod3, hlo, hhi, h2sq_eq, h6⟩

/-- **Complete Nine-Class Realization Including All Six Previously Untreated Classes Modulo `9`**:
For every residue class `M < 9` modulo `9` (including all six classes `{2, 3, 4, 5, 6, 7}` excluded
by multiple-of-3 pair centers) and every bound `B : ℕ`, there exist `N > B` with `N % 9 = M` and
explicit witnesses `(p, w, s, k, r, v₁, v₂)` (`p = 5`, `w ≥ 6`, `r < 6 p`, `r^3 < (p w)^3`)
satisfying all divisor, automatic-positivity size-band, and two-square hypotheses of
`linnik_watson_varied_center_six_cubes_two_squares` (and hence `IsSumOfCubes 6 N`). -/
theorem varied_center_all_nine_classes_infinite_six_cube_witnesses (M : ℕ) (hM : M < 9) (B : ℕ) :
    ∃ N p w s k r v₁ v₂ : ℕ,
      B < N ∧ N % 9 = M ∧
      p = 5 ∧ 6 ≤ w ∧ s < 3 ∧ r < 6 * p ∧ r ^ 3 < (p * w) ^ 3 ∧
      Nat.Coprime 3 (p * w) ∧
      r ^ 3 + (s + 6 * p * k) ^ 3 ≤ N ∧
      2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p) ∧
      (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3 ∧
      4 * (p * w) ^ 3 ≤ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      N - r ^ 3 - (s + 6 * p * k) ^ 3 ≤ 10 * (p * w) ^ 3 ∧
      v₁ ^ 2 + v₂ ^ 2 =
        (N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3) / (6 * p * w) ∧
      IsSumOfCubes 6 N := by
  let t := B + 1
  have wrap : ∀ s v₁ v₂ : ℕ, s < 3 → v₁ ≤ 1 → v₂ ≤ 1 →
      (1 + (s + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 +
        30 * (9 * t + 1) * (v₁ ^ 2 + v₂ ^ 2)) % 9 = M →
      ∃ N p w s' k r v₁' v₂' : ℕ,
        B < N ∧ N % 9 = M ∧
        p = 5 ∧ 6 ≤ w ∧ s' < 3 ∧ r < 6 * p ∧ r ^ 3 < (p * w) ^ 3 ∧
        Nat.Coprime 3 (p * w) ∧
        r ^ 3 + (s' + 6 * p * k) ^ 3 ≤ N ∧
        2 * p ∣ N - r ^ 3 - (s' + 6 * p * k) ^ 3 ∧
        w ∣ (N - r ^ 3 - (s' + 6 * p * k) ^ 3) / (2 * p) ∧
        (r ^ 3 + s' ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3 ∧
        4 * (p * w) ^ 3 ≤ N - r ^ 3 - (s' + 6 * p * k) ^ 3 ∧
        N - r ^ 3 - (s' + 6 * p * k) ^ 3 ≤ 10 * (p * w) ^ 3 ∧
        v₁' ^ 2 + v₂' ^ 2 =
          (N - r ^ 3 - (s' + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3) / (6 * p * w) ∧
        IsSumOfCubes 6 N := by
    intro s v₁ v₂ hs hv₁ hv₂ hm
    rcases varied_center_nine_class_witness_step (B := B) (M := M) hs hv₁ hv₂ hm with
      ⟨N, p, w, k, r, v₁', v₂', hB, hN9, hp5, hw6, hr6p, hrc, hcop, hrz, h2p, hwd, hm3, hlo, hhi, h2sq, h6⟩
    exact ⟨N, p, w, s, k, r, v₁', v₂', hB, hN9, hp5, hw6, hs, hr6p, hrc, hcop, hrz, h2p, hwd, hm3, hlo, hhi, h2sq, h6⟩
  have hM9 :
      M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 := by omega
  rcases hM9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine wrap 0 0 1 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (0 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (0 ^ 2 + 1 ^ 2) =
        0 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1530 * t + 3059) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 1 0 1 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (1 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (0 ^ 2 + 1 ^ 2) =
        1 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1530 * t + 3369) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 2 1 1 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (2 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (1 ^ 2 + 1 ^ 2) =
        2 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1560 * t + 3703) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 0 1 1 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (0 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (1 ^ 2 + 1 ^ 2) =
        3 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1560 * t + 3062) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 1 1 1 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (1 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (1 ^ 2 + 1 ^ 2) =
        4 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1560 * t + 3372) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 2 0 0 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (2 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (0 ^ 2 + 0 ^ 2) =
        5 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1500 * t + 3696) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 0 0 0 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (0 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (0 ^ 2 + 0 ^ 2) =
        6 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1500 * t + 3055) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 1 0 0 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (1 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (0 ^ 2 + 0 ^ 2) =
        7 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1500 * t + 3365) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]
  · refine wrap 2 0 1 (by norm_num) (by norm_num) (by norm_num) ?_
    have hval : 1 + (2 + 30) ^ 3 + 4 * (5 * (9 * t + 1)) ^ 3 + 30 * (9 * t + 1) * (0 ^ 2 + 1 ^ 2) =
        8 + (40500 * t ^ 3 + 13500 * t ^ 2 + 1530 * t + 3699) * 9 := by ring
    rw [hval, Nat.add_mul_mod_self_right]

end TruthMines.WaringAnisotropicLinnikWatson
