module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.Results.BsdCorankPairSelmerObstructions.WeierstrassTwoDescentAndHeight

/-!
# Everywhere local solubility of diagonal biquadratic coverings

The proof of `adelicTwoCoveringSoluble_diagonal_family` combines Hensel lifting
with a Jacobi sum estimate for the quartic at good odd primes. The hypotheses
on the prime divisors of P and q provide the remaining local witnesses.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BsdCorankPairSelmerObstructions

open Polynomial Finset

/-! ## Adelic `ℝ × ∏ ℚ_[ℓ]` Two-Covering Solubility via Hensel and Jacobi Sums -/

/-- Real local solubility holds unconditionally for every positive divisor pair `(u, u')` of any
`n > 0`. -/
theorem realTorsorSoluble_of_pos {n u u' : ℤ} (hn : 0 < n) (hu : 0 < u) (hu' : 0 < u') :
    RealTorsorSoluble n u u' := by
  have hu_r : (0 : ℝ) < (u : ℝ) := Int.cast_pos.mpr hu
  have hu'_r : (0 : ℝ) < (u' : ℝ) := Int.cast_pos.mpr hu'
  have hn_r : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn
  let x : ℝ := (n : ℝ)
  let y : ℝ := 1
  have hplus : 0 ≤ ((u : ℝ) * (u' : ℝ) * x ^ 2 + (n : ℝ) * y ^ 2) / (u : ℝ) := by
    dsimp only [x, y]
    positivity
  have hminus : 0 ≤ ((u : ℝ) * (u' : ℝ) * x ^ 2 - (n : ℝ) * y ^ 2) / (u' : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (u : ℝ) * (u' : ℝ) := by
      have : (1 : ℤ) ≤ u * u' := by nlinarith
      exact_mod_cast this
    have hge_n : (1 : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℤ) ≤ n := by omega
      exact_mod_cast this
    have hnum_nonneg : 0 ≤ (u : ℝ) * (u' : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) * 1 ^ 2 := by
      nlinarith
    exact div_nonneg hnum_nonneg (le_of_lt hu'_r)
  refine ⟨x, y,
    Real.sqrt (((u : ℝ) * (u' : ℝ) * x ^ 2 + (n : ℝ) * y ^ 2) / (u : ℝ)),
    Real.sqrt (((u : ℝ) * (u' : ℝ) * x ^ 2 - (n : ℝ) * y ^ 2) / (u' : ℝ)),
    Or.inr one_ne_zero, ?_, ?_⟩
  · rw [Real.sq_sqrt hplus, mul_div_cancel₀ _ (ne_of_gt hu_r)]
  · rw [Real.sq_sqrt hminus, mul_div_cancel₀ _ (ne_of_gt hu'_r)]

/-- Hensel's lemma for odd primes `ℓ ≠ 2`: if `r² ≡ m (mod ℓ)` with `ℓ ∤ r`, then `m` is a square
in `ℤ_[ℓ]` (and hence in `ℚ_[ℓ]`). -/
theorem padicInt_sq_of_odd_prime_congr {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {m r : ℤ} (hr_ndvd : ¬ (ℓ : ℤ) ∣ r) (hcongr : (ℓ : ℤ) ∣ (r ^ 2 - m)) :
    ∃ z : ℤ_[ℓ], z ^ 2 = (m : ℤ_[ℓ]) := by
  let F : Polynomial ℤ := X ^ 2 - C m
  let a : ℤ_[ℓ] := (r : ℤ_[ℓ])
  have heval : F.aeval a = ((r ^ 2 - m : ℤ) : ℤ_[ℓ]) := by
    simp [F, a]
  have hderiv : F.derivative.aeval a = ((2 * r : ℤ) : ℤ_[ℓ]) := by
    have hd : F.derivative = C 2 * X := by
      dsimp only [F]
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      simp
    rw [hd]
    simp [a, map_ofNat]
  have hnorm_eval : ‖F.aeval a‖ < 1 := by
    rw [heval]
    exact (PadicInt.norm_int_lt_one_iff_dvd (r ^ 2 - m)).mpr hcongr
  have hndvd_2r : ¬ (ℓ : ℤ) ∣ 2 * r := by
    intro hd
    have hprime_z : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
    rcases hprime_z.dvd_or_dvd hd with h2 | hr
    · have h2_nat : ℓ ∣ 2 := Int.ofNat_dvd.mp h2
      rcases (Nat.dvd_prime Nat.prime_two).mp h2_nat with h1 | h2eq
      · exact hℓ.out.ne_one h1
      · exact hodd h2eq
    · exact hr_ndvd hr
  have hnorm_deriv : ‖F.derivative.aeval a‖ = 1 := by
    rw [hderiv]
    have hnot_lt : ¬ ‖((2 * r : ℤ) : ℤ_[ℓ])‖ < 1 :=
      fun hlt ↦ hndvd_2r ((PadicInt.norm_int_lt_one_iff_dvd (2 * r)).mp hlt)
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
  have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hnorm_deriv, one_pow]
    exact hnorm_eval
  rcases hensels_lemma hhensel with ⟨z, hz, _, _, _⟩
  refine ⟨z, ?_⟩
  have hsub : z ^ 2 - (m : ℤ_[ℓ]) = 0 := by simpa [F] using hz
  exact sub_eq_zero.mp hsub

/-- Hensel's lemma at `ℓ = 2`: every integer `m ≡ 1 (mod 8)` is a square in `ℤ_[2]`. -/
theorem padicInt_two_sq_of_mod_eight_eq_one {m : ℤ} (hm : m % 8 = 1) :
    ∃ z : ℤ_[2], z ^ 2 = (m : ℤ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : ℤ := (m - 1) / 8
  have hm_eq : m = 1 + 8 * k := by
    dsimp only [k]
    omega
  let F : Polynomial ℤ := X ^ 2 + X - C (2 * k)
  let a : ℤ_[2] := 0
  have heval : F.aeval a = ((-2 * k : ℤ) : ℤ_[2]) := by
    simp [F, a, map_ofNat]
  have hderiv : F.derivative.aeval a = (1 : ℤ_[2]) := by
    have hd : F.derivative = C 2 * X + 1 := by
      dsimp only [F]
      rw [derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_C, sub_zero]
      simp
    rw [hd]
    simp [a, map_ofNat]
  have hnorm_eval : ‖F.aeval a‖ < 1 := by
    rw [heval]
    exact (PadicInt.norm_int_lt_one_iff_dvd (-2 * k)).mpr ⟨-k, by ring⟩
  have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hderiv, norm_one, one_pow]
    exact hnorm_eval
  rcases hensels_lemma hhensel with ⟨t, ht, _, _, _⟩
  have ht_eq : t ^ 2 + t = ((2 * k : ℤ) : ℤ_[2]) := by
    have hsub : t ^ 2 + t - ((2 * k : ℤ) : ℤ_[2]) = 0 := by simpa [F, map_ofNat] using ht
    exact sub_eq_zero.mp hsub
  refine ⟨1 + 2 * t, ?_⟩
  have hcalc : (1 + 2 * t) ^ 2 = 1 + 4 * (t ^ 2 + t) := by ring
  rw [hcalc, ht_eq, hm_eq]
  push_cast
  ring

/-- Lift any nonzero square in `ZMod ℓ` (`ℓ ≠ 2` prime) to a square in `ℚ_[ℓ]`. -/
theorem padic_sq_of_zmod_isSquare {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {m : ℤ} (hm_nz : (m : ZMod ℓ) ≠ 0) (hm_sq : IsSquare (m : ZMod ℓ)) :
    ∃ z : ℚ_[ℓ], z ≠ 0 ∧ z ^ 2 = (m : ℚ_[ℓ]) := by
  rcases hm_sq with ⟨r₀, hr₀⟩
  have hr₀_nz : r₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hr₀
    exact hm_nz hr₀
  let r : ℤ := (r₀.val : ℤ)
  have hr_cast : (r : ZMod ℓ) = r₀ := by
    dsimp only [r]
    simp
  have hr_ndvd : ¬ (ℓ : ℤ) ∣ r := by
    intro hd
    have hzero : (r : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r ℓ).mpr hd
    rw [hr_cast] at hzero
    exact hr₀_nz hzero
  have hcongr : (ℓ : ℤ) ∣ (r ^ 2 - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr_cast, sq, ← hr₀, sub_self]
  rcases padicInt_sq_of_odd_prime_congr hodd hr_ndvd hcongr with ⟨z, hz⟩
  have hmq_nz : (m : ℚ_[ℓ]) ≠ 0 := by
    intro h0
    have hm_zero : m = 0 := Int.cast_eq_zero.mp h0
    rw [hm_zero, Int.cast_zero] at hm_nz
    exact hm_nz rfl
  refine ⟨(z : ℚ_[ℓ]), ?_, ?_⟩
  · intro hz0
    have : (z : ℚ_[ℓ]) ^ 2 = 0 := by rw [hz0]; ring
    have hcast : ((z ^ 2 : ℤ_[ℓ]) : ℚ_[ℓ]) = (m : ℚ_[ℓ]) := by
      rw [hz]
      simp
    rw [PadicInt.coe_pow] at hcast
    exact hmq_nz (hcast.symm.trans this)
  · have hcast : ((z ^ 2 : ℤ_[ℓ]) : ℚ_[ℓ]) = (m : ℚ_[ℓ]) := by
      rw [hz]
      simp
    rwa [PadicInt.coe_pow] at hcast

/-- Conic parametrization reducing diagonal `P x² ± q y² = z², w²` in `ℚ_[ℓ]` to the diagonal
Fermat quartic `P x² = 4 q² u⁴ + v⁴` with `x ≠ 0`. -/
private theorem padicTorsorSoluble_diag_of_fermat_quartic {P q : ℤ}
    {ℓ : ℕ} [Fact ℓ.Prime] {x u v : ℚ_[ℓ]} (hx : x ≠ 0)
    (hfq : (P : ℚ_[ℓ]) * x ^ 2 = 4 * (q : ℚ_[ℓ]) ^ 2 * u ^ 4 + v ^ 4) :
    PadicTorsorSoluble (P * q) P P ℓ := by
  let y : ℚ_[ℓ] := 2 * u * v
  let z : ℚ_[ℓ] := 2 * (q : ℚ_[ℓ]) * u ^ 2 + v ^ 2
  let w : ℚ_[ℓ] := 2 * (q : ℚ_[ℓ]) * u ^ 2 - v ^ 2
  refine ⟨x, y, z, w, Or.inl hx, ?_, ?_⟩
  · dsimp only [y, z]
    push_cast
    linear_combination (P : ℚ_[ℓ]) * hfq
  · dsimp only [y, w]
    push_cast
    linear_combination (P : ℚ_[ℓ]) * hfq

private theorem isPrimitiveRoot_I_four : IsPrimitiveRoot Complex.I 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num [pow_succ, Complex.I_sq], fun l hl ↦ ?_⟩
  by_contra hndvd
  have hmod : l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  have hpow : Complex.I ^ l = Complex.I ^ (l % 4) := by
    have hdiv : l = 4 * (l / 4) + l % 4 := (Nat.div_add_mod l 4).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul]
    have hI4 : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_sq]
    rw [hI4, one_pow, one_mul]
  rw [hpow] at hl
  rcases hmod with h1 | h2 | h3
  · rw [h1, pow_one] at hl
    have := congrArg Complex.im hl
    norm_num at this
  · rw [h2, Complex.I_sq] at hl
    have := congrArg Complex.re hl
    norm_num at this
  · rw [h3] at hl
    have hI3 : Complex.I ^ 3 = -Complex.I := by norm_num [pow_succ, Complex.I_sq]
    rw [hI3] at hl
    have := congrArg Complex.im hl
    norm_num at this

/-- Jacobi-sum character-sum existence theorem on `ZMod ℓ` for `ℓ ≡ 1 (mod 4)`, `ℓ ≥ 13`:
if `P` is a non-square in `(ZMod ℓ)ˣ` and `q ≠ 0` in `ZMod ℓ`, there exists `u : ZMod ℓ` such that
`P * (4 * q² * u⁴ + 1)` is a nonzero square in `ZMod ℓ`. -/
private theorem exists_fermat_quartic_zmod_of_mod_four_eq_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hmod4 : ℓ % 4 = 1) (hge13 : 13 ≤ ℓ) {P q : ZMod ℓ}
    (hP_nz : P ≠ 0) (hq_nz : q ≠ 0) (hP_nsq : ¬ IsSquare P) :
    ∃ u : ZMod ℓ, 4 * q ^ 2 * u ^ 4 + 1 ≠ 0 ∧ IsSquare (P * (4 * q ^ 2 * u ^ 4 + 1)) := by
  classical
  have hcard : Fintype.card (ZMod ℓ) = ℓ := ZMod.card ℓ
  have hdiv4 : 4 ∣ Fintype.card (ZMod ℓ) - 1 := by
    rw [hcard]
    omega
  rcases MulChar.exists_mulChar_orderOf (F := ZMod ℓ) (R := ℂ) hdiv4 isPrimitiveRoot_I_four with
    ⟨χ, hord⟩
  let φ : MulChar (ZMod ℓ) ℂ := χ ^ 2
  have hχ4 : χ ^ 4 = 1 := hord ▸ pow_orderOf_eq_one χ
  have hχ_ne : χ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hφ_ne : φ ≠ 1 := by
    dsimp only [φ]
    exact pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have hχ3_ne : χ ^ 3 ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have hχφ_ne : χ * φ ≠ 1 := by
    have : χ * φ = χ ^ 3 := by dsimp only [φ]; ring_nf; exact (pow_succ' χ 2).symm
    -- careful: MulChar is a CommGroup, use pow_add!
    have hmul : χ * (χ ^ 2) = χ ^ 3 := by rw [← pow_succ' χ 2]
    rwa [hmul]
  have hχ3_eq_inv : χ ^ 3 = χ⁻¹ := by
    apply mul_left_cancel (a := χ)
    rw [← pow_succ', hχ4, mul_inv_cancel]
  have hφ_inv : φ⁻¹ = φ := by
    apply mul_left_cancel (a := φ)
    have hφ2 : φ * φ = 1 := by
      dsimp only [φ]
      rw [← pow_add]
      exact hχ4
    rw [mul_inv_cancel, hφ2]
  -- Generator of cyclic group (ZMod ℓ)ˣ characterizes squares and fourth powers!
  rcases IsCyclic.exists_monoid_generator (α := (ZMod ℓ)ˣ) with ⟨g, hg_gen⟩
  have hφ_g : φ (g : ZMod ℓ) = -1 := by
    have hsq1 : (φ (g : ZMod ℓ)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' φ (by norm_num), show φ ^ 2 = χ ^ 4 by dsimp [φ]; rw [← pow_mul]]
      rw [hχ4, MulChar.one_apply g.isUnit]
    rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
    · exfalso
      apply hφ_ne
      rw [MulChar.eq_one_iff]
      intro u
      rcases hg_gen u with ⟨k, rfl⟩
      rw [Units.val_pow_eq_pow_val, map_pow, hpos, one_pow]
    · exact hneg
  have hφ_unit_iff : ∀ u : (ZMod ℓ)ˣ,
      (IsSquare (u : ZMod ℓ) ↔ φ (u : ZMod ℓ) = 1) ∧
      (¬ IsSquare (u : ZMod ℓ) ↔ φ (u : ZMod ℓ) = -1) := by
    intro u
    rcases hg_gen u with ⟨k, hk⟩
    have hval : φ (u : ZMod ℓ) = (-1 : ℂ) ^ k := by
      rw [← hk, Units.val_pow_eq_pow_val, map_pow, hφ_g]
    have hsq_even : IsSquare (u : ZMod ℓ) ↔ Even k := by
      constructor
      · rintro ⟨y, hy⟩
        have hy_nz : y ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hy; exact Units.ne_zero u hy
        rcases hg_gen (Units.mk0 y hy_nz) with ⟨m, hm⟩
        have hpow_eq : φ (u : ZMod ℓ) = 1 := by
          rw [hy, map_mul, ← Units.val_mk0 hy_nz, ← hm, Units.val_pow_eq_pow_val,
            map_pow, hφ_g, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩]
        rw [hval] at hpow_eq
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [Odd.neg_one_pow hodd] at hpow_eq
        norm_num at hpow_eq
      · rintro ⟨m, rfl⟩
        dsimp only at hk
        refine ⟨((g ^ m : (ZMod ℓ)ˣ) : ZMod ℓ), ?_⟩
        rw [← hk, pow_add, Units.val_mul]
    constructor
    · rw [hsq_even, hval]
      constructor
      · intro hev; exact Even.neg_one_pow hev
      · intro h1
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [Odd.neg_one_pow hodd] at h1
        norm_num at h1
    · rw [hsq_even, hval]
      constructor
      · intro hnev
        rw [Nat.not_even_iff_odd] at hnev
        exact Odd.neg_one_pow hnev
      · intro hm1 hev
        rw [Even.neg_one_pow hev] at hm1
        norm_num at hm1
  have hφ_P : φ P = -1 := ((hφ_unit_iff (Units.mk0 P hP_nz)).2).mp hP_nsq
  -- Suppose for contradiction no u gives IsSquare (P * (4 * q^2 * u^4 + 1)) with 4*q^2*u^4 + 1 ≠ 0!
  by_contra hno
  push Not at hno
  -- Then for every u : ZMod ℓ, either 4*q^2*u^4 + 1 = 0 or φ (4*q^2*u^4 + 1) = 1!
  have hφ_quartic_nonneg : ∀ u : ZMod ℓ,
      4 * q ^ 2 * u ^ 4 + 1 = 0 ∨ φ (4 * q ^ 2 * u ^ 4 + 1) = 1 := by
    intro u
    by_cases h0 : 4 * q ^ 2 * u ^ 4 + 1 = 0
    · exact Or.inl h0
    · right
      by_contra hne1
      have hnsq_val : ¬ IsSquare (4 * q ^ 2 * u ^ 4 + 1) :=
        fun hsq ↦ hne1 (((hφ_unit_iff (Units.mk0 _ h0)).1).mp hsq)
      have hφ_val : φ (4 * q ^ 2 * u ^ 4 + 1) = -1 :=
        (((hφ_unit_iff (Units.mk0 _ h0)).2).mp hnsq_val)
      have hφ_prod : φ (P * (4 * q ^ 2 * u ^ 4 + 1)) = 1 := by
        rw [map_mul, hφ_P, hφ_val]
        ring
      have hprod_nz : P * (4 * q ^ 2 * u ^ 4 + 1) ≠ 0 := mul_ne_zero hP_nz h0
      have hsq_prod : IsSquare (P * (4 * q ^ 2 * u ^ 4 + 1)) :=
        (((hφ_unit_iff (Units.mk0 _ hprod_nz)).1).mpr hφ_prod)
      exact hno u h0 hsq_prod
  -- Set a = -4 * q^2 ≠ 0 and c₀ = a⁻¹!
  have hfour_nz : (4 : ZMod ℓ) ≠ 0 := by
    intro h4
    have hd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp (by simpa using h4)
    have hle : ℓ ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    omega
  let a : ZMod ℓ := -(4 * q ^ 2)
  have ha_nz : a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hfour_nz (pow_ne_zero 2 hq_nz))
  let c₀ : ZMod ℓ := a⁻¹
  have hc₀_nz : c₀ ≠ 0 := inv_ne_zero ha_nz
  -- Evaluate the indicator sum S = ∑ x : ZMod ℓ, (1 + χ(c₀ x) + φ(c₀ x) + χ³(c₀ x)) * φ(1 - x)
  let term : ZMod ℓ → ℂ := fun x ↦
    (1 + χ (c₀ * x) + φ (c₀ * x) + (χ ^ 3) (c₀ * x)) * φ (1 - x)
  have hS_jacobi : ∑ x : ZMod ℓ, term x =
      χ c₀ * jacobiSum χ φ + φ c₀ * jacobiSum φ φ + (χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ := by
    have hsplit : ∀ x : ZMod ℓ, term x =
        φ (1 - x) + χ c₀ * (χ x * φ (1 - x)) +
          φ c₀ * (φ x * φ (1 - x)) + (χ ^ 3) c₀ * ((χ ^ 3) x * φ (1 - x)) := by
      intro x
      dsimp only [term]
      rw [map_mul, map_mul, map_mul]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_φ : ∑ x : ZMod ℓ, φ (1 - x) = 0 := by
      have hcomp := Equiv.sum_comp (Equiv.subLeft (1 : ZMod ℓ)) φ
      simpa only [Equiv.subLeft_apply] using hcomp.trans (MulChar.sum_eq_zero_of_ne_one hφ_ne)
    rw [hsum_φ, zero_add]
    rfl
  -- Norm upper bound: ‖∑ x, term x‖ ≤ 2 * √ℓ + 1!
  have hchar_ne : ringChar ℂ ≠ ringChar (ZMod ℓ) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact ne_of_lt hℓ.out.pos
  have hJ1_norm : ‖jacobiSum χ φ‖ = Real.sqrt (ℓ : ℝ) := by
    have hprod := jacobiSum_mul_jacobiSum_inv hchar_ne hχ_ne hφ_ne hχφ_ne
    rw [hcard, ← MulChar.star_eq_inv χ, ← MulChar.star_eq_inv φ] at hprod
    have hstar_J : jacobiSum (star χ) (star φ) = star (jacobiSum χ φ) := by
      rw [jacobiSum, jacobiSum, star_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MulChar.star_apply, MulChar.star_apply, star_mul']
    rw [hstar_J] at hprod
    have hnorm_sq : (‖jacobiSum χ φ‖ : ℂ) ^ 2 = (ℓ : ℂ) := by
      rw [← Complex.mul_conj', ← Complex.star_def]
      exact hprod
    have hreal_sq : ‖jacobiSum χ φ‖ ^ 2 = (ℓ : ℝ) := by exact_mod_cast hnorm_sq
    rw [← Real.sqrt_sq (norm_nonneg _), hreal_sq]
  have hJ2_val : jacobiSum φ φ = -1 := by
    have hinv := jacobiSum_nontrivial_inv hφ_ne
    rw [hφ_inv] at hinv
    have hneg1_sq : IsSquare (-1 : ZMod ℓ) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hneg1_nz : (-1 : ZMod ℓ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hφ_neg1 : φ (-1 : ZMod ℓ) = 1 :=
      ((hφ_unit_iff (Units.mk0 (-1) hneg1_nz)).1).mp hneg1_sq
    rw [hφ_neg1] at hinv
    exact hinv
  have hJ3_norm : ‖jacobiSum (χ ^ 3) φ‖ = Real.sqrt (ℓ : ℝ) := by
    have hχ3_star : χ ^ 3 = star χ := by rw [hχ3_eq_inv, MulChar.star_eq_inv]
    have hφ_star : φ = star φ := by rw [MulChar.star_eq_inv, hφ_inv]
    have hJ3_conj : jacobiSum (χ ^ 3) φ = star (jacobiSum χ φ) := by
      conv_lhs => rw [hχ3_star, hφ_star]
      rw [jacobiSum, jacobiSum, star_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MulChar.star_apply, MulChar.star_apply, star_mul']
    rw [hJ3_conj, norm_star, hJ1_norm]
  have hχ_c0_norm : ‖χ c₀‖ = 1 := by
    have hpow4 : (χ c₀) ^ 4 = 1 := by
      rw [← MulChar.pow_apply' χ (by norm_num), hχ4, MulChar.one_apply (IsUnit.mk0 c₀ hc₀_nz)]
    have hnorm4 : ‖χ c₀‖ ^ 4 = 1 := by rw [← norm_pow, hpow4, norm_one]
    nlinarith [norm_nonneg (χ c₀), sq_nonneg (‖χ c₀‖ ^ 2 - 1)]
  have hφ_c0_norm : ‖φ c₀‖ = 1 := by
    dsimp only [φ]
    rw [MulChar.pow_apply' χ (by norm_num), norm_pow, hχ_c0_norm, one_pow]
  have hχ3_c0_norm : ‖(χ ^ 3) c₀‖ = 1 := by
    rw [MulChar.pow_apply' χ (by norm_num), norm_pow, hχ_c0_norm, one_pow]
  have hupper : ‖∑ x : ZMod ℓ, term x‖ ≤ 2 * Real.sqrt (ℓ : ℝ) + 1 := by
    rw [hS_jacobi]
    calc
      ‖χ c₀ * jacobiSum χ φ + φ c₀ * jacobiSum φ φ + (χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ‖
        ≤ ‖χ c₀ * jacobiSum χ φ + φ c₀ * jacobiSum φ φ‖ +
            ‖(χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ‖ := norm_add_le _ _
      _ ≤ ‖χ c₀ * jacobiSum χ φ‖ + ‖φ c₀ * jacobiSum φ φ‖ +
            ‖(χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ‖ := by
          linarith [norm_add_le (χ c₀ * jacobiSum χ φ) (φ c₀ * jacobiSum φ φ)]
      _ = 2 * Real.sqrt (ℓ : ℝ) + 1 := by
          rw [norm_mul, norm_mul, norm_mul, hχ_c0_norm, hφ_c0_norm, hχ3_c0_norm,
            hJ1_norm, hJ3_norm, hJ2_val, norm_neg, norm_one]
          ring
  -- Now prove real lower bound: every term x is a nonnegative real integer (0, 1, or 4),
  -- and at least (ℓ - 5) / 4 distinct elements x ≠ 0, 1 contribute 4!
  have hχ_g_ne1 : χ (g : ZMod ℓ) ≠ 1 := by
    intro h1
    have : φ (g : ZMod ℓ) = 1 := by
      dsimp only [φ]
      rw [MulChar.pow_apply' χ (by norm_num), h1, one_pow]
    rw [hφ_g] at this
    norm_num at this
  have hterm_nonneg : ∀ x : ZMod ℓ, 0 ≤ (term x).re ∧ (term x).im = 0 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : χ (0 : ZMod ℓ) = 0 := χ.map_zero
      have hφ0 : φ (0 : ZMod ℓ) = 0 := φ.map_zero
      have hχ30 : (χ ^ 3) (0 : ZMod ℓ) = 0 := (χ ^ 3).map_zero
      have hφ1 : φ (1 : ZMod ℓ) = 1 := φ.map_one
      dsimp only [term]
      rw [mul_zero, sub_zero, h0, hφ0, hχ30, hφ1]
      norm_num
    · have hcx_nz : c₀ * x ≠ 0 := mul_ne_zero hc₀_nz hx0
      rcases hg_gen (Units.mk0 (c₀ * x) hcx_nz) with ⟨k, hk⟩
      by_cases h4k : 4 ∣ k
      · rcases h4k with ⟨m, rfl⟩
        dsimp only at hk
        let u_unit : (ZMod ℓ)ˣ := g ^ m
        have hcx_u4 : c₀ * x = (u_unit : ZMod ℓ) ^ 4 := by
          have := congrArg Units.val hk
          dsimp only [u_unit]
          rw [mul_comm 4 m, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at this
          exact this.symm
        have hx_eq : x = -(4 * q ^ 2 * (u_unit : ZMod ℓ) ^ 4) := by
          have : a * (c₀ * x) = a * (u_unit : ZMod ℓ) ^ 4 := congrArg (a * ·) hcx_u4
          have hac : a * c₀ = 1 := mul_inv_cancel₀ ha_nz
          rw [← mul_assoc, hac, one_mul] at this
          dsimp only [a] at this
          linear_combination this
        have h1mx : 1 - x = 4 * q ^ 2 * (u_unit : ZMod ℓ) ^ 4 + 1 := by
          rw [hx_eq]; ring
        have hsum4 : 1 + χ (c₀ * x) + φ (c₀ * x) + (χ ^ 3) (c₀ * x) = 4 := by
          have hχ_u4 : χ ((u_unit : ZMod ℓ) ^ 4) = 1 := by
            rw [map_pow, ← MulChar.pow_apply' χ (by norm_num), hχ4,
              MulChar.one_apply u_unit.isUnit]
          have hφ_u4 : φ ((u_unit : ZMod ℓ) ^ 4) = 1 := by
            dsimp only [φ]
            rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
          have hχ3_u4 : (χ ^ 3) ((u_unit : ZMod ℓ) ^ 4) = 1 := by
            rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
          rw [hcx_u4, hχ_u4, hφ_u4, hχ3_u4]
          norm_num
        dsimp only [term]
        rw [hsum4, h1mx]
        rcases hφ_quartic_nonneg (u_unit : ZMod ℓ) with hzero | hone
        · rw [hzero, φ.map_zero, mul_zero]
          norm_num
        · rw [hone, mul_one]
          norm_num
      · -- 4 ∤ k: 1 + z + z^2 + z^3 = 0 where z = χ(c₀ x)!
        have hz_ne1 : χ (c₀ * x) ≠ 1 := by
          have hval : χ (c₀ * x) = (χ (g : ZMod ℓ)) ^ k := by
            have := congrArg Units.val hk
            simp only [Units.val_mk0] at this
            rw [← this, Units.val_pow_eq_pow_val, map_pow]
          rw [hval]
          intro h1
          have hχg2 : (χ (g : ZMod ℓ)) ^ 2 = -1 := by
            rw [← MulChar.pow_apply' χ (by norm_num)]
            exact hφ_g
          have hχg4 : (χ (g : ZMod ℓ)) ^ 4 = 1 := by
            have : (χ (g : ZMod ℓ)) ^ 4 = ((χ (g : ZMod ℓ)) ^ 2) ^ 2 := by ring
            rw [this, hχg2]; ring
          have hmod_k : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
          have hpow_k : (χ (g : ZMod ℓ)) ^ k = (χ (g : ZMod ℓ)) ^ (k % 4) := by
            conv_lhs => rw [(Nat.div_add_mod k 4).symm]
            rw [pow_add, pow_mul, hχg4, one_pow, one_mul]
          rw [hpow_k] at h1
          rcases hmod_k with hk1 | hk2 | hk3
          · rw [hk1, pow_one] at h1; exact hχ_g_ne1 h1
          · rw [hk2, hχg2] at h1; norm_num at h1
          · rw [hk3, pow_succ, hχg2] at h1
            have : χ (g : ZMod ℓ) = -1 := by linear_combination -h1
            have hsq_pos : (χ (g : ZMod ℓ)) ^ 2 = 1 := by rw [this]; ring
            rw [hχg2] at hsq_pos; norm_num at hsq_pos
        have hgeom : 1 + χ (c₀ * x) + φ (c₀ * x) + (χ ^ 3) (c₀ * x) = 0 := by
          dsimp only [φ]
          rw [MulChar.pow_apply' χ (by norm_num), MulChar.pow_apply' χ (by norm_num)]
          have h4 : (χ (c₀ * x)) ^ 4 = 1 := by
            rw [← MulChar.pow_apply' χ (by norm_num), hχ4,
              MulChar.one_apply (IsUnit.mk0 _ hcx_nz)]
          have hfac : (1 - χ (c₀ * x)) *
              (1 + χ (c₀ * x) + (χ (c₀ * x)) ^ 2 + (χ (c₀ * x)) ^ 3) = 0 := by
            calc
              (1 - χ (c₀ * x)) * (1 + χ (c₀ * x) + (χ (c₀ * x)) ^ 2 + (χ (c₀ * x)) ^ 3)
                = 1 - (χ (c₀ * x)) ^ 4 := by ring
              _ = 0 := by rw [h4, sub_self]
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz_ne1.symm)
        dsimp only [term]
        rw [hgeom, zero_mul]
        norm_num
  -- Exhibit the set Q4 of (ℓ - 1) / 4 fourth-power points x_m = a * (g^(4*m))!
  let m_cnt : ℕ := (ℓ - 1) / 4
  have hm_cnt : 4 * m_cnt = ℓ - 1 := by dsimp only [m_cnt]; omega
  have hord_g : orderOf g = ℓ - 1 := by
    have hcard_u : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hℓ.out]
    rw [← hcard_u]
    exact orderOf_eq_card_of_forall_mem_zpowers fun u ↦ by
      rcases hg_gen u with ⟨k, hk⟩
      dsimp only at hk
      exact ⟨(k : ℤ), hk ▸ zpow_natCast g k⟩
  let f_pt : Fin m_cnt → ZMod ℓ := fun m ↦ a * ((g ^ (4 * m.1) : (ZMod ℓ)ˣ) : ZMod ℓ)
  have hf_inj : Function.Injective f_pt := by
    intro m₁ m₂ hfeq
    have hval_eq : ((g ^ (4 * m₁.1) : (ZMod ℓ)ˣ) : ZMod ℓ) =
        ((g ^ (4 * m₂.1) : (ZMod ℓ)ˣ) : ZMod ℓ) := mul_left_cancel₀ ha_nz hfeq
    have hu_eq : g ^ (4 * m₁.1) = g ^ (4 * m₂.1) := Units.ext hval_eq
    have hlt1 : 4 * m₁.1 < orderOf g := by rw [hord_g]; omega
    have hlt2 : 4 * m₂.1 < orderOf g := by rw [hord_g]; omega
    have h4eq : 4 * m₁.1 = 4 * m₂.1 :=
      pow_injOn_Iio_orderOf hlt1 hlt2 hu_eq
    exact Fin.ext (by omega)
  let S4 : Finset (ZMod ℓ) := Finset.univ.image f_pt
  have hS4_card : S4.card = m_cnt := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have h0_not_mem_S4 : (0 : ZMod ℓ) ∉ S4 := by
    simp only [S4, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨m, hm0⟩
    exact mul_ne_zero ha_nz (Units.ne_zero _) hm0
  let S4' : Finset (ZMod ℓ) := S4.erase 1
  have hS4'_card : m_cnt - 1 ≤ S4'.card := by
    dsimp only [S4']
    by_cases h1mem : (1 : ZMod ℓ) ∈ S4
    · rw [Finset.card_erase_of_mem h1mem, hS4_card]
    · rw [Finset.erase_eq_of_notMem h1mem, hS4_card]
      omega
  have hterm_on_S4' : ∀ x ∈ S4', (term x).re = 4 := by
    intro x hx
    have hx_ne1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    have hx_S4 : x ∈ S4 := (Finset.mem_erase.mp hx).2
    simp only [S4, Finset.mem_image, Finset.mem_univ, true_and] at hx_S4
    rcases hx_S4 with ⟨m, rfl⟩
    let u_m : (ZMod ℓ)ˣ := g ^ m.1
    have hcx_eq : c₀ * f_pt m = (u_m : ZMod ℓ) ^ 4 := by
      dsimp only [f_pt, u_m]
      have hac : c₀ * a = 1 := inv_mul_cancel₀ ha_nz
      rw [← mul_assoc, hac, one_mul, mul_comm 4 m.1, pow_mul,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    have hsum4 : 1 + χ (c₀ * f_pt m) + φ (c₀ * f_pt m) + (χ ^ 3) (c₀ * f_pt m) = 4 := by
      have hχ_u4 : χ ((u_m : ZMod ℓ) ^ 4) = 1 := by
        rw [map_pow, ← MulChar.pow_apply' χ (by norm_num), hχ4, MulChar.one_apply u_m.isUnit]
      have hφ_u4 : φ ((u_m : ZMod ℓ) ^ 4) = 1 := by
        dsimp only [φ]; rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
      have hχ3_u4 : (χ ^ 3) ((u_m : ZMod ℓ) ^ 4) = 1 := by
        rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
      rw [hcx_eq, hχ_u4, hφ_u4, hχ3_u4]
      norm_num
    have h1mx : 1 - f_pt m = 4 * q ^ 2 * (u_m : ZMod ℓ) ^ 4 + 1 := by
      dsimp only [f_pt, a, u_m]
      rw [mul_comm 4 m.1, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      ring
    have h1mx_nz : 4 * q ^ 2 * (u_m : ZMod ℓ) ^ 4 + 1 ≠ 0 := by
      rw [← h1mx]
      exact sub_ne_zero.mpr hx_ne1.symm
    have hφ1 : φ (1 - f_pt m) = 1 := by
      rw [h1mx]
      exact (hφ_quartic_nonneg (u_m : ZMod ℓ)).resolve_left h1mx_nz
    dsimp only [term]
    rw [hsum4, hφ1, mul_one]
    norm_num
  have hterm_zero : (term 0).re = 1 := by
    dsimp only [term]
    rw [mul_zero, sub_zero, χ.map_zero, φ.map_zero, (χ ^ 3).map_zero, φ.map_one]
    norm_num
  have h0_not_mem_S4' : (0 : ZMod ℓ) ∉ S4' :=
    fun h ↦ h0_not_mem_S4 (Finset.mem_of_mem_erase h)
  have hlower_re : ((ℓ - 4 : ℕ) : ℝ) ≤ (∑ x : ZMod ℓ, term x).re := by
    rw [Complex.re_sum]
    have hsub : insert (0 : ZMod ℓ) S4' ⊆ Finset.univ := Finset.subset_univ _
    have hle_sum : ∑ x ∈ insert (0 : ZMod ℓ) S4', (term x).re ≤
        ∑ x : ZMod ℓ, (term x).re :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hterm_nonneg x).1
    rw [Finset.sum_insert h0_not_mem_S4', hterm_zero,
      Finset.sum_congr rfl (fun x hx ↦ hterm_on_S4' x hx),
      Finset.sum_const, nsmul_eq_mul] at hle_sum
    have hcard_ineq : ((ℓ - 4 : ℕ) : ℝ) ≤ 1 + (S4'.card : ℝ) * 4 := by
      have hnat : ℓ - 4 ≤ 1 + S4'.card * 4 := by omega
      exact_mod_cast hnat
    linarith
  have hre_le_norm : (∑ x : ZMod ℓ, term x).re ≤ ‖∑ x : ZMod ℓ, term x‖ :=
    Complex.re_le_norm _
  have hineq : ((ℓ - 4 : ℕ) : ℝ) ≤ 2 * Real.sqrt (ℓ : ℝ) + 1 :=
    le_trans hlower_re (le_trans hre_le_norm hupper)
  have hsub5 : (ℓ : ℝ) - 5 ≤ 2 * Real.sqrt (ℓ : ℝ) := by
    have hcast4 : ((ℓ - 4 : ℕ) : ℝ) = (ℓ : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    linarith
  have hsq_ineq : ((ℓ : ℝ) - 5) ^ 2 ≤ (2 * Real.sqrt (ℓ : ℝ)) ^ 2 := by
    have hpos5 : 0 ≤ (ℓ : ℝ) - 5 := by
      have : (13 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hge13
      linarith
    nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
  have hrhs_sq : (2 * Real.sqrt (ℓ : ℝ)) ^ 2 = 4 * (ℓ : ℝ) := by
    calc
      (2 * Real.sqrt (ℓ : ℝ)) ^ 2 = 4 * (Real.sqrt (ℓ : ℝ)) ^ 2 := by ring
      _ = 4 * (ℓ : ℝ) := by rw [Real.sq_sqrt (by positivity)]
  rw [hrhs_sq] at hsq_ineq
  have hge13_r : (13 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hge13
  nlinarith [sq_nonneg ((ℓ : ℝ) - 13)]

/-- Pigeonhole sum-of-two-squares lemma over `ZMod ℓ` (`ℓ ≠ 2` prime): every element `P : ZMod ℓ`
is a sum `a² + b²` in `ZMod ℓ`. -/
private theorem exists_sum_two_squares_zmod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (P : ZMod ℓ) : ∃ a b : ZMod ℓ, a ^ 2 + b ^ 2 = P := by
  classical
  have h2_nz : (2 : ZMod ℓ) ≠ 0 := by
    intro h2
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2eq
    · exact hℓ.out.ne_one h1
    · exact hodd h2eq
  let S₁ : Finset (ZMod ℓ) := Finset.univ.image (fun a : ZMod ℓ ↦ a ^ 2)
  let S₂ : Finset (ZMod ℓ) := Finset.univ.image (fun b : ZMod ℓ ↦ P - b ^ 2)
  -- Show ℓ + 1 ≤ 2 * S₁.card because each value in S₁ has at most 2 preimages
  have hcard_S₁ : ℓ + 1 ≤ 2 * S₁.card := by
    have hsum : (Finset.univ : Finset (ZMod ℓ)).card =
        ∑ y ∈ S₁, ((Finset.univ : Finset (ZMod ℓ)).filter (fun a ↦ a ^ 2 = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp [S₁]
      · intro y₁ _ y₂ _ hne s hs₁ hs₂ x hx
        have h1 := (Finset.mem_filter.mp (hs₁ hx)).2
        have h2 := (Finset.mem_filter.mp (hs₂ hx)).2
        exact (hne (h1.symm.trans h2)).elim
    have h0_mem : (0 : ZMod ℓ) ∈ S₁ := by
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨0, by ring⟩
    have h0_card : ((Finset.univ : Finset (ZMod ℓ)).filter
        (fun a : ZMod ℓ ↦ a ^ 2 = 0)).card = 1 := by
      have hset : (Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = 0) = {0} := by
        ext a
        simp
      rw [hset, Finset.card_singleton]
    have hle_two : ∀ y ∈ S₁.erase 0,
        ((Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = y)).card ≤ 2 := by
      intro y hy
      have hy_S₁ : y ∈ S₁ := Finset.mem_of_mem_erase hy
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hy_S₁
      rcases hy_S₁ with ⟨r, rfl⟩
      have hsub : (Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = r ^ 2) ⊆
          {r, -r} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp ha
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le r {-r})
    rw [Finset.card_univ, ZMod.card ℓ, ← Finset.sum_erase_add _ _ h0_mem, h0_card] at hsum
    have hbound : ∑ y ∈ S₁.erase 0,
        ((Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = y)).card ≤
        (S₁.erase 0).card * 2 := by
      calc
        ∑ y ∈ S₁.erase 0,
            ((Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = y)).card
          ≤ ∑ _ ∈ S₁.erase 0, 2 := Finset.sum_le_sum hle_two
        _ = (S₁.erase 0).card * 2 := by simp
    have herase : (S₁.erase 0).card = S₁.card - 1 := Finset.card_erase_of_mem h0_mem
    have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    omega
  have hcard_S₂ : S₂.card = S₁.card := by
    have hbij : S₂ = S₁.image (fun y ↦ P - y) := by
      ext z
      simp [S₁, S₂]
    rw [hbij, Finset.card_image_of_injective]
    intro y₁ y₂ h
    linear_combination -h
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle_univ : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod ℓ) := Finset.card_le_univ _
    rw [ZMod.card ℓ, hunion, hcard_S₂] at hle_univ
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hz₁, hz₂⟩
  simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hz₁ hz₂
  rcases hz₁ with ⟨a, rfl⟩
  rcases hz₂ with ⟨b, hb⟩
  exact ⟨a, b, by linear_combination -hb⟩

/-- Diagonal Fermat-quartic solution over `ZMod ℓ` when `ℓ ≡ 3 (mod 4)` (`ℓ ∤ 2 P q`), using the
fourth-root map `r ↦ r^((ℓ + 1) / 4)` on squares in `ZMod ℓ`. -/
private theorem exists_fermat_quartic_zmod_of_mod_four_eq_three {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hmod4 : ℓ % 4 = 3) {P q : ZMod ℓ} (_hP_nz : P ≠ 0) (hq_nz : q ≠ 0) :
    ∃ u v : ZMod ℓ, 4 * q ^ 2 * u ^ 4 + v ^ 4 = P := by
  have hodd : ℓ ≠ 2 := by omega
  have h2_nz : (2 : ZMod ℓ) ≠ 0 := by
    intro h2
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2)
    have : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases exists_sum_two_squares_zmod hodd P with ⟨a, b, hab⟩
  let r : ZMod ℓ := (2 * q)⁻¹ * a
  let s : ZMod ℓ := b
  let e : ℕ := (ℓ + 1) / 4
  have he : 4 * e = ℓ + 1 := by dsimp only [e]; omega
  refine ⟨r ^ e, s ^ e, ?_⟩
  have hr4 : (r ^ e) ^ 4 = r ^ 2 := by
    rw [← pow_mul, mul_comm e 4, he, pow_succ, ZMod.pow_card, sq]
  have hs4 : (s ^ e) ^ 4 = s ^ 2 := by
    rw [← pow_mul, mul_comm e 4, he, pow_succ, ZMod.pow_card, sq]
  rw [hr4, hs4]
  dsimp only [r, s]
  have h2q_nz : (2 * q : ZMod ℓ) ≠ 0 := mul_ne_zero h2_nz hq_nz
  have h4q : 4 * q ^ 2 * ((2 * q)⁻¹ * a) ^ 2 = a ^ 2 := by
    have : 4 * q ^ 2 * ((2 * q)⁻¹ * a) ^ 2 = ((2 * q) * (2 * q)⁻¹) ^ 2 * a ^ 2 := by ring
    rw [this, mul_inv_cancel₀ h2q_nz, one_pow, one_mul]
  rw [h4q, hab]

private theorem zmod_five_nsq_mul_sq :
    ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → ¬ IsSquare a → ¬ IsSquare b → IsSquare (a * b) := by
  decide

private theorem zmod_five_two_mul_nsq_sq :
    ∀ b : ZMod 5, b ≠ 0 → ¬ IsSquare b → IsSquare ((2 : ZMod 5) * b) := by
  decide

private theorem zmod_five_neg_one_sq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩

private theorem zmod_five_two_nz : ((2 : ℤ) : ZMod 5) ≠ 0 := by decide

/-- Direct `ℚ_[5]` solubility of the diagonal two-covering `(P, P)` for `5 ∤ P q`. -/
private theorem padicTorsorSoluble_diag_five {P q : ℤ}
    (hP_nz : (P : ZMod 5) ≠ 0) (hq_nz : (q : ZMod 5) ≠ 0) :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    PadicTorsorSoluble (P * q) P P 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hP_sq : IsSquare (P : ZMod 5)
  · rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hP_nz hP_sq with ⟨z, _, hz⟩
    refine ⟨1, 0, z, z, Or.inl one_ne_zero, ?_, ?_⟩
    · push_cast; rw [hz]; ring
    · push_cast; rw [hz]; ring
  · by_cases hq_sq : IsSquare (q : ZMod 5)
    · have hnegq_sq : IsSquare ((-q : ℤ) : ZMod 5) := by
        rw [Int.cast_neg, neg_eq_neg_one_mul]
        exact zmod_five_neg_one_sq.mul hq_sq
      have hnegq_nz : ((-q : ℤ) : ZMod 5) ≠ 0 := by
        rw [Int.cast_neg]; exact neg_ne_zero.mpr hq_nz
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hq_nz hq_sq with ⟨z, _, hz⟩
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hnegq_nz hnegq_sq with ⟨w, _, hw⟩
      refine ⟨0, 1, z, w, Or.inr one_ne_zero, ?_, ?_⟩
      · push_cast; rw [hz]; ring
      · push_cast at hw ⊢; rw [hw]; ring
    · have hPq_nz : ((P * q : ℤ) : ZMod 5) ≠ 0 := by
        rw [Int.cast_mul]; exact mul_ne_zero hP_nz hq_nz
      have h2q_nz : ((2 * q : ℤ) : ZMod 5) ≠ 0 := by
        rw [Int.cast_mul]; exact mul_ne_zero zmod_five_two_nz hq_nz
      have hPq_sq : IsSquare ((P * q : ℤ) : ZMod 5) := by
        rw [Int.cast_mul]
        exact zmod_five_nsq_mul_sq _ _ hP_nz hq_nz hP_sq hq_sq
      have h2q_sq : IsSquare ((2 * q : ℤ) : ZMod 5) := by
        rw [Int.cast_mul]
        exact zmod_five_two_mul_nsq_sq _ hq_nz hq_sq
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hPq_nz hPq_sq with ⟨x₀, _, hx₀⟩
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) h2q_nz h2q_sq with ⟨z, _, hz⟩
      have hP_padic_nz : (P : ℚ_[5]) ≠ 0 := by
        intro h0
        have : P = 0 := Int.cast_eq_zero.mp h0
        rw [this, Int.cast_zero] at hP_nz
        exact hP_nz rfl
      refine ⟨x₀ / (P : ℚ_[5]), 1, z, 0, Or.inr one_ne_zero, ?_, ?_⟩
      · push_cast at hx₀ hz ⊢
        field_simp [hP_padic_nz]
        rw [hx₀, hz]
        ring
      · push_cast at hx₀ ⊢
        field_simp [hP_padic_nz]
        rw [hx₀]
        ring

/-- **Universal Everywhere Adelic (`ℝ × ∏_{ℓ prime} ℚ_[ℓ]`) Solubility of the Diagonal
Two-Covering `(P, P)`**:
For any positive integers `P, q` satisfying `P ≡ 1 (mod 8)`, such that every prime `p ∣ P` has
`p ≡ 1 (mod 4)` and `q` a nonzero quadratic residue mod `p`, and every prime `r ∣ q` is odd with
`P` a nonzero quadratic residue mod `r`, the diagonal two-covering `(P, P)` of
`congruentCurve (P * q)` is soluble over `ℝ` and in `ℚ_[ℓ]` for **every** prime `ℓ`. -/
theorem adelicTwoCoveringSoluble_diagonal_family_aux {P q : ℤ}
    (hP_pos : 0 < P) (hq_pos : 0 < q) (hP_mod8 : P % 8 = 1)
    (hP_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P →
      p % 4 = 1 ∧ (q : ZMod p) ≠ 0 ∧ IsSquare (q : ZMod p))
    (hq_primes : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ q →
      r ≠ 2 ∧ (P : ZMod r) ≠ 0 ∧ IsSquare (P : ZMod r)) :
    AdelicTwoCoveringSoluble (P * q) P P := by
  have hPq_pos : 0 < P * q := mul_pos hP_pos hq_pos
  have hP_dvd : P ∣ P * q := dvd_mul_right P q
  refine ⟨hP_pos, hP_pos, hP_dvd, hP_dvd,
    realTorsorSoluble_of_pos hPq_pos hP_pos hP_pos, ?_⟩
  intro ℓ hℓ
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    rcases padicInt_two_sq_of_mod_eight_eq_one hP_mod8 with ⟨z₀, hz₀⟩
    refine ⟨1, 0, (z₀ : ℚ_[2]), (z₀ : ℚ_[2]), Or.inl one_ne_zero, ?_, ?_⟩
    · have hz : ((z₀ : ℚ_[2])) ^ 2 = (P : ℚ_[2]) := by
        have : ((z₀ ^ 2 : ℤ_[2]) : ℚ_[2]) = (P : ℚ_[2]) := by rw [hz₀]; simp
        rwa [PadicInt.coe_pow] at this
      push_cast; rw [hz]; ring
    · have hz : ((z₀ : ℚ_[2])) ^ 2 = (P : ℚ_[2]) := by
        have : ((z₀ ^ 2 : ℤ_[2]) : ℚ_[2]) = (P : ℚ_[2]) := by rw [hz₀]; simp
        rwa [PadicInt.coe_pow] at this
      push_cast; rw [hz]; ring
  · by_cases hdP : (ℓ : ℤ) ∣ P
    · rcases hP_primes ℓ hℓ.out hdP with ⟨hmod4, hq_nz, hq_sq⟩
      have hneg1_sq : IsSquare (-1 : ZMod ℓ) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have hnegq_sq : IsSquare ((-q : ℤ) : ZMod ℓ) := by
        rw [Int.cast_neg, neg_eq_neg_one_mul]
        exact hneg1_sq.mul hq_sq
      have hnegq_nz : ((-q : ℤ) : ZMod ℓ) ≠ 0 := by
        rw [Int.cast_neg]; exact neg_ne_zero.mpr hq_nz
      rcases padic_sq_of_zmod_isSquare hℓ2 hq_nz hq_sq with ⟨z, _, hz⟩
      rcases padic_sq_of_zmod_isSquare hℓ2 hnegq_nz hnegq_sq with ⟨w, _, hw⟩
      refine ⟨0, 1, z, w, Or.inr one_ne_zero, ?_, ?_⟩
      · push_cast; rw [hz]; ring
      · push_cast at hw ⊢; rw [hw]; ring
    · by_cases hdq : (ℓ : ℤ) ∣ q
      · rcases hq_primes ℓ hℓ.out hdq with ⟨_, hP_nz, hP_sq⟩
        rcases padic_sq_of_zmod_isSquare hℓ2 hP_nz hP_sq with ⟨z, _, hz⟩
        refine ⟨1, 0, z, z, Or.inl one_ne_zero, ?_, ?_⟩
        · push_cast; rw [hz]; ring
        · push_cast; rw [hz]; ring
      · -- Good odd prime ℓ ∤ 2 P q!
        have hP_nz : (P : ZMod ℓ) ≠ 0 :=
          fun h0 ↦ hdP ((ZMod.intCast_zmod_eq_zero_iff_dvd P ℓ).mp h0)
        have hq_nz : (q : ZMod ℓ) ≠ 0 :=
          fun h0 ↦ hdq ((ZMod.intCast_zmod_eq_zero_iff_dvd q ℓ).mp h0)
        have hP_padic_nz : (P : ℚ_[ℓ]) ≠ 0 :=
          Int.cast_ne_zero.mpr (ne_of_gt hP_pos)
        by_cases hP_sq : IsSquare (P : ZMod ℓ)
        · rcases padic_sq_of_zmod_isSquare hℓ2 hP_nz hP_sq with ⟨z, _, hz⟩
          refine ⟨1, 0, z, z, Or.inl one_ne_zero, ?_, ?_⟩
          · push_cast; rw [hz]; ring
          · push_cast; rw [hz]; ring
        · have hmod4_cases : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
            have hodd_mod2 : ℓ % 2 = 1 :=
              (Nat.Prime.mod_two_eq_one_iff_ne_two hℓ.out).mpr hℓ2
            omega
          rcases hmod4_cases with hmod1 | hmod3
          · by_cases hlt13 : ℓ < 13
            · -- The only prime < 13 with ℓ % 4 = 1 is ℓ = 5!
              have hℓ5 : ℓ = 5 := by
                have hge2 : 2 ≤ ℓ := hℓ.out.two_le
                have hcand : ℓ = 5 ∨ ℓ = 9 := by omega
                rcases hcand with h5 | h9
                · exact h5
                · exfalso
                  have hnp9 : ¬ Nat.Prime 9 := by decide
                  exact hnp9 (h9 ▸ hℓ.out)
              subst hℓ5
              exact padicTorsorSoluble_diag_five hP_nz hq_nz
            · have hge13 : 13 ≤ ℓ := by omega
              rcases exists_fermat_quartic_zmod_of_mod_four_eq_one hmod1 hge13
                  hP_nz hq_nz hP_sq with ⟨u₀, hu₀_nz, hu₀_sq⟩
              let U : ℤ := (u₀.val : ℤ)
              let M : ℤ := P * (4 * q ^ 2 * U ^ 4 + 1)
              have hU_cast : (U : ZMod ℓ) = u₀ := by dsimp only [U]; simp
              have hM_cast : (M : ZMod ℓ) = (P : ZMod ℓ) * (4 * (q : ZMod ℓ) ^ 2 * u₀ ^ 4 + 1) := by
                dsimp only [M]
                push_cast
                rw [hU_cast]
              have hM_nz : (M : ZMod ℓ) ≠ 0 := by
                rw [hM_cast]; exact mul_ne_zero hP_nz hu₀_nz
              have hM_sq : IsSquare (M : ZMod ℓ) := by rwa [hM_cast]
              rcases padic_sq_of_zmod_isSquare hℓ2 hM_nz hM_sq with ⟨X₁, hX₁_nz, hX₁_sq⟩
              refine padicTorsorSoluble_diag_of_fermat_quartic
                (x := X₁ / (P : ℚ_[ℓ])) (u := (U : ℚ_[ℓ])) (v := 1)
                (div_ne_zero hX₁_nz hP_padic_nz) ?_
              dsimp only [M] at hX₁_sq
              push_cast at hX₁_sq ⊢
              field_simp [hP_padic_nz]
              linear_combination hX₁_sq
          · -- ℓ % 4 = 3!
            rcases exists_fermat_quartic_zmod_of_mod_four_eq_three hmod3 hP_nz hq_nz with
              ⟨u₀, v₀, huv₀⟩
            let U : ℤ := (u₀.val : ℤ)
            let V : ℤ := (v₀.val : ℤ)
            let M : ℤ := P * (4 * q ^ 2 * U ^ 4 + V ^ 4)
            have hU_cast : (U : ZMod ℓ) = u₀ := by dsimp only [U]; simp
            have hV_cast : (V : ZMod ℓ) = v₀ := by dsimp only [V]; simp
            have hM_cast : (M : ZMod ℓ) = (P : ZMod ℓ) ^ 2 := by
              dsimp only [M]
              push_cast
              rw [hU_cast, hV_cast, huv₀, sq]
            have hM_nz : (M : ZMod ℓ) ≠ 0 := by
              rw [hM_cast]; exact pow_ne_zero 2 hP_nz
            have hM_sq : IsSquare (M : ZMod ℓ) := by
              rw [hM_cast]; exact ⟨(P : ZMod ℓ), sq _⟩
            rcases padic_sq_of_zmod_isSquare hℓ2 hM_nz hM_sq with ⟨X₁, hX₁_nz, hX₁_sq⟩
            refine padicTorsorSoluble_diag_of_fermat_quartic
              (x := X₁ / (P : ℚ_[ℓ])) (u := (U : ℚ_[ℓ])) (v := (V : ℚ_[ℓ]))
              (div_ne_zero hX₁_nz hP_padic_nz) ?_
            dsimp only [M] at hX₁_sq
            push_cast at hX₁_sq ⊢
            field_simp [hP_padic_nz]
            linear_combination hX₁_sq

end TruthMines.Results.BsdCorankPairSelmerObstructions
