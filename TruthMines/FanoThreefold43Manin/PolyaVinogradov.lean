module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TruthMines.FanoThreefold43Manin.PeyreConstant
public import TruthMines.FanoThreefold43Manin.SmallZSlab

/-!
# Pólya–Vinogradov Character Bounds for Jacobi Symbols and `chiZ`

This module establishes self-contained finite-Fourier Gauss-sum and Pólya–Vinogradov inequalities
for Jacobi characters `n ↦ jacobiSym n k` (squarefree `k ≥ 2`) and `k ↦ chiZ D k` (`D ≠ 0`,
`¬ IsSquare D`), together with the Abel-summation reciprocal bound
`|(∑_{K₁ ≤ k ≤ K₂} chiZ D k / k)| ≤ 32 √|D| (1 + log(4 |D|)) / K₁` used in `LatticeCount.lean`
to close the hyperbola divisor sum over `(x, z)` above `MaxNorm2 z > (log B)⁴`.
-/

open Finset
open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: Additive Characters `eAdd m a = exp(2 π i a / m)` and Trigonometric Bounds -/

private def eAdd (m : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (m : ℂ))

private lemma eAdd_zero (m : ℕ) : eAdd m 0 = 1 := by
  simp [eAdd]

private lemma eAdd_add (m : ℕ) (a b : ℤ) :
    eAdd m (a + b) = eAdd m a * eAdd m b := by
  unfold eAdd
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eAdd_neg (m : ℕ) (a : ℤ) :
    eAdd m (-a) = (eAdd m a)⁻¹ := by
  unfold eAdd
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma conj_eAdd (m : ℕ) (a : ℤ) :
    starRingEnd ℂ (eAdd m a) = eAdd m (-a) := by
  unfold eAdd
  set x : ℝ := 2 * Real.pi * (a : ℝ) / (m : ℝ)
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (m : ℂ) = (x : ℂ) * Complex.I := by
    dsimp [x]; push_cast; ring
  have hexp_neg :
      2 * (Real.pi : ℂ) * Complex.I * ((-a : ℤ) : ℂ) / (m : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
    dsimp [x]; push_cast; ring
  rw [hexp, hexp_neg, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

private lemma norm_eAdd (m : ℕ) (a : ℤ) : ‖eAdd m a‖ = 1 := by
  unfold eAdd
  set x : ℝ := 2 * Real.pi * (a : ℝ) / (m : ℝ)
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (m : ℂ) = (x : ℂ) * Complex.I := by
    dsimp [x]; push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma eAdd_periodic {m : ℕ} (hm : 1 ≤ m) (a k : ℤ) :
    eAdd m (a + k * (m : ℤ)) = eAdd m a := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold eAdd
  have hsplit :
      2 * (Real.pi : ℂ) * Complex.I * ((a + k * (m : ℤ) : ℤ) : ℂ) / (m : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (m : ℂ) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hm_ne]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eAdd_mod {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    eAdd m (a % (m : ℤ)) = eAdd m a := by
  conv_rhs => rw [← Int.emod_add_mul_ediv a (m : ℤ)]
  have hcomm : a % (m : ℤ) + (m : ℤ) * (a / (m : ℤ)) =
      a % (m : ℤ) + (a / (m : ℤ)) * (m : ℤ) := by ring
  rw [hcomm, eAdd_periodic hm]

private lemma eAdd_pow (m : ℕ) (a : ℤ) (j : ℕ) :
    (eAdd m a) ^ j = eAdd m (a * (j : ℤ)) := by
  induction j with
  | zero => simp [eAdd_zero]
  | succ j ih =>
      rw [pow_succ, ih, ← eAdd_add]
      congr 1
      push_cast; ring

private lemma norm_eAdd_sub_one_eq {m b : ℕ} :
    ‖eAdd m (b : ℤ) - 1‖ = 2 * |Real.sin (Real.pi * (b : ℝ) / (m : ℝ))| := by
  set θ : ℝ := Real.pi * (b : ℝ) / (m : ℝ)
  have hexp :
      eAdd m (b : ℤ) = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    unfold eAdd
    congr 1
    dsimp [θ]
    push_cast; ring
  have hfactor :
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff :
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hexp, hfactor, hdiff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma four_min_div_le_norm_eAdd_sub_one {m b : ℕ} (hm : 2 ≤ m)
    (hb1 : 1 ≤ b) (hb2 : b ≤ m - 1) :
    4 * ((min b (m - b) : ℕ) : ℝ) / (m : ℝ) ≤ ‖eAdd m (b : ℤ) - 1‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [norm_eAdd_sub_one_eq]
  set θ : ℝ := Real.pi * (b : ℝ) / (m : ℝ)
  by_cases hhalf : b ≤ m - b
  · rw [Nat.min_eq_left hhalf]
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ_le : θ ≤ Real.pi / 2 := by
      dsimp [θ]
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have h2b : (2 * (b : ℝ)) ≤ (m : ℝ) := by
        have : 2 * b ≤ m := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    have hsin_ge : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ_nn hθ_le
    have hsin_nn : 0 ≤ Real.sin θ := le_trans (by positivity) hsin_ge
    rw [abs_of_nonneg hsin_nn]
    have hval : 2 * ((2 / Real.pi) * θ) = 4 * (b : ℝ) / (m : ℝ) := by
      dsimp [θ]
      field_simp [Real.pi_pos.ne', hm_pos.ne']
      ring
    linarith
  · rw [Nat.min_eq_right (le_of_not_ge hhalf)]
    set c : ℕ := m - b
    have hc1 : 1 ≤ c := by dsimp [c]; omega
    have h2c : 2 * c ≤ m := by dsimp [c]; omega
    set φ : ℝ := Real.pi * (c : ℝ) / (m : ℝ)
    have hφ_eq : Real.pi - θ = φ := by
      dsimp [θ, φ, c]
      have hbc : ((m - b : ℕ) : ℝ) = (m : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
      rw [hbc]
      field_simp [hm_pos.ne']
    have hφ_nn : 0 ≤ φ := by dsimp [φ]; positivity
    have hφ_le : φ ≤ Real.pi / 2 := by
      dsimp [φ]
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have h2c_r : 2 * (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2c
      nlinarith [Real.pi_pos]
    have hsin_ge : (2 / Real.pi) * φ ≤ Real.sin φ := Real.mul_le_sin hφ_nn hφ_le
    have hsin_eq : Real.sin θ = Real.sin φ := by
      rw [← hφ_eq, Real.sin_pi_sub]
    rw [hsin_eq, abs_of_nonneg (le_trans (by positivity) hsin_ge)]
    have hval : 2 * ((2 / Real.pi) * φ) = 4 * (c : ℝ) / (m : ℝ) := by
      dsimp [φ]
      field_simp [Real.pi_pos.ne', hm_pos.ne']
      ring
    linarith

private lemma sum_eAdd_range {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    (∑ r ∈ Finset.range m, eAdd m (a * (r : ℤ))) =
      if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ r ∈ Finset.range m, eAdd m ((m : ℤ) * k * (r : ℤ)) = 1 := by
      intro r _
      have heq : (m : ℤ) * k * (r : ℤ) = 0 + (k * (r : ℤ)) * (m : ℤ) := by ring
      rw [heq, eAdd_periodic hm, eAdd_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1
      exact hdvd (one_dvd a)
    set rem : ℤ := a % (m : ℤ)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg a (by omega)
    have hrem_lt : rem < (m : ℤ) := Int.emod_lt_of_pos a (by omega)
    have hrem_ne0 : rem ≠ 0 := fun h0 => hdvd (Int.dvd_of_emod_eq_zero h0)
    set b : ℕ := rem.toNat
    have hb_eq : (b : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
    have hb1 : 1 ≤ b := by omega
    have hb2 : b ≤ m - 1 := by omega
    have hζ_eq : eAdd m a = eAdd m (b : ℤ) := by
      rw [hb_eq, eAdd_mod hm]
    have hζ_ne1 : eAdd m a ≠ 1 := by
      rw [hζ_eq]
      intro h1
      have hpos : 0 < 4 * ((min b (m - b) : ℕ) : ℝ) / (m : ℝ) := by
        have hmin_pos : 0 < min b (m - b) := lt_min (by omega) (by omega)
        have hmin_r : (0 : ℝ) < ((min b (m - b) : ℕ) : ℝ) := by exact_mod_cast hmin_pos
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      have hle := four_min_div_le_norm_eAdd_sub_one hm2 hb1 hb2
      rw [h1, sub_self, norm_zero] at hle
      linarith
    have hgeom :
        (eAdd m a - 1) * (∑ r ∈ Finset.range m, eAdd m (a * (r : ℤ))) =
          (eAdd m a) ^ m - 1 := by
      have hpow_sum :
          (∑ r ∈ Finset.range m, eAdd m (a * (r : ℤ))) =
            ∑ r ∈ Finset.range m, (eAdd m a) ^ r :=
        Finset.sum_congr rfl fun r _ => (eAdd_pow m a r).symm
      rw [hpow_sum, mul_comm, geom_sum_mul]
    have hpow_m : (eAdd m a) ^ m = 1 := by
      rw [eAdd_pow]
      have : a * (m : ℤ) = 0 + a * (m : ℤ) := by ring
      rw [this, eAdd_periodic hm, eAdd_zero]
    rw [hpow_m, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)

private lemma norm_sum_eAdd_prog_le {m b : ℕ} (hm : 2 ≤ m)
    (hb1 : 1 ≤ b) (hb2 : b ≤ m - 1) (A : ℤ) (L_len : ℕ) :
    ‖∑ j ∈ Finset.range L_len, eAdd m ((b : ℤ) * (A + (j : ℤ)))‖ ≤
      (m : ℝ) / (2 * ((min b (m - b) : ℕ) : ℝ)) := by
  have hpull :
      (∑ j ∈ Finset.range L_len, eAdd m ((b : ℤ) * (A + (j : ℤ)))) =
        eAdd m ((b : ℤ) * A) * ∑ j ∈ Finset.range L_len, (eAdd m (b : ℤ)) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eAdd_pow, ← eAdd_add]
    congr 1; ring
  rw [hpull, norm_mul, norm_eAdd, one_mul]
  have hgeom :
      (∑ j ∈ Finset.range L_len, (eAdd m (b : ℤ)) ^ j) * (eAdd m (b : ℤ) - 1) =
        (eAdd m (b : ℤ)) ^ L_len - 1 :=
    geom_sum_mul (eAdd m (b : ℤ)) L_len
  have hnorm_prod :
      ‖∑ j ∈ Finset.range L_len, (eAdd m (b : ℤ)) ^ j‖ * ‖eAdd m (b : ℤ) - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖(eAdd m (b : ℤ)) ^ L_len - 1‖
        ≤ ‖(eAdd m (b : ℤ)) ^ L_len‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [eAdd_pow, norm_eAdd, norm_one]
      _ = 2 := by norm_num
  have hden_lb := four_min_div_le_norm_eAdd_sub_one hm hb1 hb2
  have hmin_pos : (0 : ℝ) < ((min b (m - b) : ℕ) : ℝ) := by
    have : 0 < min b (m - b) := lt_min (by omega) (by omega)
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlb_pos : 0 < 4 * ((min b (m - b) : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hprod2 :
      ‖∑ j ∈ Finset.range L_len, (eAdd m (b : ℤ)) ^ j‖ *
        (4 * ((min b (m - b) : ℕ) : ℝ) / (m : ℝ)) ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hden_lb (norm_nonneg _)) hnorm_prod
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((min b (m - b) : ℕ) : ℝ))]
  have hmul_m := mul_le_mul_of_nonneg_right hprod2 hm_pos.le
  have hsimp :
      ‖∑ j ∈ Finset.range L_len, (eAdd m (b : ℤ)) ^ j‖ *
        (4 * ((min b (m - b) : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) =
      2 * (‖∑ j ∈ Finset.range L_len, (eAdd m (b : ℤ)) ^ j‖ *
        (2 * ((min b (m - b) : ℕ) : ℝ))) := by
    field_simp [hm_pos.ne']; ring
  linarith


/-! ### Section 2: Finite-Fourier Pólya–Vinogradov Inequality Along Arithmetic Progressions -/

private lemma periodic_add_mul_int {m : ℕ} {f : ℤ → ℂ}
    (hper : ∀ n : ℤ, f (n + (m : ℤ)) = f n) (n k : ℤ) :
    f (n + k * (m : ℤ)) = f n := by
  have hnat_pos : ∀ t : ℕ, ∀ x : ℤ, f (x + (t : ℤ) * (m : ℤ)) = f x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
        intro x
        have heq : x + ((t + 1 : ℕ) : ℤ) * (m : ℤ) = (x + (t : ℤ) * (m : ℤ)) + (m : ℤ) := by
          push_cast; ring
        rw [heq, hper, ih]
  have hsub_one : ∀ x : ℤ, f (x - (m : ℤ)) = f x := by
    intro x
    have := hper (x - (m : ℤ))
    simpa [sub_add_cancel] using this.symm
  have hnat_neg : ∀ t : ℕ, ∀ x : ℤ, f (x - (t : ℤ) * (m : ℤ)) = f x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
        intro x
        have heq : x - ((t + 1 : ℕ) : ℤ) * (m : ℤ) = (x - (t : ℤ) * (m : ℤ)) - (m : ℤ) := by
          push_cast; ring
        rw [heq, hsub_one, ih]
  rcases Int.eq_nat_or_neg k with ⟨t, rfl | rfl⟩
  · exact hnat_pos t n
  · have : n + -(t : ℤ) * (m : ℤ) = n - (t : ℤ) * (m : ℤ) := by ring
    rw [this]
    exact hnat_neg t n

private lemma periodic_emod {m : ℕ} {f : ℤ → ℂ}
    (hper : ∀ n : ℤ, f (n + (m : ℤ)) = f n) (n : ℤ) :
    f (n % (m : ℤ)) = f n := by
  conv_rhs => rw [← Int.emod_add_mul_ediv n (m : ℤ)]
  have : n % (m : ℤ) + (m : ℤ) * (n / (m : ℤ)) =
      n % (m : ℤ) + (n / (m : ℤ)) * (m : ℤ) := by ring
  rw [this, periodic_add_mul_int hper]

private lemma fourier_inv_periodic {m : ℕ} (hm : 1 ≤ m) {f : ℤ → ℂ}
    (hper : ∀ n : ℤ, f (n + (m : ℤ)) = f n) (n : ℤ) :
    (m : ℂ) * f n =
      ∑ b ∈ Finset.range m,
        (∑ r ∈ Finset.range m, f (r : ℤ) * eAdd m (-(b : ℤ) * (r : ℤ))) *
          eAdd m ((b : ℤ) * n) := by
  have hswap :
      (∑ b ∈ Finset.range m,
        (∑ r ∈ Finset.range m, f (r : ℤ) * eAdd m (-(b : ℤ) * (r : ℤ))) *
          eAdd m ((b : ℤ) * n)) =
      ∑ r ∈ Finset.range m,
        f (r : ℤ) * (∑ b ∈ Finset.range m, eAdd m ((n - (r : ℤ)) * (b : ℤ))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← eAdd_add]
    congr 2; ring
  rw [hswap]
  set r₀ : ℕ := (n % (m : ℤ)).toNat
  have hrem_nn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
  have hrem_lt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
  have hr₀_eq : (r₀ : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hrem_nn
  have hr₀_mem : r₀ ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hterm : ∀ r ∈ Finset.range m,
      f (r : ℤ) * (∑ b ∈ Finset.range m, eAdd m ((n - (r : ℤ)) * (b : ℤ))) =
        if r = r₀ then f (r₀ : ℤ) * (m : ℂ) else 0 := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    rw [sum_eAdd_range hm]
    by_cases heq : r = r₀
    · subst r
      have hdvd : (m : ℤ) ∣ n - (r₀ : ℤ) := by
        rw [hr₀_eq]
        refine ⟨n / (m : ℤ), ?_⟩
        linarith [Int.emod_add_mul_ediv n (m : ℤ)]
      simp only [hdvd, ↓reduceIte]
    · have hndvd : ¬ ((m : ℤ) ∣ n - (r : ℤ)) := by
        intro hdvd
        have hdvd0 : (m : ℤ) ∣ n - (r₀ : ℤ) := by
          rw [hr₀_eq]
          refine ⟨n / (m : ℤ), ?_⟩
          linarith [Int.emod_add_mul_ediv n (m : ℤ)]
        have hdiff : (m : ℤ) ∣ (r₀ : ℤ) - (r : ℤ) := by
          have := dvd_sub hdvd hdvd0
          have hsub : (n - (r : ℤ)) - (n - (r₀ : ℤ)) = (r₀ : ℤ) - (r : ℤ) := by ring
          rwa [hsub] at this
        have habs_lt : ((r₀ : ℤ) - (r : ℤ)).natAbs < m := by
          have : r₀ < m := Finset.mem_range.mp hr₀_mem
          omega
        have hzero : ((r₀ : ℤ) - (r : ℤ)).natAbs = 0 := by
          by_contra hne0
          have h1 : m ≤ ((r₀ : ℤ) - (r : ℤ)).natAbs :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) (Int.natCast_dvd.mp hdiff)
          omega
        have : (r₀ : ℤ) - (r : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero
        omega
      simp only [hndvd, ↓reduceIte, mul_zero, heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ _]
  simp only [hr₀_mem, ↓reduceIte, hr₀_eq, periodic_emod hper, mul_comm]

private lemma sum_inv_two_min_le_one_add_log {m : ℕ} (hm : 2 ≤ m) :
    (∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (2 * ((min c (m - c) : ℕ) : ℝ))) ≤
      1 + Real.log (m : ℝ) := by
  have hpoint : ∀ c ∈ Finset.Icc 1 (m - 1),
      (1 : ℝ) / (2 * ((min c (m - c) : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) * ((1 : ℝ) / (c : ℝ) + (1 : ℝ) / ((m - c : ℕ) : ℝ)) := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    have hmc_pos : (0 : ℝ) < ((m - c : ℕ) : ℝ) := by
      have : 1 ≤ m - c := by omega
      exact_mod_cast this
    by_cases hle : c ≤ m - c
    · rw [Nat.min_eq_left hle]
      have : (1 : ℝ) / (2 * (c : ℝ)) = (1 / 2 : ℝ) * ((1 : ℝ) / (c : ℝ)) := by ring
      have hnn : 0 ≤ (1 : ℝ) / ((m - c : ℕ) : ℝ) := by positivity
      linarith
    · rw [Nat.min_eq_right (le_of_not_ge hle)]
      have : (1 : ℝ) / (2 * ((m - c : ℕ) : ℝ)) =
          (1 / 2 : ℝ) * ((1 : ℝ) / ((m - c : ℕ) : ℝ)) := by ring
      have hnn : 0 ≤ (1 : ℝ) / (c : ℝ) := by positivity
      linarith
  have hrefl :
      (∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - c : ℕ) : ℝ)) =
        ∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (c : ℝ) := by
    refine Finset.sum_bij (fun c _ => m - c) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hc₁
      obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hc₂
      omega
    · intro c hc
      obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
      refine ⟨m - c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  calc (∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (2 * ((min c (m - c) : ℕ) : ℝ)))
      ≤ ∑ c ∈ Finset.Icc 1 (m - 1),
          (1 / 2 : ℝ) * ((1 : ℝ) / (c : ℝ) + (1 : ℝ) / ((m - c : ℕ) : ℝ)) :=
        Finset.sum_le_sum hpoint
    _ = (1 / 2 : ℝ) *
          ((∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (c : ℝ)) +
            (∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - c : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (c : ℝ) := by
        rw [hrefl]; ring
    _ ≤ ∑ c ∈ Finset.Icc 1 m, (1 : ℝ) / (c : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro c hc
          obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
          exact Finset.mem_Icc.mpr ⟨hc1, by omega⟩
        · intro c _ _; positivity
    _ ≤ 1 + Real.log (m : ℝ) := harmonic_Icc_le_one_add_log (by omega)

private lemma norm_sum_periodic_prog_le {m : ℕ} (hm : 2 ≤ m) {f : ℤ → ℂ} {G : ℝ}
    (hG : 0 ≤ G)
    (hper : ∀ n : ℤ, f (n + (m : ℤ)) = f n)
    (hzero : (∑ r ∈ Finset.range m, f (r : ℤ)) = 0)
    (hgauss : ∀ b ∈ Finset.Icc 1 (m - 1),
      ‖∑ r ∈ Finset.range m, f (r : ℤ) * eAdd m (-(b : ℤ) * (r : ℤ))‖ ≤ G)
    (A S : ℤ) (hcop : Nat.Coprime S.natAbs m) (L_len : ℕ) :
    ‖∑ j ∈ Finset.range L_len, f (A + S * (j : ℤ))‖ ≤
      G * (1 + Real.log (m : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set τ : ℕ → ℂ := fun b => ∑ r ∈ Finset.range m, f (r : ℤ) * eAdd m (-(b : ℤ) * (r : ℤ))
  have hτ0 : τ 0 = 0 := by
    dsimp [τ]
    simp [eAdd_zero, hzero]
  have hrange_split : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (m - 1) := by simp
  have hsum_eq :
      (m : ℂ) * (∑ j ∈ Finset.range L_len, f (A + S * (j : ℤ))) =
        ∑ b ∈ Finset.Icc 1 (m - 1),
          τ b * (∑ j ∈ Finset.range L_len, eAdd m ((b : ℤ) * (A + S * (j : ℤ)))) := by
    rw [Finset.mul_sum]
    have h1 : ∀ j ∈ Finset.range L_len,
        (m : ℂ) * f (A + S * (j : ℤ)) =
          ∑ b ∈ Finset.Icc 1 (m - 1), τ b * eAdd m ((b : ℤ) * (A + S * (j : ℤ))) := by
      intro j _
      have hinv : (m : ℂ) * f (A + S * (j : ℤ)) =
          ∑ b ∈ Finset.range m, τ b * eAdd m ((b : ℤ) * (A + S * (j : ℤ))) :=
        fourier_inv_periodic hm1 hper (A + S * (j : ℤ))
      rw [hinv, hrange_split, Finset.sum_insert h0_not, hτ0, zero_mul, zero_add]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
  set g : ℕ → ℕ := fun b => (((b : ℤ) * S) % (m : ℤ)).toNat
  have hg_mem : ∀ b ∈ Finset.Icc 1 (m - 1), g b ∈ Finset.Icc 1 (m - 1) := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
    have hnn : 0 ≤ ((b : ℤ) * S) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((b : ℤ) * S) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hne0 : ((b : ℤ) * S) % (m : ℤ) ≠ 0 := by
      intro h0
      have hdvd_z : (m : ℤ) ∣ (b : ℤ) * S := Int.dvd_of_emod_eq_zero h0
      have hdvd_nat : m ∣ ((b : ℤ) * S).natAbs := Int.natCast_dvd.mp hdvd_z
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_nat
      have hmb : m ∣ b := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
      have := Nat.le_of_dvd (by omega) hmb
      omega
    have hgb_eq : (g b : ℤ) = ((b : ℤ) * S) % (m : ℤ) := Int.toNat_of_nonneg hnn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hg_inj : Set.InjOn g (Finset.Icc 1 (m - 1) : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨hb₁1, hb₁2⟩ := Finset.mem_Icc.mp hb₁
    obtain ⟨hb₂1, hb₂2⟩ := Finset.mem_Icc.mp hb₂
    have hnn1 : 0 ≤ ((b₁ : ℤ) * S) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ ((b₂ : ℤ) * S) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_eq : ((b₁ : ℤ) * S) % (m : ℤ) = ((b₂ : ℤ) * S) % (m : ℤ) := by
      have h1 : (g b₁ : ℤ) = ((b₁ : ℤ) * S) % (m : ℤ) := Int.toNat_of_nonneg hnn1
      have h2 : (g b₂ : ℤ) = ((b₂ : ℤ) * S) % (m : ℤ) := Int.toNat_of_nonneg hnn2
      linarith [congrArg (Nat.cast : ℕ → ℤ) heq]
    have hdvd_diff : (m : ℤ) ∣ ((b₁ : ℤ) - (b₂ : ℤ)) * S := by
      have hsub : ((b₁ : ℤ) - (b₂ : ℤ)) * S = (b₁ : ℤ) * S - (b₂ : ℤ) * S := by ring
      rw [hsub]
      refine ⟨((b₁ : ℤ) * S) / (m : ℤ) - ((b₂ : ℤ) * S) / (m : ℤ), ?_⟩
      linarith [Int.emod_add_mul_ediv ((b₁ : ℤ) * S) (m : ℤ),
        Int.emod_add_mul_ediv ((b₂ : ℤ) * S) (m : ℤ)]
    have hdvd_nat : m ∣ (((b₁ : ℤ) - (b₂ : ℤ)) * S).natAbs := Int.natCast_dvd.mp hdvd_diff
    rw [Int.natAbs_mul] at hdvd_nat
    have hmdiff : m ∣ ((b₁ : ℤ) - (b₂ : ℤ)).natAbs :=
      hcop.symm.dvd_of_dvd_mul_right hdvd_nat
    have hlt_m : ((b₁ : ℤ) - (b₂ : ℤ)).natAbs < m := by omega
    have hzero : ((b₁ : ℤ) - (b₂ : ℤ)).natAbs = 0 := by
      by_contra hne0
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hmdiff
      omega
    have : (b₁ : ℤ) - (b₂ : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero
    omega
  have hinner_le : ∀ b ∈ Finset.Icc 1 (m - 1),
      ‖∑ j ∈ Finset.range L_len, eAdd m ((b : ℤ) * (A + S * (j : ℤ)))‖ ≤
        (m : ℝ) / (2 * ((min (g b) (m - g b) : ℕ) : ℝ)) := by
    intro b hb
    obtain ⟨hgb1, hgb2⟩ := Finset.mem_Icc.mp (hg_mem b hb)
    have hnn : 0 ≤ ((b : ℤ) * S) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hgb_eq : (g b : ℤ) = ((b : ℤ) * S) % (m : ℤ) := Int.toNat_of_nonneg hnn
    have hrew :
        (∑ j ∈ Finset.range L_len, eAdd m ((b : ℤ) * (A + S * (j : ℤ)))) =
          eAdd m ((b : ℤ) * A) *
            (∑ j ∈ Finset.range L_len, eAdd m ((g b : ℤ) * (0 + (j : ℤ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlin : (b : ℤ) * (A + S * (j : ℤ)) =
          (b : ℤ) * A + ((b : ℤ) * S) * (j : ℤ) := by ring
      rw [hlin, eAdd_add, ← eAdd_pow, ← eAdd_mod hm1 ((b : ℤ) * S), ← hgb_eq, eAdd_pow, zero_add]
    rw [hrew, norm_mul, norm_eAdd, one_mul]
    exact norm_sum_eAdd_prog_le hm hgb1 hgb2 0 L_len
  have hnorm_mul :
      (m : ℝ) * ‖∑ j ∈ Finset.range L_len, f (A + S * (j : ℤ))‖ ≤
        (m : ℝ) * (G * (1 + Real.log (m : ℝ))) := by
    have lhs_eq :
        (m : ℝ) * ‖∑ j ∈ Finset.range L_len, f (A + S * (j : ℤ))‖ =
          ‖(m : ℂ) * (∑ j ∈ Finset.range L_len, f (A + S * (j : ℤ)))‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [lhs_eq, hsum_eq]
    calc ‖∑ b ∈ Finset.Icc 1 (m - 1),
            τ b * (∑ j ∈ Finset.range L_len, eAdd m ((b : ℤ) * (A + S * (j : ℤ))))‖
        ≤ ∑ b ∈ Finset.Icc 1 (m - 1),
            ‖τ b * (∑ j ∈ Finset.range L_len, eAdd m ((b : ℤ) * (A + S * (j : ℤ))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 (m - 1),
            G * ((m : ℝ) / (2 * ((min (g b) (m - g b) : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [norm_mul]
          exact mul_le_mul (hgauss b hb) (hinner_le b hb) (norm_nonneg _) hG
      _ = (m : ℝ) * G *
            (∑ b ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (2 * ((min (g b) (m - g b) : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = (m : ℝ) * G *
            (∑ c ∈ (Finset.Icc 1 (m - 1)).image g,
              (1 : ℝ) / (2 * ((min c (m - c) : ℕ) : ℝ))) := by
          rw [Finset.sum_image hg_inj]
      _ ≤ (m : ℝ) * G *
            (∑ c ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (2 * ((min c (m - c) : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (mul_nonneg hm_pos.le hG)
          · intro c hc
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
            exact hg_mem b hb
          · intro c _ _; positivity
      _ ≤ (m : ℝ) * G * (1 + Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_two_min_le_one_add_log hm) (mul_nonneg hm_pos.le hG)
      _ = (m : ℝ) * (G * (1 + Real.log (m : ℝ))) := by ring
  exact le_of_mul_le_mul_left hnorm_mul hm_pos

/-! ### Section 3: Odd-Squarefree Jacobi Gauss Sums via Prime Evaluation & Twisted CRT -/

private def gaussJacobi (m : ℕ) (b : ℤ) : ℂ :=
  ∑ r ∈ Finset.range m, (jacobiSym (r : ℤ) m : ℂ) * eAdd m (b * (r : ℤ))

private lemma sum_jacobiSym_prime_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∑ r ∈ Finset.range p, jacobiSym (r : ℤ) p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hbij :
      (∑ r ∈ Finset.range p, jacobiSym (r : ℤ) p) =
        ∑ a : ZMod p, quadraticChar (ZMod p) a := by
    refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < p := Finset.mem_range.mp hr₁
      have h2 : r₂ < p := Finset.mem_range.mp hr₂
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · intro a _
      refine ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    · intro r _
      rw [← jacobiSym.legendreSym.to_jacobiSym p (r : ℤ)]
      change quadraticChar (ZMod p) ((r : ℤ) : ZMod p) = quadraticChar (ZMod p) (r : ZMod p)
      simp
  rw [hbij]
  exact quadraticChar_sum_zero hchar

private lemma norm_gaussJacobi_prime_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (b : ℤ) :
    ‖gaussJacobi p b‖ ≤ Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  by_cases hdvd : (p : ℤ) ∣ b
  · obtain ⟨k, rfl⟩ := hdvd
    have hzero : gaussJacobi p ((p : ℤ) * k) = 0 := by
      unfold gaussJacobi
      have hterm : ∀ r ∈ Finset.range p,
          (jacobiSym (r : ℤ) p : ℂ) * eAdd p ((p : ℤ) * k * (r : ℤ)) =
            (jacobiSym (r : ℤ) p : ℂ) := by
        intro r _
        have : (p : ℤ) * k * (r : ℤ) = 0 + (k * (r : ℤ)) * (p : ℤ) := by ring
        rw [this, eAdd_periodic hp1, eAdd_zero, mul_one]
      rw [Finset.sum_congr rfl hterm]
      exact_mod_cast sum_jacobiSym_prime_eq_zero hp hp2
    rw [hzero, norm_zero]
    exact Real.sqrt_nonneg _
  · have hsq_eq :
        gaussJacobi p b * starRingEnd ℂ (gaussJacobi p b) = (p : ℂ) := by
      have hp2_le : 2 ≤ p := hp.two_le
      have hdouble :
          gaussJacobi p b * starRingEnd ℂ (gaussJacobi p b) =
            ∑ s ∈ Finset.range p, ∑ r ∈ Finset.range p,
              ((jacobiSym (r : ℤ) p * jacobiSym (s : ℤ) p : ℤ) : ℂ) *
                eAdd p (b * ((r : ℤ) - (s : ℤ))) := by
        unfold gaussJacobi
        rw [map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, conj_eAdd]
        have hcs : (starRingEnd ℂ) (jacobiSym (s : ℤ) p : ℂ) = (jacobiSym (s : ℤ) p : ℂ) := by
          simp
        rw [hcs]
        have he : eAdd p (b * (r : ℤ)) * eAdd p (-(b * (s : ℤ))) =
            eAdd p (b * ((r : ℤ) - (s : ℤ))) := by
          rw [← eAdd_add]; congr 1; ring
        push_cast
        calc (jacobiSym (r : ℤ) p : ℂ) * eAdd p (b * (r : ℤ)) *
              ((jacobiSym (s : ℤ) p : ℂ) * eAdd p (-(b * (s : ℤ))))
            = ((jacobiSym (r : ℤ) p : ℂ) * (jacobiSym (s : ℤ) p : ℂ)) *
                (eAdd p (b * (r : ℤ)) * eAdd p (-(b * (s : ℤ)))) := by ring
          _ = ((jacobiSym (r : ℤ) p : ℂ) * (jacobiSym (s : ℤ) p : ℂ)) *
                eAdd p (b * ((r : ℤ) - (s : ℤ))) := by rw [he]
      have hsplit_p : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
      have hs0 :
          (∑ r ∈ Finset.range p,
            ((jacobiSym (r : ℤ) p * jacobiSym (0 : ℤ) p : ℤ) : ℂ) *
              eAdd p (b * ((r : ℤ) - (0 : ℤ)))) = 0 := by
        have hj0 : jacobiSym (0 : ℤ) p = 0 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym p (0 : ℤ), legendreSym.at_zero]
        simp [hj0]
      have hs_pos : ∀ s ∈ Finset.Icc 1 (p - 1),
          (∑ r ∈ Finset.range p,
            ((jacobiSym (r : ℤ) p * jacobiSym (s : ℤ) p : ℤ) : ℂ) *
              eAdd p (b * ((r : ℤ) - (s : ℤ)))) =
          ∑ t ∈ Finset.range p,
            (jacobiSym (t : ℤ) p : ℂ) * eAdd p (b * ((t : ℤ) - 1) * (s : ℤ)) := by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
        have hs_lt : s < p := by omega
        have hs_zmod_ne0 : (s : ZMod p) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt hs_lt, ZMod.val_zero] at hv
          omega
        symm
        refine Finset.sum_bij (fun t _ => (t * s) % p) ?_ ?_ ?_ ?_
        · intro t _
          exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
        · intro t₁ ht₁ t₂ ht₂ heq
          have ht₁_lt : t₁ < p := Finset.mem_range.mp ht₁
          have ht₂_lt : t₂ < p := Finset.mem_range.mp ht₂
          have hz : (((t₁ * s) % p : ℕ) : ZMod p) = (((t₂ * s) % p : ℕ) : ZMod p) :=
            congrArg Nat.cast heq
          simp only [ZMod.natCast_mod, Nat.cast_mul] at hz
          have ht_eq : (t₁ : ZMod p) = (t₂ : ZMod p) := mul_right_cancel₀ hs_zmod_ne0 hz
          have hv := congrArg ZMod.val ht_eq
          rwa [ZMod.val_natCast_of_lt ht₁_lt, ZMod.val_natCast_of_lt ht₂_lt] at hv
        · intro r hr
          have hr_lt : r < p := Finset.mem_range.mp hr
          let t : ℕ := ((r : ZMod p) * (s : ZMod p)⁻¹).val
          refine ⟨t, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
          have hz : (((t * s) % p : ℕ) : ZMod p) = (r : ZMod p) := by
            rw [ZMod.natCast_mod, Nat.cast_mul]
            dsimp [t]
            rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hs_zmod_ne0, mul_one]
          have hv := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt hr_lt] at hv
        · intro t _
          have hmod_eq : (((t * s) % p : ℕ) : ℤ) % (p : ℤ) =
              ((t : ℤ) * (s : ℤ)) % (p : ℤ) := by
            have hdiv := Nat.div_add_mod (t * s) p
            have hzdiv : ((t : ℤ) * (s : ℤ)) =
                (((t * s) % p : ℕ) : ℤ) + (((t * s) / p : ℕ) : ℤ) * (p : ℤ) := by
              have : (t * s : ℕ) = (t * s) % p + ((t * s) / p) * p := by
                rw [mul_comm ((t * s) / p) p]; linarith
              exact_mod_cast this
            rw [hzdiv, Int.add_mul_emod_self_right]
          have hjac :
              jacobiSym (((t * s) % p : ℕ) : ℤ) p * jacobiSym (s : ℤ) p =
                jacobiSym (t : ℤ) p := by
            rw [jacobiSym.mod_left' hmod_eq, jacobiSym.mul_left, mul_assoc, ← sq]
            have hsq1 : jacobiSym (s : ℤ) p ^ 2 = 1 := by
              rw [← jacobiSym.legendreSym.to_jacobiSym p (s : ℤ)]
              apply legendreSym.sq_one
              simpa using hs_zmod_ne0
            rw [hsq1, mul_one]
          have headd :
              eAdd p (b * ((((t * s) % p : ℕ) : ℤ) - (s : ℤ))) =
                eAdd p (b * ((t : ℤ) - 1) * (s : ℤ)) := by
            have hdiv := Nat.div_add_mod (t * s) p
            have hzdiv : (((t * s) % p : ℕ) : ℤ) =
                (t : ℤ) * (s : ℤ) - (((t * s) / p : ℕ) : ℤ) * (p : ℤ) := by
              have : (t * s : ℕ) = p * ((t * s) / p) + (t * s) % p := hdiv.symm
              have hz : (t : ℤ) * (s : ℤ) =
                  (p : ℤ) * (((t * s) / p : ℕ) : ℤ) + (((t * s) % p : ℕ) : ℤ) := by
                exact_mod_cast this
              linarith
            have hexpr :
                b * ((((t * s) % p : ℕ) : ℤ) - (s : ℤ)) =
                  b * ((t : ℤ) - 1) * (s : ℤ) +
                    (-b * (((t * s) / p : ℕ) : ℤ)) * (p : ℤ) := by
              rw [hzdiv]; ring
            rw [hexpr, eAdd_periodic hp1]
          rw [← hjac, ← headd]
      rw [hdouble]
      nth_rw 1 [hsplit_p]
      rw [Finset.sum_insert h0_not]
      change (∑ r ∈ Finset.range p,
            ((jacobiSym (r : ℤ) p * jacobiSym (0 : ℤ) p : ℤ) : ℂ) *
              eAdd p (b * ((r : ℤ) - (0 : ℤ)))) +
          (∑ s ∈ Finset.Icc 1 (p - 1), ∑ r ∈ Finset.range p,
            ((jacobiSym (r : ℤ) p * jacobiSym (s : ℤ) p : ℤ) : ℂ) *
              eAdd p (b * ((r : ℤ) - (s : ℤ)))) = (p : ℂ)
      rw [hs0, zero_add, Finset.sum_congr rfl hs_pos, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hinner_s : ∀ t ∈ Finset.range p,
          (jacobiSym (t : ℤ) p : ℂ) *
            (∑ s ∈ Finset.Icc 1 (p - 1), eAdd p (b * ((t : ℤ) - 1) * (s : ℤ))) =
          (jacobiSym (t : ℤ) p : ℂ) *
            (∑ s ∈ Finset.range p, eAdd p (b * ((t : ℤ) - 1) * (s : ℤ))) -
            (jacobiSym (t : ℤ) p : ℂ) := by
        intro t _
        have hsp :
            (∑ s ∈ Finset.range p, eAdd p (b * ((t : ℤ) - 1) * (s : ℤ))) =
              1 + ∑ s ∈ Finset.Icc 1 (p - 1), eAdd p (b * ((t : ℤ) - 1) * (s : ℤ)) := by
          rw [hsplit_p, Finset.sum_insert h0_not]
          simp [eAdd_zero]
        rw [hsp]; ring
      rw [Finset.sum_congr rfl hinner_s, Finset.sum_sub_distrib]
      have hzero_t : (∑ t ∈ Finset.range p, (jacobiSym (t : ℤ) p : ℂ)) = 0 := by
        exact_mod_cast sum_jacobiSym_prime_eq_zero hp hp2
      rw [hzero_t, sub_zero]
      have hcop_pb : Nat.Coprime p b.natAbs :=
        hp.coprime_iff_not_dvd.mpr fun h => hdvd (Int.natCast_dvd.mpr h)
      have hterm_t : ∀ t ∈ Finset.range p,
          (jacobiSym (t : ℤ) p : ℂ) *
            (∑ s ∈ Finset.range p, eAdd p (b * ((t : ℤ) - 1) * (s : ℤ))) =
          if t = 1 then (p : ℂ) else 0 := by
        intro t ht
        have ht_lt : t < p := Finset.mem_range.mp ht
        rw [sum_eAdd_range hp1 (b * ((t : ℤ) - 1))]
        by_cases ht1 : t = 1
        · subst ht1
          have hj1 : jacobiSym (1 : ℤ) p = 1 := by
            rw [← jacobiSym.legendreSym.to_jacobiSym p (1 : ℤ), legendreSym.at_one]
          simp [hj1]
        · have hndvd : ¬ ((p : ℤ) ∣ b * ((t : ℤ) - 1)) := by
            intro hdv
            have hnat : p ∣ (b * ((t : ℤ) - 1)).natAbs := Int.natCast_dvd.mp hdv
            rw [Int.natAbs_mul] at hnat
            have hpt : p ∣ ((t : ℤ) - 1).natAbs := hcop_pb.dvd_of_dvd_mul_left hnat
            have hlt : ((t : ℤ) - 1).natAbs < p := by omega
            have h0 : ((t : ℤ) - 1).natAbs = 0 := by
              by_contra hne0
              have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hpt
              omega
            have : (t : ℤ) - 1 = 0 := Int.natAbs_eq_zero.mp h0
            omega
          simp [hndvd, ht1]
      rw [Finset.sum_congr rfl hterm_t, Finset.sum_ite_eq' _ _ _]
      have h1_mem : (1 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp2_le
      simp [h1_mem]
    have hnormSq : ‖gaussJacobi p b‖ ^ 2 = (p : ℝ) := by
      have hmc : gaussJacobi p b * starRingEnd ℂ (gaussJacobi p b) =
          (((‖gaussJacobi p b‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmc] at hsq_eq
      exact Complex.ofReal_inj.mp hsq_eq
    have hsqrt := congrArg Real.sqrt hnormSq
    rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt.le

private lemma gaussJacobi_mul_coprime {p q : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hcop : Nat.Coprime p q) (b : ℤ) :
    gaussJacobi (p * q) b =
      ((jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q : ℤ) : ℂ) *
        gaussJacobi p b * gaussJacobi q b := by
  have hpq_pos : 0 < p * q := Nat.mul_pos hp1 hq1
  have hpq1 : 1 ≤ p * q := hpq_pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : ℕ × ℕ → ℕ := fun uv => (uv.1 * q + uv.2 * p) % (p * q)
  have hφ_inj : Set.InjOn φ ((Finset.range p ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨u₁, v₁⟩ huv₁ ⟨u₂, v₂⟩ huv₂ heq
    obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp huv₁
    obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp huv₂
    have hu₁_lt : u₁ < p := Finset.mem_range.mp hu₁
    have hv₁_lt : v₁ < q := Finset.mem_range.mp hv₁
    have hu₂_lt : u₂ < p := Finset.mem_range.mp hu₂
    have hv₂_lt : v₂ < q := Finset.mem_range.mp hv₂
    dsimp [φ] at heq
    have hdvd_pq :
        ((p * q : ℕ) : ℤ) ∣
          ((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) + ((v₁ : ℤ) - (v₂ : ℤ)) * (p : ℤ) := by
      have h1 := Nat.div_add_mod (u₁ * q + v₁ * p) (p * q)
      have h2 := Nat.div_add_mod (u₂ * q + v₂ * p) (p * q)
      refine ⟨(((u₁ * q + v₁ * p) / (p * q) : ℕ) : ℤ) -
        (((u₂ * q + v₂ * p) / (p * q) : ℕ) : ℤ), ?_⟩
      have hz1 : (u₁ : ℤ) * (q : ℤ) + (v₁ : ℤ) * (p : ℤ) =
          ((p * q : ℕ) : ℤ) * (((u₁ * q + v₁ * p) / (p * q) : ℕ) : ℤ) +
            (((u₁ * q + v₁ * p) % (p * q) : ℕ) : ℤ) := by exact_mod_cast h1.symm
      have hz2 : (u₂ : ℤ) * (q : ℤ) + (v₂ : ℤ) * (p : ℤ) =
          ((p * q : ℕ) : ℤ) * (((u₂ * q + v₂ * p) / (p * q) : ℕ) : ℤ) +
            (((u₂ * q + v₂ * p) % (p * q) : ℕ) : ℤ) := by exact_mod_cast h2.symm
      have hmod_z :
          (((u₁ * q + v₁ * p) % (p * q) : ℕ) : ℤ) =
            (((u₂ * q + v₂ * p) % (p * q) : ℕ) : ℤ) := congrArg Nat.cast heq
      linarith
    have hu_eq : u₁ = u₂ := by
      have hp_dvd_pq : (p : ℤ) ∣ ((p * q : ℕ) : ℤ) := ⟨(q : ℤ), by push_cast; ring⟩
      have hp_dvd_sum :
          (p : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) + ((v₁ : ℤ) - (v₂ : ℤ)) * (p : ℤ) :=
        dvd_trans hp_dvd_pq hdvd_pq
      have hp_dvd_uq : (p : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) := by
        have hp_dvd_vp : (p : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) * (p : ℤ) :=
          ⟨(v₁ : ℤ) - (v₂ : ℤ), by ring⟩
        have := dvd_sub hp_dvd_sum hp_dvd_vp
        simpa using this
      have hnat : p ∣ (((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ)).natAbs := Int.natCast_dvd.mp hp_dvd_uq
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
      have hpu : p ∣ ((u₁ : ℤ) - (u₂ : ℤ)).natAbs := hcop.dvd_of_dvd_mul_right hnat
      have h0 : ((u₁ : ℤ) - (u₂ : ℤ)).natAbs = 0 := by
        by_contra hne0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hpu
        omega
      have : (u₁ : ℤ) - (u₂ : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
      omega
    have hv_eq : v₁ = v₂ := by
      have hq_dvd_pq : (q : ℤ) ∣ ((p * q : ℕ) : ℤ) := ⟨(p : ℤ), by push_cast; ring⟩
      have hq_dvd_sum :
          (q : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) + ((v₁ : ℤ) - (v₂ : ℤ)) * (p : ℤ) :=
        dvd_trans hq_dvd_pq hdvd_pq
      have hq_dvd_vp : (q : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) * (p : ℤ) := by
        have hq_dvd_uq : (q : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) :=
          ⟨(u₁ : ℤ) - (u₂ : ℤ), by ring⟩
        have := dvd_sub hq_dvd_sum hq_dvd_uq
        simpa using this
      have hnat : q ∣ (((v₁ : ℤ) - (v₂ : ℤ)) * (p : ℤ)).natAbs := Int.natCast_dvd.mp hq_dvd_vp
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
      have hqv : q ∣ ((v₁ : ℤ) - (v₂ : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_right hnat
      have h0 : ((v₁ : ℤ) - (v₂ : ℤ)).natAbs = 0 := by
        by_contra hne0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hqv
        omega
      have : (v₁ : ℤ) - (v₂ : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
      omega
    exact Prod.ext hu_eq hv_eq
  have hφ_sub : (Finset.range p ×ˢ Finset.range q).image φ ⊆ Finset.range (p * q) := by
    intro r hr
    obtain ⟨uv, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hpq_pos)
  have hφ_eq : (Finset.range p ×ˢ Finset.range q).image φ = Finset.range (p * q) := by
    refine Finset.eq_of_subset_of_card_le hφ_sub ?_
    rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_range]
  unfold gaussJacobi
  rw [← hφ_eq, Finset.sum_image hφ_inj, Finset.sum_product]
  have hterm : ∀ u ∈ Finset.range p, ∀ v ∈ Finset.range q,
      (jacobiSym (φ (u, v) : ℤ) (p * q) : ℂ) * eAdd (p * q) (b * (φ (u, v) : ℤ)) =
        ((jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q : ℤ) : ℂ) *
          ((jacobiSym (u : ℤ) p : ℂ) * eAdd p (b * (u : ℤ))) *
          ((jacobiSym (v : ℤ) q : ℂ) * eAdd q (b * (v : ℤ))) := by
    intro u _ v _
    dsimp only [φ]
    set S_uv : ℕ := u * q + v * p
    have hdiv := Nat.div_add_mod S_uv (p * q)
    have hzdiv : ((S_uv % (p * q) : ℕ) : ℤ) =
        (u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ) -
          (((S_uv / (p * q) : ℕ) : ℤ)) * ((p * q : ℕ) : ℤ) := by
      have hz : (u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ) =
          ((p * q : ℕ) : ℤ) * (((S_uv / (p * q) : ℕ) : ℤ)) + ((S_uv % (p * q) : ℕ) : ℤ) := by
        exact_mod_cast hdiv.symm
      linarith
    have hmod_pq :
        ((S_uv % (p * q) : ℕ) : ℤ) % ((p * q : ℕ) : ℤ) =
          ((u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ)) % ((p * q : ℕ) : ℤ) := by
      have h1 :
          (u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ) =
            ((S_uv % (p * q) : ℕ) : ℤ) + (((S_uv / (p * q) : ℕ) : ℤ)) * ((p * q : ℕ) : ℤ) := by
        linarith
      rw [h1, Int.add_mul_emod_self_right]
    have hjac :
        jacobiSym ((S_uv % (p * q) : ℕ) : ℤ) (p * q) =
          (jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q) *
            jacobiSym (u : ℤ) p * jacobiSym (v : ℤ) q := by
      rw [jacobiSym.mod_left' hmod_pq,
        jacobiSym.mul_right' _ (by omega) (by omega)]
      have hjp :
          jacobiSym ((u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ)) p =
            jacobiSym (u : ℤ) p * jacobiSym (q : ℤ) p := by
        rw [jacobiSym.mod_left ((u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ)) p,
          Int.add_mul_emod_self_right, ← jacobiSym.mod_left, jacobiSym.mul_left]
      have hjq :
          jacobiSym ((u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ)) q =
            jacobiSym (v : ℤ) q * jacobiSym (p : ℤ) q := by
        have hcomm : (u : ℤ) * (q : ℤ) + (v : ℤ) * (p : ℤ) =
            (v : ℤ) * (p : ℤ) + (u : ℤ) * (q : ℤ) := by ring
        rw [hcomm, jacobiSym.mod_left ((v : ℤ) * (p : ℤ) + (u : ℤ) * (q : ℤ)) q,
          Int.add_mul_emod_self_right, ← jacobiSym.mod_left, jacobiSym.mul_left]
      rw [hjp, hjq]; ring
    have headd :
        eAdd (p * q) (b * ((S_uv % (p * q) : ℕ) : ℤ)) =
          eAdd p (b * (u : ℤ)) * eAdd q (b * (v : ℤ)) := by
      have hper :
          b * ((S_uv % (p * q) : ℕ) : ℤ) =
            (b * (u : ℤ) * (q : ℤ) + b * (v : ℤ) * (p : ℤ)) +
              (-b * (((S_uv / (p * q) : ℕ) : ℤ))) * ((p * q : ℕ) : ℤ) := by
        rw [hzdiv]; ring
      rw [hper, eAdd_periodic hpq1, eAdd_add]
      have he1 : eAdd (p * q) (b * (u : ℤ) * (q : ℤ)) = eAdd p (b * (u : ℤ)) := by
        unfold eAdd
        congr 1
        push_cast
        field_simp [hp_ne, hq_ne]
      have he2 : eAdd (p * q) (b * (v : ℤ) * (p : ℤ)) = eAdd q (b * (v : ℤ)) := by
        unfold eAdd
        congr 1
        push_cast
        field_simp [hp_ne, hq_ne]
      rw [he1, he2]
    rw [hjac, headd]
    push_cast; ring
  have hsum_u : ∀ u ∈ Finset.range p,
      (∑ v ∈ Finset.range q,
        (jacobiSym (φ (u, v) : ℤ) (p * q) : ℂ) * eAdd (p * q) (b * (φ (u, v) : ℤ))) =
      (((jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q : ℤ) : ℂ) *
        ((jacobiSym (u : ℤ) p : ℂ) * eAdd p (b * (u : ℤ)))) *
        (∑ v ∈ Finset.range q, (jacobiSym (v : ℤ) q : ℂ) * eAdd q (b * (v : ℤ))) := by
    intro u hu
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => hterm u hu v hv
  rw [Finset.sum_congr rfl hsum_u, ← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]

private lemma norm_gaussJacobi_le_sqrt :
    ∀ m : ℕ, Odd m → Squarefree m → ∀ b : ℤ, ‖gaussJacobi m b‖ ≤ Real.sqrt (m : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hodd hsqf b
      have hm_pos : 1 ≤ m := by
        rcases hodd with ⟨k, rfl⟩
        omega
      by_cases hm1 : m = 1
      · subst hm1
        unfold gaussJacobi
        have : Finset.range 1 = ({0} : Finset ℕ) := by decide
        rw [this]
        simp [eAdd_zero]
      · set p : ℕ := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        set q : ℕ := m / p
        have hm_eq : p * q = m := Nat.mul_div_cancel' hp_dvd
        have hp2 : p ≠ 2 := by
          intro hp2_eq
          have h2m : 2 ∣ m := hp2_eq ▸ hp_dvd
          rcases hodd with ⟨k, hk⟩
          omega
        have hq_pos : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with hq0 | hqp
          · exfalso
            have hm0 : m = 0 := hm_eq.symm.trans (by simp [hq0])
            exact Nat.ne_of_gt hm_pos hm0
          · exact hqp
        have hq_lt : q < m := Nat.div_lt_self hm_pos hp.one_lt
        have hq_odd : Odd q := by
          rw [← hm_eq, Nat.odd_mul] at hodd
          exact hodd.2
        have hq_sqf : Squarefree q :=
          hsqf.squarefree_of_dvd ⟨p, by rw [mul_comm, hm_eq]⟩
        have hnot_p_dvd_q : ¬ (p ∣ q) := by
          intro hpq
          obtain ⟨t, hq_eq⟩ := hpq
          have hpp_dvd : p * p ∣ m := ⟨t, by rw [← hm_eq, hq_eq]; ring⟩
          exact hp.ne_one (Nat.isUnit_iff.mp (hsqf p hpp_dvd))
        have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hnot_p_dvd_q
        rw [← hm_eq, gaussJacobi_mul_coprime hp.one_lt.le hq_pos hcop b,
          norm_mul, norm_mul]
        have hsign_le : ‖((jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q : ℤ) : ℂ)‖ ≤ 1 := by
          have h1 : |(jacobiSym (q : ℤ) p : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (q : ℤ) p with h | h | h <;> rw [h] <;> norm_num
          have h2 : |(jacobiSym (p : ℤ) q : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (p : ℤ) q with h | h | h <;> rw [h] <;> norm_num
          rw [Complex.norm_intCast, Int.cast_mul, abs_mul]
          calc |(jacobiSym (q : ℤ) p : ℝ)| * |(jacobiSym (p : ℤ) q : ℝ)|
              ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        have hp_le := norm_gaussJacobi_prime_le hp hp2 b
        have hq_le := ih q hq_lt hq_odd hq_sqf b
        calc ‖((jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q : ℤ) : ℂ)‖ *
              ‖gaussJacobi p b‖ * ‖gaussJacobi q b‖
            ≤ 1 * Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) := by
              refine mul_le_mul
                (mul_le_mul hsign_le hp_le (norm_nonneg _) (by norm_num))
                hq_le (norm_nonneg _) (by positivity)
          _ = Real.sqrt ((p * q : ℕ) : ℝ) := by
              rw [one_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]

private lemma sum_jacobiSym_odd_sqfree_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (hodd : Odd m) (hsqf : Squarefree m) :
    (∑ r ∈ Finset.range m, jacobiSym (r : ℤ) m) = 0 := by
  have hm1 : m ≠ 1 := by omega
  have hm_pos : 0 < m := by omega
  set p : ℕ := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  set q : ℕ := m / p
  have hm_eq : p * q = m := Nat.mul_div_cancel' hp_dvd
  have hp2 : p ≠ 2 := by
    intro hp2_eq
    have h2m : 2 ∣ m := hp2_eq ▸ hp_dvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hqp
    · exfalso
      have hm0 : m = 0 := hm_eq.symm.trans (by simp [hq0])
      exact Nat.ne_of_gt hm_pos hm0
    · exact hqp
  have hnot_p_dvd_q : ¬ (p ∣ q) := by
    intro hpq
    obtain ⟨t, hq_eq⟩ := hpq
    have hpp_dvd : p * p ∣ m := ⟨t, by rw [← hm_eq, hq_eq]; ring⟩
    exact hp.ne_one (Nat.isUnit_iff.mp (hsqf p hpp_dvd))
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hnot_p_dvd_q
  have hg0 : gaussJacobi m 0 = 0 := by
    rw [← hm_eq, gaussJacobi_mul_coprime hp.one_lt.le hq_pos hcop 0]
    have hp0 : gaussJacobi p 0 = 0 := by
      unfold gaussJacobi
      simp only [zero_mul, eAdd_zero, mul_one]
      exact_mod_cast sum_jacobiSym_prime_eq_zero hp hp2
    rw [hp0, mul_zero, zero_mul]
  have hg0_eq :
      gaussJacobi m 0 = ((∑ r ∈ Finset.range m, jacobiSym (r : ℤ) m : ℤ) : ℂ) := by
    unfold gaussJacobi
    simp [eAdd_zero]
  rw [hg0_eq] at hg0
  exact Int.cast_eq_zero.mp hg0


/-! ### Section 4: Pólya–Vinogradov & Abel-Summation Bounds for `jacobiSym` and `chiZ` -/

theorem abs_sum_jacobiSym_prog_odd_sqfree_le {k : ℕ} (hk : 2 ≤ k)
    (hodd : Odd k) (hsqf : Squarefree k) (A S : ℤ)
    (hcop : Nat.Coprime S.natAbs k) (L_len : ℕ) :
    |(∑ j ∈ Finset.range L_len, (jacobiSym (A + S * (j : ℤ)) k : ℝ))| ≤
      Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) := by
  let f : ℤ → ℂ := fun n => (jacobiSym n k : ℂ)
  have hper : ∀ n : ℤ, f (n + (k : ℤ)) = f n := by
    intro n
    dsimp [f]
    congr 1
    rw [jacobiSym.mod_left (n + (k : ℤ)) k, Int.add_emod_right, ← jacobiSym.mod_left]
  have hzero : (∑ r ∈ Finset.range k, f (r : ℤ)) = 0 := by
    dsimp [f]
    exact_mod_cast sum_jacobiSym_odd_sqfree_eq_zero hk hodd hsqf
  have hgauss : ∀ b ∈ Finset.Icc 1 (k - 1),
      ‖∑ r ∈ Finset.range k, f (r : ℤ) * eAdd k (-(b : ℤ) * (r : ℤ))‖ ≤
        Real.sqrt (k : ℝ) := by
    intro b _
    exact norm_gaussJacobi_le_sqrt k hodd hsqf (-(b : ℤ))
  have hbound :=
    norm_sum_periodic_prog_le hk (Real.sqrt_nonneg _) hper hzero hgauss A S hcop L_len
  have hnorm_eq :
      ‖∑ j ∈ Finset.range L_len, f (A + S * (j : ℤ))‖ =
        |(∑ j ∈ Finset.range L_len, (jacobiSym (A + S * (j : ℤ)) k : ℝ))| := by
    have hcast :
        (∑ j ∈ Finset.range L_len, f (A + S * (j : ℤ))) =
          (((∑ j ∈ Finset.range L_len, (jacobiSym (A + S * (j : ℤ)) k : ℝ)) : ℝ) : ℂ) := by
      dsimp [f]
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm_eq] at hbound

theorem abs_sum_jacobiSym_Icc_odd_sqfree_le {k : ℕ} (hk : 2 ≤ k)
    (hodd : Odd k) (hsqf : Squarefree k) (A B_hi : ℤ) :
    |(∑ n ∈ Finset.Icc A B_hi, (jacobiSym n k : ℝ))| ≤
      Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) := by
  by_cases hAB : A ≤ B_hi
  · set L_len : ℕ := (B_hi - A + 1).toNat
    have hL_eq : (L_len : ℤ) = B_hi - A + 1 := Int.toNat_of_nonneg (by omega)
    let φ : ℕ → ℤ := fun j => A + 1 * (j : ℤ)
    have hφ_inj : Set.InjOn φ (Finset.range L_len : Set ℕ) := by
      intro j₁ _ j₂ _ heq
      dsimp [φ] at heq
      omega
    have hφ_img : (Finset.range L_len).image φ = Finset.Icc A B_hi := by
      ext n
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc, φ]
      constructor
      · rintro ⟨j, hj, rfl⟩
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨(n - A).toNat, ?_, ?_⟩
        · have : ((n - A).toNat : ℤ) = n - A := Int.toNat_of_nonneg (by omega)
          omega
        · have : ((n - A).toNat : ℤ) = n - A := Int.toNat_of_nonneg (by omega)
          omega
    rw [← hφ_img, Finset.sum_image hφ_inj]
    exact abs_sum_jacobiSym_prog_odd_sqfree_le hk hodd hsqf A 1 (by simp) L_len
  · rw [Finset.Icc_eq_empty hAB, Finset.sum_empty, abs_zero]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)

private lemma chiZ_eq_zero_of_even (D : ℤ) {k : ℕ} (hk : ¬ Odd k) :
    chiZ D k = 0 := by
  have hk2 : 2 ∣ k := by
    rw [Nat.odd_iff] at hk
    omega
  have hncop : ¬ Nat.Coprime k (2 * D.natAbs) := by
    intro hcop
    have h2 : 2 ∣ Nat.gcd k (2 * D.natAbs) := Nat.dvd_gcd hk2 (dvd_mul_right 2 _)
    rw [hcop.gcd_eq_one] at h2
    omega
  unfold chiZ
  simp [hncop]

private lemma chiZ_eq_jacobiSym_of_odd (D : ℤ) {k : ℕ} (hk : Odd k) :
    chiZ D k = jacobiSym D k := by
  have hk_ne0 : k ≠ 0 := by
    rcases hk with ⟨t, rfl⟩
    omega
  have hcop2 : Nat.Coprime k 2 := Nat.coprime_two_right.mpr hk
  by_cases hcopD : Nat.Coprime k D.natAbs
  · have hcop : Nat.Coprime k (2 * D.natAbs) := hcop2.mul_right hcopD
    exact chiZ_of_coprime hcop
  · have hncop : ¬ Nat.Coprime k (2 * D.natAbs) :=
      fun h => hcopD (h.coprime_dvd_right (dvd_mul_left D.natAbs 2))
    unfold chiZ
    simp only [hncop, ↓reduceIte]
    symm
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hk_ne0, ?_⟩
    intro hgcd
    apply hcopD
    rw [Nat.Coprime, Nat.gcd_comm]
    simpa [Int.gcd] using hgcd

private lemma abs_sum_chiZ_Icc_polya_sqfree_le {D₀ : ℤ} (hD₀ : D₀ ≠ 0)
    (hnsq₀ : ¬ IsSquare D₀) (hsqf₀ : Squarefree D₀.natAbs) (M : ℕ) :
    |(∑ k ∈ Finset.Icc 1 M, (chiZ D₀ k : ℝ))| ≤
      4 * Real.sqrt (D₀.natAbs : ℝ) * (1 + Real.log (4 * (D₀.natAbs : ℝ))) := by
  set d₀ : ℕ := D₀.natAbs
  have hd₀_pos : 1 ≤ d₀ := Int.natAbs_pos.mpr hD₀
  set m : ℕ := if 2 ∣ d₀ then d₀ / 2 else d₀
  have hm_odd : Odd m := by
    dsimp [m]
    split_ifs with h2
    · obtain ⟨t, ht⟩ := h2
      have hdiv : (2 * t) / 2 = t := Nat.mul_div_right t (by omega)
      rw [ht, hdiv]
      rw [Nat.odd_iff]
      by_contra hev
      have h2t : 2 ∣ t := by omega
      obtain ⟨u, rfl⟩ := h2t
      have h4 : 2 * 2 ∣ d₀ := ⟨u, by rw [ht]; ring⟩
      have hunit : IsUnit 2 := hsqf₀ 2 h4
      simp at hunit
    · rw [Nat.odd_iff]
      omega
  have hm_sqf : Squarefree m := by
    dsimp [m]
    split_ifs with h2
    · exact hsqf₀.squarefree_of_dvd ⟨2, by rw [mul_comm, Nat.mul_div_cancel' h2]⟩
    · exact hsqf₀
  have hm_le : m ≤ d₀ := by
    dsimp [m]
    split_ifs
    · exact Nat.div_le_self d₀ 2
    · exact le_rfl
  by_cases hm1 : m ≤ 1
  · -- Then `m = 1`, so `d₀ ∈ {1, 2}` and `abs_sum_chiZ_Icc_le` already suffices
    have hd₀_le2 : d₀ ≤ 2 := by
      dsimp [m] at hm1
      split_ifs at hm1 with h2 <;> omega
    have htriv := abs_sum_chiZ_Icc_le hD₀ hnsq₀ M
    have h4d_ge4 : (4 : ℝ) ≤ 4 * (d₀ : ℝ) := by
      have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
      linarith
    have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [exp_one_lt_three]
    have hlog_gt1 : (1 : ℝ) < Real.log (4 * (d₀ : ℝ)) :=
      lt_of_lt_of_le hlog4_gt1 (Real.log_le_log (by norm_num) h4d_ge4)
    rcases (by omega : d₀ = 1 ∨ d₀ = 2) with hd1 | hd2
    · refine htriv.trans ?_
      change 4 * (d₀ : ℝ) ≤ 4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))
      rw [hd1]
      simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      nlinarith
    · refine htriv.trans ?_
      change 4 * (d₀ : ℝ) ≤ 4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))
      have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [hd2] at hlog_gt1 ⊢
      push_cast at hlog_gt1 ⊢
      nlinarith
  · have hm2 : 2 ≤ m := by omega
    -- Rewrite `∑_{k=1}^M chiZ D₀ k` as `∑_{k=0}^M chiZ D₀ k` and partition by `k % 8`
    have hrange_eq :
        (∑ k ∈ Finset.Icc 1 M, (chiZ D₀ k : ℝ)) =
          ∑ k ∈ Finset.range (M + 1), (chiZ D₀ k : ℝ) := by
      have hsp : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hn0 : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
      rw [hsp, Finset.sum_insert hn0, chiZ_zero_right hD₀, Int.cast_zero, zero_add]
    have hpart8 :
        (∑ k ∈ Finset.range (M + 1), (chiZ D₀ k : ℝ)) =
          ∑ r₀ ∈ ({1, 3, 5, 7} : Finset ℕ),
            ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k % 8 = r₀), (chiZ D₀ k : ℝ) := by
      have hfib :=
        (Finset.sum_fiberwise_of_maps_to
          (s := Finset.range (M + 1)) (t := Finset.range 8)
          (g := fun k => k % 8)
          (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
          (fun k => (chiZ D₀ k : ℝ))).symm
      rw [hfib]
      have hsub : ({1, 3, 5, 7} : Finset ℕ) ⊆ Finset.range 8 := by decide
      symm
      refine Finset.sum_subset hsub fun r₀ hr₀ hnot => ?_
      have heven_r₀ : r₀ = 0 ∨ r₀ = 2 ∨ r₀ = 4 ∨ r₀ = 6 := by
        have hr8 : r₀ < 8 := Finset.mem_range.mp hr₀
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        omega
      refine Finset.sum_eq_zero fun k hk => ?_
      have hmod : k % 8 = r₀ := (Finset.mem_filter.mp hk).2
      have hnot_odd : ¬ Odd k := by
        rw [Nat.odd_iff]
        rcases heven_r₀ with rfl | rfl | rfl | rfl <;> omega
      simp [chiZ_eq_zero_of_even D₀ hnot_odd]
    set sgn : ℤ := if 0 ≤ D₀ then 1 else -1
    set c₂ : ℤ := if 2 ∣ d₀ then 2 else 1
    have hD₀_fact : D₀ = sgn * c₂ * (m : ℤ) := by
      have hc₂m : c₂ * (m : ℤ) = (d₀ : ℤ) := by
        dsimp [c₂, m]
        split_ifs with h2
        · exact_mod_cast Nat.mul_div_cancel' h2
        · simp
      rw [mul_assoc, hc₂m]
      dsimp [sgn, d₀]
      split_ifs with hnn
      · simp [Int.natAbs_of_nonneg hnn]
      · have hneg : D₀ < 0 := lt_of_not_ge hnn
        have : (D₀.natAbs : ℤ) = -D₀ := Int.ofNat_natAbs_of_nonpos hneg.le
        linarith
    have hprog_bound : ∀ r₀ ∈ ({1, 3, 5, 7} : Finset ℕ),
        |(∑ k ∈ (Finset.range (M + 1)).filter (fun k => k % 8 = r₀), (chiZ D₀ k : ℝ))| ≤
          Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) := by
      intro r₀ hr₀
      have hr₀_lt : r₀ < 8 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀
        omega
      have hr₀_odd : Odd r₀ := by
        rw [Nat.odd_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀
        omega
      set L_r : ℕ := (M + 8 - r₀) / 8
      let ψ : ℕ → ℕ := fun j => r₀ + 8 * j
      have hψ_inj : Set.InjOn ψ (Finset.range L_r : Set ℕ) := by
        intro j₁ _ j₂ _ heq
        dsimp [ψ] at heq
        omega
      have hψ_img :
          (Finset.range L_r).image ψ =
            (Finset.range (M + 1)).filter (fun k => k % 8 = r₀) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, ψ]
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨?_, by omega⟩
          dsimp [L_r] at hj
          omega
        · rintro ⟨hk_lt, hk_mod⟩
          refine ⟨k / 8, ?_, ?_⟩
          · dsimp [L_r]; omega
          · omega
      set η : ℤ :=
        jacobiSym sgn r₀ * jacobiSym c₂ r₀ *
          (if m % 4 = 3 ∧ r₀ % 4 = 3 then -1 else 1)
      have hη_abs : |(η : ℝ)| ≤ 1 := by
        have h1 : |(jacobiSym sgn r₀ : ℝ)| ≤ 1 := by
          rcases jacobiSym.trichotomy sgn r₀ with h | h | h <;> rw [h] <;> norm_num
        have h2 : |(jacobiSym c₂ r₀ : ℝ)| ≤ 1 := by
          rcases jacobiSym.trichotomy c₂ r₀ with h | h | h <;> rw [h] <;> norm_num
        have h3 : |(if m % 4 = 3 ∧ r₀ % 4 = 3 then (-1 : ℝ) else 1)| ≤ 1 := by
          split_ifs <;> norm_num
        dsimp [η]
        push_cast
        rw [abs_mul, abs_mul]
        calc |(jacobiSym sgn r₀ : ℝ)| * |(jacobiSym c₂ r₀ : ℝ)| *
              |(if m % 4 = 3 ∧ r₀ % 4 = 3 then (-1 : ℝ) else 1)|
            ≤ 1 * 1 * 1 :=
              mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3
                (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have hterm_j : ∀ j : ℕ,
          chiZ D₀ (ψ j) = η * jacobiSym ((r₀ : ℤ) + 8 * (j : ℤ)) m := by
        intro j
        have hk_odd : Odd (ψ j) := by
          dsimp [ψ]
          rw [Nat.odd_iff]
          rw [Nat.odd_iff] at hr₀_odd
          omega
        rw [chiZ_eq_jacobiSym_of_odd D₀ hk_odd, hD₀_fact,
          jacobiSym.mul_left, jacobiSym.mul_left]
        have hsgn_eq : jacobiSym sgn (ψ j) = jacobiSym sgn r₀ := by
          dsimp [sgn]
          split_ifs
          · simp
          · rw [jacobiSym.at_neg_one hk_odd, jacobiSym.at_neg_one hr₀_odd,
              ZMod.χ₄_nat_mod_four (ψ j), ZMod.χ₄_nat_mod_four r₀]
            have : (ψ j) % 4 = r₀ % 4 := by dsimp [ψ]; omega
            rw [this]
        have hc₂_eq : jacobiSym c₂ (ψ j) = jacobiSym c₂ r₀ := by
          dsimp [c₂]
          split_ifs
          · rw [jacobiSym.at_two hk_odd, jacobiSym.at_two hr₀_odd,
              ZMod.χ₈_nat_mod_eight (ψ j), ZMod.χ₈_nat_mod_eight r₀]
            have : (ψ j) % 8 = r₀ % 8 := by dsimp [ψ]; omega
            rw [this]
          · simp
        have hqr :
            jacobiSym (m : ℤ) (ψ j) =
              (if m % 4 = 3 ∧ r₀ % 4 = 3 then -1 else 1) *
                jacobiSym ((r₀ : ℤ) + 8 * (j : ℤ)) m := by
          have hm_mod2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
          have hk_mod2 : (ψ j) % 2 = 1 := Nat.odd_iff.mp hk_odd
          have hrec := (jacobiSym.quadratic_reciprocity_if hm_mod2 hk_mod2).symm
          have hmod4 : (ψ j) % 4 = r₀ % 4 := by dsimp [ψ]; omega
          have hcast_k : ((ψ j : ℕ) : ℤ) = (r₀ : ℤ) + 8 * (j : ℤ) := by
            simp [ψ]
          rw [hrec, hmod4, hcast_k]
          by_cases hcond : m % 4 = 3 ∧ r₀ % 4 = 3 <;> simp [hcond]
        rw [hsgn_eq, hc₂_eq, hqr]
        dsimp [η]; ring
      rw [← hψ_img, Finset.sum_image hψ_inj]
      have hpull_η :
          (∑ j ∈ Finset.range L_r, (chiZ D₀ (ψ j) : ℝ)) =
            (η : ℝ) * (∑ j ∈ Finset.range L_r, (jacobiSym ((r₀ : ℤ) + 8 * (j : ℤ)) m : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact_mod_cast hterm_j j
      have hcop8 : Nat.Coprime (8 : ℤ).natAbs m := by
        change Nat.Coprime (2 ^ 3) m
        exact (Nat.coprime_two_left.mpr hm_odd).pow_left 3
      rw [hpull_η, abs_mul]
      calc |(η : ℝ)| *
            |(∑ j ∈ Finset.range L_r, (jacobiSym ((r₀ : ℤ) + 8 * (j : ℤ)) m : ℝ))|
          ≤ 1 * (Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ))) :=
            mul_le_mul hη_abs
              (abs_sum_jacobiSym_prog_odd_sqfree_le hm2 hm_odd hm_sqf (r₀ : ℤ) 8 hcop8 L_r)
              (abs_nonneg _) (by norm_num)
        _ = Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) := one_mul _
    rw [hrange_eq, hpart8]
    have hm_le_r : (m : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hm_le
    have hm_le_4d : (m : ℝ) ≤ 4 * (d₀ : ℝ) := by linarith
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_m_nn : 0 ≤ 1 + Real.log (m : ℝ) := by
      have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      linarith
    calc |(∑ r₀ ∈ ({1, 3, 5, 7} : Finset ℕ),
            ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k % 8 = r₀), (chiZ D₀ k : ℝ))|
        ≤ ∑ r₀ ∈ ({1, 3, 5, 7} : Finset ℕ),
            |(∑ k ∈ (Finset.range (M + 1)).filter (fun k => k % 8 = r₀), (chiZ D₀ k : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r₀ ∈ ({1, 3, 5, 7} : Finset ℕ),
            Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) :=
          Finset.sum_le_sum hprog_bound
      _ = 4 * (Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ))) := by
          have hcard : ({1, 3, 5, 7} : Finset ℕ).card = 4 := by decide
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          norm_num
      _ ≤ 4 * (Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (Real.sqrt_le_sqrt hm_le_r)
            (add_le_add_right (Real.log_le_log hm_pos_r hm_le_4d) 1)
            hlog_m_nn (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ))) := by ring

/-- **Pólya–Vinogradov Inequality for `chiZ D` (`D ≠ 0`, `¬ IsSquare D`)**:
For every non-zero non-square integer `D` and every `N : ℕ`,
`|∑_{n = 1}^N chiZ D n| ≤ 8 √|D| (1 + log(4 |D|))`. -/
theorem abs_sum_chiZ_Icc_polya_le {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D) (N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, (chiZ D n : ℝ))| ≤
      8 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ))) := by
  obtain ⟨s, d₀, hsd_eq, hsqf₀⟩ := exists_sq_mul_squarefree D.natAbs
  have hD_pos : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hsd_eq
    simp at hsd_eq
    omega
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0
    have hd0 : d₀ = 0 := by omega
    rw [hd0, mul_zero] at hsd_eq
    omega
  set D₀ : ℤ := if 0 ≤ D then (d₀ : ℤ) else -(d₀ : ℤ)
  have hD₀_natAbs : D₀.natAbs = d₀ := by
    dsimp [D₀]
    split_ifs <;> simp
  have hD₀_ne0 : D₀ ≠ 0 := Int.natAbs_pos.mp (by rw [hD₀_natAbs]; exact hd₀_pos)
  have hD_fact : D = D₀ * (s : ℤ) ^ 2 := by
    have hcast : (s : ℤ) ^ 2 * (d₀ : ℤ) = (D.natAbs : ℤ) := by
      exact_mod_cast hsd_eq
    dsimp [D₀]
    split_ifs with hnn
    · have habs : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hnn
      linarith
    · have hneg : D < 0 := lt_of_not_ge hnn
      have habs : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hneg.le
      linarith
  have hnsq₀ : ¬ IsSquare D₀ := by
    rintro ⟨u, hu⟩
    apply hnsq
    refine ⟨u * (s : ℤ), ?_⟩
    rw [hD_fact, hu]; ring
  have hsqf_D₀ : Squarefree D₀.natAbs := by
    rwa [hD₀_natAbs]
  have hchi_decomp : ∀ k : ℕ, 1 ≤ k →
      chiZ D k =
        (∑ r ∈ s.divisors, if r ∣ k then ArithmeticFunction.moebius r else 0) * chiZ D₀ k := by
    intro k hk1
    have hmoeb_gcd :
        (∑ r ∈ s.divisors, if r ∣ k then ArithmeticFunction.moebius r else 0) =
          if Nat.Coprime k s then (1 : ℤ) else 0 := by
      have hfilter :
          (∑ r ∈ s.divisors, if r ∣ k then ArithmeticFunction.moebius r else 0) =
            ∑ r ∈ (Nat.gcd k s).divisors, ArithmeticFunction.moebius r := by
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hrs, _⟩, hrk⟩
          exact ⟨Nat.dvd_gcd hrk hrs, Nat.gcd_ne_zero_right (by omega)⟩
        · rintro ⟨hrg, _⟩
          exact ⟨⟨dvd_trans hrg (Nat.gcd_dvd_right k s), by omega⟩,
            dvd_trans hrg (Nat.gcd_dvd_left k s)⟩
      rw [hfilter]
      have hmz :=
        congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd k s))
          ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
      exact hmz
    rw [hmoeb_gcd]
    split_ifs with hcop_s
    · rw [one_mul]
      by_cases hk_odd : Odd k
      · rw [chiZ_eq_jacobiSym_of_odd D hk_odd, chiZ_eq_jacobiSym_of_odd D₀ hk_odd,
          hD_fact, jacobiSym.mul_left, sq, jacobiSym.mul_left, ← sq]
        have hgcd1 : Int.gcd (s : ℤ) k = 1 := by
          simpa [Int.gcd] using hcop_s.symm
        have hpm : jacobiSym (s : ℤ) k = 1 ∨ jacobiSym (s : ℤ) k = -1 :=
          jacobiSym.eq_one_or_neg_one hgcd1
        have hsq1 : jacobiSym (s : ℤ) k ^ 2 = 1 := by
          rcases hpm with h | h <;> rw [h] <;> norm_num
        rw [hsq1, mul_one]
      · rw [chiZ_eq_zero_of_even D hk_odd, chiZ_eq_zero_of_even D₀ hk_odd]
    · rw [zero_mul, chiZ]
      have hncop : ¬ Nat.Coprime k (2 * D.natAbs) := by
        intro hcop
        apply hcop_s
        have hs_dvd : s ∣ 2 * D.natAbs := by
          refine ⟨2 * s * d₀, ?_⟩
          rw [← hsd_eq]; ring
        exact hcop.coprime_dvd_right hs_dvd
      split_ifs; rfl
  have hsum_swap :
      (∑ n ∈ Finset.Icc 1 N, chiZ D n) =
        ∑ r ∈ s.divisors,
          ArithmeticFunction.moebius r * chiZ D₀ r *
            (∑ m ∈ Finset.Icc 1 (N / r), chiZ D₀ m) := by
    have h1 :
        (∑ n ∈ Finset.Icc 1 N, chiZ D n) =
          ∑ n ∈ Finset.Icc 1 N,
            ∑ r ∈ s.divisors,
              (if r ∣ n then ArithmeticFunction.moebius r * chiZ D₀ n else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hchi_decomp n (Finset.mem_Icc.mp hn).1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_pos : 1 ≤ r := Nat.pos_of_mem_divisors hr
    rw [← Finset.sum_filter]
    let μ_mul : ℕ → ℕ := fun m => r * m
    have hμ_inj : Set.InjOn μ_mul (Finset.Icc 1 (N / r) : Set ℕ) := by
      intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hr_pos heq
    have hμ_img :
        (Finset.Icc 1 (N / r)).image μ_mul = (Finset.Icc 1 N).filter (fun n => r ∣ n) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, μ_mul]
      constructor
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hr_pos hm1, ?_⟩, dvd_mul_right r m⟩
        calc r * m = m * r := mul_comm r m
          _ ≤ N := (Nat.le_div_iff_mul_le hr_pos).mp hm2
      · rintro ⟨⟨hn1, hn2⟩, ⟨m, rfl⟩⟩
        have hm_pos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hn1
          omega
        refine ⟨m, ⟨hm_pos, ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hr_pos, mul_comm]
        exact hn2
    rw [← hμ_img, Finset.sum_image hμ_inj]
    simp only [μ_mul, chiZ_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hcast :
      (∑ n ∈ Finset.Icc 1 N, (chiZ D n : ℝ)) =
        ∑ r ∈ s.divisors,
          (ArithmeticFunction.moebius r : ℝ) * (chiZ D₀ r : ℝ) *
            (∑ m ∈ Finset.Icc 1 (N / r), (chiZ D₀ m : ℝ)) := by
    exact_mod_cast hsum_swap
  rw [hcast]
  set B₀ : ℝ := 4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))
  have hd₀_ge1_r : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp [B₀]
    have hlog_nn : 0 ≤ Real.log (4 * (d₀ : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hterm_le : ∀ r ∈ s.divisors,
      |(ArithmeticFunction.moebius r : ℝ) * (chiZ D₀ r : ℝ) *
          (∑ m ∈ Finset.Icc 1 (N / r), (chiZ D₀ m : ℝ))| ≤ B₀ := by
    intro r _
    rw [abs_mul, abs_mul]
    have hμ_le : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
    have hχ_le : |(chiZ D₀ r : ℝ)| ≤ 1 := abs_chiZ_le_one D₀ r
    have hsum_le : |(∑ m ∈ Finset.Icc 1 (N / r), (chiZ D₀ m : ℝ))| ≤ B₀ := by
      have := abs_sum_chiZ_Icc_polya_sqfree_le hD₀_ne0 hnsq₀ hsqf_D₀ (N / r)
      rwa [hD₀_natAbs] at this
    calc |(ArithmeticFunction.moebius r : ℝ)| * |(chiZ D₀ r : ℝ)| *
          |(∑ m ∈ Finset.Icc 1 (N / r), (chiZ D₀ m : ℝ))|
        ≤ 1 * 1 * B₀ :=
          mul_le_mul (mul_le_mul hμ_le hχ_le (abs_nonneg _) (by norm_num)) hsum_le
            (abs_nonneg _) (by norm_num)
      _ = B₀ := by ring
  have hcard_s : (s.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by
    have h1 : s.divisors.card ≤ 2 * s :=
      (card_divisors_le_two_mul_sqrt s).trans (Nat.mul_le_mul_left 2 (Nat.sqrt_le_self s))
    exact_mod_cast h1
  have hd₀_le_D : (d₀ : ℝ) ≤ (D.natAbs : ℝ) := by
    have : d₀ ≤ D.natAbs := by
      rw [← hsd_eq]
      exact Nat.le_mul_of_pos_left d₀ (Nat.pow_pos hs_pos)
    exact_mod_cast this
  have hsd_sqrt : (s : ℝ) * Real.sqrt (d₀ : ℝ) = Real.sqrt (D.natAbs : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
    rw [← hsd_eq, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hs_nn]
  have hd₀_pos_r : (0 : ℝ) < 4 * (d₀ : ℝ) := by linarith
  have hlog_le : 1 + Real.log (4 * (d₀ : ℝ)) ≤ 1 + Real.log (4 * (D.natAbs : ℝ)) :=
    add_le_add_right (Real.log_le_log hd₀_pos_r (by linarith)) 1
  have hlog_nn : 0 ≤ 1 + Real.log (4 * (d₀ : ℝ)) := by
    have : 0 ≤ Real.log (4 * (d₀ : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  calc |(∑ r ∈ s.divisors,
          (ArithmeticFunction.moebius r : ℝ) * (chiZ D₀ r : ℝ) *
            (∑ m ∈ Finset.Icc 1 (N / r), (chiZ D₀ m : ℝ)))|
      ≤ ∑ r ∈ s.divisors,
          |(ArithmeticFunction.moebius r : ℝ) * (chiZ D₀ r : ℝ) *
              (∑ m ∈ Finset.Icc 1 (N / r), (chiZ D₀ m : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ s.divisors, B₀ := Finset.sum_le_sum hterm_le
    _ = (s.divisors.card : ℝ) * B₀ := by simp
    _ ≤ (2 * (s : ℝ)) * B₀ := mul_le_mul_of_nonneg_right hcard_s hB₀_nn
    _ = 8 * ((s : ℝ) * Real.sqrt (d₀ : ℝ)) * (1 + Real.log (4 * (d₀ : ℝ))) := by
        dsimp [B₀]; ring
    _ = 8 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (d₀ : ℝ))) := by rw [hsd_sqrt]
    _ ≤ 8 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)

theorem abs_sum_chiZ_Icc_sub_polya_le {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D)
    (K₁ K₂ : ℕ) :
    |(∑ k ∈ Finset.Icc (max 1 K₁) K₂, (chiZ D k : ℝ))| ≤
      16 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ))) := by
  set K₀ : ℕ := max 1 K₁
  have hK₀ : 1 ≤ K₀ := le_max_left 1 K₁
  set B_pv : ℝ := 8 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ)))
  have hD_pos : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
  have hD_ge1_r : (1 : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast hD_pos
  have hB_nn : 0 ≤ B_pv := by
    dsimp [B_pv]
    have : 0 ≤ Real.log (4 * (D.natAbs : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  by_cases hle : K₀ ≤ K₂
  · have hsplit :
        Finset.Icc 1 K₂ = Finset.Icc 1 (K₀ - 1) ∪ Finset.Icc K₀ K₂ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (K₀ - 1)) (Finset.Icc K₀ K₂) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hk1
      obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hk2
      omega
    have hsum_diff :
        (∑ k ∈ Finset.Icc K₀ K₂, (chiZ D k : ℝ)) =
          (∑ k ∈ Finset.Icc 1 K₂, (chiZ D k : ℝ)) -
            (∑ k ∈ Finset.Icc 1 (K₀ - 1), (chiZ D k : ℝ)) := by
      have := Finset.sum_union hdisj (f := fun k => (chiZ D k : ℝ))
      rw [← hsplit] at this
      linarith
    rw [hsum_diff]
    have h1 := abs_sum_chiZ_Icc_polya_le hD hnsq K₂
    have h2 := abs_sum_chiZ_Icc_polya_le hD hnsq (K₀ - 1)
    calc |(∑ k ∈ Finset.Icc 1 K₂, (chiZ D k : ℝ)) -
            (∑ k ∈ Finset.Icc 1 (K₀ - 1), (chiZ D k : ℝ))|
        ≤ |(∑ k ∈ Finset.Icc 1 K₂, (chiZ D k : ℝ))| +
            |(∑ k ∈ Finset.Icc 1 (K₀ - 1), (chiZ D k : ℝ))| := abs_sub _ _
      _ ≤ B_pv + B_pv := add_le_add h1 h2
      _ = 16 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ))) := by
          dsimp [B_pv]; ring
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, abs_zero]
    have : 2 * B_pv =
        16 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ))) := by
      dsimp [B_pv]; ring
    linarith

/-- **Abel-Summation Tail Bound for `∑_{k = K₁}^{K₂} chiZ D k / k` (`1 ≤ K₁`)**:
For every non-zero non-square integer `D` and every `1 ≤ K₁`, `K₂ : ℕ`,
`|∑_{k = K₁}^{K₂} chiZ D k / k| ≤ 16 √|D| (1 + log(4 |D|)) / K₁`. -/
theorem abs_sum_chiZ_div_Icc_polya_le {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D)
    {K₁ : ℕ} (hK₁ : 1 ≤ K₁) (K₂ : ℕ) :
    |(∑ k ∈ Finset.Icc K₁ K₂, (chiZ D k : ℝ) / (k : ℝ))| ≤
      16 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ))) / (K₁ : ℝ) := by
  set B_pv : ℝ := 16 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ)))
  have hD_pos : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
  have hD_ge1_r : (1 : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast hD_pos
  have hB_nn : 0 ≤ B_pv := by
    dsimp [B_pv]
    have : 0 ≤ Real.log (4 * (D.natAbs : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK₁
  let P : ℕ → ℝ := fun M => ∑ k ∈ Finset.Icc K₁ M, (chiZ D k : ℝ)
  have hP_le : ∀ M : ℕ, |P M| ≤ B_pv := by
    intro M
    dsimp [P, B_pv]
    have hmax : max 1 K₁ = K₁ := max_eq_right hK₁
    simpa [hmax] using abs_sum_chiZ_Icc_sub_polya_le hD hnsq K₁ M
  by_cases hle : K₁ ≤ K₂
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, K₂ = K₁ + d := ⟨K₂ - K₁, by omega⟩
    clear hle
    have habel : ∀ t : ℕ,
        (∑ k ∈ Finset.Icc K₁ (K₁ + t), (chiZ D k : ℝ) / (k : ℝ)) =
          P (K₁ + t) / ((K₁ + t : ℕ) : ℝ) +
            ∑ j ∈ Finset.range t,
              P (K₁ + j) *
                ((1 : ℝ) / ((K₁ + j : ℕ) : ℝ) - (1 : ℝ) / ((K₁ + j + 1 : ℕ) : ℝ)) := by
      intro t
      induction t with
      | zero =>
          simp [P]
      | succ t ih =>
          have hsp_div :
              Finset.Icc K₁ (K₁ + (t + 1)) =
                insert (K₁ + t + 1) (Finset.Icc K₁ (K₁ + t)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_div : (K₁ + t + 1) ∉ Finset.Icc K₁ (K₁ + t) := by simp
          have hP_step :
              P (K₁ + (t + 1)) = P (K₁ + t) + (chiZ D (K₁ + t + 1) : ℝ) := by
            dsimp [P]
            rw [hsp_div, Finset.sum_insert hnot_div]
            ring
          rw [hsp_div, Finset.sum_insert hnot_div, ih, Finset.sum_range_succ, hP_step]
          have hcast_eq : ((K₁ + (t + 1) : ℕ) : ℝ) = ((K₁ + t + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hcast_eq]
          ring
    have htelesc : ∀ t : ℕ,
        (∑ j ∈ Finset.range t,
          ((1 : ℝ) / ((K₁ + j : ℕ) : ℝ) - (1 : ℝ) / ((K₁ + j + 1 : ℕ) : ℝ))) =
          (1 : ℝ) / (K₁ : ℝ) - (1 : ℝ) / ((K₁ + t : ℕ) : ℝ) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Finset.sum_range_succ, ih]
          have : ((K₁ + (t + 1) : ℕ) : ℝ) = ((K₁ + t + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]; ring
    rw [habel d]
    have hK₂_pos : (0 : ℝ) < ((K₁ + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K₁ + d)
    have hdiff_nn : ∀ j : ℕ,
        0 ≤ (1 : ℝ) / ((K₁ + j : ℕ) : ℝ) - (1 : ℝ) / ((K₁ + j + 1 : ℕ) : ℝ) := by
      intro j
      have h1 : (0 : ℝ) < ((K₁ + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K₁ + j)
      have h2 : ((K₁ + j : ℕ) : ℝ) ≤ ((K₁ + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K₁ + j ≤ K₁ + j + 1)
      have := one_div_le_one_div_of_le h1 h2
      linarith
    calc |P (K₁ + d) / ((K₁ + d : ℕ) : ℝ) +
            ∑ j ∈ Finset.range d,
              P (K₁ + j) *
                ((1 : ℝ) / ((K₁ + j : ℕ) : ℝ) - (1 : ℝ) / ((K₁ + j + 1 : ℕ) : ℝ))|
        ≤ |P (K₁ + d) / ((K₁ + d : ℕ) : ℝ)| +
            |∑ j ∈ Finset.range d,
              P (K₁ + j) *
                ((1 : ℝ) / ((K₁ + j : ℕ) : ℝ) - (1 : ℝ) / ((K₁ + j + 1 : ℕ) : ℝ))| :=
          abs_add_le _ _
      _ ≤ B_pv / ((K₁ + d : ℕ) : ℝ) +
            ∑ j ∈ Finset.range d,
              B_pv *
                ((1 : ℝ) / ((K₁ + j : ℕ) : ℝ) - (1 : ℝ) / ((K₁ + j + 1 : ℕ) : ℝ)) := by
          refine add_le_add ?_ ?_
          · rw [abs_div, abs_of_pos hK₂_pos]
            exact div_le_div_of_nonneg_right (hP_le (K₁ + d)) hK₂_pos.le
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (hdiff_nn j)]
            exact mul_le_mul_of_nonneg_right (hP_le (K₁ + j)) (hdiff_nn j)
      _ = B_pv / ((K₁ + d : ℕ) : ℝ) +
            B_pv * ((1 : ℝ) / (K₁ : ℝ) - (1 : ℝ) / ((K₁ + d : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, htelesc d]
      _ = B_pv / (K₁ : ℝ) := by ring
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, abs_zero]
    exact div_nonneg hB_nn hK₁_pos.le

end TruthMines.FanoThreefold43Manin

end
