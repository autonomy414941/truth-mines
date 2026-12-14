import TruthMines.LittlewoodConjecture.QuadraticNormObstruction
import TruthMines.LittlewoodConjecture.MultiplicativeDualTransference

/-!
# Pisot–Pell Base-`λ` Orbit Separation, Zero-Run Criteria, and Triple-Pell Biquadratic Unit Symmetry

This module connects the universal multiplicative dual transference and biquadratic quartic-norm
machinery of `MultiplicativeDualTransference.lean` with the Binet / Pell unit dynamics of
`QuadraticNormObstruction.lean`, establishing two new structural frameworks for `(√d, β)` and
`(√2, √3)`:

1. **Greedy Base-`λ` Pisot–Pell Numeration System, Scale-Cancelling Orbit Differences, and Uniform
   Arithmetic-Progression Separation** (`pellPisot_telescoping_eq`, `pellPisot_diff_dual_bound`,
   `littlewoodPair_sqrt_of_pisot_weighted_gap`, `littlewoodPair_sqrt_of_pisot_proximal_multiples`,
   `littlewoodPair_sqrt_of_pisot_zero_runs`,
   `pisot_multiples_uniform_separation_of_not_littlewoodPair`):
   - For every non-square `d` and Pell unit `(u, v)` (`u² - d v² = 1`, `λ = u + v √d > 2`,
     `λ̄ = u - v √d = λ⁻¹`, `D = ⌊λ⌋₊`, `S_max = D / (λ - 1) > 1`), the piecewise-linear
     expanding Pisot map `T_λ(ρ) = λ ρ - min(D, ⌊λ ρ⌋₊)` preserves `[0, S_max]` and satisfies the
     exact finite-`k` Binet telescoping identity
     `γ - (M_k(γ) - N_k(γ) √d) = λ̄ᵏ T_λᵏ(γ)` with `0 ≤ N_k(γ) ≤ (S_max λ) λᵏ`.
   - Subtracting at any two distinct integer multiples `{w₁ β}` and `{w₂ β}` (`w₁ ≠ w₂`) cancels
     `λᵏ · λ̄ᵏ = 1` identically, yielding
     `max(|n|, 1) · |w₁ - w₂| · ‖n √d + (w₁ - w₂) β‖ ≤ (S_max λ) · |w₁ - w₂| · |T_λᵏ({w₁ β}) - T_λᵏ({w₂ β})|`.
   - Consequently, unconditionally for **every** `β ∈ ℝ`, vanishing of
     `inf_{w₁ ≠ w₂, k} |w₁ - w₂| · |T_λᵏ({w₁ β}) - T_λᵏ({w₂ β})|` (including proximality of any
     two multiples under `T_λ` or `|w| λ̄ᴸ → 0` across length-`L` digit zero-runs of `{w β}`)
     implies `LittlewoodPair √d β`; contrapositively, any counterexample `(√d, β)` forces uniform
     `η₀ / |w₁ - w₂|` separation across all `{w β}` simultaneously at **every** iterate `k ∈ ℕ`.

2. **Triple-Pell Simultaneous Norm Decomposition and Biquadratic Unit-Plane `√(ab)`-Elimination**
   (`biquadraticNorm_eq_pell_ab`, `biquadraticNorm_eq_pell_a`, `biquadraticNorm_eq_pell_b`,
   `triple_pell_simultaneous_approx_of_biquadraticNorm`, `biquadraticNormFull_mul`,
   `biquadraticMul_sqrt_ab_zero_iff`, `biquadraticNorm_unit_plane_invariant`):
   - Proves that `biquadraticNorm a b u v m = (m² - a u² - b v²)² - 4 a b u² v²` is simultaneously
     a quadratic Pell norm in `ℤ[√(ab)]`, `ℤ[√a]`, and `ℤ[√b]`, forcing every small quartic witness
     to produce simultaneous rational approximations to `√a`, `√b`, and `√(ab)` at denominators
     `2 m u`, `2 m v`, and `2 u v`.
   - Formalizes the full ring `ℤ[√a, √b, √(ab)]` and its multiplicative 4-conjugate Galois norm
     `biquadraticNormFull`, proving that multiplication of `(m₀, -u₀, -v₀, 0)` by a biquadratic
     unit `(A, B, C, D)` eliminates the `√(ab)`-coordinate if and only if `D m₀ - C u₀ - B v₀ = 0`,
     preserving `|biquadraticNorm a b u v m|` identically along the kernel lattice.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Greedy Base-`λ` Pisot–Pell Numeration & Exact Binet Telescoping -/

/-- Maximum digit `D = ⌊λ⌋₊` in the greedy base-`λ` Pisot–Pell expansion (`λ = u + v √d`). -/
noncomputable def pellPisotMaxDigit (d : ℕ) (u v : ℤ) : ℕ :=
  ⌊pellEigen d u v⌋₊

/-- Invariant interval upper endpoint `S_max = D / (λ - 1) > 1` for the base-`λ` Pisot map. -/
noncomputable def pellPisotCap (d : ℕ) (u v : ℤ) : ℝ :=
  (pellPisotMaxDigit d u v : ℝ) / (pellEigen d u v - 1)

/-- Single greedy base-`λ` digit `min(D, ⌊λ ρ⌋₊) ∈ {0, …, D}`. -/
noncomputable def pellPisotDigit (d : ℕ) (u v : ℤ) (ρ : ℝ) : ℕ :=
  min (pellPisotMaxDigit d u v) ⌊pellEigen d u v * ρ⌋₊

/-- Single step of the expanding base-`λ` Pisot map `T_λ(ρ) = λ ρ - min(D, ⌊λ ρ⌋₊)`. -/
noncomputable def pellPisotStep (d : ℕ) (u v : ℤ) (ρ : ℝ) : ℝ :=
  pellEigen d u v * ρ - (pellPisotDigit d u v ρ : ℝ)

/-- `k`-th iterated remainder `ρ_k(γ) = T_λ^k(γ)`. -/
noncomputable def pellPisotRem (d : ℕ) (u v : ℤ) (γ : ℝ) : ℕ → ℝ
  | 0 => γ
  | k + 1 => pellPisotStep d u v (pellPisotRem d u v γ k)

/-- Accumulated Pell numerator `M_k(γ) = ∑_{j=1}^k c_j(γ) P_j ∈ ℤ`. -/
noncomputable def pellPisotNum (d : ℕ) (u v : ℤ) (γ : ℝ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      pellPisotNum d u v γ k +
        (pellPisotDigit d u v (pellPisotRem d u v γ k) : ℤ) * pellNum (d : ℤ) u v (k + 1)

/-- Accumulated Pell denominator `N_k(γ) = ∑_{j=1}^k c_j(γ) Q_j ∈ ℤ`. -/
noncomputable def pellPisotDen (d : ℕ) (u v : ℤ) (γ : ℝ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      pellPisotDen d u v γ k +
        (pellPisotDigit d u v (pellPisotRem d u v γ k) : ℤ) * pellDen (d : ℤ) u v (k + 1)

theorem one_lt_pellPisotCap {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 < pellPisotCap d u v := by
  have hlam2 : 2 < pellEigen d u v := two_lt_pellEigen hd hu hv
  have hsub_pos : 0 < pellEigen d u v - 1 := by linarith
  dsimp [pellPisotCap, pellPisotMaxDigit]
  rw [one_lt_div hsub_pos]
  have hlt : pellEigen d u v < (⌊pellEigen d u v⌋₊ : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (pellEigen d u v)
  linarith

theorem pellPisotStep_mem_Icc {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ pellPisotCap d u v) :
    0 ≤ pellPisotStep d u v ρ ∧ pellPisotStep d u v ρ ≤ pellPisotCap d u v := by
  have hlam2 : 2 < pellEigen d u v := two_lt_pellEigen hd hu hv
  have hlam_pos : 0 < pellEigen d u v := by linarith
  have hlam_rho_nn : 0 ≤ pellEigen d u v * ρ := mul_nonneg (le_of_lt hlam_pos) hρ0
  have hdig_le_floor : pellPisotDigit d u v ρ ≤ ⌊pellEigen d u v * ρ⌋₊ :=
    min_le_right _ _
  have hdig_le_real : (pellPisotDigit d u v ρ : ℝ) ≤ pellEigen d u v * ρ :=
    le_trans (by exact_mod_cast hdig_le_floor) (Nat.floor_le hlam_rho_nn)
  constructor
  · dsimp [pellPisotStep]
    linarith
  · dsimp [pellPisotStep, pellPisotDigit]
    rcases le_total ⌊pellEigen d u v * ρ⌋₊ (pellPisotMaxDigit d u v) with hle | hge
    · rw [min_eq_right hle]
      have hlt1 : pellEigen d u v * ρ - (⌊pellEigen d u v * ρ⌋₊ : ℝ) < 1 := by
        have h1 : pellEigen d u v * ρ < (⌊pellEigen d u v * ρ⌋₊ : ℝ) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (pellEigen d u v * ρ)
        linarith
      exact le_of_lt (lt_trans hlt1 (one_lt_pellPisotCap hd hu hv))
    · rw [min_eq_left hge]
      have hsub_ne : pellEigen d u v - 1 ≠ 0 := by linarith
      calc pellEigen d u v * ρ - (pellPisotMaxDigit d u v : ℝ)
          ≤ pellEigen d u v * pellPisotCap d u v - (pellPisotMaxDigit d u v : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hρ1 (le_of_lt hlam_pos)]
        _ = pellEigen d u v * ((pellPisotMaxDigit d u v : ℝ) / (pellEigen d u v - 1)) -
              (pellPisotMaxDigit d u v : ℝ) := rfl
        _ = (pellPisotMaxDigit d u v : ℝ) / (pellEigen d u v - 1) := by
            field_simp [hsub_ne]; ring
        _ = pellPisotCap d u v := rfl

theorem pellPisotRem_mem_Icc {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ pellPisotCap d u v) (k : ℕ) :
    0 ≤ pellPisotRem d u v γ k ∧ pellPisotRem d u v γ k ≤ pellPisotCap d u v := by
  induction k with
  | zero => exact ⟨hγ0, hγ1⟩
  | succ k ih => exact pellPisotStep_mem_Icc hd hu hv ih.1 ih.2

theorem pellPisotRem_zero (d : ℕ) (u v : ℤ) (k : ℕ) :
    pellPisotRem d u v 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [pellPisotRem, pellPisotStep, pellPisotDigit]
    rw [ih, mul_zero, Nat.floor_zero, Nat.min_zero, Nat.cast_zero, sub_zero]

/-- **Exact Finite-`k` Binet Telescoping Identity for Base-`λ` Pisot–Pell Expansions**:
for every `γ ∈ ℝ` and every `k ∈ ℕ`,
`γ - (M_k(γ) - N_k(γ) √d) = λ̄^k · ρ_k(γ)`. -/
theorem pellPisot_telescoping_eq {d : ℕ} {u v : ℤ}
    (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) (γ : ℝ) (k : ℕ) :
    γ - ((pellPisotNum d u v γ k : ℝ) - (pellPisotDen d u v γ k : ℝ) * Real.sqrt (d : ℝ)) =
      (pellConj d u v) ^ k * pellPisotRem d u v γ k := by
  have hmul1 : pellEigen d u v * pellConj d u v = 1 := pellEigen_mul_pellConj hunit
  induction k with
  | zero =>
    dsimp [pellPisotNum, pellPisotDen, pellPisotRem]
    ring
  | succ k ih =>
    let ρ : ℝ := pellPisotRem d u v γ k
    let c : ℕ := pellPisotDigit d u v ρ
    have hbinet := pell_binet_minus d u v (k + 1)
    have hstep : pellPisotRem d u v γ (k + 1) = pellEigen d u v * ρ - (c : ℝ) := rfl
    have hnum : (pellPisotNum d u v γ (k + 1) : ℝ) =
        (pellPisotNum d u v γ k : ℝ) + (c : ℝ) * (pellNum (d : ℤ) u v (k + 1) : ℝ) := by
      dsimp [pellPisotNum, c, ρ]; push_cast; ring
    have hden : (pellPisotDen d u v γ (k + 1) : ℝ) =
        (pellPisotDen d u v γ k : ℝ) + (c : ℝ) * (pellDen (d : ℤ) u v (k + 1) : ℝ) := by
      dsimp [pellPisotDen, c, ρ]; push_cast; ring
    rw [hnum, hden, hstep]
    calc γ - (((pellPisotNum d u v γ k : ℝ) + (c : ℝ) * (pellNum (d : ℤ) u v (k + 1) : ℝ)) -
            ((pellPisotDen d u v γ k : ℝ) + (c : ℝ) * (pellDen (d : ℤ) u v (k + 1) : ℝ)) *
              Real.sqrt (d : ℝ))
        = (γ - ((pellPisotNum d u v γ k : ℝ) - (pellPisotDen d u v γ k : ℝ) * Real.sqrt (d : ℝ))) -
            (c : ℝ) * ((pellNum (d : ℤ) u v (k + 1) : ℝ) -
              (pellDen (d : ℤ) u v (k + 1) : ℝ) * Real.sqrt (d : ℝ)) := by ring
      _ = (pellConj d u v) ^ k * ρ - (c : ℝ) * (pellConj d u v) ^ (k + 1) := by
          rw [ih, hbinet]
      _ = (pellConj d u v) ^ k * ((pellEigen d u v * pellConj d u v) * ρ) -
            (c : ℝ) * (pellConj d u v) ^ (k + 1) := by rw [hmul1, one_mul]
      _ = (pellConj d u v) ^ (k + 1) * (pellEigen d u v * ρ - (c : ℝ)) := by
          rw [pow_succ]; ring

/-- Nonnegativity and exponential upper bound `0 ≤ N_k(γ) ≤ (S_max · λ) · λ^k` for all `k ∈ ℕ`. -/
theorem pellPisotDen_bounds {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (γ : ℝ) (k : ℕ) :
    0 ≤ pellPisotDen d u v γ k ∧
      (pellPisotDen d u v γ k : ℝ) ≤
        pellPisotCap d u v * pellEigen d u v * ((pellEigen d u v) ^ k - 1) := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  have hd1_int : (1 : ℤ) ≤ (d : ℤ) := by omega
  have hlam2 : 2 < pellEigen d u v := two_lt_pellEigen hd hu hv
  have hlam_pos : 0 < pellEigen d u v := by linarith
  have hsub_ne : pellEigen d u v - 1 ≠ 0 := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
  induction k with
  | zero =>
    dsimp [pellPisotDen]
    simp
  | succ k ih =>
    let c : ℕ := pellPisotDigit d u v (pellPisotRem d u v γ k)
    have hQ_nn : 0 ≤ pellDen (d : ℤ) u v (k + 1) := by
      have hk_le := (pellNum_pos_and_pellDen_ge hd1_int hu hv (k + 1)).2
      omega
    have hnn : 0 ≤ pellPisotDen d u v γ (k + 1) := by
      dsimp [pellPisotDen]
      exact add_nonneg ih.1 (mul_nonneg (Nat.cast_nonneg _) hQ_nn)
    refine ⟨hnn, ?_⟩
    have hc_le_D : (c : ℝ) ≤ (pellPisotMaxDigit d u v : ℝ) := by
      dsimp [c, pellPisotDigit]
      exact_mod_cast min_le_left (pellPisotMaxDigit d u v) _
    have hQ_le_pow : (pellDen (d : ℤ) u v (k + 1) : ℝ) ≤ (pellEigen d u v) ^ (k + 1) := by
      have hbp := pell_binet_plus d u v (k + 1)
      have hP_pos : (1 : ℝ) ≤ (pellNum (d : ℤ) u v (k + 1) : ℝ) := by
        exact_mod_cast (pellNum_pos_and_pellDen_ge hd1_int hu hv (k + 1)).1
      have hQ_nn_real : (0 : ℝ) ≤ (pellDen (d : ℤ) u v (k + 1) : ℝ) := by exact_mod_cast hQ_nn
      have hQ_le_Qsqrt :
          (pellDen (d : ℤ) u v (k + 1) : ℝ) ≤
            (pellDen (d : ℤ) u v (k + 1) : ℝ) * Real.sqrt (d : ℝ) :=
        le_mul_of_one_le_right hQ_nn_real hsqrt_ge1
      linarith
    have hD_eq :
        (pellPisotMaxDigit d u v : ℝ) = pellPisotCap d u v * (pellEigen d u v - 1) := by
      dsimp [pellPisotCap]
      exact (div_mul_cancel₀ _ hsub_ne).symm
    have hden_cast :
        (pellPisotDen d u v γ (k + 1) : ℝ) =
          (pellPisotDen d u v γ k : ℝ) + (c : ℝ) * (pellDen (d : ℤ) u v (k + 1) : ℝ) := by
      dsimp [pellPisotDen, c]; push_cast; ring
    rw [hden_cast]
    have hterm2 :
        (c : ℝ) * (pellDen (d : ℤ) u v (k + 1) : ℝ) ≤
          pellPisotCap d u v * (pellEigen d u v - 1) * (pellEigen d u v) ^ (k + 1) := by
      rw [← hD_eq]
      exact mul_le_mul hc_le_D hQ_le_pow (by exact_mod_cast hQ_nn) (Nat.cast_nonneg _)
    calc (pellPisotDen d u v γ k : ℝ) + (c : ℝ) * (pellDen (d : ℤ) u v (k + 1) : ℝ)
        ≤ pellPisotCap d u v * pellEigen d u v * ((pellEigen d u v) ^ k - 1) +
            pellPisotCap d u v * (pellEigen d u v - 1) * (pellEigen d u v) ^ (k + 1) :=
          add_le_add ih.2 hterm2
      _ = pellPisotCap d u v * pellEigen d u v * ((pellEigen d u v) ^ (k + 1) - 1) := by
          rw [pow_succ]; ring

/-! ## Section 2: Scale-Cancelling Orbit Differences, Zero-Runs & Uniform Separation -/

/-- **Scale-Cancelling Pisot–Pell Pairwise Orbit Difference Bound**:
for any `β ∈ ℝ`, any distinct integers `w₁ ≠ w₂`, and any iterate `k ∈ ℕ`, setting
`w = w₁ - w₂ ≠ 0` and `n = N_k({w₁ β}) - N_k({w₂ β}) ∈ ℤ` cancels `λ^k · λ̄^k = 1` identically and
yields
`max(|n|, 1) · max(|w|, 1) · ‖n √d + w β‖ ≤ (S_max · λ) · |w₁ - w₂| · |ρ_k({w₁ β}) - ρ_k({w₂ β})|`. -/
theorem pellPisot_diff_dual_bound {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    (β : ℝ) {w₁ w₂ : ℤ} (hw_ne : w₁ ≠ w₂) (k : ℕ) :
    let γ₁ : ℝ := Int.fract ((w₁ : ℝ) * β)
    let γ₂ : ℝ := Int.fract ((w₂ : ℝ) * β)
    let n : ℤ := pellPisotDen d u v γ₁ k - pellPisotDen d u v γ₂ k
    let w : ℤ := w₁ - w₂
    (n ≠ 0 ∨ w ≠ 0) ∧
      max |(n : ℝ)| 1 * max |(w : ℝ)| 1 *
        nearestIntDist ((n : ℝ) * Real.sqrt (d : ℝ) + (w : ℝ) * β) ≤
        (pellPisotCap d u v * pellEigen d u v) *
          |(w₁ : ℝ) - (w₂ : ℝ)| *
          |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| := by
  intro γ₁ γ₂ n w
  have hw_nz : w ≠ 0 := sub_ne_zero.mpr hw_ne
  refine ⟨Or.inr hw_nz, ?_⟩
  have hlam2 : 2 < pellEigen d u v := two_lt_pellEigen hd hu hv
  have hlam_pos : 0 < pellEigen d u v := by linarith
  have hcap1 : 1 < pellPisotCap d u v := one_lt_pellPisotCap hd hu hv
  have hconj_pos : 0 < pellConj d u v := (pellConj_pos_and_lt_half hd hu hv hunit).1
  have hmul1 : pellEigen d u v * pellConj d u v = 1 := pellEigen_mul_pellConj hunit
  have hpow_mul1 : (pellEigen d u v) ^ k * (pellConj d u v) ^ k = 1 := by
    rw [← mul_pow, hmul1, one_pow]
  have hb1 := pellPisotDen_bounds hd hu hv γ₁ k
  have hb2 := pellPisotDen_bounds hd hu hv γ₂ k
  let C : ℝ := pellPisotCap d u v * pellEigen d u v
  have hC_gt2 : 2 < C := by
    dsimp only [C]
    calc (2 : ℝ) = 1 * 2 := by ring
      _ < pellPisotCap d u v * pellEigen d u v :=
          mul_lt_mul'' hcap1 hlam2 zero_le_one (by norm_num)
  have hC_pos : 0 < C := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (pellEigen d u v) ^ k := one_le_pow₀ (by linarith)
  have hN1_nn : (0 : ℝ) ≤ (pellPisotDen d u v γ₁ k : ℝ) := by exact_mod_cast hb1.1
  have hN2_nn : (0 : ℝ) ≤ (pellPisotDen d u v γ₂ k : ℝ) := by exact_mod_cast hb2.1
  have hN1_hi : (pellPisotDen d u v γ₁ k : ℝ) ≤ C * (pellEigen d u v) ^ k := by
    have := hb1.2
    dsimp only [C]
    linarith
  have hN2_hi : (pellPisotDen d u v γ₂ k : ℝ) ≤ C * (pellEigen d u v) ^ k := by
    have := hb2.2
    dsimp only [C]
    linarith
  have hn_cast : (n : ℝ) = (pellPisotDen d u v γ₁ k : ℝ) - (pellPisotDen d u v γ₂ k : ℝ) := by
    dsimp only [n]; rw [Int.cast_sub]
  have hn_abs_le : |(n : ℝ)| ≤ C * (pellEigen d u v) ^ k := by
    rw [hn_cast, abs_le]
    constructor <;> linarith
  have h1_le_Cpow : (1 : ℝ) ≤ C * (pellEigen d u v) ^ k := by
    calc (1 : ℝ) ≤ 2 * 1 := by norm_num
      _ ≤ C * (pellEigen d u v) ^ k := mul_le_mul (le_of_lt hC_gt2) hpow_ge1 zero_le_one (le_of_lt hC_pos)
  have hmax_n : max |(n : ℝ)| 1 ≤ C * (pellEigen d u v) ^ k := max_le hn_abs_le h1_le_Cpow
  have hw_ge1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw_nz
  have hw_cast : (w : ℝ) = (w₁ : ℝ) - (w₂ : ℝ) := by dsimp only [w]; rw [Int.cast_sub]
  have hmax_w : max |(w : ℝ)| 1 = |(w₁ : ℝ) - (w₂ : ℝ)| := by
    rw [max_eq_left hw_ge1, hw_cast]
  let f₁ : ℤ := ⌊(w₁ : ℝ) * β⌋
  let f₂ : ℤ := ⌊(w₂ : ℝ) * β⌋
  let m : ℤ := (f₁ - f₂) + (pellPisotNum d u v γ₁ k - pellPisotNum d u v γ₂ k)
  have hm_cast :
      (m : ℝ) = ((f₁ : ℝ) - (f₂ : ℝ)) +
        ((pellPisotNum d u v γ₁ k : ℝ) - (pellPisotNum d u v γ₂ k : ℝ)) := by
    dsimp only [m]
    rw [Int.cast_add, Int.cast_sub, Int.cast_sub]
  have hf1_eq : (f₁ : ℝ) + γ₁ = (w₁ : ℝ) * β := Int.floor_add_fract ((w₁ : ℝ) * β)
  have hf2_eq : (f₂ : ℝ) + γ₂ = (w₂ : ℝ) * β := Int.floor_add_fract ((w₂ : ℝ) * β)
  have ht1 := pellPisot_telescoping_eq hunit γ₁ k
  have ht2 := pellPisot_telescoping_eq hunit γ₂ k
  have herr_id :
      ((n : ℝ) * Real.sqrt (d : ℝ) + (w : ℝ) * β) - (m : ℝ) =
        (pellConj d u v) ^ k * (pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k) := by
    rw [hn_cast, hw_cast, hm_cast]
    linarith
  have hdist_le :
      nearestIntDist ((n : ℝ) * Real.sqrt (d : ℝ) + (w : ℝ) * β) ≤
        (pellConj d u v) ^ k * |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| := by
    calc nearestIntDist ((n : ℝ) * Real.sqrt (d : ℝ) + (w : ℝ) * β)
        ≤ |((n : ℝ) * Real.sqrt (d : ℝ) + (w : ℝ) * β) - (m : ℝ)| :=
          nearestIntDist_le_abs_sub_int _ m
      _ = |(pellConj d u v) ^ k * (pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k)| := by
          rw [herr_id]
      _ = (pellConj d u v) ^ k * |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| := by
          rw [abs_mul, abs_of_pos (pow_pos hconj_pos k)]
  rw [hmax_w]
  have hprod12 :
      max |(n : ℝ)| 1 * |(w₁ : ℝ) - (w₂ : ℝ)| ≤
        (C * (pellEigen d u v) ^ k) * |(w₁ : ℝ) - (w₂ : ℝ)| :=
    mul_le_mul_of_nonneg_right hmax_n (abs_nonneg _)
  calc max |(n : ℝ)| 1 * |(w₁ : ℝ) - (w₂ : ℝ)| *
        nearestIntDist ((n : ℝ) * Real.sqrt (d : ℝ) + (w : ℝ) * β)
      ≤ ((C * (pellEigen d u v) ^ k) * |(w₁ : ℝ) - (w₂ : ℝ)|) *
          ((pellConj d u v) ^ k * |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k|) :=
        mul_le_mul hprod12 hdist_le (nearestIntDist_nonneg _)
          (mul_nonneg (mul_nonneg (le_of_lt hC_pos) (le_of_lt (pow_pos hlam_pos k))) (abs_nonneg _))
    _ = C * |(w₁ : ℝ) - (w₂ : ℝ)| * ((pellEigen d u v) ^ k * (pellConj d u v) ^ k) *
          |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| := by ring
    _ = C * |(w₁ : ℝ) - (w₂ : ℝ)| * |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| := by
        rw [hpow_mul1, mul_one]

/-- **Unconditional Weighted Pisot–Pell Orbit-Gap Criterion for `LittlewoodPair √d β`**:
for every non-square `d`, Pell unit `(u, v)` (`u² - d v² = 1`), and **every** `β ∈ ℝ`, if
`inf_{w₁ ≠ w₂, k} |w₁ - w₂| · |T_λ^k({w₁ β}) - T_λ^k({w₂ β})| = 0`, then `LittlewoodPair √d β`
holds unconditionally. -/
theorem littlewoodPair_sqrt_of_pisot_weighted_gap {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) {β : ℝ}
    (hgap : ∀ δ : ℝ, 0 < δ →
      ∃ (w₁ w₂ : ℤ) (k : ℕ), w₁ ≠ w₂ ∧
        |(w₁ : ℝ) - (w₂ : ℝ)| *
          |pellPisotRem d u v (Int.fract ((w₁ : ℝ) * β)) k -
            pellPisotRem d u v (Int.fract ((w₂ : ℝ) * β)) k| < δ) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  by_cases hdep : ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧
      (a : ℝ) * Real.sqrt (d : ℝ) + (b : ℝ) * β + (c : ℝ) = 0
  · rcases hdep with ⟨a, b, c, hab, hrel⟩
    exact littlewoodPair_of_rat_linear_dependent hab hrel
  · rw [littlewoodPair_iff_dualLittlewoodPair]
    let C : ℝ := pellPisotCap d u v * pellEigen d u v
    have hC_pos : 0 < C :=
      mul_pos (lt_trans zero_lt_one (one_lt_pellPisotCap hd hu hv))
        (lt_trans (by norm_num : (0 : ℝ) < 2) (two_lt_pellEigen hd hu hv))
    have hpos_all : ∀ n₀ w₀ : ℤ, (n₀ ≠ 0 ∨ w₀ ≠ 0) →
        0 < max |(n₀ : ℝ)| 1 * max |(w₀ : ℝ)| 1 *
          nearestIntDist ((n₀ : ℝ) * Real.sqrt (d : ℝ) + (w₀ : ℝ) * β) := by
      intro n₀ w₀ hnz₀
      have hne : nearestIntDist ((n₀ : ℝ) * Real.sqrt (d : ℝ) + (w₀ : ℝ) * β) ≠ 0 := by
        intro h0
        apply hdep
        let m₀ : ℤ := round ((n₀ : ℝ) * Real.sqrt (d : ℝ) + (w₀ : ℝ) * β)
        have heq_m₀ : (n₀ : ℝ) * Real.sqrt (d : ℝ) + (w₀ : ℝ) * β - (m₀ : ℝ) = 0 :=
          sub_eq_zero.mpr (sub_eq_zero.mp (abs_eq_zero.mp h0))
        have hrat_nz : (n₀ : ℚ) ≠ 0 ∨ (w₀ : ℚ) ≠ 0 := by
          rcases hnz₀ with hn | hw
          · exact Or.inl (by exact_mod_cast hn)
          · exact Or.inr (by exact_mod_cast hw)
        refine ⟨(n₀ : ℚ), (w₀ : ℚ), (-m₀ : ℚ), hrat_nz, ?_⟩
        push_cast
        linarith
      exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
        (lt_of_le_of_ne (nearestIntDist_nonneg _) (Ne.symm hne))
    let g : ℤ × ℤ → ℝ := fun p =>
      max |(p.1 : ℝ)| 1 * max |(p.2 : ℝ)| 1 *
        nearestIntDist ((p.1 : ℝ) * Real.sqrt (d : ℝ) + (p.2 : ℝ) * β)
    intro ε hε N
    by_cases hN1 : 1 ≤ N
    · let B : Finset (ℤ × ℤ) :=
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
          (fun p => p.1 ≠ 0 ∨ p.2 ≠ 0)
      have hB_ne : B.Nonempty := by
        refine ⟨(1, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Or.inl one_ne_zero⟩⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinf_pos : 0 < B.inf' hB_ne g := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact hpos_all p.1 p.2 (Finset.mem_filter.mp hp).2
      let μ : ℝ := min ε (B.inf' hB_ne g)
      have hμ_pos : 0 < μ := lt_min hε hinf_pos
      rcases hgap (μ / C) (div_pos hμ_pos hC_pos) with ⟨w₁, w₂, k, hw_ne, hlt_δ⟩
      have hdb := pellPisot_diff_dual_bound hd hu hv hunit β hw_ne k
      let γ₁ : ℝ := Int.fract ((w₁ : ℝ) * β)
      let γ₂ : ℝ := Int.fract ((w₂ : ℝ) * β)
      let n : ℤ := pellPisotDen d u v γ₁ k - pellPisotDen d u v γ₂ k
      let w : ℤ := w₁ - w₂
      have hlt_μ : g (n, w) < μ := by
        calc g (n, w)
            ≤ C * |(w₁ : ℝ) - (w₂ : ℝ)| *
                |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k| := hdb.2
          _ = C * (|(w₁ : ℝ) - (w₂ : ℝ)| *
                |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k|) := by ring
          _ < C * (μ / C) := mul_lt_mul_of_pos_left hlt_δ hC_pos
          _ = μ := mul_div_cancel₀ μ (ne_of_gt hC_pos)
      have hN_le : N ≤ max n.natAbs w.natAbs := by
        by_contra hlt_N
        have hn_abs : n.natAbs < N := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hlt_N)
        have hw_abs : w.natAbs < N := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hlt_N)
        have hmem : (n, w) ∈ B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hdb.1⟩
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hge : B.inf' hB_ne g ≤ g (n, w) := Finset.inf'_le g hmem
        have hμ_le : μ ≤ B.inf' hB_ne g := min_le_right _ _
        linarith
      exact ⟨n, w, hN_le, hdb.1, lt_of_lt_of_le hlt_μ (min_le_left _ _)⟩
    · have hN0 : N = 0 := by omega
      subst hN0
      rcases hgap (ε / C) (div_pos hε hC_pos) with ⟨w₁, w₂, k, hw_ne, hlt_δ⟩
      have hdb := pellPisot_diff_dual_bound hd hu hv hunit β hw_ne k
      let γ₁ : ℝ := Int.fract ((w₁ : ℝ) * β)
      let γ₂ : ℝ := Int.fract ((w₂ : ℝ) * β)
      let n : ℤ := pellPisotDen d u v γ₁ k - pellPisotDen d u v γ₂ k
      let w : ℤ := w₁ - w₂
      refine ⟨n, w, Nat.zero_le _, hdb.1, ?_⟩
      calc g (n, w)
          ≤ C * (|(w₁ : ℝ) - (w₂ : ℝ)| *
              |pellPisotRem d u v γ₁ k - pellPisotRem d u v γ₂ k|) := by
            linarith [hdb.2]
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt_δ hC_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)

/-- **Uniform Arithmetic-Progression Orbit-Separation Obstruction Under `T_λ`**:
if `¬ LittlewoodPair √d β`, there exists `η₀ > 0` such that for all `w₁ ≠ w₂ ∈ ℤ` and all `k ∈ ℕ`,
`|T_λ^k({w₁ β}) - T_λ^k({w₂ β})| ≥ η₀ / |w₁ - w₂|`. -/
theorem pisot_multiples_uniform_separation_of_not_littlewoodPair
    {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) {β : ℝ}
    (hnot : ¬ LittlewoodPair (Real.sqrt (d : ℝ)) β) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (w₁ w₂ : ℤ) (k : ℕ), w₁ ≠ w₂ →
      η₀ / |(w₁ : ℝ) - (w₂ : ℝ)| ≤
        |pellPisotRem d u v (Int.fract ((w₁ : ℝ) * β)) k -
          pellPisotRem d u v (Int.fract ((w₂ : ℝ) * β)) k| := by
  by_contra hall
  push Not at hall
  apply hnot
  apply littlewoodPair_sqrt_of_pisot_weighted_gap hd hu hv hunit
  intro δ hδ
  rcases hall δ hδ with ⟨w₁, w₂, k, hw_ne, hlt⟩
  have hw_pos : 0 < |(w₁ : ℝ) - (w₂ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hw_ne))
  refine ⟨w₁, w₂, k, hw_ne, ?_⟩
  rw [lt_div_iff₀' hw_pos] at hlt
  exact hlt

/-- **Topological Proximality Criterion for `LittlewoodPair √d β` Under `T_λ`**:
if any two distinct integer multiples `{w₁ β}` and `{w₂ β}` (`w₁ ≠ w₂`) form a proximal pair under
`T_λ` (`inf_k |T_λ^k({w₁ β}) - T_λ^k({w₂ β})| = 0`), then `LittlewoodPair √d β` holds. -/
theorem littlewoodPair_sqrt_of_pisot_proximal_multiples
    {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β : ℝ} {w₁ w₂ : ℤ} (hw_ne : w₁ ≠ w₂)
    (hprox : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
      |pellPisotRem d u v (Int.fract ((w₁ : ℝ) * β)) k -
        pellPisotRem d u v (Int.fract ((w₂ : ℝ) * β)) k| < δ) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  apply littlewoodPair_sqrt_of_pisot_weighted_gap hd hu hv hunit
  intro δ hδ
  have hw_pos : 0 < |(w₁ : ℝ) - (w₂ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hw_ne))
  rcases hprox (δ / |(w₁ : ℝ) - (w₂ : ℝ)|) (div_pos hδ hw_pos) with ⟨k, hk⟩
  refine ⟨w₁, w₂, k, hw_ne, ?_⟩
  calc |(w₁ : ℝ) - (w₂ : ℝ)| *
        |pellPisotRem d u v (Int.fract ((w₁ : ℝ) * β)) k -
          pellPisotRem d u v (Int.fract ((w₂ : ℝ) * β)) k|
      < |(w₁ : ℝ) - (w₂ : ℝ)| * (δ / |(w₁ : ℝ) - (w₂ : ℝ)|) :=
        mul_lt_mul_of_pos_left hk hw_pos
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hw_pos)

/-- Specialization of the Pisot proximality criterion to `(√2, √3)` (`λ = 3 + 2 √2`). -/
theorem littlewoodPair_sqrt2_sqrt3_of_pisot_proximal_multiples
    {w₁ w₂ : ℤ} (hw_ne : w₁ ≠ w₂)
    (hprox : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
      |pellPisotRem 2 3 2 (Int.fract ((w₁ : ℝ) * Real.sqrt 3)) k -
        pellPisotRem 2 3 2 (Int.fract ((w₂ : ℝ) * Real.sqrt 3)) k| < δ) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  simpa using
    littlewoodPair_sqrt_of_pisot_proximal_multiples (d := 2) (u := 3) (v := 2)
      not_isSquare_two (by omega) (by omega) (by norm_num) hw_ne hprox

/-- A zero-run of length `L` starting at position `k` (`c_{k+1} = … = c_{k+L} = 0`) bounds
`ρ_k(γ) ≤ S_max · λ̄^L`. -/
theorem pellPisotRem_le_of_zero_run {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ pellPisotCap d u v) {k L : ℕ}
    (hzeros : ∀ j : ℕ, j < L → pellPisotDigit d u v (pellPisotRem d u v γ (k + j)) = 0) :
    0 ≤ pellPisotRem d u v γ k ∧
      pellPisotRem d u v γ k ≤ pellPisotCap d u v * (pellConj d u v) ^ L := by
  have hnn : 0 ≤ pellPisotRem d u v γ k := (pellPisotRem_mem_Icc hd hu hv hγ0 hγ1 k).1
  refine ⟨hnn, ?_⟩
  have hexpand : pellPisotRem d u v γ (k + L) =
      (pellEigen d u v) ^ L * pellPisotRem d u v γ k := by
    induction L with
    | zero => simp
    | succ m ihm =>
      have hm_zeros : ∀ j : ℕ, j < m →
          pellPisotDigit d u v (pellPisotRem d u v γ (k + j)) = 0 :=
        fun j hj => hzeros j (Nat.lt_succ_of_lt hj)
      have hlast : pellPisotDigit d u v (pellPisotRem d u v γ (k + m)) = 0 :=
        hzeros m (Nat.lt_succ_self m)
      rw [← Nat.add_assoc]
      dsimp [pellPisotRem, pellPisotStep]
      rw [hlast, Nat.cast_zero, sub_zero, ihm hm_zeros, pow_succ]
      ring
  have hmul1 : pellEigen d u v * pellConj d u v = 1 := pellEigen_mul_pellConj hunit
  have hpow1 : (pellConj d u v) ^ L * (pellEigen d u v) ^ L = 1 := by
    rw [← mul_pow, mul_comm, hmul1, one_pow]
  have hconj_nn : 0 ≤ (pellConj d u v) ^ L :=
    pow_nonneg (le_of_lt (pellConj_pos_and_lt_half hd hu hv hunit).1) L
  have hcap_hi : pellPisotRem d u v γ (k + L) ≤ pellPisotCap d u v :=
    (pellPisotRem_mem_Icc hd hu hv hγ0 hγ1 (k + L)).2
  calc pellPisotRem d u v γ k
      = ((pellConj d u v) ^ L * (pellEigen d u v) ^ L) * pellPisotRem d u v γ k := by
        rw [hpow1, one_mul]
    _ = (pellConj d u v) ^ L * pellPisotRem d u v γ (k + L) := by
        rw [hexpand]; ring
    _ ≤ (pellConj d u v) ^ L * pellPisotCap d u v :=
        mul_le_mul_of_nonneg_left hcap_hi hconj_nn
    _ = pellPisotCap d u v * (pellConj d u v) ^ L := mul_comm _ _

/-- **Base-`λ` Pisot Digit Zero-Run Criterion for `LittlewoodPair √d β`**:
if `|w| · λ̄^L` becomes arbitrarily small across nonzero multiples `w ∈ ℤ \ {0}` and length-`L`
zero-runs in the base-`λ` Pisot–Pell expansion of `{w β}`, then `LittlewoodPair √d β` holds. -/
theorem littlewoodPair_sqrt_of_pisot_zero_runs {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) {β : ℝ}
    (hruns : ∀ δ : ℝ, 0 < δ →
      ∃ (w : ℤ) (k L : ℕ), w ≠ 0 ∧
        (∀ j : ℕ, j < L →
          pellPisotDigit d u v (pellPisotRem d u v (Int.fract ((w : ℝ) * β)) (k + j)) = 0) ∧
        |(w : ℝ)| * (pellConj d u v) ^ L < δ) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  apply littlewoodPair_sqrt_of_pisot_weighted_gap hd hu hv hunit
  have hcap1 : 1 < pellPisotCap d u v := one_lt_pellPisotCap hd hu hv
  have hcap_pos : 0 < pellPisotCap d u v := lt_trans zero_lt_one hcap1
  intro δ hδ
  rcases hruns (δ / pellPisotCap d u v) (div_pos hδ hcap_pos) with ⟨w, k, L, hw_nz, hzeros, hlt⟩
  let γ : ℝ := Int.fract ((w : ℝ) * β)
  have hγ0 : 0 ≤ γ := Int.fract_nonneg _
  have hγ1 : γ ≤ pellPisotCap d u v := le_of_lt (lt_trans (Int.fract_lt_one _) hcap1)
  have hrem := pellPisotRem_le_of_zero_run hd hu hv hunit hγ0 hγ1 hzeros
  refine ⟨w, 0, k, hw_nz, ?_⟩
  rw [Int.cast_zero, sub_zero, zero_mul, Int.fract_zero, pellPisotRem_zero, sub_zero,
    abs_of_nonneg hrem.1]
  have hw_pos : 0 < |(w : ℝ)| := abs_pos.mpr (by exact_mod_cast hw_nz)
  calc |(w : ℝ)| * pellPisotRem d u v γ k
      ≤ |(w : ℝ)| * (pellPisotCap d u v * (pellConj d u v) ^ L) :=
        mul_le_mul_of_nonneg_left hrem.2 (le_of_lt hw_pos)
    _ = pellPisotCap d u v * (|(w : ℝ)| * (pellConj d u v) ^ L) := by ring
    _ < pellPisotCap d u v * (δ / pellPisotCap d u v) :=
        mul_lt_mul_of_pos_left hlt hcap_pos
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hcap_pos)

/-- Specialization of the base-`λ` Pisot zero-run criterion to `(√2, √3)` (`λ̄ = 3 - 2 √2`). -/
theorem littlewoodPair_sqrt2_sqrt3_of_pisot_zero_runs
    (hruns : ∀ δ : ℝ, 0 < δ →
      ∃ (w : ℤ) (k L : ℕ), w ≠ 0 ∧
        (∀ j : ℕ, j < L →
          pellPisotDigit 2 3 2 (pellPisotRem 2 3 2 (Int.fract ((w : ℝ) * Real.sqrt 3)) (k + j)) = 0) ∧
        |(w : ℝ)| * (pellConj 2 3 2) ^ L < δ) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  simpa using
    littlewoodPair_sqrt_of_pisot_zero_runs (d := 2) (u := 3) (v := 2)
      not_isSquare_two (by omega) (by omega) (by norm_num) hruns

/-! ## Section 3: Triple-Pell Simultaneous Norm Identities & Biquadratic Unit-Plane Symmetry -/

/-- `biquadraticNorm a b u v m` as a quadratic Pell norm in `ℤ[√(a b)]` at denominator `2 u v`. -/
theorem biquadraticNorm_eq_pell_ab (a b : ℕ) (u v m : ℤ) :
    biquadraticNorm a b u v m =
      (m ^ 2 - (a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2) ^ 2 -
        ((a * b : ℕ) : ℤ) * (2 * u * v) ^ 2 := by
  dsimp [biquadraticNorm]
  ring

/-- `biquadraticNorm a b u v m` as a quadratic Pell norm in `ℤ[√a]` at denominator `2 m u`. -/
theorem biquadraticNorm_eq_pell_a (a b : ℕ) (u v m : ℤ) :
    biquadraticNorm a b u v m =
      ((b : ℤ) * v ^ 2 - m ^ 2 - (a : ℤ) * u ^ 2) ^ 2 -
        (a : ℤ) * (2 * m * u) ^ 2 := by
  dsimp [biquadraticNorm]
  ring

/-- `biquadraticNorm a b u v m` as a quadratic Pell norm in `ℤ[√b]` at denominator `2 m v`. -/
theorem biquadraticNorm_eq_pell_b (a b : ℕ) (u v m : ℤ) :
    biquadraticNorm a b u v m =
      ((a : ℤ) * u ^ 2 - m ^ 2 - (b : ℤ) * v ^ 2) ^ 2 -
        (b : ℤ) * (2 * m * v) ^ 2 := by
  dsimp [biquadraticNorm]
  ring

private lemma pell_norm_nearestIntDist_bound {d : ℕ} {P : ℤ} {Q : ℕ} :
    Real.sqrt (d : ℝ) * (Q : ℝ) * nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ)) ≤
      |((P ^ 2 - (d : ℤ) * (Q : ℤ) ^ 2 : ℤ) : ℝ)| := by
  let A : ℤ := |P|
  have hA_nn : (0 : ℝ) ≤ (A : ℝ) := by dsimp [A]; exact_mod_cast abs_nonneg P
  have hA_sq : (A : ℝ) ^ 2 = (P : ℝ) ^ 2 := by
    dsimp [A]; push_cast; exact sq_abs (P : ℝ)
  have hd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hfac :
      ((P ^ 2 - (d : ℤ) * (Q : ℤ) ^ 2 : ℤ) : ℝ) =
        ((A : ℝ) - (Q : ℝ) * Real.sqrt (d : ℝ)) *
          ((A : ℝ) + (Q : ℝ) * Real.sqrt (d : ℝ)) := by
    symm
    calc ((A : ℝ) - (Q : ℝ) * Real.sqrt (d : ℝ)) *
          ((A : ℝ) + (Q : ℝ) * Real.sqrt (d : ℝ))
        = (A : ℝ) ^ 2 - (Real.sqrt (d : ℝ)) ^ 2 * (Q : ℝ) ^ 2 := by ring
      _ = ((P ^ 2 - (d : ℤ) * (Q : ℤ) ^ 2 : ℤ) : ℝ) := by
          rw [hA_sq, hd_sq]; push_cast; ring
  have hdist :
      nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ)) ≤
        |(A : ℝ) - (Q : ℝ) * Real.sqrt (d : ℝ)| := by
    rw [abs_sub_comm]
    exact nearestIntDist_le_abs_sub_int _ A
  have hsum :
      Real.sqrt (d : ℝ) * (Q : ℝ) ≤ |(A : ℝ) + (Q : ℝ) * Real.sqrt (d : ℝ)| := by
    have hle : Real.sqrt (d : ℝ) * (Q : ℝ) ≤ (A : ℝ) + (Q : ℝ) * Real.sqrt (d : ℝ) := by
      linarith
    exact le_trans hle (le_abs_self _)
  rw [hfac, abs_mul]
  calc Real.sqrt (d : ℝ) * (Q : ℝ) * nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ))
      = nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ) * (Q : ℝ)) := by ring
    _ ≤ |(A : ℝ) - (Q : ℝ) * Real.sqrt (d : ℝ)| *
          |(A : ℝ) + (Q : ℝ) * Real.sqrt (d : ℝ)| :=
        mul_le_mul hdist hsum (by positivity) (abs_nonneg _)

/-- **Triple-Pell Simultaneous Rational Approximation Law**:
every triple `(u, v, m) ∈ ℕ³` simultaneously bounds the scaled Diophantine errors of `√a` at
denominator `2 m u`, `√b` at denominator `2 m v`, and `√(a b)` at denominator `2 u v` by
`|biquadraticNorm a b u v m|`. -/
theorem triple_pell_simultaneous_approx_of_biquadraticNorm (a b u v m : ℕ) :
    2 * Real.sqrt (a : ℝ) * (m : ℝ) * (u : ℝ) *
        nearestIntDist (((2 * m * u : ℕ) : ℝ) * Real.sqrt (a : ℝ)) ≤
        |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| ∧
    2 * Real.sqrt (b : ℝ) * (m : ℝ) * (v : ℝ) *
        nearestIntDist (((2 * m * v : ℕ) : ℝ) * Real.sqrt (b : ℝ)) ≤
        |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| ∧
    2 * Real.sqrt ((a * b : ℕ) : ℝ) * (u : ℝ) * (v : ℝ) *
        nearestIntDist (((2 * u * v : ℕ) : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) ≤
        |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pell_norm_nearestIntDist_bound (d := a)
      (P := (b : ℤ) * (v : ℤ) ^ 2 - (m : ℤ) ^ 2 - (a : ℤ) * (u : ℤ) ^ 2) (Q := 2 * m * u)
    have hid :
        (((b : ℤ) * (v : ℤ) ^ 2 - (m : ℤ) ^ 2 - (a : ℤ) * (u : ℤ) ^ 2) ^ 2 -
          (a : ℤ) * ((2 * m * u : ℕ) : ℤ) ^ 2) =
          biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) := by
      rw [biquadraticNorm_eq_pell_a]; push_cast; ring
    rw [hid] at h
    calc 2 * Real.sqrt (a : ℝ) * (m : ℝ) * (u : ℝ) *
          nearestIntDist (((2 * m * u : ℕ) : ℝ) * Real.sqrt (a : ℝ))
        = Real.sqrt (a : ℝ) * ((2 * m * u : ℕ) : ℝ) *
            nearestIntDist (((2 * m * u : ℕ) : ℝ) * Real.sqrt (a : ℝ)) := by
          push_cast; ring
      _ ≤ |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := h
  · have h := pell_norm_nearestIntDist_bound (d := b)
      (P := (a : ℤ) * (u : ℤ) ^ 2 - (m : ℤ) ^ 2 - (b : ℤ) * (v : ℤ) ^ 2) (Q := 2 * m * v)
    have hid :
        (((a : ℤ) * (u : ℤ) ^ 2 - (m : ℤ) ^ 2 - (b : ℤ) * (v : ℤ) ^ 2) ^ 2 -
          (b : ℤ) * ((2 * m * v : ℕ) : ℤ) ^ 2) =
          biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) := by
      rw [biquadraticNorm_eq_pell_b]; push_cast; ring
    rw [hid] at h
    calc 2 * Real.sqrt (b : ℝ) * (m : ℝ) * (v : ℝ) *
          nearestIntDist (((2 * m * v : ℕ) : ℝ) * Real.sqrt (b : ℝ))
        = Real.sqrt (b : ℝ) * ((2 * m * v : ℕ) : ℝ) *
            nearestIntDist (((2 * m * v : ℕ) : ℝ) * Real.sqrt (b : ℝ)) := by
          push_cast; ring
      _ ≤ |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := h
  · have h := pell_norm_nearestIntDist_bound (d := a * b)
      (P := (m : ℤ) ^ 2 - (a : ℤ) * (u : ℤ) ^ 2 - (b : ℤ) * (v : ℤ) ^ 2) (Q := 2 * u * v)
    have hid :
        (((m : ℤ) ^ 2 - (a : ℤ) * (u : ℤ) ^ 2 - (b : ℤ) * (v : ℤ) ^ 2) ^ 2 -
          ((a * b : ℕ) : ℤ) * ((2 * u * v : ℕ) : ℤ) ^ 2) =
          biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) := by
      rw [biquadraticNorm_eq_pell_ab]; push_cast; ring
    rw [hid] at h
    calc 2 * Real.sqrt ((a * b : ℕ) : ℝ) * (u : ℝ) * (v : ℝ) *
          nearestIntDist (((2 * u * v : ℕ) : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ))
        = Real.sqrt ((a * b : ℕ) : ℝ) * ((2 * u * v : ℕ) : ℝ) *
            nearestIntDist (((2 * u * v : ℕ) : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) := by
          push_cast; ring
      _ ≤ |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := h

/-- Ring multiplication in `ℤ[√a, √b, √(a b)]` represented as `(x₀, x₁, x₂, x₃)` for
`x₀ + x₁ √a + x₂ √b + x₃ √(a b)`. -/
def biquadraticMul (a b : ℕ) (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x.1 * y.1 + (a : ℤ) * x.2.1 * y.2.1 + (b : ℤ) * x.2.2.1 * y.2.2.1 +
      (a : ℤ) * (b : ℤ) * x.2.2.2 * y.2.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + (b : ℤ) * x.2.2.1 * y.2.2.2 + (b : ℤ) * x.2.2.2 * y.2.2.1,
   x.1 * y.2.2.1 + (a : ℤ) * x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + (a : ℤ) * x.2.2.2 * y.2.1,
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1)

/-- Full 4-conjugate Galois norm on `ℤ[√a, √b, √(a b)]`. -/
def biquadraticNormFull (a b : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let A₀ : ℤ := x.1 ^ 2 + (a : ℤ) * x.2.1 ^ 2 - (b : ℤ) * x.2.2.1 ^ 2 -
    (a : ℤ) * (b : ℤ) * x.2.2.2 ^ 2
  let A₁ : ℤ := 2 * (x.1 * x.2.1 - (b : ℤ) * x.2.2.1 * x.2.2.2)
  A₀ ^ 2 - (a : ℤ) * A₁ ^ 2

/-- Real embedding `(s₁, s₂)` of `ℤ[√a, √b, √(a b)]` (`√a ↦ s₁ √a`, `√b ↦ s₂ √b`). -/
noncomputable def biquadraticEmbed (a b : ℕ) (s₁ s₂ : ℝ) (x : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  (x.1 : ℝ) + s₁ * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
    s₂ * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
    (s₁ * s₂) * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)

private lemma biquadraticEmbed_mul (a b : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (x y : ℤ × ℤ × ℤ × ℤ) :
    biquadraticEmbed a b s₁ s₂ (biquadraticMul a b x y) =
      biquadraticEmbed a b s₁ s₂ x * biquadraticEmbed a b s₁ s₂ y := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  dsimp [biquadraticEmbed, biquadraticMul]
  push_cast
  calc ((x.1 : ℝ) * (y.1 : ℝ) + (a : ℝ) * (x.2.1 : ℝ) * (y.2.1 : ℝ) +
          (b : ℝ) * (x.2.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          (a : ℝ) * (b : ℝ) * (x.2.2.2 : ℝ) * (y.2.2.2 : ℝ)) +
        s₁ * ((x.1 : ℝ) * (y.2.1 : ℝ) + (x.2.1 : ℝ) * (y.1 : ℝ) +
          (b : ℝ) * (x.2.2.1 : ℝ) * (y.2.2.2 : ℝ) +
          (b : ℝ) * (x.2.2.2 : ℝ) * (y.2.2.1 : ℝ)) * Real.sqrt (a : ℝ) +
        s₂ * ((x.1 : ℝ) * (y.2.2.1 : ℝ) + (a : ℝ) * (x.2.1 : ℝ) * (y.2.2.2 : ℝ) +
          (x.2.2.1 : ℝ) * (y.1 : ℝ) + (a : ℝ) * (x.2.2.2 : ℝ) * (y.2.1 : ℝ)) *
          Real.sqrt (b : ℝ) +
        s₁ * s₂ * ((x.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          (x.2.2.1 : ℝ) * (y.2.1 : ℝ) + (x.2.2.2 : ℝ) * (y.1 : ℝ)) *
          Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
      = ((x.1 : ℝ) * (y.1 : ℝ) +
          s₁ ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 * (x.2.1 : ℝ) * (y.2.1 : ℝ) +
          s₂ ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          s₁ ^ 2 * s₂ ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 *
            (x.2.2.2 : ℝ) * (y.2.2.2 : ℝ)) +
        s₁ * ((x.1 : ℝ) * (y.2.1 : ℝ) + (x.2.1 : ℝ) * (y.1 : ℝ) +
          s₂ ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 *
            ((x.2.2.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.2.2 : ℝ) * (y.2.2.1 : ℝ))) *
          Real.sqrt (a : ℝ) +
        s₂ * ((x.1 : ℝ) * (y.2.2.1 : ℝ) + (x.2.2.1 : ℝ) * (y.1 : ℝ) +
          s₁ ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 *
            ((x.2.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.2.2 : ℝ) * (y.2.1 : ℝ))) *
          Real.sqrt (b : ℝ) +
        s₁ * s₂ * ((x.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          (x.2.2.1 : ℝ) * (y.2.1 : ℝ) + (x.2.2.2 : ℝ) * (y.1 : ℝ)) *
          Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := by
        rw [hs₁, hs₂, ha_sq, hb_sq]; ring
    _ = ((x.1 : ℝ) + s₁ * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
          s₂ * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
          s₁ * s₂ * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
        ((y.1 : ℝ) + s₁ * (y.2.1 : ℝ) * Real.sqrt (a : ℝ) +
          s₂ * (y.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
          s₁ * s₂ * (y.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by
        ring

private lemma biquadraticNormFull_cast_eq_prod (a b : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :
    ((biquadraticNormFull a b x : ℤ) : ℝ) =
      biquadraticEmbed a b 1 1 x * biquadraticEmbed a b 1 (-1) x *
        biquadraticEmbed a b (-1) 1 x * biquadraticEmbed a b (-1) (-1) x := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  let A₀ : ℝ := (x.1 : ℝ) ^ 2 + (a : ℝ) * (x.2.1 : ℝ) ^ 2 - (b : ℝ) * (x.2.2.1 : ℝ) ^ 2 -
    (a : ℝ) * (b : ℝ) * (x.2.2.2 : ℝ) ^ 2
  let A₁ : ℝ := 2 * ((x.1 : ℝ) * (x.2.1 : ℝ) - (b : ℝ) * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ))
  have hp1 : biquadraticEmbed a b 1 1 x * biquadraticEmbed a b 1 (-1) x =
      A₀ + A₁ * Real.sqrt (a : ℝ) := by
    dsimp [biquadraticEmbed, A₀, A₁]
    calc ((x.1 : ℝ) + 1 * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            1 * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            1 * 1 * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
          ((x.1 : ℝ) + 1 * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            (-1) * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            1 * (-1) * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
        = (x.1 : ℝ) ^ 2 + (Real.sqrt (a : ℝ)) ^ 2 * (x.2.1 : ℝ) ^ 2 -
            (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) ^ 2 -
            (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.2 : ℝ) ^ 2 +
            2 * ((x.1 : ℝ) * (x.2.1 : ℝ) -
              (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) * Real.sqrt (a : ℝ) := by
          ring
      _ = _ := by rw [ha_sq, hb_sq]
  have hp2 : biquadraticEmbed a b (-1) 1 x * biquadraticEmbed a b (-1) (-1) x =
      A₀ - A₁ * Real.sqrt (a : ℝ) := by
    dsimp [biquadraticEmbed, A₀, A₁]
    calc ((x.1 : ℝ) + (-1) * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            1 * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            (-1) * 1 * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
          ((x.1 : ℝ) + (-1) * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            (-1) * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            (-1) * (-1) * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
        = (x.1 : ℝ) ^ 2 + (Real.sqrt (a : ℝ)) ^ 2 * (x.2.1 : ℝ) ^ 2 -
            (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) ^ 2 -
            (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.2 : ℝ) ^ 2 -
            2 * ((x.1 : ℝ) * (x.2.1 : ℝ) -
              (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) * Real.sqrt (a : ℝ) := by
          ring
      _ = _ := by rw [ha_sq, hb_sq]
  have hprod :
      biquadraticEmbed a b 1 1 x * biquadraticEmbed a b 1 (-1) x *
        biquadraticEmbed a b (-1) 1 x * biquadraticEmbed a b (-1) (-1) x =
        A₀ ^ 2 - (a : ℝ) * A₁ ^ 2 := by
    calc biquadraticEmbed a b 1 1 x * biquadraticEmbed a b 1 (-1) x *
          biquadraticEmbed a b (-1) 1 x * biquadraticEmbed a b (-1) (-1) x
        = (biquadraticEmbed a b 1 1 x * biquadraticEmbed a b 1 (-1) x) *
            (biquadraticEmbed a b (-1) 1 x * biquadraticEmbed a b (-1) (-1) x) := by ring
      _ = (A₀ + A₁ * Real.sqrt (a : ℝ)) * (A₀ - A₁ * Real.sqrt (a : ℝ)) := by rw [hp1, hp2]
      _ = A₀ ^ 2 - (Real.sqrt (a : ℝ)) ^ 2 * A₁ ^ 2 := by ring
      _ = A₀ ^ 2 - (a : ℝ) * A₁ ^ 2 := by rw [ha_sq]
  rw [hprod]
  dsimp [biquadraticNormFull, A₀, A₁]
  push_cast
  ring

/-- Exact multiplicativity of the 4-conjugate Galois norm on `ℤ[√a, √b, √(a b)]`. -/
theorem biquadraticNormFull_mul (a b : ℕ) (x y : ℤ × ℤ × ℤ × ℤ) :
    biquadraticNormFull a b (biquadraticMul a b x y) =
      biquadraticNormFull a b x * biquadraticNormFull a b y := by
  have hreal :
      ((biquadraticNormFull a b (biquadraticMul a b x y) : ℤ) : ℝ) =
        ((biquadraticNormFull a b x * biquadraticNormFull a b y : ℤ) : ℝ) := by
    push_cast
    rw [biquadraticNormFull_cast_eq_prod, biquadraticNormFull_cast_eq_prod,
      biquadraticNormFull_cast_eq_prod,
      biquadraticEmbed_mul a b (by norm_num) (by norm_num),
      biquadraticEmbed_mul a b (by norm_num) (by norm_num),
      biquadraticEmbed_mul a b (by norm_num) (by norm_num),
      biquadraticEmbed_mul a b (by norm_num) (by norm_num)]
    ring
  exact_mod_cast hreal

/-- Compatibility of `biquadraticNormFull` with `biquadraticNorm` on `{x₃ = 0}`. -/
theorem biquadraticNormFull_zero_fourth (a b : ℕ) (u v m : ℤ) :
    biquadraticNormFull a b (m, -u, -v, 0) = biquadraticNorm a b u v m := by
  dsimp [biquadraticNormFull, biquadraticNorm]
  ring

/-- **Exact `√(a b)`-Elimination Plane Criterion**:
multiplying `(m₀, -u₀, -v₀, 0)` (`m₀ - u₀ √a - v₀ √b`) by `ε = (A, B, C, D)` in
`ℤ[√a, √b, √(a b)]` yields zero `√(a b)`-coordinate if and only if `(u₀, v₀, m₀)` lies on the
homogeneous integer plane `D m₀ - C u₀ - B v₀ = 0`. -/
theorem biquadraticMul_sqrt_ab_zero_iff (a b : ℕ) (ε : ℤ × ℤ × ℤ × ℤ) (u₀ v₀ m₀ : ℤ) :
    (biquadraticMul a b ε (m₀, -u₀, -v₀, 0)).2.2.2 = 0 ↔
      ε.2.2.2 * m₀ - ε.2.2.1 * u₀ - ε.2.1 * v₀ = 0 := by
  dsimp [biquadraticMul]
  constructor <;> intro h <;> linarith

/-- **Biquadratic Unit-Plane Quartic-Norm Invariance**:
for any unit `ε ∈ ℤ[√a, √b, √(a b)]×` (`(biquadraticNormFull a b ε)² = 1`) and any `(u₀, v₀, m₀)`
on the `√(a b)`-elimination plane `D m₀ - C u₀ - B v₀ = 0`, the image `(m, -u, -v, 0) = ε · ξ₀`
preserves `|biquadraticNorm a b u v m| = |biquadraticNorm a b u₀ v₀ m₀|` identically. -/
theorem biquadraticNorm_unit_plane_invariant (a b : ℕ) {ε : ℤ × ℤ × ℤ × ℤ}
    (hunit : (biquadraticNormFull a b ε) ^ 2 = 1) {u₀ v₀ m₀ : ℤ}
    (hplane : ε.2.2.2 * m₀ - ε.2.2.1 * u₀ - ε.2.1 * v₀ = 0) :
    let prod := biquadraticMul a b ε (m₀, -u₀, -v₀, 0)
    prod.2.2.2 = 0 ∧
      |biquadraticNorm a b (-prod.2.1) (-prod.2.2.1) prod.1| =
        |biquadraticNorm a b u₀ v₀ m₀| := by
  intro prod
  have hz : prod.2.2.2 = 0 := (biquadraticMul_sqrt_ab_zero_iff a b ε u₀ v₀ m₀).mpr hplane
  refine ⟨hz, ?_⟩
  have hprod_eq : (prod.1, -(-prod.2.1), -(-prod.2.2.1), (0 : ℤ)) = prod := by
    rcases prod with ⟨p0, p1, p2, p3⟩
    dsimp at hz ⊢
    rw [hz, neg_neg, neg_neg]
  have habs_unit : |biquadraticNormFull a b ε| = 1 := by
    have hsq : |biquadraticNormFull a b ε| ^ 2 = 1 ^ 2 := by rw [sq_abs, hunit]; ring
    have := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    exact this
  calc |biquadraticNorm a b (-prod.2.1) (-prod.2.2.1) prod.1|
      = |biquadraticNormFull a b (prod.1, -(-prod.2.1), -(-prod.2.2.1), 0)| := by
        rw [biquadraticNormFull_zero_fourth]
    _ = |biquadraticNormFull a b prod| := by rw [hprod_eq]
    _ = |biquadraticNormFull a b ε * biquadraticNormFull a b (m₀, -u₀, -v₀, 0)| := by
        dsimp [prod]; rw [biquadraticNormFull_mul]
    _ = |biquadraticNormFull a b ε| * |biquadraticNorm a b u₀ v₀ m₀| := by
        rw [abs_mul, biquadraticNormFull_zero_fourth]
    _ = |biquadraticNorm a b u₀ v₀ m₀| := by rw [habs_unit, one_mul]

end TruthMines.LittlewoodConjecture
