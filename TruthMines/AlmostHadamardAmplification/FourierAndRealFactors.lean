import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import TruthMines.AlmostHadamardAmplification.Curvature

/-!
# Cyclic Fourier Factors and Real Flat Orthogonal Factors

This file establishes two complementary pillars of the almost-Hadamard amplification theory:

1. **Cyclic Fourier factors `F_m = fourierMatrix m`:**
   - Every `fourierMatrix m` (`m ≥ 1`) is a flat unitary matrix.
   - For `m ≥ 3` and every `k : ℤ`, the cyclic shift generator `fourierShiftGen m k` realizes
     the angle `π k / m` modulo `π`.
   - For every nonflat unitary `U ∈ U(n)`, there exists `M : ℕ` such that for all `m ≥ M`,
     `U ⊗ F_m` is not a local maximizer of `E_p` (`0 < p < 2`) and not a local minimizer of `E_p`
     (`p > 2`).
   - Explicit `p = 1` cutoff via Cauchy–Schwarz: if `U` is zero-free unitary of order `n ≥ 1`,
     `m ≥ 3`, and `(1 - (π / (2 m))^2) * n^3 > (E_1(U))^2`, then `U ⊗ F_m` is not a local
     maximizer of `E_1`. In particular, for `n = 16` and `E_1(U) < 63.999414`, every `m ≥ 368`
     destabilizes `U ⊗ F_m`.

2. **Real flat orthogonal factors `H ∈ O(m)`:**
   - Exact `E_1` first-variation splitting:
     `entryEnergyFirstDeriv 1 (U ⊗ H) B = √m * ∑ k, entryEnergyFirstDeriv 1 U (C (k, k))`.
   - Exact `E_1` Hessian splitting across the real symmetric (`m(m+1)/2`) and purely imaginary
     skew-symmetric (`m(m-1)/2`) blocks of the standard orthonormal Hermitian basis:
     `entryEnergyCurvature 1 (U ⊗ H) B = √m * (∑_{α.1 ≤ α.2} Q_{1,0}(U, C_α) + ∑_{α.2 < α.1} Q_{1,π/2}(U, C_α))`.
   - Exact negative-semidefiniteness and inertia counts for `U ⊗ H`, including the
     `n = 16`, `d₀ = 31` corollary giving `31 m(m+1)/2` zero directions and
     `225 m(m+1)/2 + 256 m(m-1)/2` negative directions.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker

namespace TruthMines.AlmostHadamardAmplification

open TruthMines.Core

/-! ## Cyclic Fourier matrices and phase-grid realization -/

section CyclicFourier

theorem fourierMatrix_isFlat (m : ℕ) : IsFlat (fourierMatrix m) := by
  intro a b
  simp only [fourierMatrix, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Fintype.card_fin]
  have hnorm1 :
      ‖Complex.exp (2 * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / (m : ℂ))‖ = 1 := by
    have h : (2 : ℂ) * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / (m : ℂ) =
        ((2 * Real.pi * ((a.1 * b.1 : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hnorm1, mul_one]

theorem fourierMatrix_mem_unitaryGroup {m : ℕ} (hm : 0 < m) :
    fourierMatrix m ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change fourierMatrix m * (fourierMatrix m)ᴴ = 1
  have hm_ne_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hsq : (((Real.sqrt m : ℝ) : ℂ)⁻¹) * (((Real.sqrt m : ℝ) : ℂ)⁻¹) = (m : ℂ)⁻¹ := by
    rw [← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m),
      Complex.ofReal_natCast]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, fourierMatrix,
    Matrix.of_apply]
  have hstar_sqrt : star (((Real.sqrt m : ℝ) : ℂ)⁻¹) = ((Real.sqrt m : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hstar_exp : ∀ c : Fin m,
      star (Complex.exp (2 * Real.pi * Complex.I * ((b.1 * c.1 : ℕ) : ℂ) / (m : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((b.1 * c.1 : ℕ) : ℂ) / (m : ℂ))) := by
    intro c
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ))
  have hterm : ∀ c : Fin m,
      ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((a.1 * c.1 : ℕ) : ℂ) / (m : ℂ)) *
        star (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((b.1 * c.1 : ℕ) : ℂ) / (m : ℂ))) =
      (m : ℂ)⁻¹ * ζ ^ c.1 := by
    intro c
    rw [star_mul', hstar_sqrt, hstar_exp c]
    have hpow : ζ ^ c.1 =
        Complex.exp (2 * Real.pi * Complex.I * ((a.1 * c.1 : ℕ) : ℂ) / (m : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((b.1 * c.1 : ℕ) : ℂ) / (m : ℂ))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((a.1 * c.1 : ℕ) : ℂ) / (m : ℂ)) *
          (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * ((b.1 * c.1 : ℕ) : ℂ) / (m : ℂ))))
        = (((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt m : ℝ) : ℂ)⁻¹) *
            (Complex.exp (2 * Real.pi * Complex.I * ((a.1 * c.1 : ℕ) : ℂ) / (m : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((b.1 * c.1 : ℕ) : ℂ) / (m : ℂ)))) := by
          ring
      _ = (m : ℂ)⁻¹ * ζ ^ c.1 := by rw [hsq, ← hpow]
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hab : a = b
  · subst hab
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1, hm_ne_c]
  · simp only [hab, ↓reduceIte]
    have hζm : ζ ^ m = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ)) =
          (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hm_ne_c]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a.1 : ℤ) - (b.1 : ℤ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ)) / (m : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 : ℂ) * Real.pi * Complex.I * ((((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ))
            = 2 * Real.pi * Complex.I * (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
      have hmul : ((((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ)) = (k : ℂ) * (m : ℂ) := by
        exact (div_eq_iff hm_ne_c).mp hdiv
      have hint : (a.1 : ℤ) - (b.1 : ℤ) = k * (m : ℤ) := by
        exact_mod_cast hmul
      have ha_lt : (a.1 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr a.2
      have hb_lt : (b.1 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr b.2
      have ha_nn : (0 : ℤ) ≤ (a.1 : ℤ) := Int.natCast_nonneg _
      have hb_nn : (0 : ℤ) ≤ (b.1 : ℤ) := Int.natCast_nonneg _
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have : k * (m : ℤ) ≤ -(m : ℤ) := by nlinarith
          omega
        · have : (m : ℤ) ≤ k * (m : ℤ) := by nlinarith
          omega
      have hab_val : a.1 = b.1 := by
        subst hk0
        simp only [zero_mul] at hint
        omega
      exact hab (Fin.ext hab_val)
    rw [geom_sum_eq hζ_ne m, hζm, sub_self, zero_div, mul_zero]

/-- Weighted cyclic shift matrix `Z` with `Z_{b+1, b} = exp(2π i k b / m)` cyclically. -/
noncomputable def fourierShift (m : ℕ) (k : ℤ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun c b =>
    if c.1 = (b.1 + 1) % m then
      Complex.exp (((2 * Real.pi * ((k * (b.1 : ℤ) : ℤ) : ℝ) / (m : ℝ)) : ℝ) * Complex.I)
    else 0

/-- Hermitian generator `D = Z + Zᴴ` realizing phase `π k / m` on `fourierMatrix m` for `m ≥ 3`. -/
noncomputable def fourierShiftGen (m : ℕ) (k : ℤ) : Matrix (Fin m) (Fin m) ℂ :=
  fourierShift m k + (fourierShift m k)ᴴ

theorem fourierShiftGen_isHermitian (m : ℕ) (k : ℤ) :
    (fourierShiftGen m k).IsHermitian := by
  rw [Matrix.IsHermitian, fourierShiftGen, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

theorem fourierShiftGen_ne_zero {m : ℕ} (hm : 3 ≤ m) (k : ℤ) :
    fourierShiftGen m k ≠ 0 := by
  intro h0
  let i1 : Fin m := ⟨1, by omega⟩
  let i0 : Fin m := ⟨0, by omega⟩
  have hval := congrFun (congrFun h0 i1) i0
  simp only [fourierShiftGen, Matrix.add_apply, Matrix.conjTranspose_apply, fourierShift,
    Matrix.of_apply, Matrix.zero_apply, i1, i0] at hval
  have h1 : (0 + 1) % m = 1 := by
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : (1 + 1) % m = 2 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at hval
  simp only [↓reduceIte, OfNat.zero_ne_ofNat, Int.natCast_zero, mul_zero, Int.cast_zero, zero_div,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, star_zero, add_zero] at hval
  exact one_ne_zero hval

private lemma complex_exp_two_pi_mod {m : ℕ} (hm : 0 < m) (n : ℕ) (t : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((t * ((n % m : ℕ) : ℤ) : ℤ) : ℂ)) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((t * (n : ℤ) : ℤ) : ℂ)) / (m : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hdiv : (n : ℤ) = (n % m : ℕ) + (m : ℤ) * (n / m : ℕ) := by
    have := Nat.mod_add_div n m
    omega
  have hdiff :
      (2 : ℂ) * Real.pi * Complex.I * (((t * (n : ℤ) : ℤ) : ℂ)) / (m : ℂ) =
      2 * Real.pi * Complex.I * (((t * ((n % m : ℕ) : ℤ) : ℤ) : ℂ)) / (m : ℂ) +
        ((t * (n / m : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hdiv_c : (n : ℂ) = ((n % m : ℕ) : ℂ) + (m : ℂ) * ((n / m : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hdiv_c]
    field_simp [hm_ne]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For every `m ≥ 3` and `k : ℤ`, `fourierMatrix m` realizes the phase `π k / m` modulo `π`. -/
theorem fourierMatrix_realizesPhase_grid {m : ℕ} (hm : 3 ≤ m) (k : ℤ) :
    RealizesPhase (fourierMatrix m) (Real.pi * (k : ℝ) / (m : ℝ)) := by
  have hm_pos : 0 < m := by omega
  have hm_ne_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
  have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
  refine ⟨fourierShiftGen m k, fourierShiftGen_isHermitian m k, fourierShiftGen_ne_zero hm k, ?_⟩
  intro a b
  have hphase : entryPhase (fourierMatrix m) a b =
      Complex.exp (2 * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / (m : ℂ)) := by
    have hne := (fourierMatrix_isFlat m).ne_zero a b
    rw [entryPhase_apply_of_ne_zero hne, fourierMatrix_isFlat m a b]
    simp only [fourierMatrix, Matrix.of_apply, Fintype.card_fin]
    have hsqrt_ne : ((Real.sqrt m : ℝ) : ℂ)⁻¹ ≠ 0 := by
      simp [Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm_pos)]
    rw [Complex.ofReal_inv, mul_div_cancel_left₀ _ hsqrt_ne]
  have hstar_phase : star (entryPhase (fourierMatrix m) a b) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / (m : ℂ))) := by
    rw [hphase, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  -- Compute (F_m * Z)_{a,b}
  let cPlus : Fin m := ⟨(b.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hFZ : (fourierMatrix m * fourierShift m k) a b =
      ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I *
          (((a.1 : ℤ) * ((b.1 : ℤ) + 1) + k * (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single cPlus]
    · simp only [fourierMatrix, fourierShift, Matrix.of_apply, cPlus, ↓reduceIte]
      rw [mul_assoc]
      congr 1
      have hmod := complex_exp_two_pi_mod hm_pos (b.1 + 1) (a.1 : ℤ)
      have h1 : Complex.exp (2 * Real.pi * Complex.I * ((a.1 * ((b.1 + 1) % m) : ℕ) : ℂ) / (m : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((a.1 : ℤ) * ((b.1 + 1 : ℕ) : ℤ) : ℤ) : ℂ) / (m : ℂ)) := by
        rw [← hmod]
        simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      rw [h1, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · intro c _ hc
      have hne : c.1 ≠ (b.1 + 1) % m := fun h => hc (Fin.ext h)
      simp [fourierShift, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Compute (F_m * Zᴴ)_{a,b}
  let cMinus : Fin m := ⟨(b.1 + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  have hcMinus_eq : (cMinus.1 + 1) % m = b.1 := by
    change ((b.1 + m - 1) % m + 1) % m = b.1
    rw [Nat.mod_add_mod]
    have h1 : b.1 + m - 1 + 1 = b.1 + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  have hFZh : (fourierMatrix m * (fourierShift m k)ᴴ) a b =
      ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((a.1 : ℤ) - k) * ((b.1 : ℤ) - 1) : ℤ) : ℂ) / (m : ℂ)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single cMinus]
    · simp only [fourierMatrix, Matrix.conjTranspose_apply, fourierShift, Matrix.of_apply,
        hcMinus_eq, ↓reduceIte]
      rw [mul_assoc]
      congr 1
      have hstar_z :
          star (Complex.exp (((2 * Real.pi * ((k * (cMinus.1 : ℤ) : ℤ) : ℝ) / (m : ℝ)) : ℝ) * Complex.I)) =
          Complex.exp (-(2 * Real.pi * Complex.I * ((k * (cMinus.1 : ℤ) : ℤ) : ℂ) / (m : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        push_cast
        simp only [map_div₀, map_mul, map_ofNat, map_natCast, map_intCast, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      rw [hstar_z, ← Complex.exp_add]
      have hcomb :
          (2 : ℂ) * Real.pi * Complex.I * ((a.1 * cMinus.1 : ℕ) : ℂ) / (m : ℂ) +
            -(2 * Real.pi * Complex.I * ((k * (cMinus.1 : ℤ) : ℤ) : ℂ) / (m : ℂ)) =
          2 * Real.pi * Complex.I * ((((a.1 : ℤ) - k) * ((b.1 + m - 1) % m : ℕ) : ℤ) : ℂ) / (m : ℂ) := by
        change _ = 2 * Real.pi * Complex.I * ((((a.1 : ℤ) - k) * (cMinus.1 : ℤ) : ℤ) : ℂ) / (m : ℂ)
        push_cast
        ring
      rw [hcomb, complex_exp_two_pi_mod hm_pos (b.1 + m - 1) ((a.1 : ℤ) - k)]
      have hshift :
          (2 : ℂ) * Real.pi * Complex.I * ((((a.1 : ℤ) - k) * ((b.1 + m - 1 : ℕ) : ℤ) : ℤ) : ℂ) / (m : ℂ) =
          2 * Real.pi * Complex.I * ((((a.1 : ℤ) - k) * ((b.1 : ℤ) - 1) : ℤ) : ℂ) / (m : ℂ) +
            (((a.1 : ℤ) - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hnat : ((b.1 + m - 1 : ℕ) : ℤ) = (b.1 : ℤ) - 1 + (m : ℤ) := by omega
        have hnat_c : ((b.1 + m - 1 : ℕ) : ℂ) = (b.1 : ℂ) - 1 + (m : ℂ) := by
          exact_mod_cast hnat
        push_cast
        rw [hnat_c]
        field_simp [hm_ne_c]
      rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro c _ hc
      have hne : b.1 ≠ (c.1 + 1) % m := by
        intro heq
        apply hc
        apply Fin.ext
        change c.1 = (b.1 + m - 1) % m
        by_cases hc1 : c.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hc1] at heq
          have : b.1 + m - 1 = c.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
        · have hc_eq : c.1 = m - 1 := by omega
          have hb_eq : b.1 = 0 := by
            rw [hc_eq, show m - 1 + 1 = m by omega, Nat.mod_self] at heq
            exact heq
          rw [hc_eq, hb_eq, zero_add, Nat.mod_eq_of_lt (by omega)]
      simp [fourierShift, Matrix.conjTranspose_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Combine both terms and verify imaginary part is 0
  have hmul : (fourierMatrix m * fourierShiftGen m k) a b =
      (fourierMatrix m * fourierShift m k) a b +
      (fourierMatrix m * (fourierShift m k)ᴴ) a b := by
    rw [fourierShiftGen, Matrix.mul_add, Matrix.add_apply]
  let α : ℝ := Real.pi * ((2 * (a.1 : ℤ) + 2 * k * (b.1 : ℤ) - k : ℤ) : ℝ) / (m : ℝ)
  have hterm1 :
      Complex.exp (2 * Real.pi * Complex.I *
          (((a.1 : ℤ) * ((b.1 : ℤ) + 1) + k * (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ)) *
        star (entryPhase (fourierMatrix m) a b) *
        Complex.exp (-(Complex.I * ((Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ))) =
      Complex.exp ((α : ℂ) * Complex.I) := by
    rw [hstar_phase, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [α]
    push_cast
    ring
  have hterm2 :
      Complex.exp (2 * Real.pi * Complex.I *
          ((((a.1 : ℤ) - k) * ((b.1 : ℤ) - 1) : ℤ) : ℂ) / (m : ℂ)) *
        star (entryPhase (fourierMatrix m) a b) *
        Complex.exp (-(Complex.I * ((Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ))) =
      Complex.exp ((-α : ℂ) * Complex.I) := by
    rw [hstar_phase, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [α]
    push_cast
    ring
  have hfull :
      (fourierMatrix m * fourierShiftGen m k) a b * star (entryPhase (fourierMatrix m) a b) *
        Complex.exp (-(Complex.I * ((Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ))) =
      (((Real.sqrt m)⁻¹ : ℝ) : ℂ) *
        (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp ((-α : ℂ) * Complex.I)) := by
    rw [hmul, hFZ, hFZh]
    have hdist :
        (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I *
              (((a.1 : ℤ) * ((b.1 : ℤ) + 1) + k * (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ)) +
          ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((a.1 : ℤ) - k) * ((b.1 : ℤ) - 1) : ℤ) : ℂ) / (m : ℂ))) *
          star (entryPhase (fourierMatrix m) a b) *
          Complex.exp (-(Complex.I * ((Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ))) =
        ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I *
              (((a.1 : ℤ) * ((b.1 : ℤ) + 1) + k * (b.1 : ℤ) : ℤ) : ℂ) / (m : ℂ)) *
            star (entryPhase (fourierMatrix m) a b) *
            Complex.exp (-(Complex.I * ((Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ))) +
          Complex.exp (2 * Real.pi * Complex.I *
              ((((a.1 : ℤ) - k) * ((b.1 : ℤ) - 1) : ℤ) : ℂ) / (m : ℂ)) *
            star (entryPhase (fourierMatrix m) a b) *
            Complex.exp (-(Complex.I * ((Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ)))) := by
      ring
    rw [hdist, hterm1, hterm2, Complex.ofReal_inv]
  rw [hfull, Complex.im_ofReal_mul, Complex.add_im, Complex.exp_ofReal_mul_I_im,
    show (-α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; rfl, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg, add_neg_cancel, mul_zero]

/-- For every angle `φ` and `m ≥ 1`, there is an integer grid point `k : ℤ` such that
`sin (π k / m + φ)^2 ≤ (π / (2 m))^2`. -/
theorem exists_fourier_grid_sin_sq_le {m : ℕ} (hm : 0 < m) (φ : ℝ) :
    ∃ k : ℤ, Real.sin (Real.pi * (k : ℝ) / (m : ℝ) + φ) ^ 2 ≤ (Real.pi / (2 * (m : ℝ))) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let x : ℝ := -φ * (m : ℝ) / Real.pi
  let k : ℤ := Int.floor (x + 1 / 2)
  refine ⟨k, ?_⟩
  have h1 : (k : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  have habs_kx : |(k : ℝ) - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : Real.pi * (k : ℝ) / (m : ℝ) + φ = (Real.pi / (m : ℝ)) * ((k : ℝ) - x) := by
    simp only [x]
    field_simp [ne_of_gt hm_pos, ne_of_gt hpi_pos]
    ring
  have habs : |Real.pi * (k : ℝ) / (m : ℝ) + φ| ≤ Real.pi / (2 * (m : ℝ)) := by
    rw [hdiff, abs_mul, abs_of_pos (div_pos hpi_pos hm_pos)]
    calc (Real.pi / (m : ℝ)) * |(k : ℝ) - x|
        ≤ (Real.pi / (m : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left habs_kx (le_of_lt (div_pos hpi_pos hm_pos))
      _ = Real.pi / (2 * (m : ℝ)) := by ring
  have hsin_le : |Real.sin (Real.pi * (k : ℝ) / (m : ℝ) + φ)| ≤ Real.pi / (2 * (m : ℝ)) :=
    (Real.abs_sin_le_abs).trans habs
  have hsq := mul_self_le_mul_self (abs_nonneg _) hsin_le
  simpa [sq, abs_mul_abs_self] using hsq

/-- Cyclic Fourier amplification for `0 < p < 2`: every nonflat unitary `U ∈ U(n)` admits an
explicit threshold `M` such that `U ⊗ F_m` is not a local maximizer of `E_p` for every `m ≥ M`. -/
theorem nonflat_fourier_eventually_not_isLocalMax {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hnonflat : ¬ IsFlat U) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ¬ IsLocalMaxOnUnitary p (U ⊗ₖ fourierMatrix m) := by
  by_cases hzero : ∃ a b, U a b = 0
  · refine ⟨1, fun m hm => ?_⟩
    have hm_pos : 0 < m := by omega
    rcases hzero with ⟨a, b, hab⟩
    exact not_isLocalMaxOnUnitary_of_exists_zero hp0 hp2
      (kronecker_mem_unitaryGroup hU (fourierMatrix_mem_unitaryGroup hm_pos))
      ⟨(a, ⟨0, hm_pos⟩), (b, ⟨0, hm_pos⟩), by simp [hab]⟩
  · push Not at hzero
    rcases exists_takagi_hermitianBasis hU with ⟨C, φ, hCherm, hcomp1, hcomp2, halign⟩
    let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ (p - 2)
    let G : ℝ := S - (n : ℝ) * entryEnergy p U
    have hG_pos : 0 < G := strict_gap_pos_of_lt_two hp2 hU hzero hnonflat
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Real.rpow_nonneg (norm_nonneg _) _
    let thresh : ℝ := Real.sqrt ((2 - p) * Real.pi ^ 2 * S / (4 * G))
    refine ⟨max 3 (Nat.floor thresh + 1), fun m hm => ?_⟩
    have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
    have hm_pos : 0 < m := by omega
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_gt : thresh < (m : ℝ) := by
      have h1 : (Nat.floor thresh + 1 : ℕ) ≤ m := le_trans (le_max_right _ _) hm
      have h2 : thresh < (Nat.floor thresh : ℝ) + 1 := Nat.lt_floor_add_one thresh
      have h3 : ((Nat.floor thresh : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hmsq_gt : (2 - p) * Real.pi ^ 2 * S / (4 * G) < (m : ℝ) ^ 2 := by
      have hrad_nonneg : 0 ≤ (2 - p) * Real.pi ^ 2 * S / (4 * G) := by
        have h2p : 0 < 2 - p := by linarith
        positivity
      have hsq : thresh ^ 2 < (m : ℝ) ^ 2 := by
        have ht_nn : 0 ≤ thresh := Real.sqrt_nonneg _
        nlinarith
      rwa [Real.sq_sqrt hrad_nonneg] at hsq
    have hpert : 0 < (1 + (p - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2) * S - (n : ℝ) * entryEnergy p U := by
      have h4m : 0 < 4 * (m : ℝ) ^ 2 := by positivity
      have hmul : (2 - p) * Real.pi ^ 2 * S < 4 * G * (m : ℝ) ^ 2 := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * G)).mp hmsq_gt
        linarith
      have hdiv : (2 - p) * (Real.pi / (2 * (m : ℝ))) ^ 2 * S < G := by
        rw [div_pow, mul_pow]
        have hrew : (2 - p) * (Real.pi ^ 2 / (2 ^ 2 * (m : ℝ) ^ 2)) * S =
            ((2 - p) * Real.pi ^ 2 * S) / (4 * (m : ℝ) ^ 2) := by ring
        rw [hrew, div_lt_iff₀ h4m]
        linarith
      have heq : (1 + (p - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2) * S - (n : ℝ) * entryEnergy p U =
          G - (2 - p) * (Real.pi / (2 * (m : ℝ))) ^ 2 * S := by
        simp only [G]; ring
      linarith
    have hchoose : ∀ γ, ∃ k : ℤ,
        Real.sin (Real.pi * (k : ℝ) / (m : ℝ) + φ γ) ^ 2 ≤ (Real.pi / (2 * (m : ℝ))) ^ 2 :=
      fun γ => exists_fourier_grid_sin_sq_le hm_pos (φ γ)
    choose k hk using hchoose
    let θ : Fin n × Fin n → ℝ := fun γ => Real.pi * (k γ : ℝ) / (m : ℝ)
    have hsum_pos : 0 < ∑ γ, normalizedCurvature p (θ γ) U (C γ) := by
      have hge := sum_normalizedCurvature_takagi_ge_of_lt_two hp2 hzero hcomp1 hcomp2 halign hk
      linarith
    have hex : ∃ γ, 0 < normalizedCurvature p (θ γ) U (C γ) := by
      by_contra hall
      push Not at hall
      have := Finset.sum_nonpos fun γ (_ : γ ∈ Finset.univ) => hall γ
      linarith
    rcases hex with ⟨γ, hQpos⟩
    rcases fourierMatrix_realizesPhase_grid hm3 (k γ) with ⟨D, hDherm, hDne, hDphase⟩
    have hFm_unit := fourierMatrix_mem_unitaryGroup hm_pos
    have hFm_flat := fourierMatrix_isFlat m
    have hcurv : 0 < entryEnergyCurvature p (U ⊗ₖ fourierMatrix m) (C γ ⊗ₖ D) := by
      rw [entryEnergyCurvature_kronecker_of_phase p (θ γ) hFm_unit hFm_flat hDherm hDphase]
      have h1 : 0 < (Fintype.card (Fin m) : ℝ) ^ (1 - p / 2) := by
        rw [Fintype.card_fin]
        exact Real.rpow_pos_of_pos hm_pos_r _
      have h2 : 0 < hsNormSq D := (hsNormSq_pos_iff D).mpr hDne
      positivity
    have hvalid : ∀ x y, (U ⊗ₖ fourierMatrix m) x y ≠ 0 := fun x y => by
      simp [hzero x.1 y.1, hFm_flat.ne_zero x.2 y.2]
    exact not_isLocalMaxOnUnitary_of_curvature_pos hp0
      (isHermitian_kronecker (hCherm γ) hDherm) (Or.inl hvalid) hcurv

/-- Cyclic Fourier amplification for `p > 2`: every nonflat unitary `U ∈ U(n)` admits an
explicit threshold `M` such that `U ⊗ F_m` is not a local minimizer of `E_p` for every `m ≥ M`. -/
theorem nonflat_fourier_eventually_not_isLocalMin {n : ℕ} {p : ℝ} (hp2 : 2 < p)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hnonflat : ¬ IsFlat U) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ¬ IsLocalMinOnUnitary p (U ⊗ₖ fourierMatrix m) := by
  rcases exists_takagi_hermitianBasis hU with ⟨C, φ, hCherm, hcomp1, hcomp2, halign⟩
  let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ (p - 2)
  let G : ℝ := (n : ℝ) * entryEnergy p U - S
  have hG_pos : 0 < G := by
    have hgap := strict_gap_neg_of_two_lt hp2 hU hnonflat
    simp only [G, S]
    linarith
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Real.rpow_nonneg (norm_nonneg _) _
  let thresh : ℝ := Real.sqrt ((p - 2) * Real.pi ^ 2 * S / (4 * G))
  refine ⟨max 3 (Nat.floor thresh + 1), fun m hm => ?_⟩
  have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : 0 < m := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_gt : thresh < (m : ℝ) := by
    have h1 : (Nat.floor thresh + 1 : ℕ) ≤ m := le_trans (le_max_right _ _) hm
    have h2 : thresh < (Nat.floor thresh : ℝ) + 1 := Nat.lt_floor_add_one thresh
    have h3 : ((Nat.floor thresh : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hmsq_gt : (p - 2) * Real.pi ^ 2 * S / (4 * G) < (m : ℝ) ^ 2 := by
    have hrad_nonneg : 0 ≤ (p - 2) * Real.pi ^ 2 * S / (4 * G) := by
      have hp2' : 0 < p - 2 := by linarith
      positivity
    have hsq : thresh ^ 2 < (m : ℝ) ^ 2 := by
      have ht_nn : 0 ≤ thresh := Real.sqrt_nonneg _
      nlinarith
    rwa [Real.sq_sqrt hrad_nonneg] at hsq
  have hpert : (1 + (p - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2) * S - (n : ℝ) * entryEnergy p U < 0 := by
    have h4m : 0 < 4 * (m : ℝ) ^ 2 := by positivity
    have hmul : (p - 2) * Real.pi ^ 2 * S < 4 * G * (m : ℝ) ^ 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * G)).mp hmsq_gt
      linarith
    have hdiv : (p - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2 * S < G := by
      rw [div_pow, mul_pow]
      have hrew : (p - 2) * (Real.pi ^ 2 / (2 ^ 2 * (m : ℝ) ^ 2)) * S =
          ((p - 2) * Real.pi ^ 2 * S) / (4 * (m : ℝ) ^ 2) := by ring
      rw [hrew, div_lt_iff₀ h4m]
      linarith
    have heq : (1 + (p - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2) * S - (n : ℝ) * entryEnergy p U =
        (p - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2 * S - G := by
      simp only [G]; ring
    linarith
  have hchoose : ∀ γ, ∃ k : ℤ,
      Real.sin (Real.pi * (k : ℝ) / (m : ℝ) + φ γ) ^ 2 ≤ (Real.pi / (2 * (m : ℝ))) ^ 2 :=
    fun γ => exists_fourier_grid_sin_sq_le hm_pos (φ γ)
  choose k hk using hchoose
  let θ : Fin n × Fin n → ℝ := fun γ => Real.pi * (k γ : ℝ) / (m : ℝ)
  have hsum_neg : ∑ γ, normalizedCurvature p (θ γ) U (C γ) < 0 := by
    have hle := sum_normalizedCurvature_takagi_le_of_two_lt hp2 hcomp1 hcomp2 halign hk
    linarith
  have hex : ∃ γ, normalizedCurvature p (θ γ) U (C γ) < 0 := by
    by_contra hall
    push Not at hall
    have := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => hall γ
    linarith
  rcases hex with ⟨γ, hQneg⟩
  rcases fourierMatrix_realizesPhase_grid hm3 (k γ) with ⟨D, hDherm, hDne, hDphase⟩
  have hFm_unit := fourierMatrix_mem_unitaryGroup hm_pos
  have hFm_flat := fourierMatrix_isFlat m
  have hcurv : entryEnergyCurvature p (U ⊗ₖ fourierMatrix m) (C γ ⊗ₖ D) < 0 := by
    rw [entryEnergyCurvature_kronecker_of_phase p (θ γ) hFm_unit hFm_flat hDherm hDphase]
    have h1 : 0 < (Fintype.card (Fin m) : ℝ) ^ (1 - p / 2) := by
      rw [Fintype.card_fin]
      exact Real.rpow_pos_of_pos hm_pos_r _
    have h2 : 0 < hsNormSq D := (hsNormSq_pos_iff D).mpr hDne
    exact mul_neg_of_pos_of_neg (mul_pos h1 h2) hQneg
  exact not_isLocalMinOnUnitary_of_curvature_neg (by linarith : 0 < p)
    (isHermitian_kronecker (hCherm γ) hDherm) (Or.inr hp2) hcurv

/-- Explicit `p = 1` Fourier cutoff via Cauchy–Schwarz: if `U ∈ U(n)` (`n ≥ 1`) is zero-free,
`m ≥ 3`, and `(1 - (π / (2 m))^2) * n^3 > (E_1(U))^2`, then `U ⊗ F_m` is not a local maximizer
of `E_1`. -/
theorem fourier_not_isLocalMax_one_of_cutoff {n m : ℕ} (hn : 0 < n) (hm : 3 ≤ m)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hcutoff : (entryEnergy 1 U) ^ 2 < (1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * (n : ℝ) ^ 3) :
    ¬ IsLocalMaxOnUnitary 1 (U ⊗ₖ fourierMatrix m) := by
  have hm_pos : 0 < m := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hzero : ∃ a b, U a b = 0
  · rcases hzero with ⟨a, b, hab⟩
    exact not_isLocalMaxOnUnitary_of_exists_zero (by norm_num) (by norm_num)
      (kronecker_mem_unitaryGroup hU (fourierMatrix_mem_unitaryGroup hm_pos))
      ⟨(a, ⟨0, hm_pos⟩), (b, ⟨0, hm_pos⟩), by simp [hab]⟩
  · push Not at hzero
    rcases exists_takagi_hermitianBasis hU with ⟨C, φ, hCherm, hcomp1, hcomp2, halign⟩
    -- Cauchy-Schwarz: (n^2)^2 ≤ E_1(U) * ∑ ‖U a b‖⁻¹
    have hcs : ((n : ℝ) ^ 2) ^ 2 ≤
        entryEnergy 1 U * (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ ((1 : ℝ) - 2)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun x => Real.sqrt ‖U x.1 x.2‖) (fun x => (Real.sqrt ‖U x.1 x.2‖)⁻¹)
      have hlhs : (∑ x : Fin n × Fin n, Real.sqrt ‖U x.1 x.2‖ * (Real.sqrt ‖U x.1 x.2‖)⁻¹) =
          (n : ℝ) ^ 2 := by
        have h1 : ∀ x : Fin n × Fin n,
            Real.sqrt ‖U x.1 x.2‖ * (Real.sqrt ‖U x.1 x.2‖)⁻¹ = 1 := fun x =>
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr (hzero x.1 x.2)))
        simp [h1, sq]
      have hr1 : (∑ x : Fin n × Fin n, (Real.sqrt ‖U x.1 x.2‖) ^ 2) = entryEnergy 1 U := by
        simp only [Fintype.sum_prod_type, entryEnergy, Real.rpow_one]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Real.sq_sqrt (norm_nonneg _)
      have hr2 : (∑ x : Fin n × Fin n, ((Real.sqrt ‖U x.1 x.2‖)⁻¹) ^ 2) =
          ∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ ((1 : ℝ) - 2) := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [inv_pow, Real.sq_sqrt (norm_nonneg _), show (1 : ℝ) - 2 = -1 by norm_num,
          Real.rpow_neg_one]
      rwa [hlhs, hr1, hr2] at h
    have hE_pos : 0 < entryEnergy 1 U := by
      unfold entryEnergy
      refine Finset.sum_pos (fun a _ => Finset.sum_pos (fun b _ => ?_) ?_) ?_
      · rw [Real.rpow_one]; exact norm_pos_iff.mpr (hzero a b)
      · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    have hcoef_pos : 0 < 1 - (Real.pi / (2 * (m : ℝ))) ^ 2 := by
      have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
      have h1 : Real.pi / (2 * (m : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h0 : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
      nlinarith
    have hpert :
        0 < (1 + ((1 : ℝ) - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2) *
          (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ ((1 : ℝ) - 2)) - (n : ℝ) * entryEnergy 1 U := by
      have hinv : (n : ℝ) ^ 4 / entryEnergy 1 U ≤
          ∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ ((1 : ℝ) - 2) := by
        rw [div_le_iff₀ hE_pos]
        linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
      have hstep : (1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * ((n : ℝ) ^ 4 / entryEnergy 1 U) ≤
          (1 + ((1 : ℝ) - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2) *
            (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ ((1 : ℝ) - 2)) := by
        have h12 : 1 + ((1 : ℝ) - 2) * (Real.pi / (2 * (m : ℝ))) ^ 2 =
            1 - (Real.pi / (2 * (m : ℝ))) ^ 2 := by ring
        rw [h12]
        exact mul_le_mul_of_nonneg_left hinv (le_of_lt hcoef_pos)
      have hstrict : (n : ℝ) * entryEnergy 1 U <
          (1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * ((n : ℝ) ^ 4 / entryEnergy 1 U) := by
        rw [← mul_div_assoc, lt_div_iff₀ hE_pos]
        have hmul := mul_lt_mul_of_pos_left hcutoff hn_pos_r
        linarith [show (n : ℝ) * (entryEnergy 1 U) ^ 2 = (n : ℝ) * entryEnergy 1 U * entryEnergy 1 U by ring,
          show (n : ℝ) * ((1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * (n : ℝ) ^ 3) =
            (1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * (n : ℝ) ^ 4 by ring]
      linarith
    have hchoose : ∀ γ, ∃ k : ℤ,
        Real.sin (Real.pi * (k : ℝ) / (m : ℝ) + φ γ) ^ 2 ≤ (Real.pi / (2 * (m : ℝ))) ^ 2 :=
      fun γ => exists_fourier_grid_sin_sq_le hm_pos (φ γ)
    choose k hk using hchoose
    let θ : Fin n × Fin n → ℝ := fun γ => Real.pi * (k γ : ℝ) / (m : ℝ)
    have hsum_pos : 0 < ∑ γ, normalizedCurvature 1 (θ γ) U (C γ) := by
      have hge := sum_normalizedCurvature_takagi_ge_of_lt_two (by norm_num : (1 : ℝ) < 2)
        hzero hcomp1 hcomp2 halign hk
      linarith
    have hex : ∃ γ, 0 < normalizedCurvature 1 (θ γ) U (C γ) := by
      by_contra hall
      push Not at hall
      have := Finset.sum_nonpos fun γ (_ : γ ∈ Finset.univ) => hall γ
      linarith
    rcases hex with ⟨γ, hQpos⟩
    rcases fourierMatrix_realizesPhase_grid hm (k γ) with ⟨D, hDherm, hDne, hDphase⟩
    have hFm_unit := fourierMatrix_mem_unitaryGroup hm_pos
    have hFm_flat := fourierMatrix_isFlat m
    have hcurv : 0 < entryEnergyCurvature 1 (U ⊗ₖ fourierMatrix m) (C γ ⊗ₖ D) := by
      rw [entryEnergyCurvature_kronecker_of_phase 1 (θ γ) hFm_unit hFm_flat hDherm hDphase]
      have h1 : 0 < (Fintype.card (Fin m) : ℝ) ^ (1 - (1 : ℝ) / 2) := by
        rw [Fintype.card_fin]
        exact Real.rpow_pos_of_pos hm_pos_r _
      have h2 : 0 < hsNormSq D := (hsNormSq_pos_iff D).mpr hDne
      positivity
    have hvalid : ∀ x y, (U ⊗ₖ fourierMatrix m) x y ≠ 0 := fun x y => by
      simp [hzero x.1 y.1, hFm_flat.ne_zero x.2 y.2]
    exact not_isLocalMaxOnUnitary_of_curvature_pos (by norm_num)
      (isHermitian_kronecker (hCherm γ) hDherm) (Or.inl hvalid) hcurv

/-- Explicit order-16 Fourier cutoff: any unitary `U ∈ U(16)` with `E_1(U) < 63.999414` fails to
be a local maximizer of `E_1` after tensoring with `F_m` for every `m ≥ 368`. -/
theorem order16_fourier_cutoff_368 {m : ℕ} (hm : 368 ≤ m)
    {U : Matrix (Fin 16) (Fin 16) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 16) ℂ)
    (hE : entryEnergy 1 U < (63999414 : ℝ) / 1000000) :
    ¬ IsLocalMaxOnUnitary 1 (U ⊗ₖ fourierMatrix m) := by
  have hm3 : 3 ≤ m := by omega
  have hm_ge : (368 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi : Real.pi < (31416 : ℝ) / 10000 := by
    have := Real.pi_lt_d4
    norm_num at this ⊢
    exact this
  have hratio : Real.pi / (2 * (m : ℝ)) < (31416 : ℝ) / (10000 * (2 * 368)) := by
    have h1 : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / (2 * 368) :=
      div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
    have h2 : Real.pi / (2 * 368) < ((31416 : ℝ) / 10000) / (2 * 368) :=
      div_lt_div_of_pos_right hpi (by norm_num)
    linarith [show ((31416 : ℝ) / 10000) / (2 * 368) = (31416 : ℝ) / (10000 * (2 * 368)) by ring]
  have hratio_sq : (Real.pi / (2 * (m : ℝ))) ^ 2 < ((31416 : ℝ) / (10000 * (2 * 368))) ^ 2 := by
    have h0 : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
    nlinarith
  have hE_nonneg : 0 ≤ entryEnergy 1 U :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Real.rpow_nonneg (norm_nonneg _) _
  have hEsq : (entryEnergy 1 U) ^ 2 < ((63999414 : ℝ) / 1000000) ^ 2 := by
    nlinarith
  have hnum : ((63999414 : ℝ) / 1000000) ^ 2 <
      (1 - ((31416 : ℝ) / (10000 * (2 * 368))) ^ 2) * (16 : ℝ) ^ 3 := by
    norm_num
  have hcut : (entryEnergy 1 U) ^ 2 < (1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * (16 : ℝ) ^ 3 := by
    have : (1 - ((31416 : ℝ) / (10000 * (2 * 368))) ^ 2) * (16 : ℝ) ^ 3 <
        (1 - (Real.pi / (2 * (m : ℝ))) ^ 2) * (16 : ℝ) ^ 3 := by
      nlinarith
    linarith
  exact fourier_not_isLocalMax_one_of_cutoff (by decide) hm3 hU (by simpa using hcut)

end CyclicFourier

/-! ## Real flat orthogonal factors: exact `E_1` Hessian splitting and inertia -/

section RealFlatFactors

/-- Real subspace of Hermitian matrices over `ℂ` indexed by `ι`. -/
def hermitianSubmodule (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {B | B.IsHermitian}
  add_mem' {A B} hA hB := Matrix.IsHermitian.add hA hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r {A} hA := by
    change ((r • A) : Matrix ι ι ℂ).IsHermitian
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def]
    have hAij : star (A j i) = A i j := congrFun (congrFun hA.eq i) j
    rw [hAij]

/-- Real linear equivalence identifying `hermitianSubmodule (Fin n)` with `Fin n × Fin n → ℝ`
via the orthonormal Hermitian basis `hermitianBasis n`. -/
noncomputable def hermitianSubmoduleEquiv (n : ℕ) :
    (Fin n × Fin n → ℝ) ≃ₗ[ℝ] hermitianSubmodule (Fin n) where
  toFun f :=
    ⟨∑ α : Fin n × Fin n, (f α : ℂ) • hermitianBasis n α, by
      refine Submodule.sum_mem (hermitianSubmodule (Fin n)) fun α _ => ?_
      have h : (f α : ℂ) • hermitianBasis n α = f α • hermitianBasis n α := by
        ext i j; simp [Complex.real_smul]
      rw [h]
      exact (hermitianSubmodule (Fin n)).smul_mem (f α) (hermitianBasis_isHermitian n α)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, mul_smul, ← Finset.smul_sum]
    ext i j
    simp [Complex.real_smul]
  invFun M := fun α => (hsInner (hermitianBasis n α) M.1).re
  left_inv f := by
    funext α
    dsimp only
    rw [hsInner_sum_right]
    have hterm : ∀ β : Fin n × Fin n,
        hsInner (hermitianBasis n α) ((f β : ℂ) • hermitianBasis n β) =
          if α = β then (f α : ℂ) else 0 := by
      intro β
      rw [hsInner_smul_right, hsInner_hermitianBasis]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_re]
  right_inv M := by
    apply Subtype.ext
    exact (hermitianBasis_expand_real M.2).symm

theorem finrank_hermitianSubmodule (n : ℕ) :
    Module.finrank ℝ (hermitianSubmodule (Fin n)) = n ^ 2 := by
  rw [← (hermitianSubmoduleEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, sq]

instance finiteDimensional_hermitianSubmodule (n : ℕ) :
    Module.Finite ℝ (hermitianSubmodule (Fin n)) :=
  Module.Finite.equiv (hermitianSubmoduleEquiv n)

/-- Coefficient matrix `C_α` in the Kronecker expansion `B = ∑ α, C_α ⊗ hermitianBasis m α`. -/
noncomputable def kroneckerCoeff {n : ℕ} (m : ℕ)
    (B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) (α : Fin m × Fin m) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b =>
    ∑ k : Fin m, ∑ l : Fin m, star (hermitianBasis m α k l) * B (a, k) (b, l)

theorem kroneckerCoeff_isHermitian {n m : ℕ}
    {B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hB : B.IsHermitian) (α : Fin m × Fin m) :
    (kroneckerCoeff m B α).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, kroneckerCoeff, Matrix.of_apply, star_sum, star_mul',
    star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hE : hermitianBasis m α l k = star (hermitianBasis m α k l) :=
    (congrFun (congrFun (hermitianBasis_isHermitian m α).eq l) k).symm
  have hBij : star (B (b, l) (a, k)) = B (a, k) (b, l) :=
    congrFun (congrFun hB.eq (a, k)) (b, l)
  rw [hE, hBij]

theorem kroneckerCoeff_expand {n m : ℕ} (B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    B = ∑ α : Fin m × Fin m, kroneckerCoeff m B α ⊗ₖ hermitianBasis m α := by
  ext ⟨a, k⟩ ⟨b, l⟩
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r s => B (a, r) (b, s)
  have hM := congrFun (congrFun (hermitianBasis_expand m M) k) l
  simpa [M, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply, kroneckerCoeff,
    hsInner_eq_sum] using hM

theorem kroneckerCoeff_sum_kronecker {n m : ℕ}
    (F : Fin m × Fin m → Matrix (Fin n) (Fin n) ℂ) (α : Fin m × Fin m) :
    kroneckerCoeff m (∑ β : Fin m × Fin m, F β ⊗ₖ hermitianBasis m β) α = F α := by
  ext a b
  simp only [kroneckerCoeff, Matrix.of_apply, Matrix.sum_apply, Matrix.kronecker_apply]
  calc ∑ k : Fin m, ∑ l : Fin m,
          star (hermitianBasis m α k l) * ∑ β, F β a b * hermitianBasis m β k l
      = ∑ k : Fin m, ∑ l : Fin m, ∑ β,
          F β a b * (star (hermitianBasis m α k l) * hermitianBasis m β k l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ β, F β a b * hsInner (hermitianBasis m α) (hermitianBasis m β) := by
        calc ∑ k : Fin m, ∑ l : Fin m, ∑ β,
                F β a b * (star (hermitianBasis m α k l) * hermitianBasis m β k l)
            = ∑ k : Fin m, ∑ β, ∑ l : Fin m,
                F β a b * (star (hermitianBasis m α k l) * hermitianBasis m β k l) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ β, ∑ k : Fin m, ∑ l : Fin m,
                F β a b * (star (hermitianBasis m α k l) * hermitianBasis m β k l) :=
              Finset.sum_comm
          _ = ∑ β, F β a b * hsInner (hermitianBasis m α) (hermitianBasis m β) := by
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [hsInner_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
    _ = F α a b := by
        simp [hsInner_hermitianBasis]

/-- Real linear equivalence expanding Hermitian matrices on `Fin n × Fin m` in the Kronecker
basis `{hermitianBasis m α}`. -/
noncomputable def hermitianKroneckerEquiv (n m : ℕ) :
    (Fin m × Fin m → hermitianSubmodule (Fin n)) ≃ₗ[ℝ] hermitianSubmodule (Fin n × Fin m) where
  toFun F :=
    ⟨∑ α : Fin m × Fin m, (F α).1 ⊗ₖ hermitianBasis m α,
      Submodule.sum_mem (hermitianSubmodule (Fin n × Fin m)) fun α _ =>
        isHermitian_kronecker (F α).2 (hermitianBasis_isHermitian m α)⟩
  map_add' F G := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    ext ⟨a, k⟩ ⟨b, l⟩
    simp [add_mul]
  map_smul' r F := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    ext ⟨a, k⟩ ⟨b, l⟩
    simp [Complex.real_smul, mul_assoc]
  invFun B := fun α => ⟨kroneckerCoeff m B.1 α, kroneckerCoeff_isHermitian B.2 α⟩
  left_inv F := by
    funext α
    apply Subtype.ext
    exact kroneckerCoeff_sum_kronecker (fun β => (F β).1) α
  right_inv B := by
    apply Subtype.ext
    exact (kroneckerCoeff_expand B.1).symm

private lemma hermitianBasis_trace (m : ℕ) (α : Fin m × Fin m) :
    Matrix.trace (hermitianBasis m α) = if α.1 = α.2 then 1 else 0 := by
  rw [Matrix.trace]
  by_cases h : α.1 = α.2
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single α.2]
    · simp [hermitianBasis, h]
    · intro k _ hk; simp [hermitianBasis, h, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.diag_apply, hermitianBasis, Matrix.of_apply, h, ↓reduceIte]
    split_ifs with hlt h1 h2 h3
    · exfalso
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · exact h (h1a.symm.trans h1b)
      · exact h (h1b.symm.trans h1a)
    · rfl
    · exfalso; exact h (h2.2.symm.trans h2.1)
    · exfalso; exact h (h3.1.symm.trans h3.2)
    · rfl

private lemma flat_unitary_entryPhase_eq {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hHflat : IsFlat H) (k l : Fin m) :
    entryPhase H k l = ((Real.sqrt m : ℝ) : ℂ) * H k l := by
  have hne := hHflat.ne_zero k l
  rw [entryPhase_apply_of_ne_zero hne, hHflat k l, Fintype.card_fin, Complex.ofReal_inv,
    div_inv_eq_mul, mul_comm]

private lemma flat_unitary_sum_star_entryPhase_mul {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H ∈ Matrix.unitaryGroup (Fin m) ℂ) (hHflat : IsFlat H) (A : Matrix (Fin m) (Fin m) ℂ) :
    ∑ k : Fin m, ∑ l : Fin m, star (entryPhase H k l) * (H * A) k l =
      ((Real.sqrt m : ℝ) : ℂ) * Matrix.trace A := by
  have hstar : ∀ k l, star (entryPhase H k l) = ((Real.sqrt m : ℝ) : ℂ) * star (H k l) := by
    intro k l
    rw [flat_unitary_entryPhase_eq hHflat k l, star_mul', Complex.star_def, Complex.conj_ofReal]
  simp_rw [hstar, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← hsInner_eq_sum]
  rw [show hsInner H (H * A) = hsInner (H * (1 : Matrix (Fin m) (Fin m) ℂ)) (H * A) by simp]
  rw [hsInner_mul_left_unitary hH]
  simp [hsInner]

/-- Exact `E_1` first-variation splitting for any zero-free `U ∈ U(n)` and any flat unitary
`H ∈ U(m)`: only the diagonal Hermitian blocks `C (k, k)` contribute. -/
theorem flat_entryEnergyFirstDeriv_one_eq {n m : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hUnz : ∀ a b, U a b ≠ 0)
    (hH : H ∈ Matrix.unitaryGroup (Fin m) ℂ) (hHflat : IsFlat H)
    (B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    entryEnergyFirstDeriv 1 (U ⊗ₖ H) B =
      Real.sqrt m * ∑ k : Fin m, entryEnergyFirstDeriv 1 U (kroneckerCoeff m B (k, k)) := by
  have hW_nz : ∀ x y, (U ⊗ₖ H) x y ≠ 0 := fun x y => by
    simp [hUnz x.1 y.1, hHflat.ne_zero x.2 y.2]
  have hD1_eq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (W M : Matrix ι ι ℂ),
      (∀ i j, W i j ≠ 0) →
      entryEnergyFirstDeriv 1 W M =
        ∑ i, ∑ j, (star (entryPhase W i j) * (Complex.I * (W * M) i j)).re := by
    intro ι _ _ W M hWnz
    unfold entryEnergyFirstDeriv
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hpow : ‖W i j‖ ^ ((1 : ℝ) - 2) = ‖W i j‖⁻¹ := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have hph : star (entryPhase W i j) = (‖W i j‖⁻¹ : ℝ) * star (W i j) := by
      rw [entryPhase_apply_of_ne_zero (hWnz i j), star_div₀, Complex.star_def, Complex.conj_ofReal,
        div_eq_inv_mul, ← Complex.ofReal_inv]
    rw [hpow, hph, mul_assoc, Complex.re_ofReal_mul]
    simp [Matrix.smul_apply, smul_eq_mul]
  rw [hD1_eq (U ⊗ₖ H) B hW_nz]
  simp_rw [hD1_eq U _ hUnz]
  have hWB : (U ⊗ₖ H) * B =
      ∑ α : Fin m × Fin m, (U * kroneckerCoeff m B α) ⊗ₖ (H * hermitianBasis m α) := by
    conv_lhs => rw [kroneckerCoeff_expand B]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun α _ => kronecker_mul_kronecker _ _ _ _
  conv_lhs =>
    simp only [Fintype.sum_prod_type]
    simp only [entryPhase_kronecker, star_mul', hWB, Matrix.sum_apply, Matrix.kronecker_apply]
  have hre :
      (∑ a : Fin n, ∑ k : Fin m, ∑ b : Fin n, ∑ l : Fin m,
          (star (entryPhase U a b) * star (entryPhase H k l) *
            (Complex.I * ∑ α, (U * kroneckerCoeff m B α) a b * (H * hermitianBasis m α) k l)).re) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ α : Fin m × Fin m,
          ((star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B α) a b)) *
            ∑ k : Fin m, ∑ l : Fin m,
              star (entryPhase H k l) * (H * hermitianBasis m α) k l).re) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [← Complex.re_sum]
    congr 1
    calc ∑ k : Fin m, ∑ l : Fin m,
            star (entryPhase U a b) * star (entryPhase H k l) *
              (Complex.I * ∑ α, (U * kroneckerCoeff m B α) a b * (H * hermitianBasis m α) k l)
        = ∑ k : Fin m, ∑ l : Fin m, ∑ α : Fin m × Fin m,
            (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B α) a b)) *
              (star (entryPhase H k l) * (H * hermitianBasis m α) k l) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α : Fin m × Fin m,
            (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B α) a b)) *
              ∑ k : Fin m, ∑ l : Fin m, star (entryPhase H k l) * (H * hermitianBasis m α) k l := by
          trans ∑ k : Fin m, ∑ α : Fin m × Fin m, ∑ l : Fin m,
            (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B α) a b)) *
              (star (entryPhase H k l) * (H * hermitianBasis m α) k l)
          · exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
  rw [hre]
  simp_rw [flat_unitary_sum_star_entryPhase_mul hH hHflat, hermitianBasis_trace]
  have hdiag : ∀ a b : Fin n,
      (∑ α : Fin m × Fin m,
          (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B α) a b) *
            (((Real.sqrt m : ℝ) : ℂ) * if α.1 = α.2 then 1 else 0)).re) =
      Real.sqrt m * ∑ k : Fin m,
          (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B (k, k)) a b)).re := by
    intro a b
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
      rw [mul_comm _ ((Real.sqrt m : ℝ) : ℂ), Complex.re_ofReal_mul]
    · intro l _ hlk
      have hkl : k ≠ l := Ne.symm hlk
      simp [hkl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hdiag, ← Finset.mul_sum]
  congr 1
  calc ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin m,
          (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B (k, k)) a b)).re
      = ∑ a : Fin n, ∑ k : Fin m, ∑ b : Fin n,
          (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B (k, k)) a b)).re :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n,
          (star (entryPhase U a b) * (Complex.I * (U * kroneckerCoeff m B (k, k)) a b)).re :=
        Finset.sum_comm

/-- Exact `E_1` Hessian splitting for any zero-free `U ∈ U(n)` and any real flat orthogonal matrix
`H ∈ O(m)`: the full second variation decouples cleanly into `m(m+1)/2` copies of `Q_{1, 0}` and
`m(m-1)/2` copies of `Q_{1, π/2}`. -/
theorem realFlat_entryEnergyCurvature_one_eq {n m : ℕ} (hm : 0 < m)
    {U : Matrix (Fin n) (Fin n) ℂ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hUnz : ∀ a b, U a b ≠ 0)
    (hH : H ∈ Matrix.unitaryGroup (Fin m) ℂ) (hHflat : IsFlat H)
    (hHreal : ∀ k l, (H k l).im = 0)
    (B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    entryEnergyCurvature 1 (U ⊗ₖ H) B =
      Real.sqrt m *
        ((∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2),
            normalizedCurvature 1 0 U (kroneckerCoeff m B α)) +
         (∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1),
            normalizedCurvature 1 (Real.pi / 2) U (kroneckerCoeff m B α))) := by
  let C := kroneckerCoeff m B
  have hW_nz : ∀ x y, (U ⊗ₖ H) x y ≠ 0 := fun x y => by
    simp [hUnz x.1 y.1, hHflat.ne_zero x.2 y.2]
  have hcurv_eq : entryEnergyCurvature 1 (U ⊗ₖ H) B = normalizedCurvature 1 0 (U ⊗ₖ H) B := by
    unfold entryEnergyCurvature normalizedCurvature
    simp
  rw [hcurv_eq, normalizedCurvature_one_eq 0 hW_nz]
  -- Define auxiliary vectors v_α and real projections g_α
  let v : Fin m × Fin m → Fin m → Fin m → ℂ := fun α k l =>
    (H * hermitianBasis m α) k l * star (entryPhase H k l)
  have hphase_real : ∀ k l, (entryPhase H k l).im = 0 := by
    intro k l
    rw [flat_unitary_entryPhase_eq hHflat k l, Complex.im_ofReal_mul, hHreal k l, mul_zero]
  have hv_im_zero : ∀ {α : Fin m × Fin m}, α.1 ≤ α.2 → ∀ k l, (v α k l).im = 0 := by
    intro α hle k l
    have hHE_im : ((H * hermitianBasis m α) k l).im = 0 := by
      rw [Matrix.mul_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Complex.mul_im, hHreal k r, hermitianBasis_im_eq_zero_of_le m hle r l]
      ring
    simp only [v, Complex.mul_im, Complex.star_def, Complex.conj_im, hHE_im, hphase_real k l]
    ring
  have hv_re_zero : ∀ {α : Fin m × Fin m}, α.2 < α.1 → ∀ k l, (v α k l).re = 0 := by
    intro α hgt k l
    have hHE_re : ((H * hermitianBasis m α) k l).re = 0 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Complex.mul_re, hHreal k r, hermitianBasis_re_eq_zero_of_gt m hgt r l]
      ring
    simp only [v, Complex.mul_re, Complex.star_def, Complex.conj_im, hHE_re, hphase_real k l]
    ring
  have hv_orth : ∀ α β : Fin m × Fin m,
      ∑ k : Fin m, ∑ l : Fin m, star (v α k l) * v β k l = if α = β then 1 else 0 := by
    intro α β
    have hterm : ∀ k l, star (v α k l) * v β k l =
        star ((H * hermitianBasis m α) k l) * (H * hermitianBasis m β) k l := by
      intro k l
      have hph1 : entryPhase H k l * star (entryPhase H k l) = 1 := by
        rw [complex_mul_star_eq_norm_sq, norm_entryPhase_of_ne_zero (hHflat.ne_zero k l)]
        norm_num
      simp only [v, star_mul', star_star]
      calc star ((H * hermitianBasis m α) k l) * entryPhase H k l *
              ((H * hermitianBasis m β) k l * star (entryPhase H k l))
          = star ((H * hermitianBasis m α) k l) * (H * hermitianBasis m β) k l *
              (entryPhase H k l * star (entryPhase H k l)) := by ring
        _ = star ((H * hermitianBasis m α) k l) * (H * hermitianBasis m β) k l := by
            rw [hph1, mul_one]
    simp_rw [hterm]
    rw [← hsInner_eq_sum, hsInner_mul_left_unitary hH, hsInner_hermitianBasis]
  let g : Fin m × Fin m → Fin m → Fin m → ℝ := fun α k l =>
    if α.1 ≤ α.2 then (v α k l).re else (v α k l).im
  have hg_orth : ∀ α β : Fin m × Fin m,
      ∑ k : Fin m, ∑ l : Fin m, g α k l * g β k l = if α = β then 1 else 0 := by
    intro α β
    have h := hv_orth α β
    by_cases hα : α.1 ≤ α.2 <;> by_cases hβ : β.1 ≤ β.2
    · have hre := congrArg Complex.re h
      rw [Complex.re_sum] at hre
      simp_rw [Complex.re_sum] at hre
      have ht : ∀ k l, (star (v α k l) * v β k l).re = g α k l * g β k l := fun k l => by
        simp [g, hα, hβ, Complex.mul_re, hv_im_zero hα k l, hv_im_zero hβ k l]
      simp_rw [ht] at hre
      rw [hre]
      split_ifs <;> simp
    · have hβgt : β.2 < β.1 := not_le.mp hβ
      have hne : α ≠ β := fun heq => hβ (heq ▸ hα)
      have him := congrArg Complex.im h
      rw [Complex.im_sum] at him
      simp_rw [Complex.im_sum] at him
      have ht : ∀ k l, (star (v α k l) * v β k l).im = g α k l * g β k l := fun k l => by
        simp [g, hα, hβ, Complex.mul_im, hv_im_zero hα k l, hv_re_zero hβgt k l]
      simp_rw [ht] at him
      simpa [hne] using him
    · have hαgt : α.2 < α.1 := not_le.mp hα
      have hne : α ≠ β := fun heq => hα (heq.symm ▸ hβ)
      have him := congrArg Complex.im h
      rw [Complex.im_sum] at him
      simp_rw [Complex.im_sum] at him
      have ht : ∀ k l, (star (v α k l) * v β k l).im = -(g α k l * g β k l) := fun k l => by
        simp [g, hα, hβ, Complex.mul_im, hv_re_zero hαgt k l, hv_im_zero hβ k l]
      simp_rw [ht, Finset.sum_neg_distrib] at him
      simp only [hne, ↓reduceIte, Complex.zero_im] at him
      simp only [hne, ↓reduceIte]
      linarith
    · have hαgt : α.2 < α.1 := not_le.mp hα
      have hβgt : β.2 < β.1 := not_le.mp hβ
      have hre := congrArg Complex.re h
      rw [Complex.re_sum] at hre
      simp_rw [Complex.re_sum] at hre
      have ht : ∀ k l, (star (v α k l) * v β k l).re = g α k l * g β k l := fun k l => by
        simp [g, hα, hβ, Complex.mul_re, hv_re_zero hαgt k l, hv_re_zero hβgt k l]
      simp_rw [ht] at hre
      rw [hre]
      split_ifs <;> simp
  -- Step 1: Simplify the first sum (the squared real-part sum)
  let f : Fin m × Fin m → Fin n → Fin n → ℝ := fun α a b =>
    if α.1 ≤ α.2 then ((U * C α) a b * star (entryPhase U a b)).re
    else -((U * C α) a b * star (entryPhase U a b)).im
  have hWB : (U ⊗ₖ H) * B =
      ∑ α : Fin m × Fin m, (U * C α) ⊗ₖ (H * hermitianBasis m α) := by
    conv_lhs => rw [kroneckerCoeff_expand B]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun α _ => kronecker_mul_kronecker _ _ _ _
  have hre_entry : ∀ a b k l,
      (Complex.exp (Complex.I * (0 : ℂ)) * ((U ⊗ₖ H) * B) (a, k) (b, l) *
        star (entryPhase (U ⊗ₖ H) (a, k) (b, l))).re =
      ∑ α : Fin m × Fin m, f α a b * g α k l := by
    intro a b k l
    simp only [mul_zero, Complex.exp_zero, one_mul, hWB, Matrix.sum_apply, Matrix.kronecker_apply,
      entryPhase_kronecker, star_mul', Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod :
        (U * C α) a b * (H * hermitianBasis m α) k l *
            (star (entryPhase U a b) * star (entryPhase H k l)) =
          ((U * C α) a b * star (entryPhase U a b)) * v α k l := by
      simp only [v]; ring
    rw [hprod, Complex.mul_re]
    by_cases hα : α.1 ≤ α.2
    · simp [f, g, hα, hv_im_zero hα k l]
    · have hgt : α.2 < α.1 := not_le.mp hα
      simp [f, g, hα, hv_re_zero hgt k l]
      ring
  have hfirst :
      (∑ x : Fin n × Fin m, ∑ y : Fin n × Fin m,
          (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * ((U ⊗ₖ H) * B) x y *
            star (entryPhase (U ⊗ₖ H) x y)).re ^ 2 / ‖(U ⊗ₖ H) x y‖) =
      Real.sqrt m * ∑ α : Fin m × Fin m, ∑ a : Fin n, ∑ b : Fin n, f α a b ^ 2 / ‖U a b‖ := by
    conv_lhs => simp only [Fintype.sum_prod_type]
    have hnorm : ∀ a b k l, ‖(U ⊗ₖ H) (a, k) (b, l)‖ = ‖U a b‖ * (Real.sqrt m)⁻¹ := by
      intro a b k l
      simp [hHflat k l]
    simp_rw [Complex.ofReal_zero, hre_entry, hnorm]
    have hsum_kl : ∀ a b : Fin n,
        ∑ k : Fin m, ∑ l : Fin m, (∑ α : Fin m × Fin m, f α a b * g α k l) ^ 2 =
          ∑ α : Fin m × Fin m, f α a b ^ 2 := by
      intro a b
      calc ∑ k : Fin m, ∑ l : Fin m, (∑ α : Fin m × Fin m, f α a b * g α k l) ^ 2
          = ∑ k : Fin m, ∑ l : Fin m, ∑ α, ∑ β, (f α a b * f β a b) * (g α k l * g β k l) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        _ = ∑ α, ∑ β, (f α a b * f β a b) * ∑ k : Fin m, ∑ l : Fin m, g α k l * g β k l := by
            calc ∑ k : Fin m, ∑ l : Fin m, ∑ α, ∑ β, (f α a b * f β a b) * (g α k l * g β k l)
                = ∑ k : Fin m, ∑ α, ∑ l : Fin m, ∑ β, (f α a b * f β a b) * (g α k l * g β k l) :=
                  Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ α, ∑ k : Fin m, ∑ l : Fin m, ∑ β, (f α a b * f β a b) * (g α k l * g β k l) :=
                  Finset.sum_comm
              _ = ∑ α, ∑ k : Fin m, ∑ β, ∑ l : Fin m, (f α a b * f β a b) * (g α k l * g β k l) :=
                  Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ α, ∑ β, ∑ k : Fin m, ∑ l : Fin m, (f α a b * f β a b) * (g α k l * g β k l) :=
                  Finset.sum_congr rfl fun α _ => Finset.sum_comm
              _ = ∑ α, ∑ β, (f α a b * f β a b) * ∑ k : Fin m, ∑ l : Fin m, g α k l * g β k l := by
                  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
        _ = ∑ α, f α a b ^ 2 := by
            refine Finset.sum_congr rfl fun α _ => ?_
            simp [hg_orth, sq]
    calc ∑ a : Fin n, ∑ k : Fin m, ∑ b : Fin n, ∑ l : Fin m,
            (∑ α, f α a b * g α k l) ^ 2 / (‖U a b‖ * (Real.sqrt m)⁻¹)
        = ∑ a : Fin n, ∑ b : Fin n,
            (Real.sqrt m / ‖U a b‖) *
              ∑ k : Fin m, ∑ l : Fin m, (∑ α, f α a b * g α k l) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hsqrt_ne : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm)
          field_simp [hsqrt_ne, norm_ne_zero_iff.mpr (hUnz a b)]
      _ = ∑ a : Fin n, ∑ b : Fin n, Real.sqrt m * ∑ α, f α a b ^ 2 / ‖U a b‖ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hsum_kl a b, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = Real.sqrt m * ∑ α, ∑ a : Fin n, ∑ b : Fin n, f α a b ^ 2 / ‖U a b‖ := by
          simp_rw [← Finset.mul_sum]
          congr 1
          calc ∑ a : Fin n, ∑ b : Fin n, ∑ α : Fin m × Fin m, f α a b ^ 2 / ‖U a b‖
              = ∑ a : Fin n, ∑ α : Fin m × Fin m, ∑ b : Fin n, f α a b ^ 2 / ‖U a b‖ :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ α : Fin m × Fin m, ∑ a : Fin n, ∑ b : Fin n, f α a b ^ 2 / ‖U a b‖ :=
                Finset.sum_comm
  -- Step 2: Simplify the second sum (the acceleration term)
  have hWBB : (U ⊗ₖ H) * (B * B) =
      ∑ α : Fin m × Fin m, ∑ β : Fin m × Fin m,
        (U * (C α * C β)) ⊗ₖ (H * (hermitianBasis m α * hermitianBasis m β)) := by
    have hBB : B * B =
        ∑ α : Fin m × Fin m, ∑ β : Fin m × Fin m,
          (C α * C β) ⊗ₖ (hermitianBasis m α * hermitianBasis m β) := by
      conv_lhs => rw [kroneckerCoeff_expand B]
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun β _ => kronecker_mul_kronecker _ _ _ _
    rw [hBB, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun β _ => kronecker_mul_kronecker _ _ _ _
  have hsecond :
      (∑ x : Fin n × Fin m, ∑ y : Fin n × Fin m,
          (star (entryPhase (U ⊗ₖ H) x y) * ((U ⊗ₖ H) * (B * B)) x y).re) =
      Real.sqrt m * ∑ α : Fin m × Fin m, ∑ a : Fin n, ∑ b : Fin n,
        (star (entryPhase U a b) * (U * (C α * C α)) a b).re := by
    conv_lhs =>
      simp only [Fintype.sum_prod_type]
      simp only [entryPhase_kronecker, star_mul', hWBB, Matrix.sum_apply,
        Matrix.kronecker_apply]
    have hinner : ∀ a b : Fin n,
        (∑ k : Fin m, ∑ l : Fin m,
            (star (entryPhase U a b) * star (entryPhase H k l) *
              ∑ α, ∑ β, (U * (C α * C β)) a b *
                (H * (hermitianBasis m α * hermitianBasis m β)) k l).re) =
        Real.sqrt m * ∑ α : Fin m × Fin m,
            (star (entryPhase U a b) * (U * (C α * C α)) a b).re := by
      intro a b
      simp_rw [← Complex.re_sum]
      have hsum_c :
          (∑ k : Fin m, ∑ l : Fin m,
              star (entryPhase U a b) * star (entryPhase H k l) *
                ∑ α, ∑ β, (U * (C α * C β)) a b *
                  (H * (hermitianBasis m α * hermitianBasis m β)) k l) =
          ((Real.sqrt m : ℝ) : ℂ) * ∑ α : Fin m × Fin m,
              star (entryPhase U a b) * (U * (C α * C α)) a b := by
        calc ∑ k : Fin m, ∑ l : Fin m,
                star (entryPhase U a b) * star (entryPhase H k l) *
                  ∑ α, ∑ β, (U * (C α * C β)) a b *
                    (H * (hermitianBasis m α * hermitianBasis m β)) k l
            = ∑ k : Fin m, ∑ l : Fin m, ∑ α, ∑ β,
                (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                  (star (entryPhase H k l) *
                    (H * (hermitianBasis m α * hermitianBasis m β)) k l) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => by ring
          _ = ∑ α, ∑ β, (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                ∑ k : Fin m, ∑ l : Fin m,
                  star (entryPhase H k l) *
                    (H * (hermitianBasis m α * hermitianBasis m β)) k l := by
              calc ∑ k : Fin m, ∑ l : Fin m, ∑ α, ∑ β,
                      (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                        (star (entryPhase H k l) *
                          (H * (hermitianBasis m α * hermitianBasis m β)) k l)
                  = ∑ k : Fin m, ∑ α, ∑ l : Fin m, ∑ β,
                      (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                        (star (entryPhase H k l) *
                          (H * (hermitianBasis m α * hermitianBasis m β)) k l) :=
                    Finset.sum_congr rfl fun k _ => Finset.sum_comm
                _ = ∑ α, ∑ k : Fin m, ∑ l : Fin m, ∑ β,
                      (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                        (star (entryPhase H k l) *
                          (H * (hermitianBasis m α * hermitianBasis m β)) k l) :=
                    Finset.sum_comm
                _ = ∑ α, ∑ k : Fin m, ∑ β, ∑ l : Fin m,
                      (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                        (star (entryPhase H k l) *
                          (H * (hermitianBasis m α * hermitianBasis m β)) k l) :=
                    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
                _ = ∑ α, ∑ β, ∑ k : Fin m, ∑ l : Fin m,
                      (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                        (star (entryPhase H k l) *
                          (H * (hermitianBasis m α * hermitianBasis m β)) k l) :=
                    Finset.sum_congr rfl fun α _ => Finset.sum_comm
                _ = ∑ α, ∑ β, (star (entryPhase U a b) * (U * (C α * C β)) a b) *
                      ∑ k : Fin m, ∑ l : Fin m,
                        star (entryPhase H k l) *
                          (H * (hermitianBasis m α * hermitianBasis m β)) k l := by
                    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
          _ = ((Real.sqrt m : ℝ) : ℂ) * ∑ α, star (entryPhase U a b) * (U * (C α * C α)) a b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              have htr : ∀ β,
                  Matrix.trace (hermitianBasis m α * hermitianBasis m β) =
                    if α = β then 1 else 0 := fun β => by
                rw [← hsInner_hermitianBasis m α β, hsInner, (hermitianBasis_isHermitian m α).eq]
              simp_rw [flat_unitary_sum_star_entryPhase_mul hH hHflat, htr]
              simp [mul_comm]
      rw [hsum_c, Complex.re_ofReal_mul, Complex.re_sum]
    calc ∑ a : Fin n, ∑ k : Fin m, ∑ b : Fin n, ∑ l : Fin m,
            (star (entryPhase U a b) * star (entryPhase H k l) *
              ∑ α, ∑ β, (U * (C α * C β)) a b *
                (H * (hermitianBasis m α * hermitianBasis m β)) k l).re
        = ∑ a : Fin n, ∑ b : Fin n, Real.sqrt m * ∑ α,
            (star (entryPhase U a b) * (U * (C α * C α)) a b).re := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => hinner a b
      _ = Real.sqrt m * ∑ α, ∑ a : Fin n, ∑ b : Fin n,
            (star (entryPhase U a b) * (U * (C α * C α)) a b).re := by
          simp_rw [← Finset.mul_sum]
          congr 1
          calc ∑ a : Fin n, ∑ b : Fin n, ∑ α : Fin m × Fin m,
                  (star (entryPhase U a b) * (U * (C α * C α)) a b).re
              = ∑ a : Fin n, ∑ α : Fin m × Fin m, ∑ b : Fin n,
                  (star (entryPhase U a b) * (U * (C α * C α)) a b).re :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ α : Fin m × Fin m, ∑ a : Fin n, ∑ b : Fin n,
                  (star (entryPhase U a b) * (U * (C α * C α)) a b).re :=
                Finset.sum_comm
  -- Combine Step 1 and Step 2 and match normalizedCurvature 1 0 / normalizedCurvature 1 (π/2)
  rw [hfirst, hsecond, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have hterm_Q : ∀ α : Fin m × Fin m,
      (∑ a : Fin n, ∑ b : Fin n, f α a b ^ 2 / ‖U a b‖) -
        (∑ a : Fin n, ∑ b : Fin n, (star (entryPhase U a b) * (U * (C α * C α)) a b).re) =
      if α.1 ≤ α.2 then normalizedCurvature 1 0 U (C α)
      else normalizedCurvature 1 (Real.pi / 2) U (C α) := by
    intro α
    by_cases hα : α.1 ≤ α.2
    · simp only [hα, ↓reduceIte, normalizedCurvature_one_eq 0 hUnz]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [f, hα]
    · simp only [hα, ↓reduceIte, normalizedCurvature_one_eq (Real.pi / 2) hUnz]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        simp
      rw [hexp]
      simp [f, hα, mul_assoc, Complex.mul_re]
  simp_rw [hterm_Q]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m × Fin m))
    (fun α : Fin m × Fin m => α.1 ≤ α.2)
    (fun α => if α.1 ≤ α.2 then normalizedCurvature 1 0 U (C α)
      else normalizedCurvature 1 (Real.pi / 2) U (C α))
  rw [← hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun α hα => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    simp [C, hα]
  · refine Finset.sum_congr ?_ fun α hα => ?_
    · ext α; simp [not_le]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      simp [C, not_le.mpr hα]

private lemma normalizedCurvature_one_quadratic {n : ℕ} (θ : ℝ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hUnz : ∀ a b, U a b ≠ 0)
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ b : ℝ, ∀ t : ℝ,
      normalizedCurvature 1 θ U (t • C₁ + C₂) =
        t ^ 2 * normalizedCurvature 1 θ U C₁ + t * b + normalizedCurvature 1 θ U C₂ := by
  let L : Matrix (Fin n) (Fin n) ℂ → Fin n → Fin n → ℝ := fun C a b =>
    (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b * star (entryPhase U a b)).re
  have hL : ∀ t : ℝ, ∀ a b, L (t • C₁ + C₂) a b = t * L C₁ a b + L C₂ a b := by
    intro t a b
    have hmul : U * (t • C₁ + C₂) = (t : ℂ) • (U * C₁) + U * C₂ := by
      rw [Matrix.mul_add]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp only [L, hmul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hrew :
        Complex.exp (Complex.I * (θ : ℂ)) * ((t : ℂ) * (U * C₁) a b + (U * C₂) a b) *
            star (entryPhase U a b) =
          (t : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C₁) a b * star (entryPhase U a b)) +
            Complex.exp (Complex.I * (θ : ℂ)) * (U * C₂) a b * star (entryPhase U a b) := by
      ring
    rw [hrew, Complex.add_re, Complex.re_ofReal_mul]
  let b : ℝ :=
    (∑ a, ∑ b, 2 * L C₁ a b * L C₂ a b / ‖U a b‖) -
      ∑ a, ∑ b, (star (entryPhase U a b) * (U * (C₁ * C₂ + C₂ * C₁)) a b).re
  refine ⟨b, fun t => ?_⟩
  simp only [normalizedCurvature_one_eq θ hUnz]
  have hsq :
      (∑ a, ∑ b, (L (t • C₁ + C₂) a b) ^ 2 / ‖U a b‖) =
        t ^ 2 * (∑ a, ∑ b, (L C₁ a b) ^ 2 / ‖U a b‖) +
        t * (∑ a, ∑ b, 2 * L C₁ a b * L C₂ a b / ‖U a b‖) +
        (∑ a, ∑ b, (L C₂ a b) ^ 2 / ‖U a b‖) := by
    simp_rw [hL, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hacc :
      (∑ a, ∑ b, (star (entryPhase U a b) * (U * ((t • C₁ + C₂) * (t • C₁ + C₂))) a b).re) =
        t ^ 2 * (∑ a, ∑ b, (star (entryPhase U a b) * (U * (C₁ * C₁)) a b).re) +
        t * (∑ a, ∑ b, (star (entryPhase U a b) * (U * (C₁ * C₂ + C₂ * C₁)) a b).re) +
        (∑ a, ∑ b, (star (entryPhase U a b) * (U * (C₂ * C₂)) a b).re) := by
    have hprod :
        U * ((t • C₁ + C₂) * (t • C₁ + C₂)) =
          ((t ^ 2 : ℝ) : ℂ) • (U * (C₁ * C₁)) +
          (t : ℂ) • (U * (C₁ * C₂ + C₂ * C₁)) +
          U * (C₂ * C₂) := by
      have hsm : t • C₁ = (t : ℂ) • C₁ := by ext i j; simp [Complex.real_smul]
      rw [hsm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, ← sq, ← Complex.ofReal_pow, Matrix.mul_add,
        Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_add, smul_add]
      abel
    rw [hprod]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hrew :
        star (entryPhase U a b) *
            (((t ^ 2 : ℝ) : ℂ) * (U * (C₁ * C₁)) a b +
              (t : ℂ) * (U * (C₁ * C₂ + C₂ * C₁)) a b + (U * (C₂ * C₂)) a b) =
          ((t ^ 2 : ℝ) : ℂ) * (star (entryPhase U a b) * (U * (C₁ * C₁)) a b) +
            (t : ℂ) * (star (entryPhase U a b) * (U * (C₁ * C₂ + C₂ * C₁)) a b) +
            star (entryPhase U a b) * (U * (C₂ * C₂)) a b := by
      ring
    rw [hrew, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  change (∑ a, ∑ b, (L (t • C₁ + C₂) a b) ^ 2 / ‖U a b‖) - _ =
    t ^ 2 * ((∑ a, ∑ b, (L C₁ a b) ^ 2 / ‖U a b‖) - _) + t * b +
      ((∑ a, ∑ b, (L C₂ a b) ^ 2 / ‖U a b‖) - _)
  rw [hsq, hacc]
  simp only [b]
  ring

private lemma normalizedCurvature_one_eq_zero_iff_mem_ker {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hUnz : ∀ a b, U a b ≠ 0)
    {K₀ N₀ : Submodule ℝ (hermitianSubmodule (Fin n))} (hcompl : IsCompl K₀ N₀)
    (hQ0_nonpos : ∀ C : hermitianSubmodule (Fin n), normalizedCurvature 1 0 U C.1 ≤ 0)
    (hQ0_ker : ∀ C : hermitianSubmodule (Fin n), C ∈ K₀ → normalizedCurvature 1 0 U C.1 = 0)
    (hQ0_neg : ∀ C : hermitianSubmodule (Fin n), C ∈ N₀ → C ≠ 0 → normalizedCurvature 1 0 U C.1 < 0)
    (C : hermitianSubmodule (Fin n)) :
    normalizedCurvature 1 0 U C.1 = 0 ↔ C ∈ K₀ := by
  constructor
  · intro h0
    have hsup : C ∈ K₀ ⊔ N₀ := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsup with ⟨k, hk, x, hx, rfl⟩
    rcases normalizedCurvature_one_quadratic 0 hUnz k.1 x.1 with ⟨b, hb⟩
    have hQk : normalizedCurvature 1 0 U k.1 = 0 := hQ0_ker k hk
    have hb0 : b = 0 := by
      by_contra hne
      let t : ℝ := (1 - normalizedCurvature 1 0 U x.1) / b
      have hle := hQ0_nonpos (t • k + x)
      have hval : (t • k + x).1 = t • k.1 + x.1 := rfl
      rw [hval, hb t, hQk, mul_zero, zero_add] at hle
      have htb : t * b = 1 - normalizedCurvature 1 0 U x.1 := div_mul_cancel₀ _ hne
      linarith
    have h1 := hb 1
    rw [one_smul, hQk, hb0, mul_zero, mul_zero, zero_add, zero_add] at h1
    have hQx0 : normalizedCurvature 1 0 U x.1 = 0 := by
      have : (k + x).1 = k.1 + x.1 := rfl
      rw [this, h1] at h0
      exact h0
    have hx0 : x = 0 := by
      by_contra hxne
      exact ne_of_lt (hQ0_neg x hx hxne) hQx0
    simpa [hx0] using hk
  · exact hQ0_ker C

/-- Exact negative-semidefiniteness and inertia counts for `E_1` on `U ⊗ H` when `H ∈ O(m)` is a
real flat orthogonal matrix, `Q_{1, 0}` is negative semidefinite with complementary kernel `K₀` and
negative subspace `N₀`, and `Q_{1, π/2}` is strictly negative definite on all nonzero Hermitian
directions. -/
theorem realFlat_hessian_inertia {n m : ℕ} (hm : 0 < m)
    {U : Matrix (Fin n) (Fin n) ℂ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hUnz : ∀ a b, U a b ≠ 0)
    (hH : H ∈ Matrix.unitaryGroup (Fin m) ℂ) (hHflat : IsFlat H)
    (hHreal : ∀ k l, (H k l).im = 0)
    (K₀ N₀ : Submodule ℝ (hermitianSubmodule (Fin n))) (hcompl : IsCompl K₀ N₀)
    (hQ0_nonpos : ∀ C : hermitianSubmodule (Fin n), normalizedCurvature 1 0 U C.1 ≤ 0)
    (hQ0_ker : ∀ C : hermitianSubmodule (Fin n), C ∈ K₀ → normalizedCurvature 1 0 U C.1 = 0)
    (hQ0_neg : ∀ C : hermitianSubmodule (Fin n), C ∈ N₀ → C ≠ 0 → normalizedCurvature 1 0 U C.1 < 0)
    (hQpi2_neg : ∀ C : hermitianSubmodule (Fin n), C ≠ 0 → normalizedCurvature 1 (Real.pi / 2) U C.1 < 0) :
    ∃ (K N : Submodule ℝ (hermitianSubmodule (Fin n × Fin m))),
      IsCompl K N ∧
      (∀ B : hermitianSubmodule (Fin n × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 ≤ 0) ∧
      (∀ B : hermitianSubmodule (Fin n × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 = 0 ↔ B ∈ K) ∧
      (∀ B : hermitianSubmodule (Fin n × Fin m), B ∈ N → B ≠ 0 → entryEnergyCurvature 1 (U ⊗ₖ H) B.1 < 0) ∧
      Module.finrank ℝ K = (m * (m + 1) / 2) * Module.finrank ℝ K₀ ∧
      Module.finrank ℝ N = (m * (m + 1) / 2) * Module.finrank ℝ N₀ + (m * (m - 1) / 2) * n ^ 2 := by
  let e := hermitianKroneckerEquiv n m
  let Kpi : Submodule ℝ (Fin m × Fin m → hermitianSubmodule (Fin n)) :=
    Submodule.pi Set.univ fun α => if α.1 ≤ α.2 then K₀ else ⊥
  let Npi : Submodule ℝ (Fin m × Fin m → hermitianSubmodule (Fin n)) :=
    Submodule.pi Set.univ fun α => if α.1 ≤ α.2 then N₀ else ⊤
  let K : Submodule ℝ (hermitianSubmodule (Fin n × Fin m)) := Kpi.map e.toLinearMap
  let N : Submodule ℝ (hermitianSubmodule (Fin n × Fin m)) := Npi.map e.toLinearMap
  have hQpi2_nonpos : ∀ C : hermitianSubmodule (Fin n),
      normalizedCurvature 1 (Real.pi / 2) U C.1 ≤ 0 := by
    intro C
    by_cases hC : C = 0
    · subst hC; simp [normalizedCurvature]
    · exact le_of_lt (hQpi2_neg C hC)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hmemK : ∀ B : hermitianSubmodule (Fin n × Fin m),
      B ∈ K ↔
        (∀ α : Fin m × Fin m, α.1 ≤ α.2 → e.symm B α ∈ K₀) ∧
        (∀ α : Fin m × Fin m, α.2 < α.1 → e.symm B α = 0) := by
    intro B
    constructor
    · rintro ⟨F, hF, rfl⟩
      simp only [LinearEquiv.coe_coe, e.symm_apply_apply]
      constructor
      · intro α hle
        have h := hF α (Set.mem_univ _)
        simpa [hle] using h
      · intro α hgt
        have h := hF α (Set.mem_univ _)
        have hnot : ¬ α.1 ≤ α.2 := not_le.mpr hgt
        simpa [hnot] using h
    · rintro ⟨hle, hgt⟩
      refine ⟨e.symm B, ?_, e.apply_symm_apply B⟩
      intro α _
      by_cases h : α.1 ≤ α.2
      · simpa [h] using hle α h
      · have h' : α.2 < α.1 := not_le.mp h
        simpa [h] using hgt α h'
  have hmemN : ∀ B : hermitianSubmodule (Fin n × Fin m),
      B ∈ N ↔ ∀ α : Fin m × Fin m, α.1 ≤ α.2 → e.symm B α ∈ N₀ := by
    intro B
    constructor
    · rintro ⟨F, hF, rfl⟩ α hle
      simp only [LinearEquiv.coe_coe, e.symm_apply_apply]
      have h := hF α (Set.mem_univ _)
      simpa [hle] using h
    · intro hle
      refine ⟨e.symm B, ?_, e.apply_symm_apply B⟩
      intro α _
      by_cases h : α.1 ≤ α.2
      · simpa [h] using hle α h
      · simp [h]
  have hcompl_KN : IsCompl K N := by
    constructor
    · rw [Submodule.disjoint_def]
      intro B hBK hBN
      have hK := (hmemK B).mp hBK
      have hN := (hmemN B).mp hBN
      have hzero : e.symm B = 0 := by
        funext α
        by_cases h : α.1 ≤ α.2
        · exact (Submodule.disjoint_def.mp hcompl.disjoint) _ (hK.1 α h) (hN α h)
        · exact hK.2 α (not_le.mp h)
      simpa using congrArg e hzero
    · rw [codisjoint_iff, eq_top_iff]
      intro B _
      have hdecomp : ∀ α : Fin m × Fin m, ∃ k ∈ K₀, ∃ x ∈ N₀, k + x = e.symm B α := by
        intro α
        have : e.symm B α ∈ K₀ ⊔ N₀ := by rw [hcompl.sup_eq_top]; trivial
        exact Submodule.mem_sup.mp this
      choose k hk x hx hkx using hdecomp
      let FK : Fin m × Fin m → hermitianSubmodule (Fin n) :=
        fun α => if α.1 ≤ α.2 then k α else 0
      let FN : Fin m × Fin m → hermitianSubmodule (Fin n) :=
        fun α => if α.1 ≤ α.2 then x α else e.symm B α
      have hFK_mem : e FK ∈ K := by
        rw [hmemK]
        simp only [e.symm_apply_apply]
        exact ⟨fun α hle => by simp [FK, hle, hk α], fun α hgt => by simp [FK, not_le.mpr hgt]⟩
      have hFN_mem : e FN ∈ N := by
        rw [hmemN]
        simp only [e.symm_apply_apply]
        exact fun α hle => by simp [FN, hle, hx α]
      have hsum : e FK + e FN = B := by
        rw [← map_add]
        have hfg : FK + FN = e.symm B := by
          funext α
          by_cases h : α.1 ≤ α.2
          · simp [FK, FN, h, hkx α]
          · simp [FK, FN, h]
        rw [hfg, e.apply_symm_apply]
      rw [← hsum]
      exact Submodule.add_mem_sup hFK_mem hFN_mem
  have hnonpos : ∀ B : hermitianSubmodule (Fin n × Fin m),
      entryEnergyCurvature 1 (U ⊗ₖ H) B.1 ≤ 0 := by
    intro B
    rw [realFlat_entryEnergyCurvature_one_eq hm hUnz hH hHflat hHreal B.1]
    have h1 : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2),
        normalizedCurvature 1 0 U (kroneckerCoeff m B.1 α) ≤ 0 :=
      Finset.sum_nonpos fun α _ => hQ0_nonpos (e.symm B α)
    have h2 : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1),
        normalizedCurvature 1 (Real.pi / 2) U (kroneckerCoeff m B.1 α) ≤ 0 :=
      Finset.sum_nonpos fun α _ => hQpi2_nonpos (e.symm B α)
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hsqrt_pos) (add_nonpos h1 h2)
  have hker_iff : ∀ B : hermitianSubmodule (Fin n × Fin m),
      entryEnergyCurvature 1 (U ⊗ₖ H) B.1 = 0 ↔ B ∈ K := by
    intro B
    rw [realFlat_entryEnergyCurvature_one_eq hm hUnz hH hHflat hHreal B.1, hmemK]
    have h1_le : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2),
        normalizedCurvature 1 0 U (kroneckerCoeff m B.1 α) ≤ 0 :=
      Finset.sum_nonpos fun α _ => hQ0_nonpos (e.symm B α)
    have h2_le : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1),
        normalizedCurvature 1 (Real.pi / 2) U (kroneckerCoeff m B.1 α) ≤ 0 :=
      Finset.sum_nonpos fun α _ => hQpi2_nonpos (e.symm B α)
    constructor
    · intro h0
      have hadd0 :
          (∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2),
              normalizedCurvature 1 0 U (kroneckerCoeff m B.1 α)) +
          (∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1),
              normalizedCurvature 1 (Real.pi / 2) U (kroneckerCoeff m B.1 α)) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt hsqrt_pos)
      have hs1 : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2),
          normalizedCurvature 1 0 U (kroneckerCoeff m B.1 α) = 0 := by linarith
      have hs2 : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1),
          normalizedCurvature 1 (Real.pi / 2) U (kroneckerCoeff m B.1 α) = 0 := by linarith
      constructor
      · intro α hle
        have hterm0 : normalizedCurvature 1 0 U (e.symm B α).1 = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonpos
            (fun β _ => hQ0_nonpos (e.symm B β))).mp hs1 α (by simp [hle])
          exact hall
        exact (normalizedCurvature_one_eq_zero_iff_mem_ker hUnz hcompl hQ0_nonpos hQ0_ker hQ0_neg
          (e.symm B α)).mp hterm0
      · intro α hgt
        have hterm0 : normalizedCurvature 1 (Real.pi / 2) U (e.symm B α).1 = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonpos
            (fun β _ => hQpi2_nonpos (e.symm B β))).mp hs2 α (by simp [hgt])
          exact hall
        by_contra hne
        exact ne_of_lt (hQpi2_neg (e.symm B α) hne) hterm0
    · rintro ⟨hle, hgt⟩
      have hs1 : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2),
          normalizedCurvature 1 0 U (kroneckerCoeff m B.1 α) = 0 :=
        Finset.sum_eq_zero fun α hα => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
          exact hQ0_ker (e.symm B α) (hle α hα)
      have hs2 : ∑ α ∈ Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1),
          normalizedCurvature 1 (Real.pi / 2) U (kroneckerCoeff m B.1 α) = 0 :=
        Finset.sum_eq_zero fun α hα => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
          have h0 : (e.symm B α).1 = 0 := by rw [hgt α hα]; rfl
          change normalizedCurvature 1 (Real.pi / 2) U (e.symm B α).1 = 0
          rw [h0]
          simp [normalizedCurvature]
      rw [hs1, hs2, add_zero, mul_zero]
  have hneg : ∀ B : hermitianSubmodule (Fin n × Fin m),
      B ∈ N → B ≠ 0 → entryEnergyCurvature 1 (U ⊗ₖ H) B.1 < 0 := by
    intro B hBN hBne
    refine lt_of_le_of_ne (hnonpos B) fun h0 => hBne ?_
    have hBK : B ∈ K := (hker_iff B).mp h0
    exact (Submodule.disjoint_def.mp hcompl_KN.disjoint) B hBK hBN
  -- Compute exact finranks of K and N via explicit linear equivalences
  let leIdx := { α : Fin m × Fin m // α.1 ≤ α.2 }
  let gtIdx := { α : Fin m × Fin m // α.2 < α.1 }
  have hcard_le : Fintype.card leIdx = m * (m + 1) / 2 := by
    rw [Fintype.card_subtype]
    have h := card_le_pairs_fin m
    omega
  have hcard_gt : Fintype.card gtIdx = m * (m - 1) / 2 := by
    rw [Fintype.card_subtype]
    have h := card_gt_pairs_fin m
    omega
  let eK : K ≃ₗ[ℝ] (leIdx → K₀) :=
    { toFun := fun B α => ⟨e.symm B.1 α.1, ((hmemK B.1).mp B.2).1 α.1 α.2⟩
      map_add' := fun B₁ B₂ => by funext α; apply Subtype.ext; simp
      map_smul' := fun r B => by funext α; apply Subtype.ext; simp
      invFun := fun f =>
        ⟨e (fun α => if h : α.1 ≤ α.2 then (f ⟨α, h⟩).1 else 0), by
          rw [hmemK]
          simp only [e.symm_apply_apply]
          exact ⟨fun α hle => by simp [hle, (f ⟨α, hle⟩).2],
            fun α hgt => by simp [not_le.mpr hgt]⟩⟩
      left_inv := fun B => by
        apply Subtype.ext
        apply e.symm.injective
        rw [e.symm_apply_apply]
        funext α
        by_cases h : α.1 ≤ α.2
        · simp [h]
        · simp [h, ((hmemK B.1).mp B.2).2 α (not_le.mp h)]
      right_inv := fun f => by
        funext ⟨α, hα⟩
        apply Subtype.ext
        simp [hα] }
  let eN : N ≃ₗ[ℝ] ((leIdx → N₀) × (gtIdx → hermitianSubmodule (Fin n))) :=
    { toFun := fun B =>
        (fun α => ⟨e.symm B.1 α.1, (hmemN B.1).mp B.2 α.1 α.2⟩,
         fun α => e.symm B.1 α.1)
      map_add' := fun B₁ B₂ => by
        apply Prod.ext <;> funext α
        · apply Subtype.ext; simp
        · simp
      map_smul' := fun r B => by
        apply Prod.ext <;> funext α
        · apply Subtype.ext; simp
        · simp
      invFun := fun fg =>
        ⟨e (fun α => if h : α.1 ≤ α.2 then (fg.1 ⟨α, h⟩).1 else fg.2 ⟨α, not_le.mp h⟩), by
          rw [hmemN]
          simp only [e.symm_apply_apply]
          exact fun α hle => by simp [hle, (fg.1 ⟨α, hle⟩).2]⟩
      left_inv := fun B => by
        apply Subtype.ext
        apply e.symm.injective
        rw [e.symm_apply_apply]
        funext α
        by_cases h : α.1 ≤ α.2 <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · funext ⟨α, hα⟩; apply Subtype.ext; simp [hα]
        · funext ⟨α, hα⟩; simp [not_le.mpr hα] }
  have : Module.Free ℝ ↥K₀ := Module.Free.of_divisionRing ℝ ↥K₀
  have : Module.Free ℝ ↥N₀ := Module.Free.of_divisionRing ℝ ↥N₀
  have : Module.Free ℝ (hermitianSubmodule (Fin n)) :=
    Module.Free.of_divisionRing ℝ (hermitianSubmodule (Fin n))
  have : Module.Free ℝ (leIdx → ↥N₀) := Module.Free.of_divisionRing ℝ (leIdx → ↥N₀)
  have : Module.Free ℝ (gtIdx → hermitianSubmodule (Fin n)) :=
    Module.Free.of_divisionRing ℝ (gtIdx → hermitianSubmodule (Fin n))
  have hfinK : Module.finrank ℝ K = (m * (m + 1) / 2) * Module.finrank ℝ K₀ := by
    rw [eK.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      hcard_le]
  have hfinN : Module.finrank ℝ N =
      (m * (m + 1) / 2) * Module.finrank ℝ N₀ + (m * (m - 1) / 2) * n ^ 2 := by
    rw [eN.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, smul_eq_mul,
      smul_eq_mul, hcard_le, hcard_gt, finrank_hermitianSubmodule]
  exact ⟨K, N, hcompl_KN, hnonpos, hker_iff, hneg, hfinK, hfinN⟩

/-- Explicit inertia corollary for `n = 16` and `dim K₀ = 31` (matching the row/column phase-gauge
orbit of a certified order-16 local maximizer): for every real flat orthogonal factor `H ∈ O(m)`,
the `E_1` Hessian at `U ⊗ H` is negative semidefinite with `31 m(m+1)/2` zero directions and
`225 m(m+1)/2 + 256 m(m-1)/2` negative directions. -/
theorem realFlat_hessian_inertia_order16 {m : ℕ} (hm : 0 < m)
    {U : Matrix (Fin 16) (Fin 16) ℂ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hUnz : ∀ a b, U a b ≠ 0)
    (hH : H ∈ Matrix.unitaryGroup (Fin m) ℂ) (hHflat : IsFlat H)
    (hHreal : ∀ k l, (H k l).im = 0)
    (K₀ N₀ : Submodule ℝ (hermitianSubmodule (Fin 16))) (hcompl : IsCompl K₀ N₀)
    (hdimK : Module.finrank ℝ K₀ = 31)
    (hQ0_nonpos : ∀ C : hermitianSubmodule (Fin 16), normalizedCurvature 1 0 U C.1 ≤ 0)
    (hQ0_ker : ∀ C : hermitianSubmodule (Fin 16), C ∈ K₀ → normalizedCurvature 1 0 U C.1 = 0)
    (hQ0_neg : ∀ C : hermitianSubmodule (Fin 16), C ∈ N₀ → C ≠ 0 → normalizedCurvature 1 0 U C.1 < 0)
    (hQpi2_neg : ∀ C : hermitianSubmodule (Fin 16), C ≠ 0 → normalizedCurvature 1 (Real.pi / 2) U C.1 < 0) :
    ∃ (K N : Submodule ℝ (hermitianSubmodule (Fin 16 × Fin m))),
      IsCompl K N ∧
      (∀ B : hermitianSubmodule (Fin 16 × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 ≤ 0) ∧
      (∀ B : hermitianSubmodule (Fin 16 × Fin m), entryEnergyCurvature 1 (U ⊗ₖ H) B.1 = 0 ↔ B ∈ K) ∧
      (∀ B : hermitianSubmodule (Fin 16 × Fin m), B ∈ N → B ≠ 0 → entryEnergyCurvature 1 (U ⊗ₖ H) B.1 < 0) ∧
      Module.finrank ℝ K = 31 * (m * (m + 1) / 2) ∧
      Module.finrank ℝ N = 225 * (m * (m + 1) / 2) + 256 * (m * (m - 1) / 2) := by
  have hsum : Module.finrank ℝ K₀ + Module.finrank ℝ N₀ = 256 := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [finrank_hermitianSubmodule] at h
    norm_num at h
    exact h
  have hdimN : Module.finrank ℝ N₀ = 225 := by omega
  rcases realFlat_hessian_inertia hm hUnz hH hHflat hHreal K₀ N₀ hcompl hQ0_nonpos hQ0_ker hQ0_neg
      hQpi2_neg with ⟨K, N, hKN, hnp, hk, hn, hfk, hfn⟩
  refine ⟨K, N, hKN, hnp, hk, hn, ?_, ?_⟩
  · rw [hfk, hdimK, mul_comm]
  · rw [hfn, hdimN]
    ring

end RealFlatFactors

end TruthMines.AlmostHadamardAmplification
