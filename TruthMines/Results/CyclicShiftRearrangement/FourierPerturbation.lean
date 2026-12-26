module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import TruthMines.Results.CyclicShiftRearrangement.NumericalRange

/-!
# Fourier Perturbation Expansions for Weighted Cyclic Shifts Near Constant Weights

This module develops the discrete Fourier basis `{f_m}` on `EuclideanSpace ℂ (Fin n)` and proves
the two explicit perturbative expansions around the constant-weight shift `S(1)` used to rule out
least numerical range rearrangements in every dimension `n ≥ 6`:

1. **First-order expansion at `θ = π / n`**:
   For `n ≥ 4`, `c : Fin n → ℝ`, and sufficiently small `ε ≥ 0`,
   ```
   2 cos(π/n) + (2ε/n)(cos(π/n) ĉ_0 + |ĉ_1|)
     ≤ λ_{π/n}(1 + ε c)
     ≤ 2 cos(π/n) + (2ε/n)(cos(π/n) ĉ_0 + |ĉ_1|) + C₁ ε².
   ```
   The lower bound is exact (zero error term) via a single test vector in `span{f_0, f_{n-1}}`,
   and the upper bound uses elementary completing the square on the orthogonal complement.

2. **Second-order expansion at `θ = 0`**:
   For `n ≥ 3`, `c : Fin n → ℝ`, and sufficiently small `ε ≥ 0`,
   ```
   |λ_0(1 + ε c) - (2 + (2ε/n) ĉ_0 + ε² Q(c))| ≤ C₂ ε³,
   ```
   where
   ```
   Q(c) = (1/n²) ∑_{m=1}^{n-1} cot²(π m / n) |ĉ_m|².
   ```
   The lower bound evaluates the Rayleigh quotient on `f_0 + ε u_F`, and the upper bound completes
   the square mode-by-mode in the Fourier basis without forming any matrix inverse.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate

namespace TruthMines.Results.CyclicShiftRearrangement

/-! ### Discrete Fourier basis and coefficients -/

/-- Primitive `n`-th root of unity `ζ_n = exp(2π i / n)`. -/
noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (n : ℝ) : ℝ) * Complex.I)

/-- The `m`-th normalized discrete Fourier mode `f_m(j) = n^{-1/2} ζ_n^{m j}`. -/
noncomputable def fourierMode (n : ℕ) (m : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * zeta n ^ (m.val * j.val))

/-- The `k`-th discrete Fourier coefficient `ĉ_k = ∑_{j=0}^{n-1} c_j ζ_n^{-k j}` (for `k : ℤ`). -/
noncomputable def fourierCoeff (n : ℕ) (c : Fin n → ℝ) (k : ℤ) : ℂ :=
  ∑ j : Fin n, (c j : ℂ) * (zeta n) ^ (-(k * (j.val : ℤ)))

/-- Second-order quadratic form `Q(c) = (1/n²) ∑_{m=1}^{n-1} cot²(π m / n) ‖ĉ_m‖²`. -/
noncomputable def secondOrderQuad (n : ℕ) (c : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) *
    ∑ m : Fin n, if m.val = 0 then 0 else
      (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 * ‖fourierCoeff n c (m.val : ℤ)‖ ^ 2

lemma exp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp (-((x : ℂ) * Complex.I)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma exp_ofReal_mul_I_add_neg (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-((x : ℂ) * Complex.I)) =
      (2 * Real.cos x : ℂ) := by
  rw [Complex.exp_mul_I, exp_neg_ofReal_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma star_inv_sqrt_mul_self (n : ℕ) :
    star (((Real.sqrt (n : ℝ)) : ℂ)⁻¹) * (((Real.sqrt (n : ℝ)) : ℂ)⁻¹) = ((n : ℂ)⁻¹) := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

private lemma inner_matApply_hermitian_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (x y : EuclideanSpace ℂ (Fin n)) :
    @inner ℂ _ _ x (matApply H y) = star (@inner ℂ _ _ y (matApply H x)) := by
  have hadj : @inner ℂ _ _ x (matApply H y) = @inner ℂ _ _ (matApply H x) y := by
    simp only [PiLp.inner_apply, matApply, RCLike.inner_apply,
      Matrix.mulVec, dotProduct, ← Complex.star_def, star_sum, star_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (H i j) = H j i := by
      have := congrFun (congrFun hH.eq j) i
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]; ring
  rw [hadj, ← inner_conj_symm]; rfl

lemma norm_zeta (n : ℕ) : ‖zeta n‖ = 1 := by
  unfold zeta
  exact Complex.norm_exp_ofReal_mul_I _

lemma zeta_ne_zero (n : ℕ) : zeta n ≠ 0 := by
  unfold zeta
  exact Complex.exp_ne_zero _

lemma star_zeta (n : ℕ) : star (zeta n) = (zeta n)⁻¹ := by
  unfold zeta
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma zeta_zpow (n : ℕ) (k : ℤ) :
    (zeta n) ^ k = Complex.exp ((((k : ℝ) * (2 * Real.pi / (n : ℝ))) : ℝ) * Complex.I) := by
  unfold zeta
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma zeta_pow (n : ℕ) (k : ℕ) :
    (zeta n) ^ k = Complex.exp ((((k : ℝ) * (2 * Real.pi / (n : ℝ))) : ℝ) * Complex.I) := by
  simpa using zeta_zpow n (k : ℤ)

lemma star_zeta_zpow (n : ℕ) (k : ℤ) : star ((zeta n) ^ k) = (zeta n) ^ (-k) := by
  rw [star_zpow₀, star_zeta, inv_zpow, zpow_neg]

lemma star_zeta_pow (n : ℕ) (k : ℕ) : star ((zeta n) ^ k) = (zeta n) ^ (-(k : ℤ)) := by
  simpa using star_zeta_zpow n (k : ℤ)

lemma zeta_pow_n {n : ℕ} (hn : 0 < n) : (zeta n) ^ n = 1 := by
  rw [zeta_pow]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : ((n : ℝ) * (2 * Real.pi / (n : ℝ))) = 2 * Real.pi := by field_simp [hne]
  rw [harg]
  simpa [mul_assoc] using Complex.exp_two_pi_mul_I

lemma zeta_zpow_add_n {n : ℕ} (hn : 0 < n) (k : ℤ) : (zeta n) ^ (k + (n : ℤ)) = (zeta n) ^ k := by
  rw [zpow_add₀ (zeta_ne_zero n), zpow_natCast, zeta_pow_n hn, mul_one]

lemma zeta_zpow_sub_n {n : ℕ} (hn : 0 < n) (k : ℤ) : (zeta n) ^ (k - (n : ℤ)) = (zeta n) ^ k := by
  have h := zeta_zpow_add_n hn (k - (n : ℤ))
  simpa using h.symm

lemma zeta_pow_mod {n : ℕ} (hn : 0 < n) (k : ℕ) : (zeta n) ^ (k % n) = (zeta n) ^ k := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zeta_pow_n hn, one_pow, one_mul]

lemma zeta_zpow_eq_one_iff {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (zeta n) ^ k = 1 ↔ (n : ℤ) ∣ k := by
  rw [zeta_zpow]
  constructor
  · intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨m, hm⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (((k : ℝ) * (2 * Real.pi / (n : ℝ))) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ)) := by
      have h1 : (((k : ℝ) * (2 * Real.pi / (n : ℝ))) : ℂ) * Complex.I =
          ((m : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
        simpa [mul_assoc] using hm
      exact mul_right_cancel₀ hI h1
    have hreal : (k : ℝ) * (2 * Real.pi / (n : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.re hmul
      simpa using this
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_r : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hkm : (k : ℝ) = (n : ℝ) * (m : ℝ) := by
      have h1 : (k : ℝ) / (n : ℝ) = (m : ℝ) := by
        apply mul_right_cancel₀ hpi_r
        linarith [show (k : ℝ) / (n : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi / (n : ℝ)) by ring]
      field_simp [hn_r] at h1
      linarith
    have hkz : k = (n : ℤ) * m := by
      exact_mod_cast hkm
    exact ⟨m, hkz⟩
  · rintro ⟨m, rfl⟩
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((((n : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) = (m : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hne]
    rw [harg]
    have hargC : (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hargC, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma sum_zeta_zpow_fin {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (∑ j : Fin n, (zeta n) ^ (k * (j.val : ℤ))) = if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  split_ifs with hdvd
  · have h1 : (zeta n) ^ k = 1 := (zeta_zpow_eq_one_iff hn k).mpr hdvd
    have hterm : ∀ j : Fin n, (zeta n) ^ (k * (j.val : ℤ)) = 1 := fun j ↦ by
      rw [zpow_mul, h1, one_zpow]
    simp [hterm]
  · have hne : (zeta n) ^ k ≠ 1 := fun h ↦ hdvd ((zeta_zpow_eq_one_iff hn k).mp h)
    have hsum : (∑ j : Fin n, (zeta n) ^ (k * (j.val : ℤ))) =
        ∑ j ∈ Finset.range n, ((zeta n) ^ k) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (zeta n) ^ (k * (j : ℤ)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zpow_mul, zpow_natCast]
    rw [hsum, geom_sum_eq hne]
    have hpow : ((zeta n) ^ k) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zeta_pow_n hn, one_zpow]
    rw [hpow, sub_self, zero_div]

lemma fourierCoeff_zero (n : ℕ) (c : Fin n → ℝ) :
    fourierCoeff n c 0 = ((∑ j : Fin n, c j : ℝ) : ℂ) := by
  simp [fourierCoeff]

lemma fourierCoeff_periodic {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (k : ℤ) :
    fourierCoeff n c (k + (n : ℤ)) = fourierCoeff n c k := by
  unfold fourierCoeff
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have h : -((k + (n : ℤ)) * (j.val : ℤ)) = -(k * (j.val : ℤ)) + (n : ℤ) * (-(j.val : ℤ)) := by ring
  rw [h, zpow_add₀ (zeta_ne_zero n), zpow_mul, zpow_natCast, zeta_pow_n hn, one_zpow, mul_one]

lemma star_fourierCoeff (n : ℕ) (c : Fin n → ℝ) (k : ℤ) :
    star (fourierCoeff n c k) = fourierCoeff n c (-k) := by
  unfold fourierCoeff
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_zeta_zpow, neg_mul, neg_neg, mul_comm]

/-! ### Orthonormality and expansion in the Fourier basis -/

lemma inner_fourierMode {n : ℕ} (hn : 0 < n) (m l : Fin n) :
    @inner ℂ _ _ (fourierMode n m) (fourierMode n l) = if m = l then 1 else 0 := by
  rw [PiLp.inner_apply]
  have hterm : ∀ j : Fin n,
      @inner ℂ _ _ ((fourierMode n m).ofLp j) ((fourierMode n l).ofLp j) =
        ((n : ℂ)⁻¹) * (zeta n) ^ (((l.val : ℤ) - (m.val : ℤ)) * (j.val : ℤ)) := fun j ↦ by
    simp only [fourierMode, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, ← Complex.star_def,
      star_zeta_pow]
    have hexp : (zeta n) ^ (l.val * j.val) * (zeta n) ^ (-((m.val * j.val : ℕ) : ℤ)) =
        (zeta n) ^ (((l.val : ℤ) - (m.val : ℤ)) * (j.val : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero n)]
      congr 1; push_cast; ring
    calc (((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ (l.val * j.val)) *
          (star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ (-((m.val * j.val : ℕ) : ℤ)))
        = (star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ)) *
          ((zeta n) ^ (l.val * j.val) * (zeta n) ^ (-((m.val * j.val : ℕ) : ℤ))) := by ring
      _ = ((n : ℂ)⁻¹) * (zeta n) ^ (((l.val : ℤ) - (m.val : ℤ)) * (j.val : ℤ)) := by
          rw [star_inv_sqrt_mul_self, hexp]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_zeta_zpow_fin hn]
  have hdvd_iff : (n : ℤ) ∣ ((l.val : ℤ) - (m.val : ℤ)) ↔ m = l := by
    constructor
    · rintro ⟨q, hq⟩
      have hm : (m.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr m.isLt
      have hl : (l.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr l.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0
      exact Fin.ext (by omega)
    · rintro rfl; simp
  by_cases hml : m = l
  · subst hml
    simp only [sub_self, dvd_zero, ↓reduceIte]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.ne_of_gt hn))
  · have hndvd : ¬ ((n : ℤ) ∣ ((l.val : ℤ) - (m.val : ℤ))) := fun h ↦ hml (hdvd_iff.mp h)
    simp [hml, hndvd]

lemma norm_fourierMode {n : ℕ} (hn : 0 < n) (m : Fin n) : ‖fourierMode n m‖ = 1 := by
  have h := inner_fourierMode hn m m
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖fourierMode n m‖ ^ 2 = 1 := by
    have h1 : ((‖fourierMode n m‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h
    exact Complex.ofReal_inj.mp h1
  nlinarith [norm_nonneg (fourierMode n m)]

lemma fourier_expansion {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℂ (Fin n)) :
    x = ∑ m : Fin n, (@inner ℂ _ _ (fourierMode n m) x) • fourierMode n m := by
  ext j
  have hsum_ofLp : (∑ m : Fin n, (@inner ℂ _ _ (fourierMode n m) x) • fourierMode n m).ofLp j =
      ∑ m : Fin n, (@inner ℂ _ _ (fourierMode n m) x) * (fourierMode n m).ofLp j := by
    simp [Finset.sum_apply]
  rw [hsum_ofLp]
  have hterm : ∀ m : Fin n,
      (@inner ℂ _ _ (fourierMode n m) x) * (fourierMode n m).ofLp j =
        ∑ k : Fin n, x.ofLp k * ((n : ℂ)⁻¹ * (zeta n) ^ (((j.val : ℤ) - (k.val : ℤ)) * (m.val : ℤ))) := by
    intro m
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [fourierMode, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, ← Complex.star_def,
      star_zeta_pow]
    have hexp : (zeta n) ^ (-((m.val * k.val : ℕ) : ℤ)) * (zeta n) ^ (m.val * j.val) =
        (zeta n) ^ (((j.val : ℤ) - (k.val : ℤ)) * (m.val : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero n)]
      congr 1; push_cast; ring
    calc x.ofLp k * (star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ (-((m.val * k.val : ℕ) : ℤ))) *
          (((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ (m.val * j.val))
        = x.ofLp k * ((star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ)) *
          ((zeta n) ^ (-((m.val * k.val : ℕ) : ℤ)) * (zeta n) ^ (m.val * j.val))) := by ring
      _ = x.ofLp k * ((n : ℂ)⁻¹ * (zeta n) ^ (((j.val : ℤ) - (k.val : ℤ)) * (m.val : ℤ))) := by
          rw [star_inv_sqrt_mul_self, hexp]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_eq_single j]
  · simp only [sub_self, zero_mul, zpow_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (n : ℂ) * (x.ofLp j * (n : ℂ)⁻¹) = x.ofLp j * ((n : ℂ) * (n : ℂ)⁻¹) := by ring
      _ = x.ofLp j := by rw [mul_inv_cancel₀ hne, mul_one]
  · intro k _ hkj
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_zeta_zpow_fin hn]
    have hndvd : ¬ ((n : ℤ) ∣ ((j.val : ℤ) - (k.val : ℤ))) := by
      rintro ⟨q, hq⟩
      have hj : (j.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr j.isLt
      have hk : (k.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr k.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0
      exact hkj (Fin.ext (by omega))
    simp [hndvd]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma fourier_parseval {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℂ (Fin n)) :
    ‖x‖ ^ 2 = ∑ m : Fin n, ‖@inner ℂ _ _ (fourierMode n m) x‖ ^ 2 := by
  have hx := fourier_expansion hn x
  have hinner : (@inner ℂ _ _ x x) =
      ∑ m : Fin n, ((‖@inner ℂ _ _ (fourierMode n m) x‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hx]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single m]
    · rw [inner_smul_left, inner_smul_right, inner_fourierMode hn m m]
      simp only [↓reduceIte, mul_one]
      have hmul : (starRingEnd ℂ) (@inner ℂ _ _ (fourierMode n m) x) *
          @inner ℂ _ _ (fourierMode n m) x = ((‖@inner ℂ _ _ (fourierMode n m) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact hmul
    · intro l _ hlm
      rw [inner_smul_left, inner_smul_right, inner_fourierMode hn m l]
      simp [Ne.symm hlm]
    · intro h; exact (h (Finset.mem_univ m)).elim
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hinner' : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((∑ m : Fin n, ‖@inner ℂ _ _ (fourierMode n m) x‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum] using hinner
  exact_mod_cast hinner'

lemma inner_fourier_sum {n : ℕ} (hn : 0 < n) (a b : Fin n → ℂ) :
    @inner ℂ _ _ (∑ m : Fin n, a m • fourierMode n m) (∑ l : Fin n, b l • fourierMode n l) =
      ∑ m : Fin n, star (a m) * b m := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single m]
  · rw [inner_smul_left, inner_smul_right, inner_fourierMode hn m m]
    simp only [↓reduceIte, mul_one]; rfl
  · intro l _ hlm
    rw [inner_smul_left, inner_smul_right, inner_fourierMode hn m l]
    simp [Ne.symm hlm]
  · intro h; exact (h (Finset.mem_univ m)).elim

lemma norm_sq_fourier_sum {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) :
    ‖∑ m : Fin n, a m • fourierMode n m‖ ^ 2 = ∑ m : Fin n, ‖a m‖ ^ 2 := by
  have h := inner_fourier_sum hn a a
  rw [inner_self_eq_norm_sq_to_K] at h
  have hsum : ∑ m : Fin n, star (a m) * a m = ((∑ m : Fin n, ‖a m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum] at h
  have h1 : ((‖∑ m : Fin n, a m • fourierMode n m‖ ^ 2 : ℝ) : ℂ) =
      ((∑ m : Fin n, ‖a m‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h
  exact Complex.ofReal_inj.mp h1

/-! ### Action of `H_θ(1)` and matrix elements of `H_θ(c)` in the Fourier basis -/

/-- Eigenvalue `μ_m(θ) = 2 cos(θ + 2π m / n)` of `H_θ(1)` on the `m`-th Fourier mode. -/
noncomputable def unperturbedEig (n : ℕ) (θ : ℝ) (m : Fin n) : ℝ :=
  2 * Real.cos (θ + 2 * Real.pi * (m.val : ℝ) / (n : ℝ))

lemma matApply_weightedCyclicShift_ones {n : ℕ} (hn : 0 < n) (m : Fin n) :
    matApply (weightedCyclicShift (fun _ : Fin n ↦ (1 : ℝ))) (fourierMode n m) =
      ((zeta n) ^ m.val) • fourierMode n m := by
  ext j
  simp only [matApply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, weightedCyclicShift,
    Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩]
  · simp only [↓reduceIte, Complex.ofReal_one, one_mul, fourierMode, WithLp.ofLp_toLp]
    have hpow : (zeta n) ^ (m.val * ((j.val + 1) % n)) =
        (zeta n) ^ m.val * (zeta n) ^ (m.val * j.val) := by
      have hmod : (m.val * ((j.val + 1) % n)) % n = (m.val * (j.val + 1)) % n := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [← zeta_pow_mod hn, hmod, zeta_pow_mod hn, mul_add, mul_one, pow_add, mul_comm]
    rw [hpow]; ring
  · intro k _ hk
    have hne : (j.val + 1) % n ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma matApply_weightedCyclicShift_ones_conjTranspose {n : ℕ} (hn : 0 < n) (m : Fin n) :
    matApply (weightedCyclicShift (fun _ : Fin n ↦ (1 : ℝ)))ᴴ (fourierMode n m) =
      ((zeta n) ^ (-(m.val : ℤ))) • fourierMode n m := by
  ext j
  let prev : Fin n := ⟨(j.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
  have hprev : (prev.val + 1) % n = j.val := by
    dsimp only [prev]
    rw [Nat.mod_add_mod]
    calc (j.val + (n - 1) + 1) % n = (j.val + n) % n := by congr 1; omega
      _ = j.val % n := Nat.add_mod_right _ _
      _ = j.val := Nat.mod_eq_of_lt j.isLt
  simp only [matApply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    weightedCyclicShift, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single prev]
  · simp only [hprev, ↓reduceIte, Complex.ofReal_one, star_one, one_mul, fourierMode,
      WithLp.ofLp_toLp]
    have hpow : (zeta n) ^ (m.val * prev.val) =
        (zeta n) ^ (-(m.val : ℤ)) * (zeta n) ^ (m.val * j.val) := by
      have hsum : (m.val * prev.val + m.val) % n = (m.val * j.val) % n := by
        calc (m.val * prev.val + m.val) % n = (m.val * (prev.val + 1)) % n := by
              rw [mul_add, mul_one]
          _ = (m.val % n * ((prev.val + 1) % n)) % n := Nat.mul_mod _ _ _
          _ = (m.val % n * j.val) % n := by rw [hprev]
          _ = (m.val % n * (j.val % n)) % n := by rw [Nat.mod_eq_of_lt j.isLt]
          _ = (m.val * j.val) % n := (Nat.mul_mod _ _ _).symm
      have hz : (zeta n) ^ (m.val * prev.val) * (zeta n) ^ m.val = (zeta n) ^ (m.val * j.val) := by
        rw [← pow_add, ← zeta_pow_mod hn, hsum, zeta_pow_mod hn]
      rw [← hz, mul_comm ((zeta n) ^ (-(m.val : ℤ))), mul_assoc, ← zpow_natCast (zeta n) m.val,
        ← zpow_add₀ (zeta_ne_zero n), add_neg_cancel, zpow_zero, mul_one]
    rw [hpow]; ring
  · intro k _ hk
    have hne : (k.val + 1) % n ≠ j.val := by
      intro h
      apply hk
      ext
      dsimp only [prev]
      have hklt : k.val < n := k.isLt
      have h1 : (j.val + (n - 1)) % n = ((k.val + 1) % n + (n - 1)) % n := by rw [h]
      rw [h1, Nat.mod_add_mod]
      symm
      calc (k.val + 1 + (n - 1)) % n = (k.val + n) % n := by congr 1; omega
        _ = k.val % n := Nat.add_mod_right _ _
        _ = k.val := Nat.mod_eq_of_lt hklt
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma matApply_shiftHermitian_ones {n : ℕ} (hn : 0 < n) (θ : ℝ) (m : Fin n) :
    matApply (shiftHermitian θ (fun _ : Fin n ↦ (1 : ℝ))) (fourierMode n m) =
      (unperturbedEig n θ m : ℂ) • fourierMode n m := by
  have hlin : matApply (shiftHermitian θ (fun _ : Fin n ↦ (1 : ℝ))) (fourierMode n m) =
      Complex.exp ((θ : ℂ) * Complex.I) •
        matApply (weightedCyclicShift (fun _ : Fin n ↦ (1 : ℝ))) (fourierMode n m) +
      Complex.exp (-((θ : ℂ) * Complex.I)) •
        matApply (weightedCyclicShift (fun _ : Fin n ↦ (1 : ℝ)))ᴴ (fourierMode n m) := by
    ext j
    simp [matApply, shiftHermitian, hermitianPart, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hlin, matApply_weightedCyclicShift_ones hn m,
    matApply_weightedCyclicShift_ones_conjTranspose hn m, smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [zeta_pow, zeta_zpow, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : (θ : ℂ) * Complex.I + (((m.val : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I =
      (((θ + 2 * Real.pi * (m.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have h2 : -((θ : ℂ) * Complex.I) +
      ((((-((m.val : ℤ)) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I =
      -(((θ + 2 * Real.pi * (m.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, h2, exp_ofReal_mul_I_add_neg]
  unfold unperturbedEig
  push_cast; ring

lemma rayleigh_shiftHermitian_ones {n : ℕ} (hn : 0 < n) (θ : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    (rayleigh (shiftHermitian θ (fun _ : Fin n ↦ (1 : ℝ))) x).re =
      ∑ m : Fin n, unperturbedEig n θ m * ‖@inner ℂ _ _ (fourierMode n m) x‖ ^ 2 := by
  let a : Fin n → ℂ := fun m ↦ @inner ℂ _ _ (fourierMode n m) x
  have hx : x = ∑ m : Fin n, a m • fourierMode n m := fourier_expansion hn x
  have hAx : matApply (shiftHermitian θ (fun _ : Fin n ↦ (1 : ℝ))) x =
      ∑ m : Fin n, (a m * (unperturbedEig n θ m : ℂ)) • fourierMode n m := by
    have hlin : matApply (shiftHermitian θ (fun _ : Fin n ↦ (1 : ℝ)))
        (∑ m : Fin n, a m • fourierMode n m) =
        ∑ m : Fin n, a m • matApply (shiftHermitian θ (fun _ : Fin n ↦ (1 : ℝ))) (fourierMode n m) := by
      ext j
      simp [matApply, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]
    conv_lhs => rw [hx, hlin]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [matApply_shiftHermitian_ones hn θ m, smul_smul]
  have hray : rayleigh (shiftHermitian θ (fun _ : Fin n ↦ (1 : ℝ))) x =
      ∑ m : Fin n, star (a m) * (a m * (unperturbedEig n θ m : ℂ)) := by
    unfold rayleigh
    rw [hAx]
    conv_lhs => rw [hx]
    exact inner_fourier_sum hn a (fun m ↦ a m * (unperturbedEig n θ m : ℂ))
  rw [hray, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmul : star (a m) * (a m * (unperturbedEig n θ m : ℂ)) =
      ((unperturbedEig n θ m * ‖a m‖ ^ 2 : ℝ) : ℂ) := by
    calc star (a m) * (a m * (unperturbedEig n θ m : ℂ))
        = (unperturbedEig n θ m : ℂ) * (a m * star (a m)) := by ring
      _ = (unperturbedEig n θ m : ℂ) * ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((unperturbedEig n θ m * ‖a m‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, Complex.ofReal_re]

lemma inner_fourierMode_shiftHermitian {n : ℕ} (hn : 0 < n) (θ : ℝ) (c : Fin n → ℝ) (m l : Fin n) :
    @inner ℂ _ _ (fourierMode n m) (matApply (shiftHermitian θ c) (fourierMode n l)) =
      ((n : ℂ)⁻¹) *
        (Complex.exp ((θ : ℂ) * Complex.I) * (zeta n) ^ l.val +
          Complex.exp (-((θ : ℂ) * Complex.I)) * (zeta n) ^ (-(m.val : ℤ))) *
        fourierCoeff n c ((m.val : ℤ) - (l.val : ℤ)) := by
  have hS : @inner ℂ _ _ (fourierMode n m) (matApply (weightedCyclicShift c) (fourierMode n l)) =
      ((n : ℂ)⁻¹) * (zeta n) ^ l.val * fourierCoeff n c ((m.val : ℤ) - (l.val : ℤ)) := by
    rw [PiLp.inner_apply]
    have hrow : ∀ j : Fin n,
        (matApply (weightedCyclicShift c) (fourierMode n l)).ofLp j =
          (c j : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ l.val * (zeta n) ^ (l.val * j.val) := by
      intro j
      simp only [matApply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, weightedCyclicShift,
        Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩]
      · simp only [↓reduceIte, fourierMode, WithLp.ofLp_toLp]
        have hpow : (zeta n) ^ (l.val * ((j.val + 1) % n)) =
            (zeta n) ^ l.val * (zeta n) ^ (l.val * j.val) := by
          have hmod : (l.val * ((j.val + 1) % n)) % n = (l.val * (j.val + 1)) % n := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [← zeta_pow_mod hn, hmod, zeta_pow_mod hn, mul_add, mul_one, pow_add, mul_comm]
        rw [hpow]; ring
      · intro k _ hk
        have hne : (j.val + 1) % n ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    unfold fourierCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrow j, RCLike.inner_apply]
    simp only [fourierMode, WithLp.ofLp_toLp, map_mul, ← Complex.star_def, star_zeta_pow]
    have hexp : (zeta n) ^ (l.val * j.val) * (zeta n) ^ (-((m.val * j.val : ℕ) : ℤ)) =
        (zeta n) ^ (-(((m.val : ℤ) - (l.val : ℤ)) * (j.val : ℤ))) := by
      rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero n)]
      congr 1; push_cast; ring
    calc ((c j : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ l.val * (zeta n) ^ (l.val * j.val)) *
          (star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ (-((m.val * j.val : ℕ) : ℤ)))
        = (star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ)) * (zeta n) ^ l.val *
          ((c j : ℂ) * ((zeta n) ^ (l.val * j.val) * (zeta n) ^ (-((m.val * j.val : ℕ) : ℤ)))) := by ring
      _ = (n : ℂ)⁻¹ * (zeta n) ^ l.val *
          ((c j : ℂ) * (zeta n) ^ (-(((m.val : ℤ) - (l.val : ℤ)) * (j.val : ℤ)))) := by
          rw [star_inv_sqrt_mul_self, hexp]
  have hSstar : @inner ℂ _ _ (fourierMode n m) (matApply (weightedCyclicShift c)ᴴ (fourierMode n l)) =
      ((n : ℂ)⁻¹) * (zeta n) ^ (-(m.val : ℤ)) * fourierCoeff n c ((m.val : ℤ) - (l.val : ℤ)) := by
    have hadj : @inner ℂ _ _ (fourierMode n m) (matApply (weightedCyclicShift c)ᴴ (fourierMode n l)) =
        star (@inner ℂ _ _ (fourierMode n l) (matApply (weightedCyclicShift c) (fourierMode n m))) := by
      simp only [PiLp.inner_apply, matApply, RCLike.inner_apply,
        Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ← Complex.star_def,
        star_sum, star_mul, star_star, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hadj]
    have hSwapped : @inner ℂ _ _ (fourierMode n l) (matApply (weightedCyclicShift c) (fourierMode n m)) =
        ((n : ℂ)⁻¹) * (zeta n) ^ m.val * fourierCoeff n c ((l.val : ℤ) - (m.val : ℤ)) := by
      -- Same formula with `m` and `l` swapped
      rw [PiLp.inner_apply]
      have hrow : ∀ j : Fin n,
          (matApply (weightedCyclicShift c) (fourierMode n m)).ofLp j =
            (c j : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ m.val * (zeta n) ^ (m.val * j.val) := by
        intro j
        simp only [matApply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, weightedCyclicShift,
          Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩]
        · simp only [↓reduceIte, fourierMode, WithLp.ofLp_toLp]
          have hpow : (zeta n) ^ (m.val * ((j.val + 1) % n)) =
              (zeta n) ^ m.val * (zeta n) ^ (m.val * j.val) := by
            have hmod : (m.val * ((j.val + 1) % n)) % n = (m.val * (j.val + 1)) % n := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            rw [← zeta_pow_mod hn, hmod, zeta_pow_mod hn, mul_add, mul_one, pow_add, mul_comm]
          rw [hpow]; ring
        · intro k _ hk
          have hne : (j.val + 1) % n ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      unfold fourierCoeff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrow j, RCLike.inner_apply]
      simp only [fourierMode, WithLp.ofLp_toLp, map_mul, ← Complex.star_def, star_zeta_pow]
      have hexp : (zeta n) ^ (m.val * j.val) * (zeta n) ^ (-((l.val * j.val : ℕ) : ℤ)) =
          (zeta n) ^ (-(((l.val : ℤ) - (m.val : ℤ)) * (j.val : ℤ))) := by
        rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero n)]
        congr 1; push_cast; ring
      calc ((c j : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ m.val * (zeta n) ^ (m.val * j.val)) *
            (star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (zeta n) ^ (-((l.val * j.val : ℕ) : ℤ)))
          = (star ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ)) * (zeta n) ^ m.val *
            ((c j : ℂ) * ((zeta n) ^ (m.val * j.val) * (zeta n) ^ (-((l.val * j.val : ℕ) : ℤ)))) := by ring
        _ = (n : ℂ)⁻¹ * (zeta n) ^ m.val *
            ((c j : ℂ) * (zeta n) ^ (-(((l.val : ℤ) - (m.val : ℤ)) * (j.val : ℤ)))) := by
            rw [star_inv_sqrt_mul_self, hexp]
    rw [hSwapped, star_mul, star_mul, star_fourierCoeff, star_zeta_pow]
    have hinv : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, map_natCast]
    have hneg : -((l.val : ℤ) - (m.val : ℤ)) = (m.val : ℤ) - (l.val : ℤ) := by ring
    rw [hinv, hneg]
    ring
  have hdecomp : matApply (shiftHermitian θ c) (fourierMode n l) =
      Complex.exp ((θ : ℂ) * Complex.I) • matApply (weightedCyclicShift c) (fourierMode n l) +
      Complex.exp (-((θ : ℂ) * Complex.I)) • matApply (weightedCyclicShift c)ᴴ (fourierMode n l) := by
    ext j
    simp [matApply, shiftHermitian, hermitianPart, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hdecomp, inner_add_right, inner_smul_right, inner_smul_right, hS, hSstar]
  ring

/-! ### Operator bound `|⟪x, H_θ(c) y⟫| ≤ 2 M ‖x‖ ‖y‖` -/

lemma norm_inner_shiftHermitian_le {n : ℕ} (hn : 0 < n) (θ : ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : ∀ i, |c i| ≤ M) (x y : EuclideanSpace ℂ (Fin n)) :
    ‖@inner ℂ _ _ x (matApply (shiftHermitian θ c) y)‖ ≤ 2 * M * ‖x‖ * ‖y‖ := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c ⟨0, hn⟩)) (hM ⟨0, hn⟩)
  have hS : ∀ (u v : EuclideanSpace ℂ (Fin n)),
      ‖@inner ℂ _ _ u (matApply (weightedCyclicShift c) v)‖ ≤ M * ‖u‖ * ‖v‖ := by
    intro u v
    have hsum : @inner ℂ _ _ u (matApply (weightedCyclicShift c) v) =
        ∑ i : Fin n, star (u.ofLp i) * (c i : ℂ) * v.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : (matApply (weightedCyclicShift c) v).ofLp i =
          (c i : ℂ) * v.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
        simp only [matApply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, weightedCyclicShift,
          Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩]
        · simp
        · intro j _ hj
          have hne : (i.val + 1) % n ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hrow, RCLike.inner_apply, ← Complex.star_def]; ring
    rw [hsum]
    let nextP : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
        invFun := fun i ↦ ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
        left_inv := fun i ↦ by
          ext; dsimp only; rw [Nat.mod_add_mod]
          calc (i.val + 1 + (n - 1)) % n = (i.val + n) % n := by congr 1; omega
            _ = i.val % n := Nat.add_mod_right _ _
            _ = i.val := Nat.mod_eq_of_lt i.isLt
        right_inv := fun i ↦ by
          ext; dsimp only; rw [Nat.mod_add_mod]
          calc (i.val + (n - 1) + 1) % n = (i.val + n) % n := by congr 1; omega
            _ = i.val % n := Nat.add_mod_right _ _
            _ = i.val := Nat.mod_eq_of_lt i.isLt }
    have htri : ‖∑ i : Fin n, star (u.ofLp i) * (c i : ℂ) * v.ofLp (nextP i)‖ ≤
        M * ∑ i : Fin n, ‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖ := by
      calc ‖∑ i : Fin n, star (u.ofLp i) * (c i : ℂ) * v.ofLp (nextP i)‖
          ≤ ∑ i : Fin n, ‖star (u.ofLp i) * (c i : ℂ) * v.ofLp (nextP i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, M * (‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |c i| ≤ M := hM i
            have hp : 0 ≤ ‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            nlinarith
        _ = M * ∑ i : Fin n, ‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖ := (Finset.mul_sum _ _ _).symm
    have hcs : ∑ i : Fin n, ‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖ ≤ ‖u‖ * ‖v‖ := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun i ↦ ‖u.ofLp i‖) (fun i ↦ ‖v.ofLp (nextP i)‖)
      have hu_sq : ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hv_sq : ∑ i : Fin n, ‖v.ofLp (nextP i)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [Equiv.sum_comp nextP (fun k ↦ ‖v.ofLp k‖ ^ 2), EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hu_sq, hv_sq] at hsq
      have hnonneg : 0 ≤ ∑ i : Fin n, ‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖ :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hprod : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
      nlinarith
    have hmul : M * ∑ i : Fin n, ‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖ ≤ M * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hcs hM0
    calc ‖∑ i : Fin n, star (u.ofLp i) * (c i : ℂ) * v.ofLp (nextP i)‖
        ≤ M * ∑ i : Fin n, ‖u.ofLp i‖ * ‖v.ofLp (nextP i)‖ := htri
      _ ≤ M * (‖u‖ * ‖v‖) := hmul
      _ = M * ‖u‖ * ‖v‖ := by ring
  have hdecomp : matApply (shiftHermitian θ c) y =
      Complex.exp ((θ : ℂ) * Complex.I) • matApply (weightedCyclicShift c) y +
      Complex.exp (-((θ : ℂ) * Complex.I)) • matApply (weightedCyclicShift c)ᴴ y := by
    ext j
    simp [matApply, shiftHermitian, hermitianPart, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hadj : @inner ℂ _ _ x (matApply (weightedCyclicShift c)ᴴ y) =
      star (@inner ℂ _ _ y (matApply (weightedCyclicShift c) x)) := by
    simp only [PiLp.inner_apply, matApply, RCLike.inner_apply,
      Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ← Complex.star_def,
      star_sum, star_mul, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdecomp, inner_add_right, inner_smul_right, inner_smul_right, hadj]
  have he1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have he2 : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    have : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I (-θ)
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) * @inner ℂ _ _ x (matApply (weightedCyclicShift c) y) +
        Complex.exp (-((θ : ℂ) * Complex.I)) * star (@inner ℂ _ _ y (matApply (weightedCyclicShift c) x))‖
      ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * @inner ℂ _ _ x (matApply (weightedCyclicShift c) y)‖ +
        ‖Complex.exp (-((θ : ℂ) * Complex.I)) * star (@inner ℂ _ _ y (matApply (weightedCyclicShift c) x))‖ :=
          norm_add_le _ _
    _ = ‖@inner ℂ _ _ x (matApply (weightedCyclicShift c) y)‖ +
        ‖@inner ℂ _ _ y (matApply (weightedCyclicShift c) x)‖ := by
          rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul, norm_star]
    _ ≤ M * ‖x‖ * ‖y‖ + M * ‖y‖ * ‖x‖ := add_le_add (hS x y) (hS y x)
    _ = 2 * M * ‖x‖ * ‖y‖ := by ring

lemma shiftHermitian_perturbation {n : ℕ} (θ : ℝ) (ε : ℝ) (c : Fin n → ℝ) :
    shiftHermitian θ (fun j ↦ 1 + ε * c j) =
      shiftHermitian θ (fun _ ↦ 1) + (ε : ℂ) • shiftHermitian θ c := by
  have hw : (fun j : Fin n ↦ (1 : ℝ) + ε * c j) = (fun _ ↦ (1 : ℝ)) + ε • c := by
    ext j; simp
  rw [hw, shiftHermitian, weightedCyclicShift_add, weightedCyclicShift_smul,
    hermitianPart_add, hermitianPart_smul_real]

/-! ### First-order perturbation at `θ = π / n` (Equation (1)) -/

private lemma unperturbedEig_pi_div_n_zero {n : ℕ} (hn : 4 ≤ n) :
    unperturbedEig n (Real.pi / (n : ℝ)) ⟨0, by omega⟩ = 2 * Real.cos (Real.pi / (n : ℝ)) := by
  simp [unperturbedEig]

private lemma unperturbedEig_pi_div_n_last {n : ℕ} (hn : 4 ≤ n) :
    unperturbedEig n (Real.pi / (n : ℝ)) ⟨n - 1, by omega⟩ = 2 * Real.cos (Real.pi / (n : ℝ)) := by
  unfold unperturbedEig
  dsimp only
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi / (n : ℝ) + 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ) =
      2 * Real.pi - Real.pi / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_ne]; ring
  rw [harg, Real.cos_two_pi_sub]

private lemma unperturbedEig_pi_div_n_gap {n : ℕ} (hn : 4 ≤ n) (m : Fin n)
    (hm0 : m.val ≠ 0) (hmlast : m.val ≠ n - 1) :
    unperturbedEig n (Real.pi / (n : ℝ)) m ≤ 2 * Real.cos (3 * Real.pi / (n : ℝ)) := by
  unfold unperturbedEig
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg : Real.pi / (n : ℝ) + 2 * Real.pi * (m.val : ℝ) / (n : ℝ) =
      ((2 * (m.val : ℝ) + 1) * Real.pi) / (n : ℝ) := by ring
  rw [harg]
  have hm_ge : (1 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (show 1 ≤ m.val by omega)
  have hm_le : (m.val : ℝ) ≤ (n : ℝ) - 2 := by
    have : m.val + 2 ≤ n := by omega
    have hcast : (m.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hlow : 3 * Real.pi / (n : ℝ) ≤ ((2 * (m.val : ℝ) + 1) * Real.pi) / (n : ℝ) := by
    rw [div_le_div_iff_of_pos_right hn_pos]
    nlinarith [Real.pi_pos]
  have hhigh : ((2 * (m.val : ℝ) + 1) * Real.pi) / (n : ℝ) ≤ 2 * Real.pi - 3 * Real.pi / (n : ℝ) := by
    have hsub : 2 * Real.pi - 3 * Real.pi / (n : ℝ) = (2 * (n : ℝ) - 3) * Real.pi / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    rw [hsub, div_le_div_iff_of_pos_right hn_pos]
    nlinarith [Real.pi_pos]
  have h3_le_pi : 3 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have h3_nonneg : 0 ≤ 3 * Real.pi / (n : ℝ) := by positivity
  set φ : ℝ := ((2 * (m.val : ℝ) + 1) * Real.pi) / (n : ℝ)
  have hcos : Real.cos φ ≤ Real.cos (3 * Real.pi / (n : ℝ)) := by
    by_cases hpi : φ ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨h3_nonneg, h3_le_pi⟩ ⟨le_trans h3_nonneg hlow, hpi⟩ hlow
    · push Not at hpi
      rw [← Real.cos_two_pi_sub φ]
      have h2pi_low : 3 * Real.pi / (n : ℝ) ≤ 2 * Real.pi - φ := by linarith
      have h2pi_high : 2 * Real.pi - φ ≤ Real.pi := by linarith
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨h3_nonneg, h3_le_pi⟩ ⟨le_trans h3_nonneg h2pi_low, h2pi_high⟩ h2pi_low
  linarith

private lemma gap_pi_div_n_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < 2 * Real.cos (Real.pi / (n : ℝ)) - 2 * Real.cos (3 * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : Real.pi / (n : ℝ) < 3 * Real.pi / (n : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hn_pos]; nlinarith [Real.pi_pos]
  have h3le : 3 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos ⟨by positivity, le_trans (le_of_lt hlt) h3le⟩
    ⟨by positivity, h3le⟩ hlt
  linarith

private lemma inner_V_pi_div_n_00 {n : ℕ} (hn : 4 ≤ n) (c : Fin n → ℝ) :
    @inner ℂ _ _ (fourierMode n ⟨0, by omega⟩)
      (matApply (shiftHermitian (Real.pi / (n : ℝ)) c) (fourierMode n ⟨0, by omega⟩)) =
      (((2 / (n : ℝ)) * Real.cos (Real.pi / (n : ℝ)) * (∑ j : Fin n, c j) : ℝ) : ℂ) := by
  rw [inner_fourierMode_shiftHermitian (by omega : 0 < n)]
  simp only [pow_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one, sub_self, fourierCoeff_zero]
  rw [exp_ofReal_mul_I_add_neg]
  push_cast; ring

private lemma inner_V_pi_div_n_last_last {n : ℕ} (hn : 4 ≤ n) (c : Fin n → ℝ) :
    @inner ℂ _ _ (fourierMode n ⟨n - 1, by omega⟩)
      (matApply (shiftHermitian (Real.pi / (n : ℝ)) c) (fourierMode n ⟨n - 1, by omega⟩)) =
      (((2 / (n : ℝ)) * Real.cos (Real.pi / (n : ℝ)) * (∑ j : Fin n, c j) : ℝ) : ℂ) := by
  rw [inner_fourierMode_shiftHermitian (by omega : 0 < n)]
  simp only [sub_self, fourierCoeff_zero]
  have hz1 : (zeta n) ^ (n - 1) = Complex.exp (((-(2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have h1 : (zeta n) ^ (n - 1) = (zeta n) ^ (((n - 1 : ℕ) : ℤ) - (n : ℤ)) := by
      rw [zeta_zpow_sub_n (by omega : 0 < n), zpow_natCast]
    have hsub : ((n - 1 : ℕ) : ℤ) - (n : ℤ) = -1 := by omega
    rw [h1, hsub, zeta_zpow]
    congr 1; push_cast; ring
  have hz2 : (zeta n) ^ (-((n - 1 : ℕ) : ℤ)) = Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have h1 : (zeta n) ^ (-((n - 1 : ℕ) : ℤ)) = (zeta n) ^ (-((n - 1 : ℕ) : ℤ) + (n : ℤ)) :=
      (zeta_zpow_add_n (by omega : 0 < n) _).symm
    have hadd : -((n - 1 : ℕ) : ℤ) + (n : ℤ) = 1 := by omega
    rw [h1, hadd, zeta_zpow]
    congr 1; push_cast; ring
  rw [hz1, hz2, ← Complex.exp_add, ← Complex.exp_add]
  have ha1 : (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I +
      ((-(2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
      -(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have ha2 : (-(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) +
      ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [ha1, ha2, add_comm, exp_ofReal_mul_I_add_neg]
  push_cast; ring

private lemma inner_V_pi_div_n_0_last {n : ℕ} (hn : 4 ≤ n) (c : Fin n → ℝ) :
    @inner ℂ _ _ (fourierMode n ⟨0, by omega⟩)
      (matApply (shiftHermitian (Real.pi / (n : ℝ)) c) (fourierMode n ⟨n - 1, by omega⟩)) =
      ((2 / (n : ℂ)) * Complex.exp (-(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I))) *
        fourierCoeff n c 1 := by
  rw [inner_fourierMode_shiftHermitian (by omega : 0 < n)]
  have hz1 : (zeta n) ^ (n - 1) = Complex.exp (((-(2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have h1 : (zeta n) ^ (n - 1) = (zeta n) ^ (((n - 1 : ℕ) : ℤ) - (n : ℤ)) := by
      rw [zeta_zpow_sub_n (by omega : 0 < n), zpow_natCast]
    have hsub : ((n - 1 : ℕ) : ℤ) - (n : ℤ) = -1 := by omega
    rw [h1, hsub, zeta_zpow]
    congr 1; push_cast; ring
  have hfc : fourierCoeff n c (((0 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) = fourierCoeff n c 1 := by
    have h := fourierCoeff_periodic (by omega : 0 < n) c (((0 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ))
    have h1 : (((0 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) + (n : ℤ) = 1 := by omega
    rw [h1] at h
    exact h.symm
  rw [hz1, hfc]
  simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one]
  rw [← Complex.exp_add]
  have ha : (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I +
      ((-(2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
      -(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [ha]; ring

/-- Exact first-order lower bound at `θ = π / n` (Equation (1), with zero error term). -/
theorem shiftSupport_pi_div_n_ge {n : ℕ} (hn : 4 ≤ n) (c : Fin n → ℝ) (ε : ℝ) :
    2 * Real.cos (Real.pi / (n : ℝ)) +
      (2 * ε / (n : ℝ)) *
        (Real.cos (Real.pi / (n : ℝ)) * (∑ j : Fin n, c j) + ‖fourierCoeff n c 1‖) ≤
      shiftSupport (Real.pi / (n : ℝ)) (fun j ↦ 1 + ε * c j) := by
  have hn0 : 0 < n := by omega
  set θ : ℝ := Real.pi / (n : ℝ)
  set f0 := fourierMode n ⟨0, hn0⟩
  set fl := fourierMode n ⟨n - 1, by omega⟩
  set z : ℂ := Complex.exp (-((θ : ℂ) * Complex.I)) * fourierCoeff n c 1
  -- Choose unit phase `ω` such that `ω * z = ‖z‖ = ‖ĉ_1‖`
  let ω : ℂ := if z = 0 then 1 else Complex.exp (-(z.arg : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs
    · exact norm_one
    · have : -(z.arg : ℂ) * Complex.I = ((-z.arg : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  have hω_mul : ω * z = (‖fourierCoeff n c 1‖ : ℂ) := by
    have hz_norm : ‖z‖ = ‖fourierCoeff n c 1‖ := by
      dsimp only [z]
      rw [norm_mul]
      have : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← hz_norm]
    dsimp only [ω]
    split_ifs with hz0
    · simp [hz0]
    · have hpol := Complex.norm_mul_exp_arg_mul_I z
      calc Complex.exp (-(z.arg : ℂ) * Complex.I) * z
          = Complex.exp (-(z.arg : ℂ) * Complex.I) * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by
              rw [hpol]
        _ = (‖z‖ : ℂ) * (Complex.exp (-(z.arg : ℂ) * Complex.I) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) := by
              rw [← Complex.exp_add]; simp
  let invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let y : EuclideanSpace ℂ (Fin n) := invSqrt2 • f0 + (invSqrt2 * ω) • fl
  have hy_norm : ‖y‖ = 1 := by
    have hne : (⟨0, hn0⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsq : ‖y‖ ^ 2 = 1 := by
      have h1 : @inner ℂ _ _ y y = 1 := by
        dsimp only [y, f0, fl]
        rw [inner_add_left, inner_add_right, inner_add_right]
        simp only [inner_smul_left, inner_smul_right,
          inner_fourierMode hn0 ⟨0, hn0⟩ ⟨0, hn0⟩,
          inner_fourierMode hn0 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩,
          inner_fourierMode hn0 ⟨0, hn0⟩ ⟨n - 1, by omega⟩,
          inner_fourierMode hn0 ⟨n - 1, by omega⟩ ⟨0, hn0⟩,
          ↓reduceIte, hne, hne.symm, mul_zero, mul_one, add_zero, zero_add]
        have his : (starRingEnd ℂ) invSqrt2 * invSqrt2 = ((2 : ℝ)⁻¹ : ℂ) := by
          dsimp only [invSqrt2]
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
          have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
          rw [this, Complex.ofReal_inv, Complex.ofReal_ofNat]
        have hωs : (starRingEnd ℂ) ω * ω = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
        calc invSqrt2 * (starRingEnd ℂ) invSqrt2 +
              invSqrt2 * ω * (starRingEnd ℂ) (invSqrt2 * ω)
            = ((starRingEnd ℂ) invSqrt2 * invSqrt2) * (1 + (starRingEnd ℂ) ω * ω) := by
                rw [map_mul]; ring
          _ = ((2 : ℝ)⁻¹ : ℂ) * (1 + 1) := by rw [his, hωs]
          _ = 1 := by norm_num
      rw [inner_self_eq_norm_sq_to_K] at h1
      have h2 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        simpa [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h1
      exact Complex.ofReal_inj.mp h2
    nlinarith [norm_nonneg y]
  have hle := rayleigh_hermitianPart_le_supportMax hn0 θ (weightedCyclicShift (fun j ↦ 1 + ε * c j)) hy_norm
  -- Evaluate `rayleigh (shiftHermitian θ (1 + ε c)) y`
  have h0_eval : (rayleigh (shiftHermitian θ (fun _ ↦ 1)) y).re = 2 * Real.cos θ := by
    have hAy : matApply (shiftHermitian θ (fun _ ↦ 1)) y = ((2 * Real.cos θ : ℝ) : ℂ) • y := by
      have hlin : matApply (shiftHermitian θ (fun _ ↦ 1)) (invSqrt2 • f0 + (invSqrt2 * ω) • fl) =
          invSqrt2 • matApply (shiftHermitian θ (fun _ ↦ 1)) f0 +
          (invSqrt2 * ω) • matApply (shiftHermitian θ (fun _ ↦ 1)) fl := by
        ext j
        simp [matApply, Matrix.mulVec_add, Matrix.mulVec_smul]
      dsimp only [y]
      rw [hlin]
      dsimp only [f0, fl, θ]
      rw [matApply_shiftHermitian_ones hn0 (Real.pi / (n : ℝ)) ⟨0, hn0⟩,
        matApply_shiftHermitian_ones hn0 (Real.pi / (n : ℝ)) ⟨n - 1, by omega⟩,
        unperturbedEig_pi_div_n_zero hn, unperturbedEig_pi_div_n_last hn]
      simp only [smul_smul, smul_add, mul_comm]
    unfold rayleigh
    rw [hAy, inner_smul_right, inner_self_eq_norm_sq_to_K, hy_norm]
    simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
  have hV_eval : (rayleigh (shiftHermitian θ c) y).re =
      (2 / (n : ℝ)) * (Real.cos θ * (∑ j : Fin n, c j) + ‖fourierCoeff n c 1‖) := by
    have hVlin : matApply (shiftHermitian θ c) y =
        invSqrt2 • matApply (shiftHermitian θ c) f0 +
        (invSqrt2 * ω) • matApply (shiftHermitian θ c) fl := by
      ext j; dsimp only [y]; simp [matApply, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hray : rayleigh (shiftHermitian θ c) y =
        ((2 : ℝ)⁻¹ : ℂ) * @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) f0) +
        ((2 : ℝ)⁻¹ : ℂ) * ω * @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl) +
        ((2 : ℝ)⁻¹ : ℂ) * star ω * @inner ℂ _ _ fl (matApply (shiftHermitian θ c) f0) +
        ((2 : ℝ)⁻¹ : ℂ) * @inner ℂ _ _ fl (matApply (shiftHermitian θ c) fl) := by
      unfold rayleigh
      rw [hVlin]
      dsimp only [y]
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right]
      have his : (starRingEnd ℂ) invSqrt2 * invSqrt2 = ((2 : ℝ)⁻¹ : ℂ) := by
        dsimp only [invSqrt2]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
        have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        rw [this, Complex.ofReal_inv, Complex.ofReal_ofNat]
      have hωs : (starRingEnd ℂ) ω * ω = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
      have hmul : (starRingEnd ℂ) (invSqrt2 * ω) = (starRingEnd ℂ) invSqrt2 * star ω := by
        rw [map_mul]; rfl
      rw [hmul]
      have hs : star ω = (starRingEnd ℂ) ω := rfl
      linear_combination
        @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) f0) * his +
        (ω * @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl)) * his +
        (star ω * @inner ℂ _ _ fl (matApply (shiftHermitian θ c) f0)) * his +
        @inner ℂ _ _ fl (matApply (shiftHermitian θ c) fl) *
          (((starRingEnd ℂ) ω * ω) * his + ((2 : ℝ)⁻¹ : ℂ) * hωs) +
        ((starRingEnd ℂ) invSqrt2 * invSqrt2 * ω * @inner ℂ _ _ fl (matApply (shiftHermitian θ c) fl)) * hs
    have hfl0 : @inner ℂ _ _ fl (matApply (shiftHermitian θ c) f0) =
        star (@inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl)) :=
      inner_matApply_hermitian_symm (isHermitian_hermitianPart θ (weightedCyclicShift c)) fl f0
    rw [hray, hfl0]
    dsimp only [f0, fl, θ]
    rw [inner_V_pi_div_n_00 hn c, inner_V_pi_div_n_last_last hn c,
      inner_V_pi_div_n_0_last hn c]
    have hoff : ω * ((2 / (n : ℂ)) * Complex.exp (-(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
        fourierCoeff n c 1) = (((2 / (n : ℝ)) * ‖fourierCoeff n c 1‖ : ℝ) : ℂ) := by
      have : ω * ((2 / (n : ℂ)) * Complex.exp (-(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
          fourierCoeff n c 1) = (2 / (n : ℂ)) * (ω * z) := by dsimp only [z, θ]; ring
      rw [this, hω_mul]; push_cast; ring
    have hoff_star : star ω * star ((2 / (n : ℂ)) *
        Complex.exp (-(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)) * fourierCoeff n c 1) =
        (((2 / (n : ℝ)) * ‖fourierCoeff n c 1‖ : ℝ) : ℂ) := by
      rw [← star_mul, mul_comm, hoff, Complex.star_def, Complex.conj_ofReal]
    rw [mul_assoc ((2 : ℝ)⁻¹ : ℂ) ω, hoff, mul_assoc ((2 : ℝ)⁻¹ : ℂ) (star ω), hoff_star]
    have h2re : (((2 : ℝ)⁻¹ : ℂ)).re = (2 : ℝ)⁻¹ := by norm_num
    have h2im : (((2 : ℝ)⁻¹ : ℂ)).im = 0 := by norm_num
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      h2re, h2im, mul_zero, sub_zero]
    ring
  have htotal : (rayleigh (shiftHermitian θ (fun j ↦ 1 + ε * c j)) y).re =
      2 * Real.cos θ +
      (2 * ε / (n : ℝ)) * (Real.cos θ * (∑ j : Fin n, c j) + ‖fourierCoeff n c 1‖) := by
    rw [shiftHermitian_perturbation, rayleigh_add, rayleigh_smul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h0_eval, hV_eval]
    ring
  linarith

/-- First-order upper bound at `θ = π / n` with explicit `O(ε²)` error (Equation (1)). -/
theorem shiftSupport_pi_div_n_le {n : ℕ} (hn : 4 ≤ n) (c : Fin n → ℝ) (M : ℝ)
    (hM : ∀ i, |c i| ≤ M) :
    ∃ (ε₀ C₁ : ℝ), 0 < ε₀ ∧ 0 ≤ C₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      shiftSupport (Real.pi / (n : ℝ)) (fun j ↦ 1 + ε * c j) ≤
        2 * Real.cos (Real.pi / (n : ℝ)) +
          (2 * ε / (n : ℝ)) *
            (Real.cos (Real.pi / (n : ℝ)) * (∑ j : Fin n, c j) + ‖fourierCoeff n c 1‖) +
          C₁ * ε ^ 2 := by
  have hn0 : 0 < n := by omega
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c ⟨0, hn0⟩)) (hM ⟨0, hn0⟩)
  set θ : ℝ := Real.pi / (n : ℝ)
  set δ₁ : ℝ := 2 * Real.cos θ - 2 * Real.cos (3 * Real.pi / (n : ℝ))
  have hδ₁ : 0 < δ₁ := gap_pi_div_n_pos hn
  set A₁ : ℝ := (2 / (n : ℝ)) * (Real.cos θ * (∑ j : Fin n, c j) + ‖fourierCoeff n c 1‖)
  let B : ℝ := 2 * M + |A₁| + 1
  have hB : 0 < B := by positivity
  refine ⟨δ₁ / (2 * B), 8 * M ^ 2 / δ₁, by positivity, by positivity, ?_⟩
  intro ε hε hε_le
  rw [shiftSupport, supportMax_le_iff hn0 θ]
  intro x hx
  -- Split `x = y + z` with `y ∈ span{f_0, f_{n-1}}` and `z` orthogonal to `{f_0, f_{n-1}}`
  let a : Fin n → ℂ := fun m ↦ @inner ℂ _ _ (fourierMode n m) x
  let f0 := fourierMode n ⟨0, hn0⟩
  let fl := fourierMode n ⟨n - 1, by omega⟩
  let y : EuclideanSpace ℂ (Fin n) := a ⟨0, hn0⟩ • f0 + a ⟨n - 1, by omega⟩ • fl
  let z : EuclideanSpace ℂ (Fin n) :=
    ∑ m : Fin n, (if m.val = 0 ∨ m.val = n - 1 then (0 : ℂ) else a m) • fourierMode n m
  have hne0l : (⟨0, hn0⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hy_sum : y = ∑ m : Fin n, (if m.val = 0 ∨ m.val = n - 1 then a m else 0) • fourierMode n m := by
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, hn0⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)))]
    · rw [Finset.sum_pair hne0l]
      simp [y, f0, fl]
    · intro m _ hm
      have hm' : ¬ (m.val = 0 ∨ m.val = n - 1) := by
        intro h; apply hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; exact h
      simp [hm']
  have hxyz : x = y + z := by
    have hx_exp := fourier_expansion hn0 x
    have hsplit : (∑ m : Fin n, a m • fourierMode n m) = y + z := by
      rw [hy_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val = 0 ∨ m.val = n - 1 <;> simp [hm]
    exact hx_exp.trans hsplit
  have hy_norm_sq : ‖y‖ ^ 2 = ‖a ⟨0, hn0⟩‖ ^ 2 + ‖a ⟨n - 1, by omega⟩‖ ^ 2 := by
    rw [hy_sum, norm_sq_fourier_sum hn0]
    rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, hn0⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)))]
    · rw [Finset.sum_pair hne0l]; simp
    · intro m _ hm
      have hm' : ¬ (m.val = 0 ∨ m.val = n - 1) := by
        intro h; apply hm; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; exact h
      simp [hm']
  have hz_norm_sq : ‖z‖ ^ 2 = ∑ m : Fin n, if m.val = 0 ∨ m.val = n - 1 then 0 else ‖a m‖ ^ 2 := by
    rw [norm_sq_fourier_sum hn0]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0 ∨ m.val = n - 1 <;> simp [hm]
  have hpyth : ‖y‖ ^ 2 + ‖z‖ ^ 2 = 1 := by
    have hp := fourier_parseval hn0 x
    rw [hx, one_pow] at hp
    rw [hy_norm_sq, hz_norm_sq]
    have hsplit : ∑ m : Fin n, ‖a m‖ ^ 2 =
        (‖a ⟨0, hn0⟩‖ ^ 2 + ‖a ⟨n - 1, by omega⟩‖ ^ 2) +
        ∑ m : Fin n, if m.val = 0 ∨ m.val = n - 1 then 0 else ‖a m‖ ^ 2 := by
      have hpair : ‖a ⟨0, hn0⟩‖ ^ 2 + ‖a ⟨n - 1, by omega⟩‖ ^ 2 =
          ∑ m : Fin n, if m.val = 0 ∨ m.val = n - 1 then ‖a m‖ ^ 2 else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, hn0⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)))]
        · rw [Finset.sum_pair hne0l]; simp
        · intro m _ hm
          have hm' : ¬ (m.val = 0 ∨ m.val = n - 1) := by
            intro h; apply hm; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; exact h
          simp [hm']
      rw [hpair, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val = 0 ∨ m.val = n - 1 <;> simp [hm]
    linarith
  have hy_le_one : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y, sq_nonneg ‖z‖]
  -- Bound the unperturbed term `Re ⟪x, H_0 x⟫ ≤ 2 cos(θ) - δ₁ ‖z‖²`
  have hH0_le : (rayleigh (shiftHermitian θ (fun _ ↦ 1)) x).re ≤ 2 * Real.cos θ - δ₁ * ‖z‖ ^ 2 := by
    rw [rayleigh_shiftHermitian_ones hn0 θ x]
    have hbound : ∑ m : Fin n, unperturbedEig n θ m * ‖a m‖ ^ 2 ≤
        ∑ m : Fin n, (2 * Real.cos θ * ‖a m‖ ^ 2 -
          δ₁ * (if m.val = 0 ∨ m.val = n - 1 then 0 else ‖a m‖ ^ 2)) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hm : m.val = 0 ∨ m.val = n - 1
      · rcases hm with h0 | hl
        · have hm0 : m = ⟨0, hn0⟩ := Fin.ext h0
          rw [hm0]; dsimp only [θ]; rw [unperturbedEig_pi_div_n_zero hn]; simp
        · have hml : m = ⟨n - 1, by omega⟩ := Fin.ext hl
          rw [hml]; dsimp only [θ]; rw [unperturbedEig_pi_div_n_last hn]; simp
      · push Not at hm
        have hgap := unperturbedEig_pi_div_n_gap hn m hm.1 hm.2
        have hcond : ¬ (m.val = 0 ∨ m.val = n - 1) := by tauto
        simp only [hcond, ↓reduceIte]
        nlinarith [sq_nonneg ‖a m‖]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hz_norm_sq] at hbound
    have hsum1 : ∑ m : Fin n, ‖a m‖ ^ 2 = 1 := by
      have hp := fourier_parseval hn0 x
      rw [hx, one_pow] at hp
      exact hp.symm
    rw [hsum1, mul_one] at hbound
    exact hbound
  -- Bound the `y`-block perturbation `Re ⟪y, V y⟫ ≤ A₁ ‖y‖²`
  have hVyy : (rayleigh (shiftHermitian θ c) y).re ≤ A₁ * ‖y‖ ^ 2 := by
    have hVlin : matApply (shiftHermitian θ c) y =
        a ⟨0, hn0⟩ • matApply (shiftHermitian θ c) f0 +
        a ⟨n - 1, by omega⟩ • matApply (shiftHermitian θ c) fl := by
      ext j; dsimp only [y]; simp [matApply, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hfl0 : @inner ℂ _ _ fl (matApply (shiftHermitian θ c) f0) =
        star (@inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl)) :=
      inner_matApply_hermitian_symm (isHermitian_hermitianPart θ (weightedCyclicShift c)) fl f0
    have hray : rayleigh (shiftHermitian θ c) y =
        (((2 / (n : ℝ)) * Real.cos θ * (∑ j : Fin n, c j) : ℝ) : ℂ) *
          ((‖a ⟨0, hn0⟩‖ ^ 2 + ‖a ⟨n - 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) +
        (star (a ⟨0, hn0⟩) * a ⟨n - 1, by omega⟩ * @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl) +
          star (star (a ⟨0, hn0⟩) * a ⟨n - 1, by omega⟩ * @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl))) := by
      unfold rayleigh
      rw [hVlin]
      dsimp only [y]
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, hfl0]
      have h00 : @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) f0) =
          (((2 / (n : ℝ)) * Real.cos θ * (∑ j : Fin n, c j) : ℝ) : ℂ) :=
        inner_V_pi_div_n_00 hn c
      have hll : @inner ℂ _ _ fl (matApply (shiftHermitian θ c) fl) =
          (((2 / (n : ℝ)) * Real.cos θ * (∑ j : Fin n, c j) : ℝ) : ℂ) :=
        inner_V_pi_div_n_last_last hn c
      rw [h00, hll]
      set K : ℂ := (((2 / (n : ℝ)) * Real.cos θ * (∑ j : Fin n, c j) : ℝ) : ℂ)
      have ha0 : a ⟨0, hn0⟩ * ((starRingEnd ℂ) (a ⟨0, hn0⟩) * K) = K * ((‖a ⟨0, hn0⟩‖ ^ 2 : ℝ) : ℂ) := by
        calc a ⟨0, hn0⟩ * ((starRingEnd ℂ) (a ⟨0, hn0⟩) * K)
            = K * (a ⟨0, hn0⟩ * (starRingEnd ℂ) (a ⟨0, hn0⟩)) := by ring
          _ = K * ((‖a ⟨0, hn0⟩‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hal : a ⟨n - 1, by omega⟩ * ((starRingEnd ℂ) (a ⟨n - 1, by omega⟩) * K) =
          K * ((‖a ⟨n - 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) := by
        calc a ⟨n - 1, by omega⟩ * ((starRingEnd ℂ) (a ⟨n - 1, by omega⟩) * K)
            = K * (a ⟨n - 1, by omega⟩ * (starRingEnd ℂ) (a ⟨n - 1, by omega⟩)) := by ring
          _ = K * ((‖a ⟨n - 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [ha0, hal]
      simp only [star_mul, star_star, Complex.ofReal_add]
      have hs0 : (starRingEnd ℂ) (a ⟨0, hn0⟩) = star (a ⟨0, hn0⟩) := rfl
      have hsl : (starRingEnd ℂ) (a ⟨n - 1, by omega⟩) = star (a ⟨n - 1, by omega⟩) := rfl
      rw [hs0, hsl]
      ring
    rw [hray, Complex.add_re]
    have hre1 : ((((2 / (n : ℝ)) * Real.cos θ * (∑ j : Fin n, c j) : ℝ) : ℂ) *
        ((‖a ⟨0, hn0⟩‖ ^ 2 + ‖a ⟨n - 1, by omega⟩‖ ^ 2 : ℝ) : ℂ)).re =
        (2 / (n : ℝ)) * Real.cos θ * (∑ j : Fin n, c j) * ‖y‖ ^ 2 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re, hy_norm_sq]
    have hre2 : (star (a ⟨0, hn0⟩) * a ⟨n - 1, by omega⟩ *
          @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl) +
        star (star (a ⟨0, hn0⟩) * a ⟨n - 1, by omega⟩ *
          @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl))).re ≤
        (2 / (n : ℝ)) * ‖fourierCoeff n c 1‖ * ‖y‖ ^ 2 := by
      set w : ℂ := star (a ⟨0, hn0⟩) * a ⟨n - 1, by omega⟩ *
        @inner ℂ _ _ f0 (matApply (shiftHermitian θ c) fl)
      have hre_w : (w + star w).re = 2 * w.re := by
        rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
      rw [hre_w]
      have hw_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
      have hw_norm : ‖w‖ = ‖a ⟨0, hn0⟩‖ * ‖a ⟨n - 1, by omega⟩‖ *
          ((2 / (n : ℝ)) * ‖fourierCoeff n c 1‖) := by
        dsimp only [w, f0, fl, θ]
        rw [inner_V_pi_div_n_0_last hn c, norm_mul, norm_mul, norm_star, norm_mul, norm_mul,
          norm_div, Complex.norm_ofNat, Complex.norm_natCast]
        have he : ‖Complex.exp (-(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ = 1 := by
          have : -(((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
              ((-(Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this]; exact Complex.norm_exp_ofReal_mul_I (-(Real.pi / (n : ℝ)))
        rw [he, mul_one]
      have hamgm : 2 * (‖a ⟨0, hn0⟩‖ * ‖a ⟨n - 1, by omega⟩‖) ≤ ‖y‖ ^ 2 := by
        rw [hy_norm_sq]; nlinarith [sq_nonneg (‖a ⟨0, hn0⟩‖ - ‖a ⟨n - 1, by omega⟩‖)]
      have hcoeff_nn : 0 ≤ (2 / (n : ℝ)) * ‖fourierCoeff n c 1‖ := by positivity
      calc 2 * w.re ≤ 2 * ‖w‖ := by linarith
        _ = (2 * (‖a ⟨0, hn0⟩‖ * ‖a ⟨n - 1, by omega⟩‖)) * ((2 / (n : ℝ)) * ‖fourierCoeff n c 1‖) := by
            rw [hw_norm]; ring
        _ ≤ ‖y‖ ^ 2 * ((2 / (n : ℝ)) * ‖fourierCoeff n c 1‖) :=
            mul_le_mul_of_nonneg_right hamgm hcoeff_nn
        _ = (2 / (n : ℝ)) * ‖fourierCoeff n c 1‖ * ‖y‖ ^ 2 := by ring
    have hA1_eq : A₁ * ‖y‖ ^ 2 =
        (2 / (n : ℝ)) * Real.cos θ * (∑ j : Fin n, c j) * ‖y‖ ^ 2 +
        (2 / (n : ℝ)) * ‖fourierCoeff n c 1‖ * ‖y‖ ^ 2 := by dsimp only [A₁]; ring
    linarith only [hre1, hre2, hA1_eq]
  -- Expand `Re ⟪x, V x⟫ = Re ⟪y, V y⟫ + 2 Re ⟪y, V z⟫ + Re ⟪z, V z⟫`
  have hV_split : (rayleigh (shiftHermitian θ c) x).re =
      (rayleigh (shiftHermitian θ c) y).re +
      2 * (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re +
      (rayleigh (shiftHermitian θ c) z).re := by
    have hVlin : matApply (shiftHermitian θ c) x =
        matApply (shiftHermitian θ c) y + matApply (shiftHermitian θ c) z := by
      ext j; rw [hxyz]; simp [matApply, Matrix.mulVec_add]
    have hzy : @inner ℂ _ _ z (matApply (shiftHermitian θ c) y) =
        star (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)) :=
      inner_matApply_hermitian_symm (isHermitian_hermitianPart θ (weightedCyclicShift c)) z y
    unfold rayleigh
    rw [hVlin]
    conv_lhs => rw [hxyz]
    rw [inner_add_left, inner_add_right, inner_add_right, hzy]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hVyz : (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re ≤ 2 * M * ‖z‖ := by
    have h2Mz : 0 ≤ 2 * M * ‖z‖ := by positivity
    calc (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re
        ≤ ‖@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)‖ := Complex.re_le_norm _
      _ ≤ 2 * M * ‖y‖ * ‖z‖ := norm_inner_shiftHermitian_le hn0 θ c M hM y z
      _ = ‖y‖ * (2 * M * ‖z‖) := by ring
      _ ≤ 1 * (2 * M * ‖z‖) := mul_le_mul_of_nonneg_right hy_le_one h2Mz
      _ = 2 * M * ‖z‖ := one_mul _
  have hVzz : (rayleigh (shiftHermitian θ c) z).re ≤ 2 * M * ‖z‖ ^ 2 := by
    calc (rayleigh (shiftHermitian θ c) z).re
        ≤ ‖@inner ℂ _ _ z (matApply (shiftHermitian θ c) z)‖ := Complex.re_le_norm _
      _ ≤ 2 * M * ‖z‖ * ‖z‖ := norm_inner_shiftHermitian_le hn0 θ c M hM z z
      _ = 2 * M * ‖z‖ ^ 2 := by ring
  -- Combine and complete the square in `‖z‖`
  change (rayleigh (shiftHermitian θ (fun j ↦ 1 + ε * c j)) x).re ≤ _
  rw [shiftHermitian_perturbation, rayleigh_add, rayleigh_smul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hV_split]
  have hεB : ε * (2 * M + |A₁|) ≤ δ₁ / 2 := by
    have h1 : ε * B ≤ δ₁ / 2 := by
      have := mul_le_mul_of_nonneg_right hε_le (le_of_lt hB)
      field_simp [ne_of_gt hB] at this
      linarith only [this]
    have h2 : 2 * M + |A₁| ≤ B := by dsimp only [B]; linarith
    have h3 : ε * (2 * M + |A₁|) ≤ ε * B := mul_le_mul_of_nonneg_left h2 hε
    linarith only [h1, h3]
  have hquad : -(δ₁ / 2) * ‖z‖ ^ 2 + 4 * ε * M * ‖z‖ ≤ (8 * M ^ 2 / δ₁) * ε ^ 2 := by
    have hsq : 0 ≤ (δ₁ * ‖z‖ - 4 * ε * M) ^ 2 := sq_nonneg _
    have hmul : (-(δ₁ / 2) * ‖z‖ ^ 2 + 4 * ε * M * ‖z‖) * δ₁ ≤ 8 * M ^ 2 * ε ^ 2 := by
      linarith only [hsq, show (δ₁ * ‖z‖ - 4 * ε * M) ^ 2 =
        2 * (8 * M ^ 2 * ε ^ 2 - (-(δ₁ / 2) * ‖z‖ ^ 2 + 4 * ε * M * ‖z‖) * δ₁) by ring]
    calc -(δ₁ / 2) * ‖z‖ ^ 2 + 4 * ε * M * ‖z‖
        ≤ (8 * M ^ 2 * ε ^ 2) / δ₁ := (le_div_iff₀ hδ₁).mpr hmul
      _ = (8 * M ^ 2 / δ₁) * ε ^ 2 := by ring
  have hA1_abs : -A₁ ≤ |A₁| := neg_le_abs A₁
  have hA1_eq2 : ε * A₁ = (2 * ε / (n : ℝ)) * (Real.cos θ * (∑ j : Fin n, c j) + ‖fourierCoeff n c 1‖) := by
    dsimp only [A₁]; ring
  have hVy_step : ε * (rayleigh (shiftHermitian θ c) y).re ≤ ε * A₁ + ε * |A₁| * ‖z‖ ^ 2 := by
    have h1 : ε * (rayleigh (shiftHermitian θ c) y).re ≤ ε * (A₁ * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hVyy hε
    have hy2 : ‖y‖ ^ 2 = 1 - ‖z‖ ^ 2 := by linarith only [hpyth]
    have h2 : A₁ * ‖y‖ ^ 2 = A₁ + (-A₁) * ‖z‖ ^ 2 := by rw [hy2]; ring
    have h3 : ε * ((-A₁) * ‖z‖ ^ 2) ≤ ε * (|A₁| * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1_abs (sq_nonneg ‖z‖)) hε
    rw [h2] at h1
    linarith only [h1, h3, show ε * (A₁ + (-A₁) * ‖z‖ ^ 2) = ε * A₁ + ε * ((-A₁) * ‖z‖ ^ 2) by ring,
      show ε * (|A₁| * ‖z‖ ^ 2) = ε * |A₁| * ‖z‖ ^ 2 by ring]
  have hVyz_step : ε * (2 * (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re) ≤ 4 * ε * M * ‖z‖ := by
    have := mul_le_mul_of_nonneg_left hVyz (by positivity : 0 ≤ 2 * ε)
    linarith only [this, show 2 * ε * (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re =
      ε * (2 * (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re) by ring,
      show 2 * ε * (2 * M * ‖z‖) = 4 * ε * M * ‖z‖ by ring]
  have hVzz_step : ε * (rayleigh (shiftHermitian θ c) z).re ≤ 2 * ε * M * ‖z‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hVzz hε
    linarith only [this, show ε * (2 * M * ‖z‖ ^ 2) = 2 * ε * M * ‖z‖ ^ 2 by ring]
  have hεB_z : (ε * (2 * M + |A₁|)) * ‖z‖ ^ 2 ≤ (δ₁ / 2) * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hεB (sq_nonneg ‖z‖)
  linarith only [hH0_le, hVy_step, hVyz_step, hVzz_step, hεB_z, hquad, hA1_eq2,
    show ε * ((rayleigh (shiftHermitian θ c) y).re +
      2 * (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re +
      (rayleigh (shiftHermitian θ c) z).re) =
      ε * (rayleigh (shiftHermitian θ c) y).re +
      ε * (2 * (@inner ℂ _ _ y (matApply (shiftHermitian θ c) z)).re) +
      ε * (rayleigh (shiftHermitian θ c) z).re by ring,
    show (ε * (2 * M + |A₁|)) * ‖z‖ ^ 2 = 2 * ε * M * ‖z‖ ^ 2 + ε * |A₁| * ‖z‖ ^ 2 by ring]

/-! ### Second-order perturbation at `θ = 0` (Equation (2)) -/

private lemma unperturbedEig_zero_zero {n : ℕ} (hn : 0 < n) :
    unperturbedEig n 0 ⟨0, hn⟩ = 2 := by
  simp [unperturbedEig]

private lemma two_sub_unperturbedEig_zero {n : ℕ} (m : Fin n) :
    2 - unperturbedEig n 0 m = 4 * (Real.sin (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 := by
  unfold unperturbedEig
  have harg : (0 : ℝ) + 2 * Real.pi * (m.val : ℝ) / (n : ℝ) =
      2 * (Real.pi * (m.val : ℝ) / (n : ℝ)) := by ring
  rw [harg, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (Real.pi * (m.val : ℝ) / (n : ℝ))]

private lemma sin_pi_mul_div_pos {n : ℕ} (hn : 0 < n) (m : Fin n) (hm : m.val ≠ 0) :
    0 < Real.sin (Real.pi * (m.val : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hm_lt : (m.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr m.isLt
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hn_pos]
  nlinarith [Real.pi_pos]

private lemma two_sub_unperturbedEig_zero_ge {n : ℕ} (hn : 3 ≤ n) (m : Fin n) (hm : m.val ≠ 0) :
    4 * (Real.sin (Real.pi / (n : ℝ))) ^ 2 ≤ 2 - unperturbedEig n 0 m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 2 - unperturbedEig n 0 m = 2 - 2 * Real.cos (2 * Real.pi * (m.val : ℝ) / (n : ℝ)) := by
    simp [unperturbedEig]
  have h2 : 4 * (Real.sin (Real.pi / (n : ℝ))) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
    have harg : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
    rw [harg, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))]
  rw [h1, h2]
  have hm_ge : (1 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (show 1 ≤ m.val by omega)
  have hm_le : (m.val : ℝ) ≤ (n : ℝ) - 1 := by
    have : m.val + 1 ≤ n := m.isLt
    have hcast : (m.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hlow : 2 * Real.pi / (n : ℝ) ≤ 2 * Real.pi * (m.val : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff_of_pos_right hn_pos]; nlinarith [Real.pi_pos]
  have hhigh : 2 * Real.pi * (m.val : ℝ) / (n : ℝ) ≤ 2 * Real.pi - 2 * Real.pi / (n : ℝ) := by
    have hsub : 2 * Real.pi - 2 * Real.pi / (n : ℝ) = 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    rw [hsub, div_le_div_iff_of_pos_right hn_pos]; nlinarith [Real.pi_pos]
  have h2_le_pi : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  set φ : ℝ := 2 * Real.pi * (m.val : ℝ) / (n : ℝ)
  have hcos : Real.cos φ ≤ Real.cos (2 * Real.pi / (n : ℝ)) := by
    by_cases hpi : φ ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, h2_le_pi⟩ ⟨le_trans (by positivity) hlow, hpi⟩ hlow
    · push Not at hpi
      rw [← Real.cos_two_pi_sub φ]
      have h2pi_low : 2 * Real.pi / (n : ℝ) ≤ 2 * Real.pi - φ := by dsimp only [φ]; linarith
      have h2pi_high : 2 * Real.pi - φ ≤ Real.pi := by linarith
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, h2_le_pi⟩ ⟨le_trans (by positivity) h2pi_low, h2pi_high⟩ h2pi_low
  linarith

private lemma inner_V_zero_00 {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) :
    @inner ℂ _ _ (fourierMode n ⟨0, hn⟩) (matApply (shiftHermitian 0 c) (fourierMode n ⟨0, hn⟩)) =
      (((2 / (n : ℝ)) * (∑ j : Fin n, c j) : ℝ) : ℂ) := by
  rw [inner_fourierMode_shiftHermitian hn]
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, pow_zero,
    CharP.cast_eq_zero, zpow_zero, mul_one, sub_self, fourierCoeff_zero]
  push_cast; ring

private lemma norm_sq_inner_V_zero_m0_div {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (m : Fin n)
    (hm : m.val ≠ 0) :
    ‖@inner ℂ _ _ (fourierMode n m) (matApply (shiftHermitian 0 c) (fourierMode n ⟨0, hn⟩))‖ ^ 2 /
      (2 - unperturbedEig n 0 m) =
    (1 / ((n : ℝ) ^ 2)) * (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 *
      ‖fourierCoeff n c (m.val : ℤ)‖ ^ 2 := by
  rw [inner_fourierMode_shiftHermitian hn]
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, pow_zero,
    CharP.cast_eq_zero, one_mul, sub_zero]
  set φ : ℝ := Real.pi * (m.val : ℝ) / (n : ℝ)
  have hzeta_arg : (zeta n) ^ (-(m.val : ℤ)) = Complex.exp ((-(2 * φ : ℝ) : ℂ) * Complex.I) := by
    rw [zeta_zpow]
    congr 1; dsimp only [φ]; push_cast; ring
  have h1z_norm_sq : ‖(1 : ℂ) + (zeta n) ^ (-(m.val : ℤ))‖ ^ 2 = 4 * (Real.cos φ) ^ 2 := by
    rw [hzeta_arg]
    have hexp_eq : Complex.exp ((-(2 * φ : ℝ) : ℂ) * Complex.I) =
        (Real.cos (2 * φ) : ℂ) - (Real.sin (2 * φ) : ℂ) * Complex.I := by
      have : (-(2 * φ : ℝ) : ℂ) * Complex.I = -(((2 * φ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, exp_neg_ofReal_mul_I]
    have hre : ((1 : ℂ) + Complex.exp ((-(2 * φ : ℝ) : ℂ) * Complex.I)).re = 1 + Real.cos (2 * φ) := by
      rw [hexp_eq]
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
      ring
    have him : ((1 : ℂ) + Complex.exp ((-(2 * φ : ℝ) : ℂ) * Complex.I)).im = -Real.sin (2 * φ) := by
      rw [hexp_eq]
      simp only [Complex.add_im, Complex.one_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero, zero_sub]
    have hns : ‖(1 : ℂ) + Complex.exp ((-(2 * φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        ((1 : ℂ) + Complex.exp ((-(2 * φ : ℝ) : ℂ) * Complex.I)).re ^ 2 +
        ((1 : ℂ) + Complex.exp ((-(2 * φ : ℝ) : ℂ) * Complex.I)).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns, hre, him]
    have hpyth := Real.sin_sq_add_cos_sq (2 * φ)
    have hcos2 := Real.cos_two_mul φ
    nlinarith
  rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_inv, Complex.norm_natCast, h1z_norm_sq,
    two_sub_unperturbedEig_zero m, Real.cot_eq_cos_div_sin]
  have hsin_ne : Real.sin φ ≠ 0 := ne_of_gt (sin_pi_mul_div_pos hn m hm)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [φ] at hsin_ne ⊢
  field_simp [hsin_ne, hn_ne]

lemma secondOrderQuad_nonneg (n : ℕ) (c : Fin n → ℝ) : 0 ≤ secondOrderQuad n c := by
  unfold secondOrderQuad
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · positivity

/-- Second-order lower bound at `θ = 0` with explicit `O(ε³)` error (Equation (2)). -/
theorem shiftSupport_zero_ge {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℝ) (M : ℝ)
    (hM : ∀ i, |c i| ≤ M) :
    ∃ (ε₀ C₂ : ℝ), 0 < ε₀ ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      2 + (2 * ε / (n : ℝ)) * (∑ j : Fin n, c j) + ε ^ 2 * secondOrderQuad n c - C₂ * ε ^ 3 ≤
        shiftSupport 0 (fun j ↦ 1 + ε * c j) := by
  have hn0 : 0 < n := by omega
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c ⟨0, hn0⟩)) (hM ⟨0, hn0⟩)
  let f0 := fourierMode n ⟨0, hn0⟩
  let v : Fin n → ℂ := fun m ↦ @inner ℂ _ _ (fourierMode n m) (matApply (shiftHermitian 0 c) f0)
  let uCoeff : Fin n → ℂ := fun m ↦
    if m.val = 0 then 0 else v m / ((2 - unperturbedEig n 0 m : ℝ) : ℂ)
  let uF : EuclideanSpace ℂ (Fin n) := ∑ m : Fin n, uCoeff m • fourierMode n m
  set v0 : ℝ := (2 / (n : ℝ)) * (∑ j : Fin n, c j)
  let C₂ : ℝ := (2 * M + |v0| + secondOrderQuad n c) * ‖uF‖ ^ 2
  have hC₂ : 0 ≤ C₂ := by
    have hq := secondOrderQuad_nonneg n c
    positivity
  refine ⟨1, C₂, by norm_num, hC₂, ?_⟩
  intro ε hε hε_le
  let x : EuclideanSpace ℂ (Fin n) := f0 + (ε : ℂ) • uF
  have hx_repr : x = ∑ m : Fin n,
      (if m.val = 0 then (1 : ℂ) else (ε : ℂ) * uCoeff m) • fourierMode n m := by
    have hf0 : f0 = ∑ m : Fin n, (if m.val = 0 then (1 : ℂ) else 0) • fourierMode n m := by
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp [f0]
      · intro m _ hm
        have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
        simp [hm0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have huF : (ε : ℂ) • uF = ∑ m : Fin n, (if m.val = 0 then (0 : ℂ) else (ε : ℂ) * uCoeff m) • fourierMode n m := by
      dsimp only [uF]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val = 0
      · simp [hm, uCoeff]
      · simp [hm, smul_smul]
    dsimp only [x]
    rw [hf0, huF, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0 <;> simp [hm]
  have hx_norm_sq : ‖x‖ ^ 2 = 1 + ε ^ 2 * ‖uF‖ ^ 2 := by
    rw [hx_repr, norm_sq_fourier_sum hn0, norm_sq_fourier_sum hn0]
    have hsplit : ∑ m : Fin n, ‖if m.val = 0 then (1 : ℂ) else (ε : ℂ) * uCoeff m‖ ^ 2 =
        1 + ε ^ 2 * ∑ m : Fin n, ‖uCoeff m‖ ^ 2 := by
      have h1 : (1 : ℝ) = ∑ m : Fin n, if m.val = 0 then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single ⟨0, hn0⟩]
        · simp
        · intro m _ hm; have : m.val ≠ 0 := fun h ↦ hm (Fin.ext h); simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val = 0
      · simp [hm, uCoeff]
      · simp [hm, mul_pow]
    exact hsplit
  have hx_norm_ge_one : 1 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (ε * ‖uF‖)]
  have hx_ne : ‖x‖ ≠ 0 := by
    intro h; rw [h] at hx_norm_ge_one; norm_num at hx_norm_ge_one
  -- Compute `Re ⟪x, H_0 x⟫ = 2 + ε² (2 ‖uF‖² - Q(c))`
  have hQ_eq : secondOrderQuad n c =
      ∑ m : Fin n, if m.val = 0 then 0 else ‖v m‖ ^ 2 / (2 - unperturbedEig n 0 m) := by
    unfold secondOrderQuad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [norm_sq_inner_V_zero_m0_div hn0 c m hm]; ring
  have hH0_x : (rayleigh (shiftHermitian 0 (fun _ ↦ 1)) x).re =
      2 + ε ^ 2 * (2 * ‖uF‖ ^ 2 - secondOrderQuad n c) := by
    have hcoeff : ∀ m : Fin n, @inner ℂ _ _ (fourierMode n m) x =
        if m.val = 0 then (1 : ℂ) else (ε : ℂ) * uCoeff m := fun m ↦ by
      rw [hx_repr, inner_sum, Finset.sum_eq_single m]
      · rw [inner_smul_right, inner_fourierMode hn0 m m]; simp
      · intro l _ hlm
        rw [inner_smul_right, inner_fourierMode hn0 m l]; simp [Ne.symm hlm]
      · intro h; exact (h (Finset.mem_univ m)).elim
    rw [rayleigh_shiftHermitian_ones hn0 0 x]
    simp_rw [hcoeff]
    have h2 : (2 : ℝ) = ∑ m : Fin n, if m.val = 0 then (2 : ℝ) else 0 := by
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp
      · intro m _ hm; have : m.val ≠ 0 := fun h ↦ hm (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs_eq : 2 + ε ^ 2 * (2 * ‖uF‖ ^ 2 - secondOrderQuad n c) =
        ∑ m : Fin n, ((if m.val = 0 then (2 : ℝ) else 0) +
          ε ^ 2 * (2 * ‖uCoeff m‖ ^ 2 - if m.val = 0 then 0 else ‖v m‖ ^ 2 / (2 - unperturbedEig n 0 m))) := by
      conv_lhs => arg 1; rw [h2]
      rw [norm_sq_fourier_sum hn0, hQ_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hrhs_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0
    · have hm0 : m = ⟨0, hn0⟩ := Fin.ext hm
      rw [hm0, unperturbedEig_zero_zero hn0]; simp [uCoeff]
    · have hpos : 0 < 2 - unperturbedEig n 0 m := by
        rw [two_sub_unperturbedEig_zero m]
        have := sin_pi_mul_div_pos hn0 m hm
        positivity
      have hne : 2 - unperturbedEig n 0 m ≠ 0 := ne_of_gt hpos
      have hu_norm : ‖uCoeff m‖ ^ 2 = ‖v m‖ ^ 2 / (2 - unperturbedEig n 0 m) ^ 2 := by
        dsimp only [uCoeff]
        simp only [hm, ↓reduceIte, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [hm, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        hu_norm, zero_add]
      field_simp [hne]
      ring
  -- Compute `Re ⟪uF, V f0⟫ = Q(c)`
  have huV0 : (@inner ℂ _ _ uF (matApply (shiftHermitian 0 c) f0)).re = secondOrderQuad n c := by
    dsimp only [uF]
    rw [sum_inner, Complex.re_sum, hQ_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left]
    by_cases hm : m.val = 0
    · simp [hm, uCoeff]
    · simp only [hm, ↓reduceIte, uCoeff]
      change ((starRingEnd ℂ) (v m / ((2 - unperturbedEig n 0 m : ℝ) : ℂ)) * v m).re = _
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (v m)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
  -- Expand `Re ⟪x, V x⟫`
  have hVx : (rayleigh (shiftHermitian 0 c) x).re =
      v0 + 2 * ε * secondOrderQuad n c + ε ^ 2 * (rayleigh (shiftHermitian 0 c) uF).re := by
    have hVlin : matApply (shiftHermitian 0 c) x =
        matApply (shiftHermitian 0 c) f0 + (ε : ℂ) • matApply (shiftHermitian 0 c) uF := by
      ext j; dsimp only [x]; simp [matApply, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hf0u : @inner ℂ _ _ f0 (matApply (shiftHermitian 0 c) uF) =
        star (@inner ℂ _ _ uF (matApply (shiftHermitian 0 c) f0)) :=
      inner_matApply_hermitian_symm (isHermitian_hermitianPart 0 (weightedCyclicShift c)) f0 uF
    have hf00 : @inner ℂ _ _ f0 (matApply (shiftHermitian 0 c) f0) = (v0 : ℂ) :=
      inner_V_zero_00 hn0 c
    unfold rayleigh
    rw [hVlin]
    dsimp only [x]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hf0u, hf00]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, zero_mul, sub_zero, huV0]
    ring
  -- Bound `Re ⟪uF, V uF⟫ ≥ -2 M ‖uF‖²`
  have hVuF : -(2 * M * ‖uF‖ ^ 2) ≤ (rayleigh (shiftHermitian 0 c) uF).re := by
    have hnorm := norm_inner_shiftHermitian_le hn0 0 c M hM uF uF
    have hre : |(rayleigh (shiftHermitian 0 c) uF).re| ≤ ‖rayleigh (shiftHermitian 0 c) uF‖ :=
      Complex.abs_re_le_norm _
    have habs := le_trans hre hnorm
    rw [abs_le] at habs
    linarith [habs.1]
  -- Normalize `y = ‖x‖⁻¹ • x` and apply `rayleigh_hermitianPart_le_supportMax`
  let y : EuclideanSpace ℂ (Fin n) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hy_norm : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ hx_ne]
  have hray_y : (rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) y).re =
      (rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) x).re / ‖x‖ ^ 2 := by
    have hsc : rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) y =
        (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) * rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) x := by
      dsimp only [y]
      have hlin : matApply (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) (((‖x‖⁻¹ : ℝ) : ℂ) • x) =
          ((‖x‖⁻¹ : ℝ) : ℂ) • matApply (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) x := by
        ext j; simp [matApply, Matrix.mulVec_smul]
      unfold rayleigh
      rw [hlin, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← mul_inv, ← sq]
    rw [hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      div_eq_inv_mul]
  have hle := rayleigh_hermitianPart_le_supportMax hn0 0
    (weightedCyclicShift (fun j ↦ 1 + ε * c j)) hy_norm
  rw [hray_y] at hle
  have hnum : (rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) x).re =
      2 + ε * v0 + ε ^ 2 * (2 * ‖uF‖ ^ 2 + secondOrderQuad n c) +
      ε ^ 3 * (rayleigh (shiftHermitian 0 c) uF).re := by
    rw [shiftHermitian_perturbation, rayleigh_add, rayleigh_smul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hH0_x, hVx]
    ring
  -- Check `(2 + ε v0 + ε² Q - C₂ ε³) * ‖x‖² ≤ hnum`
  have hdiff : (2 + ε * v0 + ε ^ 2 * secondOrderQuad n c - C₂ * ε ^ 3) * ‖x‖ ^ 2 ≤
      (rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) x).re := by
    rw [hnum, hx_norm_sq]
    have hv0_le : v0 ≤ |v0| := le_abs_self v0
    have hq_nn : 0 ≤ secondOrderQuad n c := secondOrderQuad_nonneg n c
    have hε3_nn : 0 ≤ ε ^ 3 := by positivity
    have hε4_le : ε ^ 4 ≤ ε ^ 3 := by nlinarith
    have h1 : ε ^ 3 * (-(2 * M * ‖uF‖ ^ 2)) ≤ ε ^ 3 * (rayleigh (shiftHermitian 0 c) uF).re :=
      mul_le_mul_of_nonneg_left hVuF hε3_nn
    have h2 : ε ^ 3 * v0 * ‖uF‖ ^ 2 ≤ ε ^ 3 * |v0| * ‖uF‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv0_le hε3_nn) (sq_nonneg ‖uF‖)
    have h3 : ε ^ 4 * secondOrderQuad n c * ‖uF‖ ^ 2 ≤ ε ^ 3 * secondOrderQuad n c * ‖uF‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε4_le hq_nn) (sq_nonneg ‖uF‖)
    have h4 : 0 ≤ C₂ * ε ^ 5 * ‖uF‖ ^ 2 := by positivity
    dsimp only [C₂] at h4 ⊢
    nlinarith
  have hdiv : 2 + ε * v0 + ε ^ 2 * secondOrderQuad n c - C₂ * ε ^ 3 ≤
      (rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) x).re / ‖x‖ ^ 2 := by
    rw [le_div_iff₀ (by linarith : 0 < ‖x‖ ^ 2)]
    exact hdiff
  have hv0_eq : ε * v0 = (2 * ε / (n : ℝ)) * (∑ j : Fin n, c j) := by dsimp only [v0]; ring
  linarith

/-- Second-order upper bound at `θ = 0` with explicit `O(ε³)` error (Equation (2)). -/
theorem shiftSupport_zero_le {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℝ) (M : ℝ)
    (hM : ∀ i, |c i| ≤ M) :
    ∃ (ε₀ C₂ : ℝ), 0 < ε₀ ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      shiftSupport 0 (fun j ↦ 1 + ε * c j) ≤
        2 + (2 * ε / (n : ℝ)) * (∑ j : Fin n, c j) + ε ^ 2 * secondOrderQuad n c + C₂ * ε ^ 3 := by
  have hn0 : 0 < n := by omega
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c ⟨0, hn0⟩)) (hM ⟨0, hn0⟩)
  set δ₀ : ℝ := 4 * (Real.sin (Real.pi / (n : ℝ))) ^ 2
  have hδ₀ : 0 < δ₀ := by
    have hsin : 0 < Real.sin (Real.pi / (n : ℝ)) := by
      have := sin_pi_mul_div_pos hn0 ⟨1, by omega⟩ (by norm_num)
      simpa using this
    positivity
  set v0 : ℝ := (2 / (n : ℝ)) * (∑ j : Fin n, c j)
  let B : ℝ := 2 * M + |v0| + 1
  have hB : 0 < B := by positivity
  let C₂ : ℝ := (2 * B / δ₀) * secondOrderQuad n c
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by positivity) (secondOrderQuad_nonneg n c)
  refine ⟨δ₀ / (2 * B), C₂, by positivity, hC₂, ?_⟩
  intro ε hε hε_le
  rw [shiftSupport, supportMax_le_iff hn0 0]
  intro x hx
  let f0 := fourierMode n ⟨0, hn0⟩
  let a : Fin n → ℂ := fun m ↦ @inner ℂ _ _ (fourierMode n m) x
  let α : ℂ := a ⟨0, hn0⟩
  let z : EuclideanSpace ℂ (Fin n) :=
    ∑ m : Fin n, (if m.val = 0 then (0 : ℂ) else a m) • fourierMode n m
  let v : Fin n → ℂ := fun m ↦ @inner ℂ _ _ (fourierMode n m) (matApply (shiftHermitian 0 c) f0)
  have hxyz : x = α • f0 + z := by
    have hx_exp := fourier_expansion hn0 x
    have hf0 : α • f0 = ∑ m : Fin n, (if m.val = 0 then a m else 0) • fourierMode n m := by
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp [α, f0]
      · intro m _ hm; have : m.val ≠ 0 := fun h ↦ hm (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    conv_lhs => rw [hx_exp]
    rw [hf0]
    dsimp only [z]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0 <;> simp [hm, a]
  have hz_norm_sq : ‖z‖ ^ 2 = ∑ m : Fin n, if m.val = 0 then 0 else ‖a m‖ ^ 2 := by
    rw [norm_sq_fourier_sum hn0]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0 <;> simp [hm]
  have hpyth : ‖α‖ ^ 2 + ‖z‖ ^ 2 = 1 := by
    have hp := fourier_parseval hn0 x
    rw [hx, one_pow] at hp
    rw [hz_norm_sq]
    have h1 : ‖α‖ ^ 2 = ∑ m : Fin n, if m.val = 0 then ‖a m‖ ^ 2 else 0 := by
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp [α]
      · intro m _ hm; have : m.val ≠ 0 := fun h ↦ hm (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, ← Finset.sum_add_distrib]
    have : ∑ m : Fin n, ((if m.val = 0 then ‖a m‖ ^ 2 else 0) +
        (if m.val = 0 then 0 else ‖a m‖ ^ 2)) = ∑ m : Fin n, ‖a m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val = 0 <;> simp [hm]
    linarith
  have hα_le_one : ‖α‖ ≤ 1 := by nlinarith [norm_nonneg α, sq_nonneg ‖z‖]
  -- Exact decomposition of `Re ⟪x, H_0 x⟫ - 2`
  have hH0_x : (rayleigh (shiftHermitian 0 (fun _ ↦ 1)) x).re =
      2 - ∑ m : Fin n, if m.val = 0 then 0 else (2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2 := by
    rw [rayleigh_shiftHermitian_ones hn0 0 x]
    have hsum1 : ∑ m : Fin n, ‖a m‖ ^ 2 = 1 := by
      have hp := fourier_parseval hn0 x
      rw [hx, one_pow] at hp
      exact hp.symm
    have h2 : (2 : ℝ) = ∑ m : Fin n, 2 * ‖a m‖ ^ 2 := by
      rw [← Finset.mul_sum, hsum1, mul_one]
    have hrhs : 2 - ∑ m : Fin n, (if m.val = 0 then (0 : ℝ) else (2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2) =
        ∑ m : Fin n, (2 * ‖a m‖ ^ 2 - if m.val = 0 then (0 : ℝ) else (2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2) := by
      conv_lhs => arg 1; rw [h2]
      rw [← Finset.sum_sub_distrib]
    rw [hrhs]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0
    · have hm0 : m = ⟨0, hn0⟩ := Fin.ext hm
      rw [hm0, unperturbedEig_zero_zero hn0]; simp [a]
    · simp only [hm, ↓reduceIte]; change unperturbedEig n 0 m * ‖a m‖ ^ 2 = _; ring
  -- Exact decomposition of `Re ⟪x, V x⟫`
  have hVx : (rayleigh (shiftHermitian 0 c) x).re =
      v0 * ‖α‖ ^ 2 +
      2 * (star α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m).re +
      (rayleigh (shiftHermitian 0 c) z).re := by
    have hVlin : matApply (shiftHermitian 0 c) x =
        α • matApply (shiftHermitian 0 c) f0 + matApply (shiftHermitian 0 c) z := by
      ext j; rw [hxyz]; simp [matApply, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hzf0 : @inner ℂ _ _ z (matApply (shiftHermitian 0 c) f0) =
        ∑ m : Fin n, if m.val = 0 then 0 else star (a m) * v m := by
      dsimp only [z]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_left]
      by_cases hm : m.val = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]; rfl
    have hf0z : @inner ℂ _ _ f0 (matApply (shiftHermitian 0 c) z) =
        ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m := by
      have hadj : @inner ℂ _ _ f0 (matApply (shiftHermitian 0 c) z) =
          star (@inner ℂ _ _ z (matApply (shiftHermitian 0 c) f0)) :=
        inner_matApply_hermitian_symm (isHermitian_hermitianPart 0 (weightedCyclicShift c)) f0 z
      rw [hadj, hzf0, star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte, star_mul, star_star]
    have hf00 : @inner ℂ _ _ f0 (matApply (shiftHermitian 0 c) f0) = (v0 : ℂ) :=
      inner_V_zero_00 hn0 c
    unfold rayleigh
    rw [hVlin]
    conv_lhs => rw [hxyz]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, hf00, hf0z]
    have hαsq : α * ((starRingEnd ℂ) α * (v0 : ℂ)) = ((v0 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
      calc α * ((starRingEnd ℂ) α * (v0 : ℂ))
          = (v0 : ℂ) * (α * (starRingEnd ℂ) α) := by ring
        _ = (v0 : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((v0 * ‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hcross_conj : α * @inner ℂ _ _ z (matApply (shiftHermitian 0 c) f0) =
        star ((starRingEnd ℂ) α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m) := by
      rw [hzf0, star_mul, star_sum]
      have hαs : star ((starRingEnd ℂ) α) = α := Complex.conj_conj α
      rw [hαs, mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte, star_mul, star_star]
    rw [hαsq, hcross_conj]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
    ring
  -- Absorb `ε (Re ⟪z, V z⟫ - v0 ‖z‖²)` into `κ ∑ (2 - μ_m) |a_m|²`
  set κ : ℝ := ε * B / δ₀
  have hκ_nn : 0 ≤ κ := by positivity
  have hκ_le : κ ≤ 1 / 2 := by
    dsimp only [κ]
    rw [div_le_iff₀ hδ₀]
    have := mul_le_mul_of_nonneg_right hε_le (le_of_lt hB)
    field_simp [ne_of_gt hB] at this
    linarith
  have hVzz_abs : (rayleigh (shiftHermitian 0 c) z).re - v0 * ‖z‖ ^ 2 ≤ B * ‖z‖ ^ 2 := by
    have h1 : (rayleigh (shiftHermitian 0 c) z).re ≤ 2 * M * ‖z‖ ^ 2 := by
      calc (rayleigh (shiftHermitian 0 c) z).re
          ≤ ‖@inner ℂ _ _ z (matApply (shiftHermitian 0 c) z)‖ := Complex.re_le_norm _
        _ ≤ 2 * M * ‖z‖ * ‖z‖ := norm_inner_shiftHermitian_le hn0 0 c M hM z z
        _ = 2 * M * ‖z‖ ^ 2 := by ring
    have h2 : -v0 ≤ |v0| := neg_le_abs v0
    dsimp only [B]
    nlinarith [sq_nonneg ‖z‖]
  have hgap_sum : δ₀ * ‖z‖ ^ 2 ≤
      ∑ m : Fin n, if m.val = 0 then 0 else (2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2 := by
    rw [hz_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hm : m.val = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hge := two_sub_unperturbedEig_zero_ge hn m hm
      nlinarith [sq_nonneg ‖a m‖]
  have habsorb : ε * ((rayleigh (shiftHermitian 0 c) z).re - v0 * ‖z‖ ^ 2) ≤
      κ * ∑ m : Fin n, if m.val = 0 then 0 else (2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2 := by
    have h1 : ε * ((rayleigh (shiftHermitian 0 c) z).re - v0 * ‖z‖ ^ 2) ≤ ε * B * ‖z‖ ^ 2 := by
      nlinarith
    have h2 : ε * B * ‖z‖ ^ 2 = κ * (δ₀ * ‖z‖ ^ 2) := by
      dsimp only [κ]; field_simp [ne_of_gt hδ₀]
    nlinarith
  -- Bound the cross term mode by mode
  have hcross_le : (star α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m).re ≤
      ∑ m : Fin n, if m.val = 0 then 0 else ‖v m‖ * ‖a m‖ := by
    calc (star α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m).re
        ≤ ‖star α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m‖ := Complex.re_le_norm _
      _ = ‖α‖ * ‖∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m‖ := by
          rw [norm_mul, norm_star]
      _ ≤ 1 * ‖∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m‖ := by
          nlinarith [norm_nonneg (∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m)]
      _ ≤ ∑ m : Fin n, ‖if m.val = 0 then (0 : ℂ) else star (v m) * a m‖ := by
          rw [one_mul]; exact norm_sum_le _ _
      _ = ∑ m : Fin n, if m.val = 0 then 0 else ‖v m‖ * ‖a m‖ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : m.val = 0 <;> simp [hm]
  -- Complete the square mode-by-mode
  have hQ_eq : secondOrderQuad n c =
      ∑ m : Fin n, if m.val = 0 then 0 else ‖v m‖ ^ 2 / (2 - unperturbedEig n 0 m) := by
    unfold secondOrderQuad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [norm_sq_inner_V_zero_m0_div hn0 c m hm]; ring
  have hmodes : -(1 - κ) * (∑ m : Fin n, if m.val = 0 then 0 else (2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2) +
      2 * ε * (∑ m : Fin n, if m.val = 0 then 0 else ‖v m‖ * ‖a m‖) ≤
      (ε ^ 2 / (1 - κ)) * secondOrderQuad n c := by
    rw [hQ_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hm : m.val = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hpos : 0 < 2 - unperturbedEig n 0 m := by
        rw [two_sub_unperturbedEig_zero m]
        have := sin_pi_mul_div_pos hn0 m hm
        positivity
      have h1k : 0 < 1 - κ := by linarith
      set d : ℝ := (1 - κ) * (2 - unperturbedEig n 0 m)
      have hd : 0 < d := mul_pos h1k hpos
      have hsq : 0 ≤ (d * ‖a m‖ - ε * ‖v m‖) ^ 2 := sq_nonneg _
      have hdiv_le : -(d * ‖a m‖ ^ 2) + 2 * ε * (‖v m‖ * ‖a m‖) ≤ (ε * ‖v m‖) ^ 2 / d := by
        rw [le_div_iff₀ hd]
        nlinarith
      have hrhs : (ε * ‖v m‖) ^ 2 / d = (ε ^ 2 / (1 - κ)) * (‖v m‖ ^ 2 / (2 - unperturbedEig n 0 m)) := by
        dsimp only [d]; field_simp [ne_of_gt h1k, ne_of_gt hpos]
      have hlhs : -(1 - κ) * ((2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2) + 2 * ε * (‖v m‖ * ‖a m‖) =
          -(d * ‖a m‖ ^ 2) + 2 * ε * (‖v m‖ * ‖a m‖) := by dsimp only [d]; ring
      linarith
  have hinv_le : ε ^ 2 / (1 - κ) ≤ ε ^ 2 + (2 * B / δ₀) * ε ^ 3 := by
    have h1k : 1 / 2 ≤ 1 - κ := by linarith
    have h1k_pos : 0 < 1 - κ := by linarith
    rw [div_le_iff₀ h1k_pos]
    have hκ_def : (2 * B / δ₀) * ε ^ 3 = 2 * (κ * ε ^ 2) := by dsimp only [κ]; ring
    rw [hκ_def]
    have hprod_nn : 0 ≤ κ * ε ^ 2 := mul_nonneg hκ_nn (sq_nonneg ε)
    nlinarith
  have hfinal_Q : (ε ^ 2 / (1 - κ)) * secondOrderQuad n c ≤
      ε ^ 2 * secondOrderQuad n c + C₂ * ε ^ 3 := by
    have hq_nn := secondOrderQuad_nonneg n c
    have := mul_le_mul_of_nonneg_right hinv_le hq_nn
    dsimp only [C₂]
    linarith
  -- Assemble the full inequality
  change (rayleigh (shiftHermitian 0 (fun j ↦ 1 + ε * c j)) x).re ≤ _
  rw [shiftHermitian_perturbation, rayleigh_add, rayleigh_smul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hH0_x, hVx]
  have hα_sub : v0 * ‖α‖ ^ 2 = v0 - v0 * ‖z‖ ^ 2 := by
    linarith only [show v0 * (‖α‖ ^ 2 + ‖z‖ ^ 2) = v0 * ‖α‖ ^ 2 + v0 * ‖z‖ ^ 2 by ring,
      congrArg (v0 * ·) hpyth]
  have hv0_eq : ε * v0 = (2 * ε / (n : ℝ)) * (∑ j : Fin n, c j) := by dsimp only [v0]; ring
  have hcross_ε : 2 * ε * (star α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m).re ≤
      2 * ε * ∑ m : Fin n, if m.val = 0 then 0 else ‖v m‖ * ‖a m‖ :=
    mul_le_mul_of_nonneg_left hcross_le (by positivity)
  set S : ℝ := ∑ m : Fin n, if m.val = 0 then 0 else (2 - unperturbedEig n 0 m) * ‖a m‖ ^ 2
  have htot_eq : (2 - S) + ε * (v0 * ‖α‖ ^ 2 +
      2 * (star α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m).re +
      (rayleigh (shiftHermitian 0 c) z).re) =
      2 + ε * v0 + (-S + ε * ((rayleigh (shiftHermitian 0 c) z).re - v0 * ‖z‖ ^ 2)) +
      2 * ε * (star α * ∑ m : Fin n, if m.val = 0 then 0 else star (v m) * a m).re := by
    rw [hα_sub]; ring
  linarith only [htot_eq, habsorb, hcross_ε, hmodes, hfinal_Q, hv0_eq,
    show -S + κ * S = -(1 - κ) * S by ring]

end TruthMines.Results.CyclicShiftRearrangement
