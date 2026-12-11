import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Exact Gauss-Sum Norm, Unit-Circle Root Numbers, the Sharp Schur–Pólya–Vinogradov Inequality, and Imprimitive Sieve Amplification Barriers

Establishes the character-sum and Gauss-sum foundation underlying the quadratic-twist zero-density
selection and primitive functional-equation symmetry in the Alpöge–Claude Dirichlet `L`-function
architecture (Banks `arXiv:2612.09198` §3.2 & §10.1), directly on Mathlib's `DirichletCharacter`,
`gaussSum`, `ZMod.stdAddChar`, and `DirichletCharacter.rootNumber`:

1. **Exact Gauss-Sum Product, Complex Conjugation, and `√N` Modulus
   (`gaussSum_mul_gaussSum_inv_of_isPrimitive`, `norm_gaussSum_eq_sqrt_of_isPrimitive`,
   `norm_rootNumber_eq_one_of_isPrimitive`)**:
   Applies discrete Fourier inversion `ZMod.dft_dft` to `IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`
   to prove `τ(χ) τ(χ⁻¹) = χ(-1) N`, `‖τ(χ)‖ = √N`, and `‖χ.rootNumber‖ = 1` (`χ.rootNumber ≠ 0`)
   for every primitive `χ : DirichletCharacter ℂ N`.
2. **Sharp Schur–Pólya–Vinogradov Inequality with Constant `1` (`polya_vinogradov_primitive`)**:
   Combines Fourier expansion of primitive `χ` with exact exponential-sum majorization
   `‖∑_{k < L} e(a(M + k)/N)‖ ≤ 1 / sin(π a / N)` and a two-zone cubic/monotonicity bound on
   `∑_{a=1}^{N-1} 1 / sin(π a / N)` (`Real.sin_ge_sub_cube` on `[0, π / 3]` plus monotonicity on
   `[π / 3, π / 2]`) to prove unconditionally for **every** `N ≥ 2`, **every** primitive
   `χ : DirichletCharacter ℂ N`, **every** `M : ℤ`, and **every** `L : ℕ`:
   `‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤ √N * log N`.
3. **Imprimitive Extension and Same-Radical Conductor Invariance (`polya_vinogradov_imprimitive`)**:
   Extends Pólya–Vinogradov to arbitrary non-principal characters `χ : DirichletCharacter ℂ N`
   (`χ ≠ 1`) via inclusion-exclusion over `extraPrimes χ = {p ∈ N.primeFactors | ¬ p ∣ χ.conductor}`:
   `‖∑_{k < L} χ(M + k)‖ ≤ 2^(extraPrimes χ).card * √(χ.conductor) * log(χ.conductor)`, showing
   zero loss whenever `N` and `χ.conductor` share the same prime radical.
4. **Imprimitive Character-Sum Unbounded Growth Barrier
   (`imprimitive_character_sum_unbounded_growth_barrier`)**:
   Proves that while the primitive quadratic character `chiModThree` mod `3` satisfies
   `‖∑_{k < L} chiModThree(M + k)‖ ≤ 1` on every interval, for every `r ∈ ℕ` there exists an
   imprimitive modulus `N` (`3 ∣ N`) and an interval `[M, M + 3r + 2)` on which
   `changeLevel _ chiModThree` sums to `r + 1`, proving that extra-prime dependence cannot be
   eliminated for general imprimitive levels.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.DirichletTwistLandauAndPolyaBarriers

open scoped Real ZMod
open Complex DirichletCharacter Finset

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

/-! ## Exact Gauss-sum product, norm `√N`, and unit-norm root number -/

/-- Pointwise complex conjugation of a `ℂ`-valued Dirichlet character equals its group inverse. -/
theorem dirichletChar_star_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ZMod N) :
    star (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hnorm : ‖χ u‖ = 1 := χ.unit_norm_eq_one u
    have h1 : star (χ u) * χ u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
    have h2 : χ⁻¹ u * χ u = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    have hne : χ u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx, star_zero]

/-- Pointwise complex conjugation of `ZMod.stdAddChar` negates the argument. -/
theorem stdAddChar_star_apply {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have h1 : star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  have h2 : ZMod.stdAddChar (-x) * ZMod.stdAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Complex conjugate of the standard Gauss sum `gaussSum χ ZMod.stdAddChar`. -/
theorem star_gaussSum_stdAddChar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    star (gaussSum χ ZMod.stdAddChar) = χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  unfold gaussSum
  rw [star_sum]
  have hneg1_sq : (-1 : ZMod N) * (-1 : ZMod N) = 1 := by ring
  have hchi_neg1 : χ⁻¹ (-1) = χ (-1) := by
    have hprod : χ⁻¹ (-1) * χ (-1) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
    have hsq : χ (-1) * χ (-1) = 1 := by
      rw [← map_mul, hneg1_sq, map_one]
    have hne : χ (-1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsq
      exact zero_ne_one hsq
    exact mul_right_cancel₀ hne (hprod.trans hsq.symm)
  calc ∑ a : ZMod N, star (χ a * ZMod.stdAddChar a)
      = ∑ a : ZMod N, χ⁻¹ a * ZMod.stdAddChar (-a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [star_mul', dirichletChar_star_apply, stdAddChar_star_apply]
    _ = ∑ b : ZMod N, χ⁻¹ (-b) * ZMod.stdAddChar b := by
          refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun a => ?_
          simp
    _ = ∑ b : ZMod N, χ⁻¹ (-1) * (χ⁻¹ b * ZMod.stdAddChar b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hnb : (-b : ZMod N) = (-1 : ZMod N) * b := by ring
          rw [hnb, map_mul, mul_assoc]
    _ = χ (-1) * ∑ b : ZMod N, χ⁻¹ b * ZMod.stdAddChar b := by
          rw [← Finset.mul_sum, hchi_neg1]

/-- For every primitive Dirichlet character `χ` mod `N`,
`gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar = χ (-1) * N`. -/
theorem gaussSum_mul_gaussSum_inv_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * (N : ℂ) := by
  have hχ_inv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hdft1 : 𝓕 (χ : ZMod N → ℂ) = fun k => χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar :=
    funext fun k => hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hdft2 : 𝓕 (𝓕 (χ : ZMod N → ℂ)) 1 = (N : ℂ) * χ (-1) := by
    have h := congrFun (ZMod.dft_dft (Φ := (χ : ZMod N → ℂ))) 1
    simpa [smul_eq_mul] using h
  rw [hdft1, ZMod.dft_mul_const] at hdft2
  dsimp only at hdft2
  have hcomp :
      𝓕 (fun k : ZMod N => χ⁻¹ (-k)) 1 = 𝓕 (⇑(χ⁻¹) : ZMod N → ℂ) (-1) :=
    congrFun (ZMod.dft_comp_neg (Φ := (⇑(χ⁻¹) : ZMod N → ℂ))) 1
  rw [hcomp, hχ_inv.fourierTransform_eq_inv_mul_gaussSum (-1), inv_inv, neg_neg, map_one,
    one_mul, mul_comm (gaussSum χ⁻¹ _) (gaussSum χ _)] at hdft2
  rw [hdft2, mul_comm]

/-- Squared Euclidean norm of a primitive Gauss sum: `‖gaussSum χ stdAddChar‖ ^ 2 = N`. -/
theorem norm_sq_gaussSum_eq_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (N : ℝ) := by
  have hmul :
      ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) = (N : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.star_def, star_gaussSum_stdAddChar]
    calc gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar)
        = χ (-1) * (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) := by ring
      _ = (χ (-1) * χ (-1)) * (N : ℂ) := by
          rw [gaussSum_mul_gaussSum_inv_of_isPrimitive hχ]
          ring
      _ = (N : ℂ) := by
          rw [← map_mul, show (-1 : ZMod N) * (-1 : ZMod N) = 1 by ring, map_one, one_mul]
  exact_mod_cast hmul

/-- Exact Euclidean norm `‖gaussSum χ stdAddChar‖ = √N` for every primitive Dirichlet character. -/
theorem norm_gaussSum_eq_sqrt_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (N : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_gaussSum_eq_of_isPrimitive hχ]

theorem gaussSum_ne_zero_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h0
  have hn := norm_gaussSum_eq_sqrt_of_isPrimitive hχ
  rw [h0, norm_zero, eq_comm, Real.sqrt_eq_zero'] at hn
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  linarith

/-- The root number of every primitive Dirichlet character lies on the complex unit circle. -/
theorem norm_rootNumber_eq_one_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖χ.rootNumber‖ = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  unfold DirichletCharacter.rootNumber
  rw [norm_div, norm_div, norm_gaussSum_eq_sqrt_of_isPrimitive hχ, norm_pow, Complex.norm_I,
    one_pow, div_one]
  have hcpow : ‖(N : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (N : ℝ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hre : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    rw [hre, ← Real.sqrt_eq_rpow]
  rw [hcpow, div_self hsqrt_ne]

theorem rootNumber_ne_zero_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    χ.rootNumber ≠ 0 := by
  intro h0
  have hn := norm_rootNumber_eq_one_of_isPrimitive hχ
  rw [h0, norm_zero] at hn
  norm_num at hn

/-! ## Exponential-sum geometric bound and sharp `N log N` cosecant sum bound -/

/-- For `1 ≤ a ≤ N - 1` (`N ≥ 2`), the interval additive-character sum over `[M, M + L)` is bounded
in norm by `1 / sin(π a / N)`. -/
theorem stdAddChar_interval_sum_norm_le_inv_sin {N : ℕ} [NeZero N] (_hN : 2 ≤ N)
    {a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N - 1) (M : ℤ) (L : ℕ) :
    ‖∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N))‖ ≤
      1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) := by
  let θ : ℝ := Real.pi * (a : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ha_lt_N : (a : ℝ) < (N : ℝ) := by
    have : a < N := by omega
    exact_mod_cast this
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hN_pos]
    exact mul_lt_mul_of_pos_left ha_lt_N Real.pi_pos
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  let ζ : ℂ := ZMod.stdAddChar (a : ZMod N)
  have hζ_exp : ζ = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    dsimp [ζ, θ]
    have hcoe := ZMod.stdAddChar_coe (N := N) (a : ℤ)
    simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using hcoe
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hM_norm : ‖ZMod.stdAddChar ((a : ZMod N) * (M : ZMod N))‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hgeom : ∀ m : ℕ, (1 - ζ) * ∑ k ∈ Finset.range m, ζ ^ k = 1 - ζ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hterm_factor :
      (∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N))) =
        ZMod.stdAddChar ((a : ZMod N) * (M : ZMod N)) * ∑ k ∈ Finset.range L, ζ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit :
        (a : ZMod N) * ((M + k : ℤ) : ZMod N) =
          (a : ZMod N) * (M : ZMod N) + k • (a : ZMod N) := by
      push_cast
      rw [nsmul_eq_mul]
      ring
    rw [hsplit, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
  have h1_sub_ζ_norm : ‖1 - ζ‖ = 2 * Real.sin θ := by
    have hfactor :
        1 - ζ = Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
      rw [hζ_exp]
      have hexp2 :
          Complex.exp (2 * (θ : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        ring_nf
      have hexp_inv :
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have hzero : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [hzero, Complex.exp_zero]
      have heuler1 :
          Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I :=
        Complex.exp_mul_I (θ : ℂ)
      have heuler2 :
          Complex.exp (-(θ : ℂ) * Complex.I) =
            Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
        have h := Complex.exp_mul_I (-(θ : ℂ))
        simpa [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg] using h
      have hsin_coe : (Real.sin θ : ℂ) = Complex.sin (θ : ℂ) := Complex.ofReal_sin θ
      calc 1 - Complex.exp (2 * (θ : ℂ) * Complex.I)
          = Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) -
              Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
                rw [hexp_inv, hexp2]
        _ = Complex.exp ((θ : ℂ) * Complex.I) *
              (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
              rw [heuler1, heuler2, hsin_coe]
              ring
    rw [hfactor, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hsin_pos.le]
  have hprod_le :
      (2 * Real.sin θ) * ‖∑ k ∈ Finset.range L, ζ ^ k‖ ≤ 2 := by
    rw [← h1_sub_ζ_norm, ← norm_mul, hgeom L]
    calc ‖1 - ζ ^ L‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ L‖ := norm_sub_le _ _
      _ = 1 + ‖ζ‖ ^ L := by rw [norm_one, norm_pow]
      _ = 2 := by rw [hζ_norm, one_pow]; norm_num
  rw [hterm_factor, norm_mul, hM_norm, one_mul]
  rw [le_div_iff₀ hsin_pos]
  linarith

private lemma harmonic_sum_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    (∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 1 := ⟨K - 1, by omega⟩
  clear hK
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
        Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      set u : ℝ := ((m + 2 : ℕ) : ℝ)
      have hu_pos : 0 < u := by dsimp [u]; positivity
      have hu1_pos : 0 < u - 1 := by
        dsimp [u]
        push_cast
        linarith
      have hexp := Real.add_one_le_exp (-(1 / u))
      have hrat : -(1 / u) + 1 = (u - 1) / u := by
        field_simp [hu_pos.ne']
        ring
      rw [hrat] at hexp
      have hlog := Real.log_le_log (div_pos hu1_pos hu_pos) hexp
      rw [Real.log_exp, Real.log_div hu1_pos.ne' hu_pos.ne'] at hlog
      have hu1_eq : u - 1 = ((m + 1 : ℕ) : ℝ) := by
        dsimp [u]
        push_cast
        ring
      rw [hu1_eq] at hlog
      linarith
    linarith

private lemma log_two_gt_three_fifths : (3 : ℝ) / 5 < Real.log 2 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp3 : Real.exp 3 < 32 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    calc Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 := by gcongr
      _ < 32 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 3) hexp3
  rw [Real.log_exp, show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_two_lt_seven_tenths : Real.log 2 < (7 : ℝ) / 10 := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp7 : (1024 : ℝ) < Real.exp 7 := by
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h7]
    calc (1024 : ℝ) < (2.718 : ℝ) ^ 7 := by norm_num
      _ < Real.exp 1 ^ 7 := by gcongr
  have hlog := Real.log_lt_log (by norm_num) hexp7
  rw [Real.log_exp, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_three_gt_twelve_elevenths : (12 : ℝ) / 11 < Real.log 3 := by
  have he : Real.exp 1 < 2.718282 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp12 : Real.exp 12 < (3 : ℝ) ^ 11 := by
    have h12 : Real.exp 12 = Real.exp 1 ^ 12 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h12]
    calc Real.exp 1 ^ 12 < (2.718282 : ℝ) ^ 12 := by gcongr
      _ < (3 : ℝ) ^ 11 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 12) hexp12
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Sharp uniform cosecant sum bound `∑_{a = 1}^{N - 1} 1 / sin(π a / N) ≤ N * log N` for all
`N ≥ 2`. -/
theorem sum_inv_sin_le_mul_log {N : ℕ} (hN : 2 ≤ N) :
    (∑ a ∈ Finset.Icc 1 (N - 1), 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) ≤
      (N : ℝ) * Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsin_small :
      ∀ {a : ℕ}, 1 ≤ a → 3 * a ≤ N →
        1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) ≤ 2 * (N : ℝ) / (5 * (a : ℝ)) := by
    intro a ha1 ha3
    set x : ℝ := Real.pi * (a : ℝ) / (N : ℝ)
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_le : x ≤ Real.pi / 3 := by
      dsimp [x]
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      have h3r : 3 * (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha3
      nlinarith [Real.pi_pos]
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
    have hcube := Real.sin_ge_sub_cube hx_pos.le
    have hx2_le : x ^ 2 ≤ (3.1416 / 3 : ℝ) ^ 2 := by
      have hx_lt_num : x ≤ 3.1416 / 3 := le_trans hx_le (by linarith)
      nlinarith
    have hlin : (5 : ℝ) / (2 * Real.pi) * x ≤ x - x ^ 3 / 6 := by
      have h1 : (5 : ℝ) / (2 * Real.pi) ≤ 1 - x ^ 2 / 6 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right h1 hx_pos.le
      linarith [show (1 - x ^ 2 / 6) * x = x - x ^ 3 / 6 by ring]
    have hsin_ge : (5 : ℝ) / 2 * ((a : ℝ) / (N : ℝ)) ≤ Real.sin x := by
      have hrewrite : (5 : ℝ) / (2 * Real.pi) * x = (5 : ℝ) / 2 * ((a : ℝ) / (N : ℝ)) := by
        dsimp [x]
        field_simp [Real.pi_pos.ne', hN_pos.ne']
      linarith
    have hlhs_pos : 0 < (5 : ℝ) / 2 * ((a : ℝ) / (N : ℝ)) := by positivity
    have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le hlhs_pos hsin_ge
    rw [div_le_div_iff₀ hsin_pos (by positivity)]
    have hmul2 : (5 : ℝ) * (a : ℝ) ≤ 2 * (N : ℝ) * Real.sin x := by
      have := mul_le_mul_of_nonneg_left hsin_ge (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)
      have hsimp : 2 * (N : ℝ) * ((5 : ℝ) / 2 * ((a : ℝ) / (N : ℝ))) = 5 * (a : ℝ) := by
        field_simp [hN_pos.ne']
      linarith
    linarith
  have hsin_mid :
      ∀ {a : ℕ}, 3 * a > N → 3 * (N - a) > N →
        1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) ≤ (6 : ℝ) / 5 := by
    intro a ha_lo ha_hi
    set x : ℝ := Real.pi * (a : ℝ) / (N : ℝ)
    have hsub : Real.sin (Real.pi - x) = Real.sin x := Real.sin_pi_sub x
    have hsin_ge : (5 : ℝ) / 6 ≤ Real.sin x := by
      have hsqrt3 : (5 : ℝ) / 6 ≤ Real.sin (Real.pi / 3) := by
        rw [Real.sin_pi_div_three]
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        have hsq : ((5 : ℝ) * 2) ^ 2 ≤ (Real.sqrt 3 * 6) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sqrt_nonneg 3]
      by_cases hhalf : 2 * a ≤ N
      · have hx_lo : Real.pi / 3 ≤ x := by
          dsimp [x]
          rw [div_le_div_iff₀ (by norm_num) hN_pos]
          have : (N : ℝ) < 3 * (a : ℝ) := by exact_mod_cast ha_lo
          nlinarith [Real.pi_pos]
        have hx_hi : x ≤ Real.pi / 2 := by
          dsimp [x]
          rw [div_le_div_iff₀ hN_pos (by norm_num)]
          have : 2 * (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhalf
          nlinarith [Real.pi_pos]
        exact le_trans hsqrt3
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx_hi hx_lo)
      · rw [← hsub]
        have hba : Real.pi - x = Real.pi * ((N - a : ℕ) : ℝ) / (N : ℝ) := by
          have ha_le : a ≤ N := by omega
          dsimp [x]
          rw [Nat.cast_sub ha_le]
          field_simp [hN_pos.ne']
        have hy_lo : Real.pi / 3 ≤ Real.pi - x := by
          rw [hba, div_le_div_iff₀ (by norm_num) hN_pos]
          have : (N : ℝ) < 3 * ((N - a : ℕ) : ℝ) := by exact_mod_cast ha_hi
          nlinarith [Real.pi_pos]
        have hy_hi : Real.pi - x ≤ Real.pi / 2 := by
          rw [hba, div_le_div_iff₀ hN_pos (by norm_num)]
          have : 2 * (N - a) ≤ N := by omega
          have hr : 2 * ((N - a : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          nlinarith [Real.pi_pos]
        exact le_trans hsqrt3
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy_hi hy_lo)
    have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by norm_num) hsin_ge
    rw [div_le_div_iff₀ hsin_pos (by norm_num)]
    linarith
  by_cases hN2 : N = 2
  · subst hN2
    have hset : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := rfl
    rw [hset, Finset.sum_singleton]
    push_cast
    have harg : Real.pi * 1 / 2 = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    linarith [log_two_gt_three_fifths]
  have hN3 : 3 ≤ N := by omega
  have hK1 : 1 ≤ N / 3 := by omega
  have hpart1 :
      Finset.Icc 1 (N - 1) =
        Finset.Icc 1 (N / 3) ∪
          (Finset.Icc (N / 3 + 1) (N - 1 - N / 3) ∪ Finset.Icc (N - N / 3) (N - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj1 :
      Disjoint (Finset.Icc 1 (N / 3))
        (Finset.Icc (N / 3 + 1) (N - 1 - N / 3) ∪ Finset.Icc (N - N / 3) (N - 1)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc, Finset.mem_union] at ha1 ha2
    omega
  have hdisj2 :
      Disjoint (Finset.Icc (N / 3 + 1) (N - 1 - N / 3)) (Finset.Icc (N - N / 3) (N - 1)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2
    omega
  rw [hpart1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hleft_le :
      (∑ a ∈ Finset.Icc 1 (N / 3), 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) ≤
        (2 * (N : ℝ) / 5) * ∑ a ∈ Finset.Icc 1 (N / 3), (1 : ℝ) / (a : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨ha1, haK⟩ := Finset.mem_Icc.mp ha
    calc 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))
        ≤ 2 * (N : ℝ) / (5 * (a : ℝ)) := hsin_small ha1 (by omega)
      _ = 2 * (N : ℝ) / 5 * (1 / (a : ℝ)) := by ring
  have hright_eq_left :
      (∑ a ∈ Finset.Icc (N - N / 3) (N - 1), 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) =
        ∑ b ∈ Finset.Icc 1 (N / 3), 1 / Real.sin (Real.pi * (b : ℝ) / (N : ℝ)) := by
    refine Finset.sum_bij (fun a _ => N - a)
      (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ h => ?_) (fun b hb => ?_) (fun a ha => ?_)
    · simp only [Finset.mem_Icc] at ha ⊢; omega
    · simp only [Finset.mem_Icc] at ha₁ ha₂; omega
    · simp only [Finset.mem_Icc] at hb
      refine ⟨N - b, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · simp only [Finset.mem_Icc] at ha
      have ha_le : a ≤ N := by omega
      have hsin_eq :
          Real.sin (Real.pi * ((N - a : ℕ) : ℝ) / (N : ℝ)) =
            Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) := by
        rw [Nat.cast_sub ha_le]
        have harg :
            Real.pi * ((N : ℝ) - (a : ℝ)) / (N : ℝ) =
              Real.pi - Real.pi * (a : ℝ) / (N : ℝ) := by
          field_simp [hN_pos.ne']
        rw [harg, Real.sin_pi_sub]
      rw [hsin_eq]
  have hmid_le :
      (∑ a ∈ Finset.Icc (N / 3 + 1) (N - 1 - N / 3),
          1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) ≤
        ((N - 1 - 2 * (N / 3) : ℕ) : ℝ) * ((6 : ℝ) / 5) := by
    calc _ ≤ ∑ _ ∈ Finset.Icc (N / 3 + 1) (N - 1 - N / 3), ((6 : ℝ) / 5) := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
          exact hsin_mid (by omega) (by omega)
      _ = ((Finset.Icc (N / 3 + 1) (N - 1 - N / 3)).card : ℝ) * ((6 : ℝ) / 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N - 1 - 2 * (N / 3) : ℕ) : ℝ) * ((6 : ℝ) / 5) := by
          have hcard : (Finset.Icc (N / 3 + 1) (N - 1 - N / 3)).card = N - 1 - 2 * (N / 3) := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]
  have hharm := harmonic_sum_le_one_add_log (N / 3) hK1
  have htot_le :
      (∑ a ∈ Finset.Icc 1 (N / 3), 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) +
        ((∑ a ∈ Finset.Icc (N / 3 + 1) (N - 1 - N / 3),
            1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) +
          ∑ a ∈ Finset.Icc (N - N / 3) (N - 1),
            1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) ≤
        (4 / 5 : ℝ) * (N : ℝ) * (1 + Real.log ((N / 3 : ℕ) : ℝ)) +
          ((N - 1 - 2 * (N / 3) : ℕ) : ℝ) * ((6 : ℝ) / 5) := by
    rw [hright_eq_left]
    have h2left :
        2 * (∑ a ∈ Finset.Icc 1 (N / 3), 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) ≤
          (4 / 5 : ℝ) * (N : ℝ) * (1 + Real.log ((N / 3 : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hharm (show (0 : ℝ) ≤ 4 / 5 * (N : ℝ) by positivity)
      linarith
    linarith
  refine le_trans htot_le ?_
  by_cases hN8 : 8 ≤ N
  · have hK_le : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      have : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
      have hr : (3 : ℝ) * ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hlogK : Real.log ((N / 3 : ℕ) : ℝ) ≤ Real.log (N : ℝ) - Real.log 3 := by
      have hposK : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hK1
      calc Real.log ((N / 3 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 3) := Real.log_le_log hposK hK_le
        _ = Real.log (N : ℝ) - Real.log 3 := Real.log_div hN_pos.ne' (by norm_num)
    have hmid_real : ((N - 1 - 2 * (N / 3) : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / 3 := by
      have h1 : 3 * (N - 1 - 2 * (N / 3)) ≤ N + 1 := by omega
      have h2 : (3 : ℝ) * ((N - 1 - 2 * (N / 3) : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hlogN_ge : (2 : ℝ) < Real.log (N : ℝ) := by
      have h8le : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      have hlog8 : Real.log 8 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h8le
      have he2 : Real.exp 2 < 8 := by
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 := by
              gcongr; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
          _ < 8 := by norm_num
      have h2lt : (2 : ℝ) < Real.log 8 := by
        have h := Real.log_lt_log (Real.exp_pos 2) he2
        rwa [Real.log_exp] at h
      linarith
    have hN8r : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    have h1 :
        (4 / 5 : ℝ) * (N : ℝ) * (1 + Real.log ((N / 3 : ℕ) : ℝ)) ≤
          (4 / 5 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ) - Real.log 3) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 :
        (4 / 5 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ) - Real.log 3) ≤
          (4 / 5 : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) - (4 / 55 : ℝ) * (N : ℝ) := by
      have hl3 : (12 : ℝ) / 11 ≤ Real.log 3 := log_three_gt_twelve_elevenths.le
      have hmul := mul_le_mul_of_nonneg_left hl3 (show (0 : ℝ) ≤ (4 / 5 : ℝ) * (N : ℝ) by positivity)
      linarith
    have h3 :
        (2 : ℝ) * (N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      rw [mul_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_right hlogN_ge.le hN_pos.le
    have hmid2 :
        ((N - 1 - 2 * (N / 3) : ℕ) : ℝ) * ((6 : ℝ) / 5) ≤ ((N : ℝ) + 1) / 3 * ((6 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right hmid_real (by norm_num)
    linarith
  · have hcases : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · norm_num [Real.log_one]
      linarith [log_three_gt_twelve_elevenths]
    · norm_num [Real.log_one]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith [log_two_gt_three_fifths]
    · norm_num [Real.log_one]
      have he4 : Real.exp 4 < (5 : ℝ) ^ 3 := by
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 := by
              gcongr; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
          _ < (5 : ℝ) ^ 3 := by norm_num
      have hlog5 := Real.log_lt_log (Real.exp_pos 4) he4
      rw [Real.log_exp, Real.log_pow] at hlog5
      push_cast at hlog5
      linarith
    · norm_num
      have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_gt_three_fifths, log_three_gt_twelve_elevenths]
    · norm_num
      have he7 : Real.exp 7 < (7 : ℝ) ^ 4 := by
        have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h7]
        calc Real.exp 1 ^ 7 < (2.72 : ℝ) ^ 7 := by
              gcongr; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
          _ < (7 : ℝ) ^ 4 := by norm_num
      have hlog7 := Real.log_lt_log (Real.exp_pos 7) he7
      rw [Real.log_exp, Real.log_pow] at hlog7
      push_cast at hlog7
      linarith [log_two_lt_seven_tenths]

/-! ## Sharp Schur–Pólya–Vinogradov inequality (primitive and imprimitive) and sieve barrier -/

/-- **Sharp Schur–Pólya–Vinogradov Inequality for Primitive Dirichlet Characters**:
for every `N ≥ 2`, every primitive `χ : DirichletCharacter ℂ N`, every starting integer `M : ℤ`,
and every interval length `L : ℕ`,
`‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤ √N * log N`. -/
theorem polya_vinogradov_primitive {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (M : ℤ) (L : ℕ) :
    ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hχ_inv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hτ_norm : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = Real.sqrt (N : ℝ) :=
    norm_gaussSum_eq_sqrt_of_isPrimitive hχ_inv
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hexpand :
      ∀ x : ZMod N,
        χ x * gaussSum χ⁻¹ ZMod.stdAddChar =
          ∑ a : ZMod N, χ⁻¹ a * ZMod.stdAddChar (a * x) := by
    intro x
    have hms := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ_inv x
    rw [inv_inv] at hms
    rw [← hms]
    unfold gaussSum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [AddChar.mulShift_apply, mul_comm x a]
  have hsum_mul :
      (∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)) * gaussSum χ⁻¹ ZMod.stdAddChar =
        ∑ a ∈ Finset.Icc 1 (N - 1),
          χ⁻¹ (a : ZMod N) *
            ∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N)) := by
    calc (∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)) * gaussSum χ⁻¹ ZMod.stdAddChar
        = ∑ k ∈ Finset.range L,
            ∑ a : ZMod N, χ⁻¹ a * ZMod.stdAddChar (a * ((M + k : ℤ) : ZMod N)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => hexpand _
      _ = ∑ a : ZMod N,
            χ⁻¹ a * ∑ k ∈ Finset.range L, ZMod.stdAddChar (a * ((M + k : ℤ) : ZMod N)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ Finset.range N,
            χ⁻¹ (a : ZMod N) *
              ∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N)) := by
            symm
            refine Finset.sum_bij (fun a _ => (a : ZMod N))
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ ha₁ a₂ ha₂ h => ?_)
              (fun x _ => ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
              (fun _ _ => rfl)
            rw [Finset.mem_range] at ha₁ ha₂
            have hv1 : ((a₁ : ZMod N)).val = a₁ := ZMod.val_natCast_of_lt ha₁
            have hv2 : ((a₂ : ZMod N)).val = a₂ := ZMod.val_natCast_of_lt ha₂
            rw [← hv1, ← hv2, h]
      _ = ∑ a ∈ Finset.Icc 1 (N - 1),
            χ⁻¹ (a : ZMod N) *
              ∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N)) := by
            have hrange_split : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
              ext a
              simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
              omega
            rw [hrange_split, Finset.sum_insert (by simp)]
            have hzero : χ⁻¹ ((0 : ℕ) : ZMod N) = 0 := by
              rw [Nat.cast_zero]
              exact DirichletCharacter.map_zero' χ⁻¹ (by omega)
            rw [hzero, zero_mul, zero_add]
  have hnorm_prod :
      ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ * Real.sqrt (N : ℝ) ≤
        (N : ℝ) * Real.log (N : ℝ) := by
    rw [← hτ_norm, ← norm_mul, hsum_mul]
    calc ‖∑ a ∈ Finset.Icc 1 (N - 1),
            χ⁻¹ (a : ZMod N) *
              ∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N))‖
        ≤ ∑ a ∈ Finset.Icc 1 (N - 1),
            ‖χ⁻¹ (a : ZMod N) *
              ∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 (N - 1), 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
          rw [norm_mul]
          calc ‖χ⁻¹ (a : ZMod N)‖ *
                ‖∑ k ∈ Finset.range L, ZMod.stdAddChar ((a : ZMod N) * ((M + k : ℤ) : ZMod N))‖
              ≤ 1 * (1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ))) := by
                refine mul_le_mul (DirichletCharacter.norm_le_one χ⁻¹ _)
                  (stdAddChar_interval_sum_norm_le_inv_sin hN ha1 haN M L)
                  (norm_nonneg _) zero_le_one
            _ = 1 / Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) := one_mul _
      _ ≤ (N : ℝ) * Real.log (N : ℝ) := sum_inv_sin_le_mul_log hN
  have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt (by positivity)).symm
  have hrewrite :
      (N : ℝ) * Real.log (N : ℝ) =
        (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * Real.sqrt (N : ℝ) := by
    calc (N : ℝ) * Real.log (N : ℝ)
        = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) :=
            congrArg (· * Real.log (N : ℝ)) hN_sq
      _ = (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * Real.sqrt (N : ℝ) := by ring
  rw [hrewrite] at hnorm_prod
  exact le_of_mul_le_mul_right hnorm_prod hsqrt_pos

/-- Prime factors of the modulus `N` that do not divide the conductor of `χ`. -/
noncomputable def extraPrimes {N : ℕ} (χ : DirichletCharacter ℂ N) : Finset ℕ :=
  N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)

private lemma sum_range_dvd_eq_mul_interval {d : ℕ} (hd : 1 ≤ d) (f : ℤ → ℂ) (M : ℤ) (L : ℕ) :
    ∃ (M' : ℤ) (L' : ℕ),
      (∑ k ∈ Finset.range L, if (d : ℤ) ∣ (M + (k : ℤ)) then f (M + (k : ℤ)) else 0) =
        ∑ j ∈ Finset.range L', f ((d : ℤ) * (M' + (j : ℤ))) := by
  classical
  by_cases hex : ∃ k, k < L ∧ (d : ℤ) ∣ (M + (k : ℤ))
  · let k₀ : ℕ := Nat.find hex
    have hk₀_spec : k₀ < L ∧ (d : ℤ) ∣ (M + (k₀ : ℤ)) := Nat.find_spec hex
    have hk₀_min : ∀ k < k₀, ¬ ((d : ℤ) ∣ (M + (k : ℤ))) := fun k hk => by
      intro hdvd
      exact (Nat.find_min hex hk) ⟨lt_trans hk hk₀_spec.1, hdvd⟩
    obtain ⟨M', hM'⟩ := hk₀_spec.2
    let L' : ℕ := (L - 1 - k₀) / d + 1
    refine ⟨M', L', ?_⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => (k - k₀) / d)
      (fun k hk => ?_)
      (fun k₁ hk₁ k₂ hk₂ h => ?_)
      (fun j hj => ?_)
      (fun k hk => ?_)
    · obtain ⟨hkL, hdvd⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkL ⊢
      have hk_ge : k₀ ≤ k := by
        by_contra hlt
        exact hk₀_min k (Nat.lt_of_not_le hlt) hdvd
      have hle_num : k - k₀ ≤ L - 1 - k₀ := by omega
      have hdiv_le : (k - k₀) / d ≤ (L - 1 - k₀) / d := Nat.div_le_div_right hle_num
      dsimp [L']
      omega
    · obtain ⟨hk₁L, hdvd₁⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk₂L, hdvd₂⟩ := Finset.mem_filter.mp hk₂
      rw [Finset.mem_range] at hk₁L hk₂L
      have hge₁ : k₀ ≤ k₁ := by
        by_contra hlt; exact hk₀_min k₁ (Nat.lt_of_not_le hlt) hdvd₁
      have hge₂ : k₀ ≤ k₂ := by
        by_contra hlt; exact hk₀_min k₂ (Nat.lt_of_not_le hlt) hdvd₂
      have hd₁ : d ∣ (k₁ - k₀) := by
        apply Int.natCast_dvd_natCast.mp
        have hdiff : ((k₁ - k₀ : ℕ) : ℤ) = (M + (k₁ : ℤ)) - (M + (k₀ : ℤ)) := by omega
        rw [hdiff]; exact dvd_sub hdvd₁ hk₀_spec.2
      have hd₂ : d ∣ (k₂ - k₀) := by
        apply Int.natCast_dvd_natCast.mp
        have hdiff : ((k₂ - k₀ : ℕ) : ℤ) = (M + (k₂ : ℤ)) - (M + (k₀ : ℤ)) := by omega
        rw [hdiff]; exact dvd_sub hdvd₂ hk₀_spec.2
      have heq_sub : k₁ - k₀ = k₂ - k₀ := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, h]
      omega
    · rw [Finset.mem_range] at hj
      dsimp [L'] at hj
      have hj_le : j ≤ (L - 1 - k₀) / d := by omega
      have hmul_le : j * d ≤ L - 1 - k₀ := (Nat.le_div_iff_mul_le (by omega)).mp hj_le
      have hdj_le : d * j ≤ L - 1 - k₀ := by rwa [mul_comm]
      have hdj_lt : k₀ + d * j < L := by
        have := hk₀_spec.1
        omega
      refine ⟨k₀ + d * j, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hdj_lt, ?_⟩
        have hval : M + ((k₀ + d * j : ℕ) : ℤ) = (d : ℤ) * (M' + (j : ℤ)) := by
          push_cast; linarith
        rw [hval]
        exact dvd_mul_right _ _
      · rw [Nat.add_sub_cancel_left, Nat.mul_div_right j (by omega)]
    · obtain ⟨hkL, hdvd⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkL
      have hge : k₀ ≤ k := by
        by_contra hlt; exact hk₀_min k (Nat.lt_of_not_le hlt) hdvd
      have hd_nat : d ∣ (k - k₀) := by
        apply Int.natCast_dvd_natCast.mp
        have hdiff : ((k - k₀ : ℕ) : ℤ) = (M + (k : ℤ)) - (M + (k₀ : ℤ)) := by omega
        rw [hdiff]; exact dvd_sub hdvd hk₀_spec.2
      have hk_eq : k = k₀ + d * ((k - k₀) / d) := by
        rw [Nat.mul_div_cancel' hd_nat]
        omega
      congr 1
      conv_lhs => rw [hk_eq]
      push_cast
      linarith
  · refine ⟨0, 0, ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hnot : ¬ ((d : ℤ) ∣ (M + (k : ℤ))) := fun hdvd => hex ⟨k, hk, hdvd⟩
    exact ite_false_eq hnot _ _

private lemma prod_primes_dvd_int_iff {S : Finset ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) {T : Finset ℕ} (hTS : T ⊆ S) (n : ℤ) :
    ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n ↔ ∀ p ∈ T, (p : ℤ) ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p₀ T' hp₀ ih =>
    have hT'S : T' ⊆ S := fun q hq => hTS (Finset.mem_insert_of_mem hq)
    have hp₀_prime : Nat.Prime p₀ := hprime p₀ (hTS (Finset.mem_insert_self p₀ T'))
    rw [Finset.prod_insert hp₀, Nat.cast_mul]
    have hcop_nat : Nat.Coprime p₀ (∏ p ∈ T', p) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : Nat.Prime q := hprime q (hT'S hq)
      have hne : p₀ ≠ q := fun heq => hp₀ (heq ▸ hq)
      exact (Nat.coprime_primes hp₀_prime hq_prime).mpr hne
    have hcop_int : IsCoprime (p₀ : ℤ) ((∏ p ∈ T', p : ℕ) : ℤ) := hcop_nat.isCoprime
    constructor
    · intro hdvd q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact dvd_trans (dvd_mul_right _ _) hdvd
      · exact (ih hT'S).mp (dvd_trans (dvd_mul_left _ _) hdvd) q hq'
    · intro hall
      have h1 : (p₀ : ℤ) ∣ n := hall p₀ (Finset.mem_insert_self p₀ T')
      have h2 : ((∏ p ∈ T', p : ℕ) : ℤ) ∣ n :=
        (ih hT'S).mpr fun q hq => hall q (Finset.mem_insert_of_mem hq)
      exact hcop_int.mul_dvd h1 h2

private lemma sum_powerset_neg_one_pow {A : Finset ℕ} :
    (∑ T ∈ A.powerset, (-1 : ℂ) ^ T.card) = if A = ∅ then 1 else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a B ha _ =>
    have hne : insert a B ≠ ∅ := Finset.insert_ne_empty a B
    rw [ite_false_eq hne]
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          (∑ T ∈ B.powerset.image (insert a), (-1 : ℂ) ^ T.card) =
            -(∑ T ∈ B.powerset, (-1 : ℂ) ^ T.card) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun hm => ha (Finset.mem_powerset.mp hT hm)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun hm => ha (Finset.mem_powerset.mp hT₁ hm)
          have ha₂ : a ∉ T₂ := fun hm => ha (Finset.mem_powerset.mp hT₂ hm)
          ext x
          constructor <;> intro hx
          · have hxin : x ∈ insert a T₂ := heq ▸ Finset.mem_insert_of_mem hx
            rcases Finset.mem_insert.mp hxin with rfl | hx2
            · exact False.elim (ha₁ hx)
            · exact hx2
          · have hxin : x ∈ insert a T₁ := heq.symm ▸ Finset.mem_insert_of_mem hx
            rcases Finset.mem_insert.mp hxin with rfl | hx1
            · exact False.elim (ha₂ hx)
            · exact hx1
      rw [himg, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT₂
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a U))

/-- **General Pólya–Vinogradov Inequality for Arbitrary (Possibly Imprimitive) Non-Principal
Dirichlet Characters and Same-Radical Conductor Preservation**:
for every `N ≥ 2`, every `χ : DirichletCharacter ℂ N` with `χ ≠ 1`, every `M : ℤ`, and `L : ℕ`,
`2 ≤ χ.conductor` and
`‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤ 2 ^ (extraPrimes χ).card * √(χ.conductor) * log(χ.conductor)`.
In particular, whenever `N` and `χ.conductor` have the same prime factors, `extraPrimes χ = ∅`
and the bound collapses to `√(χ.conductor) * log(χ.conductor)` independent of `N`. -/
theorem polya_vinogradov_imprimitive {N : ℕ} [NeZero N] (_hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hχ_ne : χ ≠ 1) (M : ℤ) (L : ℕ) :
    2 ≤ χ.conductor ∧
    ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤
      (2 : ℝ) ^ (extraPrimes χ).card *
        Real.sqrt (χ.conductor : ℝ) * Real.log (χ.conductor : ℝ) ∧
    ((∀ p : ℕ, Nat.Prime p → p ∣ N → p ∣ χ.conductor) →
      ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤
        Real.sqrt (χ.conductor : ℝ) * Real.log (χ.conductor : ℝ)) := by
  let f : ℕ := χ.conductor
  have hf_ne0 : f ≠ 0 := χ.conductor_ne_zero
  have : NeZero f := ⟨hf_ne0⟩
  have hf_ne1 : f ≠ 1 := fun h1 => hχ_ne (χ.eq_one_iff_conductor_eq_one.mpr h1)
  have hf2 : 2 ≤ f := by omega
  let χ₀ : DirichletCharacter ℂ f := χ.primitiveCharacter
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  let S : Finset ℕ := extraPrimes χ
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hsieve :
      ∀ n : ℤ,
        χ (n : ZMod N) =
          ∑ T ∈ S.powerset,
            (-1 : ℂ) ^ T.card *
              (if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n then χ₀ (n : ZMod f) else 0) := by
    intro n
    by_cases hcop_f : IsCoprime n (f : ℤ)
    · let A : Finset ℕ := S.filter (fun p => (p : ℤ) ∣ n)
      have hsum_eq :
          (∑ T ∈ S.powerset,
            (-1 : ℂ) ^ T.card *
              (if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n then χ₀ (n : ZMod f) else 0)) =
            χ₀ (n : ZMod f) * ∑ T ∈ A.powerset, (-1 : ℂ) ^ T.card := by
        have hfilt_eq :
            S.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n) = A.powerset := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨hTS, hdvd⟩ q hq
            rw [Finset.mem_filter]
            exact ⟨hTS hq, (prod_primes_dvd_int_iff hS_prime hTS n).mp hdvd q hq⟩
          · intro hTA
            have hTS : T ⊆ S := fun q hq => (Finset.mem_filter.mp (hTA hq)).1
            refine ⟨hTS, (prod_primes_dvd_int_iff hS_prime hTS n).mpr fun q hq => ?_⟩
            exact (Finset.mem_filter.mp (hTA hq)).2
        rw [Finset.mul_sum]
        calc (∑ T ∈ S.powerset,
              (-1 : ℂ) ^ T.card *
                if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n then χ₀ (n : ZMod f) else 0)
            = ∑ T ∈ S.powerset,
                if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n then (-1 : ℂ) ^ T.card * χ₀ (n : ZMod f) else 0 := by
              refine Finset.sum_congr rfl fun T _ => ?_
              split_ifs <;> ring
          _ = ∑ T ∈ S.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n),
                (-1 : ℂ) ^ T.card * χ₀ (n : ZMod f) := (Finset.sum_filter _ _).symm
          _ = ∑ T ∈ A.powerset, χ₀ (n : ZMod f) * (-1 : ℂ) ^ T.card := by
              rw [hfilt_eq]
              refine Finset.sum_congr rfl fun T _ => mul_comm _ _
      rw [hsum_eq, sum_powerset_neg_one_pow]
      by_cases hA : A = ∅
      · rw [ite_true_eq hA, mul_one]
        have hcop_N : IsCoprime n (N : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one] at hcop_f ⊢
          by_contra hne1
          obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have hp_n : (p : ℤ) ∣ n :=
            dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) (Int.gcd_dvd_left n (N : ℤ))
          have hp_N : p ∣ N := by
            have h1 : (p : ℤ) ∣ (N : ℤ) :=
              dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) (Int.gcd_dvd_right n (N : ℤ))
            exact Int.natCast_dvd_natCast.mp h1
          by_cases hpf : p ∣ f
          · have hp_gcd_f : p ∣ Int.gcd n (f : ℤ) :=
              Int.dvd_gcd hp_n (Int.natCast_dvd_natCast.mpr hpf)
            rw [hcop_f] at hp_gcd_f
            exact hp_prime.not_dvd_one hp_gcd_f
          · have hp_in_A : p ∈ A := by
              simp only [A, S, extraPrimes, Finset.mem_filter, Nat.mem_primeFactors]
              exact ⟨⟨⟨hp_prime, hp_N, NeZero.ne N⟩, hpf⟩, hp_n⟩
            rw [hA] at hp_in_A
            exact Finset.notMem_empty p hp_in_A
        exact (χ.primitiveCharacter_apply_of_isCoprime hcop_N).symm
      · rw [ite_false_eq hA, mul_zero]
        obtain ⟨p, hpA⟩ := Finset.nonempty_iff_ne_empty.mpr hA
        have hpS : p ∈ S := (Finset.mem_filter.mp hpA).1
        have hpn : (p : ℤ) ∣ n := (Finset.mem_filter.mp hpA).2
        have hp_prime : Nat.Prime p := hS_prime p hpS
        have hpN : p ∣ N := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1
        have hnot_cop : ¬ IsCoprime n (N : ℤ) := by
          intro hcopN
          rw [Int.isCoprime_iff_gcd_eq_one] at hcopN
          have hp1 : p ∣ Int.gcd n (N : ℤ) :=
            Int.dvd_gcd hpn (Int.natCast_dvd_natCast.mpr hpN)
          rw [hcopN] at hp1
          exact hp_prime.not_dvd_one hp1
        exact (χ.apply_eq_zero_iff n).mpr hnot_cop
    · have hnot_cop_N : ¬ IsCoprime n (N : ℤ) := by
        intro hcopN
        apply hcop_f
        have hfdvd : (f : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr χ.conductor_dvd_level
        exact hcopN.of_isCoprime_of_dvd_right hfdvd
      have h0_N : χ (n : ZMod N) = 0 := (χ.apply_eq_zero_iff n).mpr hnot_cop_N
      have h0_f : χ₀ (n : ZMod f) = 0 := (χ₀.apply_eq_zero_iff n).mpr hcop_f
      rw [h0_N]
      symm
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [h0_f]
      split_ifs <;> simp
  have hmain_bd :
      ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤
        (2 : ℝ) ^ S.card * Real.sqrt (f : ℝ) * Real.log (f : ℝ) := by
    have hswap :
        (∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)) =
          ∑ T ∈ S.powerset,
            (-1 : ℂ) ^ T.card *
              ∑ k ∈ Finset.range L,
                if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ (M + (k : ℤ)) then
                  χ₀ (Int.cast (M + (k : ℤ)))
                else 0 := by
      calc _ = ∑ k ∈ Finset.range L,
                ∑ T ∈ S.powerset,
                  (-1 : ℂ) ^ T.card *
                    (if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ (M + (k : ℤ)) then
                      χ₀ (Int.cast (M + (k : ℤ)))
                    else 0) := by
              refine Finset.sum_congr rfl fun k _ => hsieve (M + (k : ℤ))
        _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    calc ‖∑ T ∈ S.powerset,
            (-1 : ℂ) ^ T.card *
              ∑ k ∈ Finset.range L,
                if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ (M + (k : ℤ)) then
                  χ₀ (Int.cast (M + (k : ℤ)))
                else 0‖
        ≤ ∑ T ∈ S.powerset,
            ‖(-1 : ℂ) ^ T.card *
              ∑ k ∈ Finset.range L,
                if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ (M + (k : ℤ)) then
                  χ₀ (Int.cast (M + (k : ℤ)))
                else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ S.powerset, (Real.sqrt (f : ℝ) * Real.log (f : ℝ)) := by
          refine Finset.sum_le_sum fun T hT => ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          let d : ℕ := ∏ p ∈ T, p
          have hd_pos : 1 ≤ d := by
            apply Finset.one_le_prod
            intro p hp
            exact (hS_prime p (Finset.mem_powerset.mp hT hp)).one_lt.le
          obtain ⟨M', L', hsub⟩ :=
            sum_range_dvd_eq_mul_interval hd_pos (fun z => χ₀ (Int.cast z)) M L
          rw [hsub]
          have hpull :
              (∑ j ∈ Finset.range L', χ₀ (Int.cast ((↑d : ℤ) * (M' + (j : ℤ))))) =
                χ₀ (↑d : ZMod f) * ∑ j ∈ Finset.range L', χ₀ (Int.cast (M' + (j : ℤ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Int.cast_mul, Int.cast_natCast, map_mul]
          rw [hpull, norm_mul]
          calc ‖χ₀ (Nat.cast d : ZMod f)‖ * ‖∑ j ∈ Finset.range L', χ₀ (Int.cast (M' + (j : ℤ)))‖
              ≤ 1 * (Real.sqrt (f : ℝ) * Real.log (f : ℝ)) := by
                refine mul_le_mul (DirichletCharacter.norm_le_one χ₀ _)
                  (polya_vinogradov_primitive hf2 hχ₀_prim M' L')
                  (norm_nonneg _) zero_le_one
            _ = Real.sqrt (f : ℝ) * Real.log (f : ℝ) := one_mul _
      _ = (2 : ℝ) ^ S.card * Real.sqrt (f : ℝ) * Real.log (f : ℝ) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            mul_assoc]
  refine ⟨hf2, hmain_bd, fun hrad => ?_⟩
  have hS_empty : S = ∅ := by
    ext p
    simp only [S, extraPrimes, Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty,
      iff_false, not_and, not_not]
    rintro ⟨hp_prime, hp_dvd, _⟩
    exact hrad p hp_prime hp_dvd
  have h0 : S.card = 0 := by rw [hS_empty, Finset.card_empty]
  simpa [S, f, h0] using hmain_bd

/-- Explicit integer value map `0 ↦ 0, 1 ↦ 1, 2 ↦ -1` on `ZMod 3`. -/
private def chiModThreeInt (x : ZMod 3) : ℤ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

private lemma chiModThreeInt_mul :
    ∀ a b : ZMod 3, chiModThreeInt (a * b) = chiModThreeInt a * chiModThreeInt b := by
  decide

private lemma chiModThreeInt_triple :
    ∀ x : ZMod 3, chiModThreeInt x + chiModThreeInt (x + 1) + chiModThreeInt (x + 2) = 0 := by
  decide

/-- Non-principal quadratic Dirichlet character modulo `3` (`1 ↦ 1, 2 ↦ -1, 0 ↦ 0`). -/
def chiModThree : DirichletCharacter ℂ 3 where
  toFun x := (chiModThreeInt x : ℂ)
  map_one' := by
    have h1 : chiModThreeInt 1 = 1 := by decide
    simp [h1]
  map_nonunit' a ha := by
    fin_cases a
    · have h0 : chiModThreeInt 0 = 0 := by decide
      change (chiModThreeInt 0 : ℂ) = 0
      rw [h0, Int.cast_zero]
    · exact False.elim (ha isUnit_one)
    · have hu : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
      exact False.elim (ha hu)
  map_mul' a b := by
    exact_mod_cast chiModThreeInt_mul a b

private lemma chiModThree_triple_sum (n : ℤ) :
    chiModThree (n : ZMod 3) + chiModThree ((n + 1 : ℤ) : ZMod 3) +
      chiModThree ((n + 2 : ℤ) : ZMod 3) = 0 := by
  have hcast1 : ((n + 1 : ℤ) : ZMod 3) = (n : ZMod 3) + 1 := by push_cast; rfl
  have hcast2 : ((n + 2 : ℤ) : ZMod 3) = (n : ZMod 3) + 2 := by push_cast; rfl
  rw [hcast1, hcast2]
  generalize (n : ZMod 3) = x
  change (chiModThreeInt x : ℂ) + (chiModThreeInt (x + 1) : ℂ) +
    (chiModThreeInt (x + 2) : ℂ) = 0
  exact_mod_cast chiModThreeInt_triple x

private lemma count_mod_three_eq_one_in_range (m : ℕ) :
    (∑ k ∈ Finset.range (3 * m + 2), if k % 3 = 1 then (1 : ℂ) else 0) = ((m + 1 : ℕ) : ℂ) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_one]
    rw [ite_false_eq (by omega), ite_true_eq (by omega)]
    norm_num
  | succ m ih =>
    have hsplit : 3 * (m + 1) + 2 = (3 * m + 2) + 3 := by omega
    rw [hsplit, Finset.sum_range_add, ih]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_true_eq (by omega)]
    push_cast
    ring

/-- **Imprimitive Character-Sum Unbounded Growth Barrier**:
1. The primitive quadratic character `chiModThree : DirichletCharacter ℂ 3` has conductor `3` and
   satisfies `‖∑ k ∈ Finset.range L, chiModThree (M + k)‖ ≤ 1` for **all** `M : ℤ` and `L : ℕ`.
2. Nevertheless, for **every** target `r : ℕ`, there exists an imprimitive modulus `N` with
   `3 ∣ N` (`[NeZero N]`) and a starting integer `M : ℤ` such that the lifted character
   `χ = changeLevel h3N chiModThree : DirichletCharacter ℂ N` (still of conductor `3`) satisfies
   `∑ k ∈ Finset.range (3 * r + 2), χ ((M + k : ℤ) : ZMod N) = (r + 1 : ℂ)`.
   Hence no character-sum bound depending solely on `χ.conductor` can hold uniformly across
   imprimitive levels once `extraPrimes χ` grows. -/
theorem imprimitive_character_sum_unbounded_growth_barrier :
    (∀ (M : ℤ) (L : ℕ),
      ‖∑ k ∈ Finset.range L, chiModThree ((M + k : ℤ) : ZMod 3)‖ ≤ 1) ∧
    (∀ r : ℕ, ∃ (N : ℕ) (_ : NeZero N) (h3N : 3 ∣ N) (M : ℤ),
      @DirichletCharacter.conductor ℂ _ N (changeLevel h3N chiModThree) = 3 ∧
      (∑ k ∈ Finset.range (3 * r + 2),
        (changeLevel h3N chiModThree) ((M + k : ℤ) : ZMod N)) = ((r + 1 : ℕ) : ℂ)) := by
  refine ⟨fun M L => ?_, fun r => ?_⟩
  · have hmod :
        ∀ q : ℕ, ∀ rem : ℕ,
          (∑ k ∈ Finset.range (3 * q + rem), chiModThree ((M + k : ℤ) : ZMod 3)) =
            ∑ k ∈ Finset.range rem, chiModThree ((M + (3 * q + k : ℕ) : ℤ) : ZMod 3) := by
      intro q
      induction q with
      | zero => intro rem; simp
      | succ q ih =>
        intro rem
        have hrew : 3 * (q + 1) + rem = 3 * q + (3 + rem) := by omega
        rw [hrew, ih (3 + rem), Finset.sum_range_add]
        have h3zero :
            (∑ k ∈ Finset.range 3, chiModThree ((M + (3 * q + k : ℕ) : ℤ) : ZMod 3)) = 0 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have h0 := chiModThree_triple_sum (M + (3 * q : ℕ))
          convert h0 using 2 <;> (congr 2; push_cast; ring)
        rw [h3zero, zero_add]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2
        push_cast
        ring
    have hdecomp : L = 3 * (L / 3) + L % 3 := (Nat.div_add_mod L 3).symm
    conv_lhs => rw [hdecomp, hmod (L / 3) (L % 3)]
    have hlt3 : L % 3 < 3 := Nat.mod_lt L (by omega)
    set n₀ : ℤ := M + ((3 * (L / 3) : ℕ) : ℤ)
    have hcases : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
    rcases hcases with hr0 | hr1 | hr2
    · rw [hr0]; simp
    · rw [hr1, Finset.sum_range_one]
      exact DirichletCharacter.norm_le_one chiModThree _
    · rw [hr2, Finset.sum_range_succ, Finset.sum_range_one]
      have htri := chiModThree_triple_sum n₀
      have heq_neg :
          chiModThree (((M + (3 * (L / 3) + 0 : ℕ) : ℤ) : ZMod 3)) +
            chiModThree (((M + (3 * (L / 3) + 1 : ℕ) : ℤ) : ZMod 3)) =
            -chiModThree ((n₀ + 2 : ℤ) : ZMod 3) := by
        have h0 : ((M + (3 * (L / 3) + 0 : ℕ) : ℤ) : ZMod 3) = (n₀ : ZMod 3) := by
          dsimp [n₀]
        have h1 : ((M + (3 * (L / 3) + 1 : ℕ) : ℤ) : ZMod 3) = ((n₀ + 1 : ℤ) : ZMod 3) := by
          dsimp [n₀]; push_cast; ring
        rw [h0, h1]
        exact eq_neg_of_add_eq_zero_left htri
      rw [heq_neg, norm_neg]
      exact DirichletCharacter.norm_le_one chiModThree _
  · let pSeq : ℕ → ℕ :=
      Nat.rec (Nat.exists_infinite_primes (3 * r + 5)).choose
        (fun _ prev => (Nat.exists_infinite_primes (prev + 1)).choose)
    have hp_prime : ∀ j : ℕ, Nat.Prime (pSeq j) := by
      intro j
      induction j with
      | zero => exact (Nat.exists_infinite_primes (3 * r + 5)).choose_spec.2
      | succ j _ => exact (Nat.exists_infinite_primes (pSeq j + 1)).choose_spec.2
    have hp_ge_base : ∀ j : ℕ, 3 * r + 5 ≤ pSeq j := by
      intro j
      induction j with
      | zero => exact (Nat.exists_infinite_primes (3 * r + 5)).choose_spec.1
      | succ j ih =>
        have hlt : pSeq j + 1 ≤ pSeq (j + 1) :=
          (Nat.exists_infinite_primes (pSeq j + 1)).choose_spec.1
        omega
    have hp_strictMono : StrictMono pSeq :=
      strictMono_nat_of_lt_succ fun j =>
        (Nat.exists_infinite_primes (pSeq j + 1)).choose_spec.1
    have hcrt :
        ∀ s : ℕ, s ≤ r →
          ∃ x : ℕ,
            3 ∣ x ∧ ∀ j < s, pSeq j ∣ (x + 3 * j + 2) := by
      intro s
      induction s with
      | zero =>
        intro _
        exact ⟨0, dvd_zero 3, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | succ s ih =>
        intro hsr
        obtain ⟨x₀, hx3, hxj⟩ := ih (by omega)
        let m : ℕ := 3 * ∏ j ∈ Finset.range s, pSeq j
        rcases (⟨pSeq s, rfl⟩ : ∃ p : ℕ, p = pSeq s) with ⟨p, hp_eq⟩
        have hp_pr : Nat.Prime p := hp_eq ▸ hp_prime s
        have : Fact (Nat.Prime p) := ⟨hp_pr⟩
        have hcop_mp : Nat.Coprime m p := by
          dsimp [m]
          refine Nat.Coprime.mul_left ?_ ?_
          · refine (Nat.coprime_primes (by decide) hp_pr).mpr ?_
            have := hp_ge_base s
            omega
          · refine Nat.Coprime.prod_left fun j hj => ?_
            rw [Finset.mem_range] at hj
            refine (Nat.coprime_primes (hp_prime j) hp_pr).mpr ?_
            rw [hp_eq]
            exact (hp_strictMono hj).ne
        have hm_unit : (Nat.cast m : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
          have h1 : p ∣ 1 := by
            rw [← hcop_mp.gcd_eq_one]
            exact Nat.dvd_gcd hdvd (dvd_refl p)
          exact hp_pr.not_dvd_one h1
        let r_mod : ZMod p :=
          (-(Nat.cast (x₀ + 3 * s + 2) : ZMod p)) * (Nat.cast m : ZMod p)⁻¹
        let t : ℕ := r_mod.val
        let x₁ : ℕ := x₀ + m * t
        refine ⟨x₁, ?_, ?_⟩
        · exact dvd_add hx3 (dvd_mul_of_dvd_left (dvd_mul_right 3 _) t)
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
          · have hjp_m : pSeq j ∣ m :=
              dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt)) 3
            have hrew : x₁ + 3 * j + 2 = (x₀ + 3 * j + 2) + m * t := by dsimp [x₁]; omega
            rw [hrew]
            exact dvd_add (hxj j hlt) (dvd_mul_of_dvd_left hjp_m t)
          · rw [hjeq, ← hp_eq]
            apply (ZMod.natCast_eq_zero_iff (x₁ + 3 * s + 2) p).mp
            have hcast_eq :
                (Nat.cast (x₁ + 3 * s + 2) : ZMod p) =
                  (Nat.cast (x₀ + 3 * s + 2) : ZMod p) + (Nat.cast m : ZMod p) * r_mod := by
              have hnat : x₁ + 3 * s + 2 = (x₀ + 3 * s + 2) + m * t := by dsimp [x₁]; omega
              rw [hnat, Nat.cast_add, Nat.cast_mul]
              have ht_coe : (Nat.cast t : ZMod p) = r_mod := ZMod.natCast_zmod_val r_mod
              rw [ht_coe]
            rw [hcast_eq]
            dsimp [r_mod]
            calc (Nat.cast (x₀ + 3 * s + 2) : ZMod p) +
                  (Nat.cast m : ZMod p) *
                    ((-(Nat.cast (x₀ + 3 * s + 2) : ZMod p)) * (Nat.cast m : ZMod p)⁻¹)
                = (Nat.cast (x₀ + 3 * s + 2) : ZMod p) -
                    ((Nat.cast m : ZMod p) * (Nat.cast m : ZMod p)⁻¹) *
                      (Nat.cast (x₀ + 3 * s + 2) : ZMod p) := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hm_unit, one_mul, sub_self]
    obtain ⟨x₀, hx3, hxj⟩ := hcrt r le_rfl
    let N : ℕ := 3 * ∏ i ∈ Finset.range r, pSeq i
    have hN_pos : 1 ≤ N := by
      dsimp [N]
      refine Nat.mul_pos (by omega) (Finset.prod_pos fun i _ => (hp_prime i).pos)
    have hN0 : NeZero N := ⟨by omega⟩
    have h3N : 3 ∣ N := dvd_mul_right 3 _
    have hchi3_cond : chiModThree.conductor = 3 := by
      have hdvd3 : chiModThree.conductor ∣ 3 := chiModThree.conductor_dvd_level
      have hne1 : chiModThree.conductor ≠ 1 := by
        intro h1
        have htriv : chiModThree = 1 := chiModThree.eq_one_iff_conductor_eq_one.mpr h1
        have hv : chiModThree 2 = (1 : DirichletCharacter ℂ 3) 2 :=
          congrFun (congrArg DFunLike.coe htriv) 2
        have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
        rw [MulChar.one_apply hu2] at hv
        have hval2 : chiModThree 2 = (-1 : ℂ) := by
          have h2 : chiModThreeInt 2 = -1 := by decide
          change (chiModThreeInt 2 : ℂ) = -1
          simp [h2]
        rw [hval2] at hv
        norm_num at hv
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3 with h1 | h3
      · exact False.elim (hne1 h1)
      · exact h3
    have hcond_N :
        @DirichletCharacter.conductor ℂ _ N (changeLevel h3N chiModThree) = 3 := by
      rw [chiModThree.conductor_changeLevel h3N, hchi3_cond]
    refine ⟨N, hN0, h3N, (x₀ : ℤ), hcond_N, ?_⟩
    have hval_k :
        ∀ k : ℕ, k < 3 * r + 2 →
          (changeLevel h3N chiModThree) ((((x₀ : ℤ) + (k : ℤ)) : ℤ) : ZMod N) =
            if k % 3 = 1 then 1 else 0 := by
      intro k hk
      by_cases hmod0 : k % 3 = 0
      · rw [ite_false_eq (by omega)]
        have h3dvd : (3 : ℤ) ∣ ((x₀ : ℤ) + (k : ℤ)) := by
          obtain ⟨a, rfl⟩ := hx3
          have hk3 : 3 ∣ k := Nat.dvd_of_mod_eq_zero hmod0
          obtain ⟨b, rfl⟩ := hk3
          exact ⟨(a + b : ℕ), by push_cast; ring⟩
        have hnot_cop : ¬ IsCoprime ((x₀ : ℤ) + (k : ℤ)) (N : ℤ) := by
          intro hcop
          rw [Int.isCoprime_iff_gcd_eq_one] at hcop
          have h3g : 3 ∣ Int.gcd ((x₀ : ℤ) + (k : ℤ)) (N : ℤ) :=
            Int.dvd_gcd h3dvd (Int.natCast_dvd_natCast.mpr h3N)
          rw [hcop] at h3g
          omega
        exact ((changeLevel h3N chiModThree).apply_eq_zero_iff ((x₀ : ℤ) + (k : ℤ))).mpr hnot_cop
      · by_cases hmod1 : k % 3 = 1
        · rw [ite_true_eq hmod1]
          let j : ℕ := k / 3
          have hk_eq : k = 3 * j + 1 := by
            have := Nat.div_add_mod k 3
            omega
          have hj_le : j ≤ r := by omega
          have hcop_N : IsCoprime ((x₀ : ℤ) + (k : ℤ)) (N : ℤ) := by
            dsimp [N]
            push_cast
            refine IsCoprime.mul_right ?_ ?_
            · rw [Int.isCoprime_iff_gcd_eq_one]
              have hnot3 : ¬ (3 ∣ x₀ + k) := by
                obtain ⟨a, rfl⟩ := hx3
                omega
              have hgcd_dvd : Int.gcd ((x₀ : ℤ) + (k : ℤ)) (3 : ℤ) ∣ 3 :=
                Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ((x₀ : ℤ) + (k : ℤ)) (3 : ℤ))
              rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hgcd_dvd with h1 | h3
              · exact h1
              · exfalso
                apply hnot3
                have hd1 : (3 : ℤ) ∣ ((x₀ : ℤ) + (k : ℤ)) := by
                  rw [show (3 : ℤ) = (Int.gcd ((x₀ : ℤ) + (k : ℤ)) (3 : ℤ) : ℤ) by
                    exact_mod_cast h3.symm]
                  exact Int.gcd_dvd_left ((x₀ : ℤ) + (k : ℤ)) (3 : ℤ)
                exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_add] using hd1)
            · refine IsCoprime.prod_right fun i hi => ?_
              rw [Finset.mem_range] at hi
              set pi : ℕ := pSeq i
              rw [Int.isCoprime_iff_gcd_eq_one]
              by_contra hne1
              have hpi_pr : Nat.Prime pi := hp_prime i
              have hg_dvd : Int.gcd ((x₀ : ℤ) + (k : ℤ)) (Nat.cast pi : ℤ) ∣ pi := by
                have hg_z :
                    (Int.gcd ((x₀ : ℤ) + (k : ℤ)) (Nat.cast pi : ℤ) : ℤ) ∣ (Nat.cast pi : ℤ) :=
                  Int.gcd_dvd_right ((x₀ : ℤ) + (k : ℤ)) (Nat.cast pi : ℤ)
                exact Int.natCast_dvd_natCast.mp hg_z
              rcases (Nat.dvd_prime hpi_pr).mp hg_dvd with h1 | hp_eq
              · exact hne1 h1
              · have hp_dvd1 : (Nat.cast pi : ℤ) ∣ ((x₀ : ℤ) + (k : ℤ)) := by
                  rw [show (Nat.cast pi : ℤ) =
                    (Int.gcd ((x₀ : ℤ) + (k : ℤ)) (Nat.cast pi : ℤ) : ℤ) by
                    exact_mod_cast hp_eq.symm]
                  exact Int.gcd_dvd_left ((x₀ : ℤ) + (k : ℤ)) (Nat.cast pi : ℤ)
                have hp_dvd2 : (Nat.cast pi : ℤ) ∣ ((x₀ + 3 * i + 2 : ℕ) : ℤ) :=
                  Int.natCast_dvd_natCast.mpr (hxj i hi)
                have hdiff_dvd : (Nat.cast pi : ℤ) ∣
                    (((x₀ : ℤ) + (k : ℤ)) - ((x₀ + 3 * i + 2 : ℕ) : ℤ)) :=
                  dvd_sub hp_dvd1 hp_dvd2
                have hdiff_val :
                    ((x₀ : ℤ) + (k : ℤ)) - ((x₀ + 3 * i + 2 : ℕ) : ℤ) =
                      3 * ((j : ℤ) - (i : ℤ)) - 1 := by
                  rw [hk_eq]
                  push_cast
                  ring
                rw [hdiff_val] at hdiff_dvd
                have hne_zero : (3 * ((j : ℤ) - (i : ℤ)) - 1 : ℤ) ≠ 0 := by omega
                have habs_le : (3 * ((j : ℤ) - (i : ℤ)) - 1 : ℤ).natAbs < pi := by
                  have hbase := hp_ge_base i
                  dsimp [pi]
                  omega
                have hdvd_abs : pi ∣ (3 * ((j : ℤ) - (i : ℤ)) - 1 : ℤ).natAbs :=
                  Int.natCast_dvd.mp hdiff_dvd
                have hle_abs : pi ≤ (3 * ((j : ℤ) - (i : ℤ)) - 1 : ℤ).natAbs :=
                  Nat.le_of_dvd (Int.natAbs_pos.mpr hne_zero) hdvd_abs
                omega
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' chiModThree h3N hcop_N]
          have hmod3_eq : ((((x₀ : ℤ) + (k : ℤ)) : ℤ) : ZMod 3) = 1 := by
            obtain ⟨a, rfl⟩ := hx3
            rw [hk_eq]
            push_cast
            have h30 : (3 : ZMod 3) = 0 := by decide
            simp [h30]
          rw [hmod3_eq]
          exact chiModThree.map_one
        · rw [ite_false_eq hmod1]
          let j : ℕ := k / 3
          have hk_eq : k = 3 * j + 2 := by
            have := Nat.div_add_mod k 3
            omega
          have hj_lt : j < r := by omega
          set pj : ℕ := pSeq j
          have hp_dvd : pj ∣ (x₀ + k) := by
            dsimp [pj]
            rw [hk_eq, ← add_assoc]
            exact hxj j hj_lt
          have hp_N : pj ∣ N :=
            dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj_lt)) 3
          have hnot_cop : ¬ IsCoprime ((x₀ : ℤ) + (k : ℤ)) (Nat.cast N : ℤ) := by
            intro hcop
            rw [Int.isCoprime_iff_gcd_eq_one] at hcop
            have hpd1 : (Nat.cast pj : ℤ) ∣ ((x₀ : ℤ) + (k : ℤ)) := by
              simpa [Nat.cast_add] using Int.natCast_dvd_natCast.mpr hp_dvd
            have hpg : pj ∣ Int.gcd ((x₀ : ℤ) + (k : ℤ)) (Nat.cast N : ℤ) :=
              Int.dvd_gcd hpd1 (Int.natCast_dvd_natCast.mpr hp_N)
            rw [hcop] at hpg
            exact (hp_prime j).not_dvd_one hpg
          exact ((changeLevel h3N chiModThree).apply_eq_zero_iff ((x₀ : ℤ) + (k : ℤ))).mpr hnot_cop
    calc (∑ k ∈ Finset.range (3 * r + 2),
            (changeLevel h3N chiModThree) ((((x₀ : ℤ) + (k : ℤ)) : ℤ) : ZMod N))
        = ∑ k ∈ Finset.range (3 * r + 2), (if k % 3 = 1 then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            exact hval_k k (Finset.mem_range.mp hk)
      _ = ((r + 1 : ℕ) : ℂ) := count_mod_three_eq_one_in_range r

end TruthMines.DirichletTwistLandauAndPolyaBarriers
