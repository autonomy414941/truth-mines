module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.Positivity
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroFreeRegion

/-! # Positive coefficients for the four-character Dirichlet product

Twist the arithmetic convolution ζχ by the completely multiplicative
character ψ. At each prime power the twisted coefficients are nonnegative
if ψ(p) is nonnegative or χ(p)=-1 (in the latter case all the odd
coefficients of ζχ vanish). Symmetry deals with the remaining case.
This proves positivity for the four-function product using a single
convolution identity and Mathlib's quadratic-character positivity.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology Set Finset ArithmeticFunction DirichletCharacter
open scoped Classical ComplexOrder

private noncomputable def charCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ := toArithmeticFunction (fun n : ℕ => χ n)

private theorem charCoefficients_at {q : ℕ} (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : n ≠ 0) : charCoefficients χ n = χ n :=
  (χ.apply_eq_toArithmeticFunction_apply hn).symm

private theorem charCoefficients_primePow {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (k : ℕ) : charCoefficients χ (p^k) = χ p^k := by
  rw [charCoefficients_at χ (pow_ne_zero _ hp.ne_zero),Nat.cast_pow,map_pow]

open scoped LSeries.notation in
private theorem twist_char_convolution {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℂ) :
    (charCoefficients ψ).pmul (f*g) =
      ((charCoefficients ψ).pmul f)*((charCoefficients ψ).pmul g) := by
  -- Translate the existing Mathlib sequence convolution identity to arithmetic functions.
  have hcoe (u : ArithmeticFunction ℂ) :
      ((fun n : ℕ => ψ n) * (u:ℕ → ℂ)) = ⇑((charCoefficients ψ).pmul u) := by
    funext n
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    · simp only [Pi.mul_apply,ArithmeticFunction.pmul_apply,charCoefficients_at ψ hn]
  have h := ψ.mul_convolution_distrib (f:ℕ → ℂ) (g:ℕ → ℂ)
  rw [hcoe f,hcoe g,ArithmeticFunction.coe_mul,ArithmeticFunction.coe_mul,hcoe (f*g)] at h
  exact DFunLike.coe_injective h.symm

/-- Convolve ζχ with the pointwise twist of ζχ by the second character.
The convolution-distribution identity identifies its series with the
four actual L-functions, including the native character at the lcm. -/
noncomputable def siegelBiquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  χ.zetaMul * (toArithmeticFunction (fun n : ℕ => ψ n)).pmul χ.zetaMul

private theorem siegel_four_factors {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    siegelBiquadraticCoefficients χ ψ =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charCoefficients χ *
        charCoefficients ψ * (charCoefficients χ).pmul (charCoefficients ψ) := by
  change χ.zetaMul * (charCoefficients ψ).pmul χ.zetaMul = _
  have h : χ.zetaMul = ArithmeticFunction.zeta * charCoefficients χ := rfl
  rw [h,twist_char_convolution,ArithmeticFunction.pmul_zeta,ArithmeticFunction.pmul_comm (charCoefficients ψ)]
  ring

private theorem siegel_biquadratic_swap {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    siegelBiquadraticCoefficients χ ψ = siegelBiquadraticCoefficients ψ χ := by
  rw [siegel_four_factors χ ψ,siegel_four_factors ψ χ]
  rw [ArithmeticFunction.pmul_comm (charCoefficients ψ)]
  ring

/-- The twisted four-function coefficients are multiplicative. -/
theorem siegelBiquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (siegelBiquadraticCoefficients χ ψ).IsMultiplicative := by
  change (χ.zetaMul * (charCoefficients ψ).pmul χ.zetaMul).IsMultiplicative
  exact χ.isMultiplicative_zetaMul.mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction ψ).pmul
      χ.isMultiplicative_zetaMul)

private theorem zetaMul_odd_pow_vanish {q p k : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (hχ : χ p = -1) (hk : ¬Even k) : χ.zetaMul (p^k) = 0 := by
  change (ArithmeticFunction.zeta * charCoefficients χ) (p^k) = 0
  rw [ArithmeticFunction.coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp]
  have hsum : (∑ i ∈ Finset.range (k+1), charCoefficients χ (p^i)) =
      ∑ i ∈ Finset.range (k+1), (-1:ℂ)^i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [charCoefficients_primePow χ hp,hχ]
  rw [hsum,neg_one_geom_sum]
  have hh : _root_.Even (k+1) := by rw [Nat.even_add_one]; exact hk
  simp [hh]

private theorem twisted_zetaMul_primePow_nonneg {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (hp : p.Prime)
    (hc : χ p = -1 ∨ 0 ≤ ψ p) (j : ℕ) :
    0 ≤ (charCoefficients ψ).pmul χ.zetaMul (p^j) := by
  rw [ArithmeticFunction.pmul_apply,charCoefficients_primePow ψ hp]
  have hp0 := DirichletCharacter.zetaMul_nonneg hχ.sq_eq_one (p^j)
  rcases hc with hneg|hpos
  · by_cases he : _root_.Even j
    · have hp1 : 0 ≤ ψ p^j := by
        rcases hψ (p:ZMod r) with h0|h1|hm
        · rw [h0]; exact pow_nonneg (le_refl (0:ℂ)) _
        · rw [h1,one_pow]; exact zero_le_one
        · rw [hm,he.neg_one_pow]; exact zero_le_one
      exact mul_nonneg hp1 hp0
    · rw [zetaMul_odd_pow_vanish χ hp hneg he,mul_zero]
  · exact mul_nonneg (pow_nonneg hpos _) hp0

private theorem siegel_biquadratic_primePow_nonneg {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (hp : p.Prime)
    (hc : χ p = -1 ∨ 0 ≤ ψ p) (k : ℕ) :
    0 ≤ siegelBiquadraticCoefficients χ ψ (p^k) := by
  change 0 ≤ (χ.zetaMul * (charCoefficients ψ).pmul χ.zetaMul) (p^k)
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_nonneg
  intro ij hij
  have hd := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hij)).1
  obtain ⟨j,_,hej⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact mul_nonneg (DirichletCharacter.zetaMul_nonneg hχ.sq_eq_one ij.1)
    (hej ▸ twisted_zetaMul_primePow_nonneg χ ψ hχ hψ hp hc j)

/-- The coefficients of ζL(χ)L(ψ)L(χψ) are nonnegative for quadratic χ and ψ. -/
theorem siegelBiquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ siegelBiquadraticCoefficients χ ψ n := by
  have h1 : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ
  have h2 : ψ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hψ
  have hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 ≤ siegelBiquadraticCoefficients χ ψ (p^k) := by
    intro p hp k
    by_cases h : 0 ≤ ψ p
    · exact siegel_biquadratic_primePow_nonneg χ ψ h1 h2 hp (.inr h) k
    · have hn : ψ p = -1 := by
        rcases h2 (p:ZMod r) with h0|h1'|hn
        · exact (h (h0 ▸ le_refl (0:ℂ))).elim
        · exact (h (h1' ▸ zero_le_one)).elim
        · exact hn
      rw [siegel_biquadratic_swap χ ψ]
      exact siegel_biquadratic_primePow_nonneg ψ χ h2 h1 hp (.inl hn) k
  by_cases hn : n = 0
  · simp [hn]
  have hfac := (siegelBiquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn
  have hprod : 0 ≤ ∏ p ∈ n.primeFactors,
      siegelBiquadraticCoefficients χ ψ (p ^ n.factorization p) :=
    Finset.prod_nonneg fun p hp => hpow p (Nat.prime_of_mem_primeFactors hp) _
  simpa only [hfac,Finsupp.prod,Nat.support_factorization] using hprod

private theorem native_character_coefficients_mul {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    charCoefficients (χ.mul ψ) = (charCoefficients χ).pmul (charCoefficients ψ) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.pmul_apply,charCoefficients_at _ hn,charCoefficients_at _ hn,
    charCoefficients_at _ hn]
  exact dirichlet_mul_apply_nat χ ψ n

local instance {q r : ℕ} [NeZero q] [NeZero r] : NeZero (q.lcm r) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne r)⟩

/-- Native multiplication preserves quadratic characters, including at distinct levels. -/
theorem siegel_quadratic_native_mul {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) :
    (χ.mul ψ).IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one]
  unfold DirichletCharacter.mul
  rw [mul_pow,←map_pow,←map_pow,hχ.sq_eq_one,hψ.sq_eq_one,map_one,map_one,mul_one]

private theorem charCoefficients_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (charCoefficients χ) s := by
  exact (LSeriesSummable_congr s (fun hn => charCoefficients_at χ hn)).2
    (ZMod.LSeriesSummable_of_one_lt_re χ hs)

private theorem charCoefficients_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeries (charCoefficients χ) s = χ.LFunction s := by
  calc _ = LSeries (fun n : ℕ => χ n) s :=
        LSeries_congr (fun hn => charCoefficients_at χ hn) s
    _ = _ := (χ.LFunction_eq_LSeries hs).symm

private theorem zeta_coeff_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s :=
  LSeriesSummable_zeta_iff.mpr hs

private theorem zeta_coeff_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s = riemannZeta s :=
  LSeries_zeta_eq_riemannZeta hs

/-- The ordinary ζχ convolution has series ζ(s)L(s,χ) on its domain of absolute convergence. -/
theorem siegel_LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeries χ.zetaMul s = riemannZeta s * χ.LFunction s := by
  change LSeries (ArithmeticFunction.zeta*charCoefficients χ : ArithmeticFunction ℂ) s = _
  calc _ = LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s *
      LSeries (charCoefficients χ) s := ArithmeticFunction.LSeries_mul'
        (zeta_coeff_summable hs) (charCoefficients_summable χ hs)
    _ = _ := congrArg₂ (·*·) (zeta_coeff_LSeries hs) (charCoefficients_LSeries χ hs)

/-- Absolute convergence of the four-function convolution on Re s > 1. -/
theorem siegelBiquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (siegelBiquadraticCoefficients χ ψ) s := by
  have hz := zeta_coeff_summable hs
  have hc := charCoefficients_summable χ hs
  have hp := charCoefficients_summable ψ hs
  have hcp := charCoefficients_summable (χ.mul ψ) hs
  rw [siegel_four_factors,←native_character_coefficients_mul]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hc) hp) hcp

/-- The actual series of the four-function convolution, with its native lcm-level product character. -/
theorem siegel_LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    LSeries (siegelBiquadraticCoefficients χ ψ) s =
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(χ.mul ψ).LFunction s) := by
  have hz := zeta_coeff_summable hs
  have hc := charCoefficients_summable χ hs
  have hp := charCoefficients_summable ψ hs
  have hcp := charCoefficients_summable (χ.mul ψ) hs
  have hzc := ArithmeticFunction.LSeriesSummable_mul hz hc
  have hzcp := ArithmeticFunction.LSeriesSummable_mul hzc hp
  rw [siegel_four_factors,←native_character_coefficients_mul]
  rw [ArithmeticFunction.LSeries_mul' hzcp hcp,
    ArithmeticFunction.LSeries_mul' hzc hp,ArithmeticFunction.LSeries_mul' hz hc]
  simp only [zeta_coeff_LSeries hs,charCoefficients_LSeries _ hs]
  ring

/-- All real arguments of the actual nonprincipal quadratic L-function have real values. -/
theorem siegel_quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ^2=1) (x : ℝ) : (χ.LFunction x).im = 0 := by
  have hi := congrArg Complex.im
    (dirichlet_quadratic_conj (MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2) hχ (x:ℂ))
  simp only [Complex.conj_ofReal,Complex.conj_im] at hi
  linarith

private theorem siegel_quadratic_L_re_positive_right {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ^2=1) {x : ℝ} (hx : 1 < x) :
    0 < (χ.LFunction x).re := by
  have hconv := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun s hs => χ.LSeriesSummable_zetaMul hs)
  have hconv' : LSeries.abscissaOfAbsConv χ.zetaMul < (x:EReal) :=
    hconv.trans_lt (by exact_mod_cast hx)
  have hone : 0 < χ.zetaMul 1 := χ.isMultiplicative_zetaMul.map_one.symm ▸ zero_lt_one
  have hh := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ) hone hconv'
  have hreal := (Complex.pos_iff.mp hh).1
  rw [siegel_LSeries_zetaMul_eq χ hx,Complex.mul_re,
    riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hreal
  exact pos_of_mul_pos_right hreal (riemannZeta_re_pos_of_one_lt hx).le

/-- Nonvanishing and positivity on the right give the strictly positive value at one. -/
theorem siegel_quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ^2=1) :
    0 < (χ.LFunction 1).re := by
  let S : Set ℝ := {x | 0 ≤ (χ.LFunction x).re}
  have hcont : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    continuous_re.comp ((differentiable_LFunction hχ).continuous.comp continuous_ofReal)
  have hclosed : IsClosed S := isClosed_le continuous_const hcont
  have hr : Ioi (1:ℝ) ⊆ S :=
    fun x hx => (siegel_quadratic_L_re_positive_right hχ2 hx).le
  have hmem : (1:ℝ) ∈ closure (Ioi (1:ℝ)) := by rw [closure_Ioi]; exact le_rfl
  have hnonneg : 0 ≤ (χ.LFunction 1).re := by
    simpa [S] using closure_minimal hr hclosed hmem
  have hnim : (χ.LFunction 1).im = 0 := by
    simpa only [Complex.ofReal_one] using siegel_quadratic_LFunction_im hχ hχ2 1
  by_contra! h
  apply LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using le_antisymm h hnonneg
  · simpa using hnim

/-- A quadratic L-function remains positive throughout a real interval without zeros up to one. -/
theorem siegel_quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : β ≤ 1) (hz : ∀ x ∈ Icc β 1, χ.LFunction x ≠ 0) :
    0 < (χ.LFunction β).re := by
  let f : ℝ → ℝ := fun x => (χ.LFunction x).re
  have hf : Continuous f :=
    continuous_re.comp ((differentiable_LFunction hχ).continuous.comp continuous_ofReal)
  have hpos : 0 < f 1 := by simpa [f] using siegel_quadratic_LFunction_re_pos_one hχ hχ2
  by_contra! hn
  have hzero : (0:ℝ) ∈ Icc (f β) (f 1) := ⟨hn,hpos.le⟩
  have hIVT := intermediate_value_Icc hβ hf.continuousOn hzero
  obtain ⟨x,hx,hx0⟩ := hIVT
  apply hz x hx
  exact Complex.ext hx0 (siegel_quadratic_LFunction_im hχ hχ2 x)

end TruthMines.Core.NumberTheory.Analytic
