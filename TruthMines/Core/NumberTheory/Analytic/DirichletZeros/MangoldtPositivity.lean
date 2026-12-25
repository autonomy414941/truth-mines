module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positivity of the ordinary logarithmic derivatives of Dirichlet L-functions

These are the von Mangoldt-series inequalities with nonnegative trigonometric
polynomials, rather than the related inequalities for the logarithms of Euler
products. All sums below are on their actual absolutely convergent domain.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter Topology
open scoped LSeries.notation

private noncomputable def mangoldtWeight (σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ArithmeticFunction.vonMangoldt n * (n:ℝ)^(-σ)

private noncomputable def characterPhase {N : ℕ} (χ : DirichletCharacter ℂ N)
    (t : ℝ) (n : ℕ) : ℂ :=
  χ n * (n : ℂ)^(-(I * (t:ℂ)))

private theorem mangoldtWeight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ mangoldtWeight σ n := by
  unfold mangoldtWeight
  split
  · exact le_refl 0
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private theorem term_twist_re {N : ℕ} (χ : DirichletCharacter ℂ N) (σ t : ℝ) (n : ℕ) :
    (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) ((σ:ℂ)+I*(t:ℂ)) n).re =
      mangoldtWeight σ n * (characterPhase χ t n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mangoldtWeight]
  have hnC : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ hnC]
  have hp : (n:ℂ)^(-(σ:ℂ)) = (((n:ℝ)^(-σ):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-σ)]
    simp
  rw [hp]
  change (χ n * (ArithmeticFunction.vonMangoldt n:ℂ) *
    ((((n:ℝ)^(-σ):ℝ):ℂ) * (n:ℂ)^(-(I*(t:ℂ))))).re = _
  have he : χ n * (ArithmeticFunction.vonMangoldt n:ℂ) *
    ((((n:ℝ)^(-σ):ℝ):ℂ) * (n:ℂ)^(-(I*(t:ℂ)))) =
      ((ArithmeticFunction.vonMangoldt n * (n:ℝ)^(-σ):ℝ):ℂ) * characterPhase χ t n := by
    unfold characterPhase
    push_cast
    ring
  rw [he,Complex.mul_re]
  simp [mangoldtWeight,hn]

/-- The actual twisted von Mangoldt series is the negative logarithmic derivative. -/
theorem logDeriv_eq_series {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s = -logDeriv (LFunction χ) s := by
  have he : LFunction χ =ᶠ[𝓝 s] LSeries ↗χ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact LFunction_eq_LSeries χ hz
  rw [(logDeriv_congr_nhds he).self_of_nhds,logDeriv_apply]
  simpa [neg_div] using DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

private theorem hasSum_mangoldt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun n => mangoldtWeight σ n * (characterPhase χ t n).re)
      (-(logDeriv (LFunction χ) ((σ:ℂ)+I*(t:ℂ))).re) := by
  let s : ℂ := (σ:ℂ)+I*(t:ℂ)
  have hs : 1 < s.re := by simpa [s,Complex.mul_re] using hσ
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have h := Complex.hasSum_re hsum.hasSum
  change HasSum (fun n => (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n).re)
    (LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s).re at h
  rw [logDeriv_eq_series χ hs,neg_re] at h
  convert h using 1
  funext n
  exact (term_twist_re χ σ t n).symm

private theorem characterPhase_zero {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    characterPhase χ 0 n = χ n := by simp [characterPhase]

private theorem characterPhase_one (n : ℕ) :
    characterPhase (1 : DirichletCharacter ℂ 1) 0 n = 1 := by
  rw [characterPhase_zero]
  simp [Subsingleton.eq_one (α := ZMod 1)]

private theorem characterPhase_sq {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (n : ℕ) :
    characterPhase (χ ^ 2) (2*t) n = (characterPhase χ t n)^2 := by
  rw [characterPhase,characterPhase,χ.pow_apply' two_ne_zero,mul_pow]
  congr 1
  rw [show -(I*((2*t:ℝ):ℂ)) = (2:ℕ)*(-(I*(t:ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul]

private theorem characterPhase_zero_or_unit {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    characterPhase χ t n = 0 ∨ ‖characterPhase χ t n‖ = 1 := by
  by_cases h : IsUnit (n : ZMod N)
  · right
    unfold characterPhase
    rw [norm_mul,← h.unit_spec,DirichletCharacter.unit_norm_eq_one χ h.unit]
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)]
    simp [Complex.mul_re]
  · left
    simp [characterPhase,MulChar.map_nonunit χ h]

private theorem three_four_one_nonneg {z : ℂ} (h : ‖z‖ = 1) :
    0 ≤ 3+4*z.re+(z^2).re := by
  rw [pow_two,Complex.mul_re,← sq,← sq,← Complex.sq_norm_sub_sq_re,h]
  nlinarith [sq_nonneg (z.re+1)]

/-- The actual 3–4–1 logarithmic derivative inequality, at all characters and all real
ordinates, in the half-plane of absolute convergence. -/
theorem dirichlet_mangoldt_three_four_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(logDeriv (LFunction (1 : DirichletCharacter ℂ 1)) (σ:ℂ)).re) +
      4 * (-(logDeriv (LFunction χ) ((σ:ℂ)+I*(t:ℂ))).re) +
      (-(logDeriv (LFunction (χ^2)) ((σ:ℂ)+I*((2*t:ℝ):ℂ))).re) := by
  have h0 := hasSum_mangoldt_re (1 : DirichletCharacter ℂ 1) hσ 0
  have h1 := hasSum_mangoldt_re χ hσ t
  have h2 := hasSum_mangoldt_re (χ^2) hσ (2*t)
  have h := ((h0.mul_left 3).add (h1.mul_left 4)).add h2
  have hnonneg (n : ℕ) : 0 ≤
      3*(mangoldtWeight σ n*(characterPhase (1 : DirichletCharacter ℂ 1) 0 n).re) +
      4*(mangoldtWeight σ n*(characterPhase χ t n).re) +
      mangoldtWeight σ n*(characterPhase (χ^2) (2*t) n).re := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [mangoldtWeight]
    rw [characterPhase_one,Complex.one_re,characterPhase_sq]
    have hz : 0 ≤ 3+4*(characterPhase χ t n).re+((characterPhase χ t n)^2).re := by
      rcases characterPhase_zero_or_unit χ t hn with hzero | hone
      · norm_num [hzero]
      · exact three_four_one_nonneg hone
    nlinarith [mul_nonneg (mangoldtWeight_nonneg σ n) hz]
  have hh := (tsum_nonneg hnonneg).trans_eq h.tsum_eq
  simpa using hh

/-- The corresponding two-function positivity on the real axis. It does not require the
character to be primitive or real. -/
theorem dirichlet_mangoldt_two_nonneg {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(logDeriv (LFunction (1 : DirichletCharacter ℂ 1)) (σ:ℂ)).re -
      (logDeriv (LFunction χ) (σ:ℂ)).re := by
  have h0 := hasSum_mangoldt_re (1 : DirichletCharacter ℂ 1) hσ 0
  have h1 := hasSum_mangoldt_re χ hσ 0
  have h := h0.add h1
  have hnonneg (n : ℕ) : 0 ≤
      mangoldtWeight σ n*(characterPhase (1 : DirichletCharacter ℂ 1) 0 n).re +
      mangoldtWeight σ n*(characterPhase χ 0 n).re := by
    rw [characterPhase_one,one_re,characterPhase_zero,← mul_add]
    apply mul_nonneg (mangoldtWeight_nonneg σ n)
    linarith [(neg_abs_le (χ n).re), (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n)]
  have hh := (tsum_nonneg hnonneg).trans_eq h.tsum_eq
  simpa [sub_eq_add_neg] using hh

/-- The native product of characters at the least common multiple of their levels has
the pointwise product values on integers, including the nonunit cases. -/
theorem dirichlet_mul_apply_nat {N M : ℕ} (χ : DirichletCharacter ℂ N)
    (ψ : DirichletCharacter ℂ M) (n : ℕ) : χ.mul ψ n = χ n * ψ n := by
  unfold DirichletCharacter.mul
  rw [MulChar.mul_apply]
  by_cases h : IsUnit (n : ZMod (N.lcm M))
  · rw [← h.unit_spec,χ.changeLevel_eq_cast_of_dvd (Nat.dvd_lcm_left N M) h.unit,
      ψ.changeLevel_eq_cast_of_dvd (Nat.dvd_lcm_right N M) h.unit,h.unit_spec,
      ZMod.cast_natCast (Nat.dvd_lcm_left N M),ZMod.cast_natCast (Nat.dvd_lcm_right N M)]
  · have hb : ¬IsUnit (n : ZMod N) ∨ ¬IsUnit (n : ZMod M) := by
      by_contra! hn
      apply h
      rw [ZMod.isUnit_iff_coprime]
      exact ((Nat.coprime_mul_iff_right).2
        ⟨(ZMod.isUnit_iff_coprime n N).mp hn.1,(ZMod.isUnit_iff_coprime n M).mp hn.2⟩).coprime_dvd_right
          (Nat.lcm_dvd_mul N M)
    rcases hb with hN | hM
    · simp [MulChar.map_nonunit _ h,MulChar.map_nonunit χ hN]
    · simp [MulChar.map_nonunit _ h,MulChar.map_nonunit ψ hM]

/-- Real character values, expressed through Mathlib's native quadratic-character predicate. -/
theorem dirichlet_quadratic_im_eq_zero {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) (a : ZMod N) : (χ a).im = 0 := by
  rcases hχ a with h | h | h <;> simp [h]

local instance {N M : ℕ} [NeZero N] [NeZero M] : NeZero (N.lcm M) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩

/-- Landau's four-function positivity inequality, for the actual native product character.
The summand is a nonnegative multiple of `(1 + χ(n))(1 + ψ(n))`. -/
theorem dirichlet_mangoldt_four_nonneg {N M : ℕ} [NeZero N] [NeZero M]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(logDeriv (LFunction (1 : DirichletCharacter ℂ 1)) (σ:ℂ)).re -
      (logDeriv (LFunction χ) (σ:ℂ)).re - (logDeriv (LFunction ψ) (σ:ℂ)).re -
      (logDeriv (LFunction (χ.mul ψ)) (σ:ℂ)).re := by
  have h0 := hasSum_mangoldt_re (1 : DirichletCharacter ℂ 1) hσ 0
  have h1 := hasSum_mangoldt_re χ hσ 0
  have h2 := hasSum_mangoldt_re ψ hσ 0
  have h3 := hasSum_mangoldt_re (χ.mul ψ) hσ 0
  have h := ((h0.add h1).add h2).add h3
  have hnonneg (n : ℕ) : 0 ≤
      mangoldtWeight σ n*(characterPhase (1 : DirichletCharacter ℂ 1) 0 n).re +
      mangoldtWeight σ n*(characterPhase χ 0 n).re +
      mangoldtWeight σ n*(characterPhase ψ 0 n).re +
      mangoldtWeight σ n*(characterPhase (χ.mul ψ) 0 n).re := by
    rw [characterPhase_one,one_re,characterPhase_zero,characterPhase_zero,characterPhase_zero,
      dirichlet_mul_apply_nat,Complex.mul_re,dirichlet_quadratic_im_eq_zero hχ,
      dirichlet_quadratic_im_eq_zero hψ,zero_mul,sub_zero]
    have hx : 0 ≤ 1+(χ n).re := by
      linarith [(neg_abs_le (χ n).re), (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n)]
    have hy : 0 ≤ 1+(ψ n).re := by
      linarith [(neg_abs_le (ψ n).re), (Complex.abs_re_le_norm (ψ n)).trans (ψ.norm_le_one n)]
    convert mul_nonneg (mangoldtWeight_nonneg σ n) (mul_nonneg hx hy) using 1; ring
  have hh := (tsum_nonneg hnonneg).trans_eq h.tsum_eq
  simpa [sub_eq_add_neg] using hh

end TruthMines.Core.NumberTheory.Analytic
