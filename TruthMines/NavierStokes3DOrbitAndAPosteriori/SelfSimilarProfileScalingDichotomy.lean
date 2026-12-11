import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical `L³(ℝ³)` Scale Invariance, Discrete Self-Similar `L²` Dichotomy, and Forced-Work Barrier

This module establishes pure-kernel structural theorems on Mathlib's 3D Lebesgue space
`Space3D := Fin 3 → ℝ` (`MeasureTheory.volume`) clarifying the exact analytical boundary around
the 2026 3D Navier–Stokes blowup claims (`navier-stokes-3d`):

1. **Exact Parabolic Scaling Law on `ℝ³` and Uniqueness of Critical Exponent `p = 3`**:
   Under the parabolic Navier–Stokes profile rescaling `U_λ(x) = λ U(λ x)` (`λ > 0`),
   `∫_{ℝ³} ‖U_λ(x)‖^p dx = λ^(p - 3) ∫_{ℝ³} ‖U(y)‖^p dy` (`generalLpIntegral_parabolicProfile_eq`).
   In particular:
   * `p = 3` (`L³(ℝ³)`) is the **unique** scale-invariant Lebesgue exponent in 3D
     (`l3Integral_parabolicProfile_eq`, `parabolic_scale_invariant_iff_p_eq_three`),
   * `p = 2` (`L²(ℝ³)` kinetic energy) scales strictly as `λ⁻¹`
     (`l2Integral_parabolicProfile_eq`).
2. **Exact `L²(ℝ³)` Dichotomy for `Λ`-Periodic Discretely Self-Similar Profiles
   (`discrete_selfSimilar_epoch_l2Integral_eq`, `ancient_bounded_energy_discrete_selfSimilar_zero`,
   `discrete_selfSimilar_total_energy_extinction`)**:
   For the `Λ`-periodic discretely self-similar ansatz
   `u(x, t) = (T* - t)^(-1/2) U(-(1/2) log(T* - t), (T* - t)^(-1/2) x)` (`U(τ + Λ, ·) = U(τ, ·)`)
   underlying `PeriodicSimilarityProfileExists` (`tristanbuckmaster/navier-stokes`, Nov 2026),
   evaluating `‖u(·, t_n)‖_{L²(ℝ³)}²` along `t_n = T* - exp(-2 (τ₀ + n Λ))` (`n ∈ ℤ`) proves:
   * `∫_{ℝ³} ‖u(x, t_n)‖² dx = exp(-(τ₀ + n Λ)) ∫_{ℝ³} ‖U(τ₀, y)‖² dy`;
   * Any ancient (`t ∈ (-∞, T*)`) `Λ`-periodic discretely self-similar profile whose slice
     `y ↦ ‖U(τ₀, y)‖²` is Lebesgue integrable on `ℝ³` (`U(τ₀, ·) ∈ L²(ℝ³)`) and whose epoch kinetic
     energies satisfy `sup_{n : ℤ} ∫_{ℝ³} ‖u(x, t_n)‖² dx < ∞` vanishes almost everywhere:
     `U(τ₀, ·) =ᵐ[volume] 0` (`ancient_bounded_energy_discrete_selfSimilar_ae_zero`; without the
     `L²(ℝ³)` integrability hypothesis, `ancient_bounded_energy_discrete_selfSimilar_zero` gives
     only the Bochner-integral identity `∫_{ℝ³} ‖U(τ₀, y)‖² dy = 0`, which also holds trivially for
     non-integrable profiles under Mathlib's zero-totalization convention);
   * Any `L²`-integrable profile on `[0, T*)` forces total `L²(ℝ³)` kinetic energy along `t_n ↗ T*`
     to decay exponentially to `0`, ruling out any positive residual far-field kinetic energy
     unless `U(τ₀, ·) ∉ L²(ℝ³)` and a spatial cutoff + non-self-similar remainder is introduced.
3. **Conditional Scalar First-Hitting Forcing Estimate from Rest
   (`forced_blowup_from_rest_minimum_forcing_norm`,
   `forced_blowup_from_rest_minimum_forcing_norm_sharp`)**:
   For continuous scalar profiles `Z, fNormSq : ℝ → ℝ` on `[0, T*]` (`T* ≥ 0`, `ν > 0`,
   `ε_crit > 0`) starting at `Z(0) = 0` with `fNormSq ≥ 0`, conditional on the subthreshold scalar
   integral balance `Z(τ) ≤ (1 / (2 ν)) ∫_0^τ fNormSq(s) ds` holding whenever `Z ≤ ε_crit` on
   `[0, τ]`, reaching any time `t₁ ∈ [0, T*]` with `Z(t₁) ≥ ε_crit` requires
   `∫_0^{T*} fNormSq(s) ds ≥ 2 ν ε_crit` (and this `2 ν ε_crit` bound is attained with equality by
   `Z(t) = t`, `fNormSq(t) = 2 ν` on `[0, ε_crit]`).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokes3DOrbitAndAPosteriori

/-- Three-dimensional physical space `ℝ³ = Fin 3 → ℝ` equipped with Lebesgue `volume`. -/
abbrev Space3D : Type := Fin 3 → ℝ

/-- Squared Euclidean norm `|v|² = v₀² + v₁² + v₂²` of a 3D velocity vector. -/
def euclidNormSq3D (v : Space3D) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

/-- Euclidean speed `|v| = √(v₀² + v₁² + v₂²)` of a 3D velocity vector. -/
noncomputable def euclidNorm3D (v : Space3D) : ℝ :=
  Real.sqrt (euclidNormSq3D v)

/-- Parabolic Navier–Stokes spatial profile rescaling `U_s(x) = s U(s x)`. -/
def parabolicProfileDilation (s : ℝ) (U : Space3D → Space3D) (x : Space3D) : Space3D :=
  s • U (s • x)

theorem euclidNormSq3D_nonneg (v : Space3D) : 0 ≤ euclidNormSq3D v := by
  dsimp [euclidNormSq3D]
  positivity

theorem euclidNorm3D_nonneg (v : Space3D) : 0 ≤ euclidNorm3D v :=
  Real.sqrt_nonneg _

theorem euclidNorm3D_sq (v : Space3D) : (euclidNorm3D v) ^ 2 = euclidNormSq3D v :=
  Real.sq_sqrt (euclidNormSq3D_nonneg v)

theorem euclidNormSq3D_smul (c : ℝ) (v : Space3D) :
    euclidNormSq3D (c • v) = c ^ 2 * euclidNormSq3D v := by
  dsimp [euclidNormSq3D]
  ring

theorem euclidNorm3D_smul {c : ℝ} (hc : 0 ≤ c) (v : Space3D) :
    euclidNorm3D (c • v) = c * euclidNorm3D v := by
  dsimp [euclidNorm3D]
  rw [euclidNormSq3D_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-! ## Exact 3D Lebesgue Scaling Under Parabolic Navier–Stokes Dilation -/

/-- Fundamental 3D Lebesgue change-of-variables identity `∫_{ℝ³} f(s x) dx = s⁻³ ∫_{ℝ³} f(y) dy`
for `s > 0`. -/
theorem integral_space3D_comp_smul {s : ℝ} (hs : 0 < s) (f : Space3D → ℝ) :
    (∫ x : Space3D, f (s • x)) = (s ^ 3)⁻¹ * ∫ y : Space3D, f y := by
  have hhaar :=
    (MeasureTheory.volume : MeasureTheory.Measure Space3D).integral_comp_smul f s
  have hdim : Module.finrank ℝ Space3D = 3 := by
    simp [Space3D]
  rw [hdim] at hhaar
  have habs : |(s ^ 3)⁻¹| = (s ^ 3)⁻¹ := abs_of_pos (by positivity)
  simpa [habs, smul_eq_mul] using hhaar

/-- General `L^p(ℝ³)` scaling law for parabolic Navier–Stokes profile dilation (`s > 0`, `p ∈ ℝ`):
`∫_{ℝ³} |s U(s x)|^p dx = s^(p - 3) ∫_{ℝ³} |U(y)|^p dy`. -/
theorem generalLpIntegral_parabolicProfile_eq {s p : ℝ} (hs : 0 < s)
    (U : Space3D → Space3D) :
    (∫ x : Space3D, (euclidNorm3D (parabolicProfileDilation s U x)) ^ p) =
      s ^ (p - 3) * ∫ y : Space3D, (euclidNorm3D (U y)) ^ p := by
  have hpt : ∀ x : Space3D,
      (euclidNorm3D (parabolicProfileDilation s U x)) ^ p =
        (s ^ p) * (euclidNorm3D (U (s • x))) ^ p := by
    intro x
    dsimp [parabolicProfileDilation]
    rw [euclidNorm3D_smul (le_of_lt hs), Real.mul_rpow (le_of_lt hs) (euclidNorm3D_nonneg _)]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul,
    integral_space3D_comp_smul hs (fun y => (euclidNorm3D (U y)) ^ p), ← mul_assoc]
  congr 1
  have hs3 : (s ^ 3)⁻¹ = s ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg (le_of_lt hs)]
    norm_cast
  rw [hs3, ← Real.rpow_add hs, sub_eq_add_neg]

/-- **Exact Scale Invariance of the Critical `L³(ℝ³)` Norm**:
`∫_{ℝ³} |s U(s x)|³ dx = ∫_{ℝ³} |U(y)|³ dy` for every `s > 0`. -/
theorem l3Integral_parabolicProfile_eq {s : ℝ} (hs : 0 < s) (U : Space3D → Space3D) :
    (∫ x : Space3D, (euclidNorm3D (parabolicProfileDilation s U x)) ^ (3 : ℕ)) =
      ∫ y : Space3D, (euclidNorm3D (U y)) ^ (3 : ℕ) := by
  have hgen := generalLpIntegral_parabolicProfile_eq (p := 3) hs U
  simpa using hgen

/-- **Supercritical `s⁻¹` Scaling of `L²(ℝ³)` Kinetic Energy**:
`∫_{ℝ³} |s U(s x)|² dx = s⁻¹ ∫_{ℝ³} |U(y)|² dy` for every `s > 0`. -/
theorem l2Integral_parabolicProfile_eq {s : ℝ} (hs : 0 < s) (U : Space3D → Space3D) :
    (∫ x : Space3D, euclidNormSq3D (parabolicProfileDilation s U x)) =
      s⁻¹ * ∫ y : Space3D, euclidNormSq3D (U y) := by
  have hpt : ∀ x : Space3D,
      euclidNormSq3D (parabolicProfileDilation s U x) =
        s ^ 2 * euclidNormSq3D (U (s • x)) := by
    intro x
    dsimp [parabolicProfileDilation]
    exact euclidNormSq3D_smul s (U (s • x))
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul,
    integral_space3D_comp_smul hs (fun y => euclidNormSq3D (U y)), ← mul_assoc]
  congr 1
  have hne : s ≠ 0 := ne_of_gt hs
  field_simp

/-- `p = 3` is the unique exponent for which the parabolic `L^p(ℝ³)` multiplier `s^(p - 3)` is
scale-invariant across all `s > 0`. -/
theorem parabolic_scale_invariant_iff_p_eq_three {p : ℝ} :
    (∀ s : ℝ, 0 < s → s ^ (p - 3) = 1) ↔ p = 3 := by
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    have hlog := congrArg Real.log h2
    rw [Real.log_rpow (by norm_num), Real.log_one] at hlog
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hsub : p - 3 = 0 := (mul_eq_zero.mp hlog).resolve_right hlog2
    linarith
  · rintro rfl s _
    simp

/-! ## Exact `L²(ℝ³)` Dichotomy for `Λ`-Periodic Discretely Self-Similar Profiles -/

/-- Backward discretely self-similar 3D velocity field with blowup time `TStar` and profile family
`U : ℝ → Space3D → Space3D` parameterized by logarithmic time `τ = -(1/2) log(TStar - t)`:
`u(t, x) = (TStar - t)^(-1/2) U(-(1/2) log(TStar - t), (TStar - t)^(-1/2) x)`. -/
noncomputable def discreteSelfSimilarVelocity
    (TStar : ℝ) (U : ℝ → Space3D → Space3D) (t : ℝ) (x : Space3D) : Space3D :=
  let scale := (Real.sqrt (TStar - t))⁻¹
  let τ := -((1 : ℝ) / 2) * Real.log (TStar - t)
  parabolicProfileDilation scale (U τ) x

/-- Epoch time `t_n = TStar - exp(-2 (τ₀ + n Λ)) < TStar` corresponding to logarithmic phase
`τ₀ + n Λ` (`n ∈ ℤ`). -/
noncomputable def selfSimilarEpoch (TStar τ₀ Λ : ℝ) (n : ℤ) : ℝ :=
  TStar - Real.exp (-2 * (τ₀ + (n : ℝ) * Λ))

theorem selfSimilarEpoch_lt_blowup (TStar τ₀ Λ : ℝ) (n : ℤ) :
    selfSimilarEpoch TStar τ₀ Λ n < TStar := by
  dsimp [selfSimilarEpoch]
  linarith [Real.exp_pos (-2 * (τ₀ + (n : ℝ) * Λ))]

private theorem periodic_int_shift {Λ : ℝ} {U : ℝ → Space3D → Space3D}
    (hper : ∀ τ : ℝ, U (τ + Λ) = U τ) (τ₀ : ℝ) (n : ℤ) :
    U (τ₀ + (n : ℝ) * Λ) = U τ₀ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hstep : τ₀ + (((k : ℤ) + 1 : ℤ) : ℝ) * Λ = (τ₀ + ((k : ℤ) : ℝ) * Λ) + Λ := by
      push_cast; ring
    rw [hstep, hper, ih]
  | pred k ih =>
    have hstep : (τ₀ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ) + Λ = τ₀ + ((-(k : ℤ) : ℤ) : ℝ) * Λ := by
      push_cast; ring
    rw [← hper (τ₀ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ), hstep, ih]

/-- **Exact Epoch Kinetic-Energy Law for `Λ`-Periodic Discretely Self-Similar Profiles**:
For any `Λ`-periodic profile family `U(τ + Λ) = U(τ)` and every integer epoch `n ∈ ℤ`,
`∫_{ℝ³} |u(t_n, x)|² dx = exp(-(τ₀ + n Λ)) ∫_{ℝ³} |U(τ₀, y)|² dy`. -/
theorem discrete_selfSimilar_epoch_l2Integral_eq
    (TStar τ₀ Λ : ℝ) {U : ℝ → Space3D → Space3D}
    (hper : ∀ τ : ℝ, U (τ + Λ) = U τ) (n : ℤ) :
    (∫ x : Space3D,
        euclidNormSq3D (discreteSelfSimilarVelocity TStar U (selfSimilarEpoch TStar τ₀ Λ n) x)) =
      Real.exp (-(τ₀ + (n : ℝ) * Λ)) * ∫ y : Space3D, euclidNormSq3D (U τ₀ y) := by
  set α := τ₀ + (n : ℝ) * Λ
  have hdiff : TStar - selfSimilarEpoch TStar τ₀ Λ n = Real.exp (-2 * α) := by
    dsimp [selfSimilarEpoch, α]; ring
  have hsqrt : Real.sqrt (Real.exp (-2 * α)) = Real.exp (-α) := by
    have hsq : Real.exp (-2 * α) = (Real.exp (-α)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  have hscale : (Real.sqrt (TStar - selfSimilarEpoch TStar τ₀ Λ n))⁻¹ = Real.exp α := by
    rw [hdiff, hsqrt, ← Real.exp_neg, neg_neg]
  have hτ : -((1 : ℝ) / 2) * Real.log (TStar - selfSimilarEpoch TStar τ₀ Λ n) = α := by
    rw [hdiff, Real.log_exp]
    ring
  have hvel : ∀ x : Space3D,
      discreteSelfSimilarVelocity TStar U (selfSimilarEpoch TStar τ₀ Λ n) x =
        parabolicProfileDilation (Real.exp α) (U τ₀) x := by
    intro x
    dsimp [discreteSelfSimilarVelocity]
    rw [hscale, hτ, periodic_int_shift hper τ₀ n]
  simp_rw [hvel]
  rw [l2Integral_parabolicProfile_eq (Real.exp_pos α), Real.exp_neg]

theorem euclidNormSq_eq_zero_iff {v : Space3D} :
    euclidNormSq3D v = 0 ↔ v = 0 := by
  constructor
  · intro h
    dsimp [euclidNormSq3D] at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl
    simp [euclidNormSq3D]

/-- **Bochner-Integral Epoch Vanishing Identity for Discretely Self-Similar Profiles**:
If a `Λ`-periodic (`Λ > 0`) discretely self-similar 3D profile satisfies a uniform upper bound on
the Bochner integrals `∫_{ℝ³} |u(t_n, x)|² dx ≤ E_max` across all integer epochs `n ∈ ℤ`, then the
Bochner integral `∫_{ℝ³} |U(τ₀, y)|² dy` equals `0`. Because Mathlib returns `0` for non-integrable
Bochner integrals, concluding almost-everywhere vanishing `U(τ₀, ·) =ᵐ[volume] 0` additionally
requires square-integrability `Integrable (fun y => euclidNormSq3D (U τ₀ y))`; see
`ancient_bounded_energy_discrete_selfSimilar_ae_zero`. -/
theorem ancient_bounded_energy_discrete_selfSimilar_zero
    {TStar τ₀ Λ E_max : ℝ} {U : ℝ → Space3D → Space3D}
    (hΛ : 0 < Λ) (hper : ∀ τ : ℝ, U (τ + Λ) = U τ)
    (hbound : ∀ n : ℤ,
      (∫ x : Space3D,
        euclidNormSq3D (discreteSelfSimilarVelocity TStar U (selfSimilarEpoch TStar τ₀ Λ n) x)) ≤
          E_max) :
    (∫ y : Space3D, euclidNormSq3D (U τ₀ y)) = 0 := by
  have hI_nn : 0 ≤ ∫ y : Space3D, euclidNormSq3D (U τ₀ y) :=
    MeasureTheory.integral_nonneg (fun y => euclidNormSq3D_nonneg (U τ₀ y))
  by_contra hne
  have hI_pos : 0 < ∫ y : Space3D, euclidNormSq3D (U τ₀ y) := lt_of_le_of_ne hI_nn (Ne.symm hne)
  -- Choose a sufficiently negative integer `n = -k` so `exp(-(τ₀ + n Λ)) * I > E_max`.
  let target := max 1 ((|E_max| + 1) / (∫ y : Space3D, euclidNormSq3D (U τ₀ y)))
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt ((Real.log target + |τ₀|) / Λ)
  have hk_mul : Real.log target + |τ₀| < (k : ℝ) * Λ := (div_lt_iff₀ hΛ).mp hk
  have hτ_le : τ₀ ≤ |τ₀| := le_abs_self τ₀
  have hexp_arg : Real.log target < -(τ₀ + ((-(k : ℤ) : ℤ) : ℝ) * Λ) := by
    push_cast
    linarith
  have htarget_pos : 0 < target := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_gt : target < Real.exp (-(τ₀ + ((-(k : ℤ) : ℤ) : ℝ) * Λ)) := by
    rw [← Real.exp_log htarget_pos]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hprod_gt : |E_max| + 1 <
      Real.exp (-(τ₀ + ((-(k : ℤ) : ℤ) : ℝ) * Λ)) * ∫ y : Space3D, euclidNormSq3D (U τ₀ y) := by
    have htar_ge : (|E_max| + 1) / (∫ y : Space3D, euclidNormSq3D (U τ₀ y)) ≤ target :=
      le_max_right _ _
    have h1 : |E_max| + 1 ≤ target * ∫ y : Space3D, euclidNormSq3D (U τ₀ y) :=
      (div_le_iff₀ hI_pos).mp htar_ge
    have h2 : target * (∫ y : Space3D, euclidNormSq3D (U τ₀ y)) <
        Real.exp (-(τ₀ + ((-(k : ℤ) : ℤ) : ℝ) * Λ)) * ∫ y : Space3D, euclidNormSq3D (U τ₀ y) :=
      mul_lt_mul_of_pos_right hexp_gt hI_pos
    linarith
  have hepoch := hbound (-(k : ℤ))
  rw [discrete_selfSimilar_epoch_l2Integral_eq TStar τ₀ Λ hper (-(k : ℤ))] at hepoch
  have habs_E : E_max ≤ |E_max| := le_abs_self E_max
  linarith

/-- **Ancient Square-Integrable Bounded-Energy Almost-Everywhere Vanishing Theorem**:
If `y ↦ |U(τ₀, y)|²` is Lebesgue integrable on `ℝ³` (`U(τ₀, ·) ∈ L²(ℝ³)`), `U` is `Λ`-periodic
(`Λ > 0`), and the epoch kinetic energies `∫_{ℝ³} |u(t_n, x)|² dx` are uniformly bounded above by
`E_max` across all `n ∈ ℤ`, then `U(τ₀, ·) = 0` almost everywhere on `ℝ³`. -/
theorem ancient_bounded_energy_discrete_selfSimilar_ae_zero
    {TStar τ₀ Λ E_max : ℝ} {U : ℝ → Space3D → Space3D}
    (hΛ : 0 < Λ) (hper : ∀ τ : ℝ, U (τ + Λ) = U τ)
    (hint : MeasureTheory.Integrable (fun y : Space3D => euclidNormSq3D (U τ₀ y))
      MeasureTheory.volume)
    (hbound : ∀ n : ℤ,
      (∫ x : Space3D,
        euclidNormSq3D (discreteSelfSimilarVelocity TStar U (selfSimilarEpoch TStar τ₀ Λ n) x)) ≤
          E_max) :
    U τ₀ =ᵐ[MeasureTheory.volume] 0 := by
  have hzero : (∫ y : Space3D, euclidNormSq3D (U τ₀ y)) = 0 :=
    ancient_bounded_energy_discrete_selfSimilar_zero hΛ hper hbound
  have hsq_ae : (fun y : Space3D => euclidNormSq3D (U τ₀ y)) =ᵐ[MeasureTheory.volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun y => euclidNormSq3D_nonneg (U τ₀ y)) hint).mp hzero
  filter_upwards [hsq_ae] with y hy
  exact euclidNormSq_eq_zero_iff.mp hy

/-- **Forward Total Kinetic-Energy Extinction Near Blowup (`t_n ↗ T*`)**:
For any `Λ`-periodic (`Λ > 0`) discretely self-similar profile on `[0, T*)`, for every `ε > 0`
there exists `N₀ : ℕ` such that for all epochs `n ≥ N₀`, the global `L²(ℝ³)` kinetic energy
satisfies `∫_{ℝ³} |u(t_n, x)|² dx < ε` — ruling out any positive residual far-field kinetic energy
at `T*` without spatial cutoff and a non-self-similar remainder. -/
theorem discrete_selfSimilar_total_energy_extinction
    {TStar τ₀ Λ : ℝ} {U : ℝ → Space3D → Space3D}
    (hΛ : 0 < Λ) (hper : ∀ τ : ℝ, U (τ + Λ) = U τ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∫ x : Space3D,
        euclidNormSq3D
          (discreteSelfSimilarVelocity TStar U (selfSimilarEpoch TStar τ₀ Λ (n : ℤ)) x)) < ε := by
  intro ε hε
  set I := ∫ y : Space3D, euclidNormSq3D (U τ₀ y)
  have hI_nn : 0 ≤ I := MeasureTheory.integral_nonneg (fun y => euclidNormSq3D_nonneg (U τ₀ y))
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · refine ⟨0, fun n _ => ?_⟩
    rw [discrete_selfSimilar_epoch_l2Integral_eq TStar τ₀ Λ hper (n : ℤ)]
    change Real.exp (-(τ₀ + ((n : ℤ) : ℝ) * Λ)) * I < ε
    rw [← hI0, mul_zero]
    exact hε
  · obtain ⟨N₀ : ℕ, hN₀⟩ := exists_nat_gt ((Real.log (I / ε) + |τ₀|) / Λ)
    refine ⟨N₀, fun n hn => ?_⟩
    rw [discrete_selfSimilar_epoch_l2Integral_eq TStar τ₀ Λ hper (n : ℤ)]
    have hn_r : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul1 : Real.log (I / ε) + |τ₀| < (N₀ : ℝ) * Λ := (div_lt_iff₀ hΛ).mp hN₀
    have hmul2 : (N₀ : ℝ) * Λ ≤ (n : ℝ) * Λ := mul_le_mul_of_nonneg_right hn_r (le_of_lt hΛ)
    have hneg_abs : -|τ₀| ≤ τ₀ := neg_abs_le τ₀
    have hexp_lt : -(τ₀ + ((n : ℤ) : ℝ) * Λ) < Real.log (ε / I) := by
      have hlog_inv : Real.log (ε / I) = -Real.log (I / ε) := by
        rw [← Real.log_inv, inv_div]
      push_cast
      linarith
    have hexp_bound : Real.exp (-(τ₀ + ((n : ℤ) : ℝ) * Λ)) < ε / I := by
      have hdiv_pos : 0 < ε / I := div_pos hε hI_pos
      have := Real.exp_lt_exp.mpr hexp_lt
      rwa [Real.exp_log hdiv_pos] at this
    calc
      Real.exp (-(τ₀ + ((n : ℤ) : ℝ) * Λ)) * I < (ε / I) * I :=
        mul_lt_mul_of_pos_right hexp_bound hI_pos
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hI_pos)

/-! ## Conditional Scalar First-Hitting Minimum Forcing Estimate from Rest -/

/-- **Conditional Scalar First-Hitting Minimum Forcing Estimate from Rest (`Z(0) = 0`)**:
For continuous scalar profiles `Z, fNormSq : ℝ → ℝ` on `[0, TStar]` (`ν > 0`, `ε_crit > 0`,
`TStar ≥ 0`) with `Z(0) = 0` and `fNormSq ≥ 0`, if `Z` satisfies the assumed subthreshold balance
`Z(τ) ≤ (1 / (2 ν)) ∫_0^τ fNormSq(s) ds` whenever `Z ≤ ε_crit` on `[0, τ]`, then reaching any
`t₁ ∈ [0, TStar]` with `Z(t₁) ≥ ε_crit` requires `∫_0^{TStar} fNormSq(s) ds ≥ 2 ν ε_crit`. -/
theorem forced_blowup_from_rest_minimum_forcing_norm
    {ν ε_crit TStar : ℝ} {Z fNormSq : ℝ → ℝ}
    (hν : 0 < ν) (hε : 0 < ε_crit) (hT : 0 ≤ TStar)
    (hZ0 : Z 0 = 0)
    (hZ_cont : ContinuousOn Z (Set.Icc 0 TStar))
    (hf_cont : ContinuousOn fNormSq (Set.Icc 0 TStar))
    (hf_nn : ∀ s ∈ Set.Icc 0 TStar, 0 ≤ fNormSq s)
    (hsub_balance : ∀ τ ∈ Set.Icc 0 TStar, (∀ s ∈ Set.Icc 0 τ, Z s ≤ ε_crit) →
      Z τ ≤ (1 / (2 * ν)) * ∫ s in (0 : ℝ)..τ, fNormSq s)
    (hexceed : ∃ t₁ ∈ Set.Icc 0 TStar, ε_crit ≤ Z t₁) :
    2 * ν * ε_crit ≤ ∫ s in (0 : ℝ)..TStar, fNormSq s := by
  by_contra hlt
  push Not at hlt
  let B := (1 / (2 * ν)) * ∫ s in (0 : ℝ)..TStar, fNormSq s
  have hB_lt : B < ε_crit := by
    dsimp [B]
    have h2ν : 0 < 2 * ν := by linarith
    rw [one_div_mul_eq_div, div_lt_iff₀ h2ν, mul_comm]
    exact hlt
  let Good : Set ℝ := {τ ∈ Set.Icc 0 TStar | ∀ s ∈ Set.Icc 0 τ, Z s ≤ ε_crit}
  have h0_good : (0 : ℝ) ∈ Good := by
    refine ⟨⟨le_refl 0, hT⟩, ?_⟩
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, hZ0]
    exact le_of_lt hε
  have hbdd : BddAbove Good := ⟨TStar, fun τ hτ => hτ.1.2⟩
  have hne : Good.Nonempty := ⟨0, h0_good⟩
  let τStar := sSup Good
  have h0_le : 0 ≤ τStar := le_csSup hbdd h0_good
  have hle_T : τStar ≤ TStar := csSup_le hne (fun τ hτ => hτ.1.2)
  have hlt_le : ∀ s : ℝ, 0 ≤ s → s < τStar → Z s ≤ ε_crit := by
    intro s hs0 hslt
    rcases (lt_csSup_iff hbdd hne).mp hslt with ⟨τ, hτ_g, hsτ⟩
    exact hτ_g.2 s ⟨hs0, le_of_lt hsτ⟩
  have hτStar_good : τStar ∈ Good := by
    refine ⟨⟨h0_le, hle_T⟩, ?_⟩
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hslt | rfl
    · exact hlt_le s hs.1 hslt
    · rcases eq_or_lt_of_le h0_le with h0eq | hpos
      · rw [← h0eq, hZ0]; exact le_of_lt hε
      · by_contra hgt
        push Not at hgt
        let δ_val := (Z τStar - ε_crit) / 2
        rcases Metric.continuousOn_iff.mp hZ_cont τStar ⟨h0_le, hle_T⟩ δ_val (by dsimp [δ_val]; linarith)
          with ⟨δ, hδ_pos, hδ_ball⟩
        let x := max 0 (τStar - δ / 2)
        have hx0 : 0 ≤ x := le_max_left _ _
        have hx_lt : x < τStar := max_lt hpos (by linarith)
        have hZx : Z x ≤ ε_crit := hlt_le x hx0 hx_lt
        have hdist : dist x τStar < δ := by
          rw [Real.dist_eq, abs_lt]; dsimp [x]
          constructor
          · have : τStar - δ / 2 ≤ max 0 (τStar - δ / 2) := le_max_right _ _
            linarith
          · linarith
        have hball := hδ_ball x ⟨hx0, (le_of_lt hx_lt).trans hle_T⟩ hdist
        rw [Real.dist_eq, abs_lt] at hball
        dsimp [δ_val] at hball
        linarith
  have hZ_le_B : ∀ τ ∈ Set.Icc 0 τStar, Z τ ≤ B := by
    intro τ hτ
    have hτ_T : τ ∈ Set.Icc 0 TStar := ⟨hτ.1, hτ.2.trans hle_T⟩
    have hbal := hsub_balance τ hτ_T (fun s hs => hτStar_good.2 s ⟨hs.1, hs.2.trans hτ.2⟩)
    have hi1 : IntervalIntegrable fNormSq MeasureTheory.volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1]
      exact (hf_cont.mono (fun u hu => ⟨hu.1, hu.2.trans hτ_T.2⟩)).integrableOn_Icc
    have hi2 : IntervalIntegrable fNormSq MeasureTheory.volume τ TStar := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ_T.2]
      exact (hf_cont.mono (fun u hu => ⟨hτ.1.trans hu.1, hu.2⟩)).integrableOn_Icc
    have hint_mono : (∫ s in (0 : ℝ)..τ, fNormSq s) ≤ ∫ s in (0 : ℝ)..TStar, fNormSq s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hrest : 0 ≤ ∫ s in τ..TStar, fNormSq s :=
        intervalIntegral.integral_nonneg hτ_T.2 (fun u hu => hf_nn u ⟨hτ.1.trans hu.1, hu.2⟩)
      linarith
    have h2ν_pos : 0 ≤ 1 / (2 * ν) := by positivity
    exact hbal.trans (mul_le_mul_of_nonneg_left hint_mono h2ν_pos)
  have hZ_τStar_lt : Z τStar < ε_crit := (hZ_le_B τStar ⟨h0_le, le_refl τStar⟩).trans_lt hB_lt
  have hτStar_eq : τStar = TStar := by
    by_contra hne_T
    have hlt_T : τStar < TStar := lt_of_le_of_ne hle_T hne_T
    rcases Metric.continuousOn_iff.mp hZ_cont τStar ⟨h0_le, hle_T⟩
        (ε_crit - Z τStar) (by linarith) with ⟨δ, hδ_pos, hδ_ball⟩
    let τ₁ := min TStar (τStar + δ / 2)
    have hτ₁_gt : τStar < τ₁ := lt_min hlt_T (by linarith)
    have hτ₁_good : τ₁ ∈ Good := by
      refine ⟨⟨h0_le.trans (le_of_lt hτ₁_gt), min_le_left _ _⟩, ?_⟩
      intro s hs
      by_cases hs_le : s ≤ τStar
      · exact hτStar_good.2 s ⟨hs.1, hs_le⟩
      · have hdist : dist s τStar < δ := by
          rw [Real.dist_eq, abs_lt]
          have : s ≤ τStar + δ / 2 := hs.2.trans (min_le_right _ _)
          constructor <;> linarith
        have hball := hδ_ball s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ hdist
        rw [Real.dist_eq, abs_lt] at hball
        linarith
    linarith [le_csSup hbdd hτ₁_good]
  rcases hexceed with ⟨t₁, ht₁, hge⟩
  have hZt₁_lt : Z t₁ < ε_crit :=
    (hZ_le_B t₁ (hτStar_eq.symm ▸ ht₁)).trans_lt hB_lt
  linarith

/-- Sharpness of the `2 ν ε_crit` bound in `forced_blowup_from_rest_minimum_forcing_norm`:
for every `ν > 0` and `ε_crit > 0`, the linear profile `Z(t) = t` with constant forcing
`fNormSq(t) = 2 ν` on `[0, ε_crit]` satisfies every hypothesis of
`forced_blowup_from_rest_minimum_forcing_norm` with equality in `hsub_balance` and achieves
`∫_0^{ε_crit} fNormSq(s) ds = 2 ν ε_crit` (strictly less than `2 ν² ε_crit` whenever `ν > 1`). -/
theorem forced_blowup_from_rest_minimum_forcing_norm_sharp
    {ν ε_crit : ℝ} (hν : 0 < ν) (hε : 0 < ε_crit) :
    let Z : ℝ → ℝ := fun t => t
    let fNormSq : ℝ → ℝ := fun _ => 2 * ν
    Z 0 = 0 ∧
    ContinuousOn Z (Set.Icc 0 ε_crit) ∧
    ContinuousOn fNormSq (Set.Icc 0 ε_crit) ∧
    (∀ s ∈ Set.Icc 0 ε_crit, 0 ≤ fNormSq s) ∧
    (∀ τ ∈ Set.Icc 0 ε_crit, (∀ s ∈ Set.Icc 0 τ, Z s ≤ ε_crit) →
      Z τ ≤ (1 / (2 * ν)) * ∫ s in (0 : ℝ)..τ, fNormSq s) ∧
    (∃ t₁ ∈ Set.Icc 0 ε_crit, ε_crit ≤ Z t₁) ∧
    (∫ s in (0 : ℝ)..ε_crit, fNormSq s) = 2 * ν * ε_crit := by
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  refine ⟨rfl, continuousOn_id, continuousOn_const, fun _ _ => by positivity, ?_,
    ⟨ε_crit, ⟨le_of_lt hε, le_refl _⟩, le_refl _⟩, ?_⟩
  · intro τ _ _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
    exact le_refl τ
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

end TruthMines.NavierStokes3DOrbitAndAPosteriori
