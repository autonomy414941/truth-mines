module

public import TruthMines.Results.Pi3CongruentSelmerAsymptotics.MultiplicativeSieveBounds
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Zeta
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI
public import TruthMines.Core.NumberTheory.Arith.Place.Product
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Quadratic Dirichlet GRH, Sub-Polynomial Lindelöf Bounds, and Smoothed Perron Sums

This module establishes the analytic character-sum estimates (relative to `dedekindZeta_criticalLine`
in `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`) required to bound the
linked Jacobi-symbol oscillation remainder `pi3LinkedRem n` on `S(X, h)`:

1. **Quadratic Dirichlet GRH (`LFunction_ne_zero_of_cofinite_jacobiSym`)**:
   Using `QuadraticAlgebra ℚ (d : ℚ) 0` together with `dedekindZeta_criticalLine` and
   `Primes.zeta_hasResidues` from `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`,
   every non-trivial Dirichlet character `χ : DirichletCharacter ℂ N` agreeing cofinitely with
   `p ↦ jacobiSym d p` (`¬IsSquare (d : ℚ)`) satisfies `DirichletCharacter.LFunction χ s ≠ 0`
   for all `s : ℂ` with `1 / 2 < s.re`.
2. **Holomorphic Logarithm and Sub-Polynomial Lindelöf Bound (`norm_LFunction_strip_le`)**:
   Constructing the global holomorphic logarithm `G_χ` on `{s : ℂ | 1 / 2 < s.re}` via
   `wedgeIntegral`, combining a coarse Abel-summation bound `‖LFunction χ s‖ ≤ 4 N ‖s‖` on
   `s.re ≥ 1 / 4` with `Complex.borelCaratheodory` on `B(2 + i t, 95 / 64)` and
   `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` yields
   `‖LFunction χ s‖ ≤ C_L · N^{1/64} · (1 + |s.im|)^{1/64}` uniformly across `5 / 8 ≤ s.re ≤ 2`.
3. **Universal Trapezoid-Smoothed Perron Bound (`abs_prefix_sum_of_holomorphic_lseries_le`)**:
   Fourier inversion (`Continuous.fourierInv_fourier_eq`) on the piecewise-linear logarithmic
   trapezoid kernel together with Cauchy–Goursat rectangle shifting from `Re s = 2` to `Re s = 5/8`
   gives `‖∑_{n=1}^Y a(n)‖ ≤ C_P · B · Y^{13/16}`, yielding:
   - `abs_sum_odd_jacobiSym_interval_le` (for Case A Cauchy–Schwarz off-diagonal character sums),
   - `abs_sum_admissibleAll_coprime_jacobiSym_interval_le` (for Case B 1-variable `4^{-ω}` sums).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.Pi3CongruentSelmerAsymptotics

open Filter MeasureTheory Set Real Complex Asymptotics
open scoped BigOperators Topology Classical FourierTransform

/-! ## Section 1: Global Holomorphic Primitives and Logarithms on Open Right Half-Planes -/

/-- Any function `f : ℂ → ℂ` holomorphic on an open half-plane `{s : ℂ | σ₀ < s.re}` with
`σ₀ < 2` admits `w ↦ wedgeIntegral (2 : ℂ) w f` as an exact global holomorphic primitive on
`{s : ℂ | σ₀ < s.re}`, vanishing at `w = 2`. -/
private theorem hasDerivAt_wedgeIntegral_halfPlane {σ₀ : ℝ} (hσ₀ : σ₀ < 2) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s : ℂ | σ₀ < s.re}) :
    wedgeIntegral (2 : ℂ) (2 : ℂ) f = 0 ∧
      ∀ z : ℂ, σ₀ < z.re → HasDerivAt (fun w ↦ wedgeIntegral (2 : ℂ) w f) (f z) z := by
  refine ⟨by simp [wedgeIntegral], fun z hz ↦ ?_⟩
  have hdiff_pos : 0 < z.re - σ₀ := sub_pos.mpr hz
  let M : ℝ := max 3 ((z.re ^ 2 + z.im ^ 2 + σ₀ ^ 2 + 5) / (2 * (z.re - σ₀)) + 1)
  let R : ℝ := M - σ₀
  have hM_ge3 : 3 ≤ M := le_max_left _ _
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hball_sub : Metric.ball (M : ℂ) R ⊆ {s : ℂ | σ₀ < s.re} := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre : |s.re - M| ≤ ‖s - (M : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (s - (M : ℂ))
    have : M - R < s.re := by linarith [(abs_lt.mp (lt_of_le_of_lt hre hs)).1]
    change σ₀ < s.re
    dsimp [R] at this
    linarith
  have hz_mem : z ∈ Metric.ball (M : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hbound : (z.re ^ 2 + z.im ^ 2 + σ₀ ^ 2 + 5) / (2 * (z.re - σ₀)) + 1 ≤ M :=
      le_max_right _ _
    have hmul : z.re ^ 2 + z.im ^ 2 + σ₀ ^ 2 + 5 < 2 * M * (z.re - σ₀) := by
      have := (div_lt_iff₀ (mul_pos zero_lt_two hdiff_pos)).mp
        (lt_of_lt_of_le (lt_add_one _) hbound)
      linarith
    have hsq_lt : ‖z - (M : ℂ)‖ ^ 2 < R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      dsimp [R]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hR_pos.le hsq_lt
  have hf_ball : DifferentiableOn ℂ f (Metric.ball (M : ℂ) R) := hf.mono hball_sub
  have hderiv_M : HasDerivAt (fun w ↦ wedgeIntegral (M : ℂ) w f) (f z) z :=
    hf_ball.isConservativeOn.hasDerivAt_wedgeIntegral hf_ball.continuousOn hz_mem
  have hint_real : ∀ a b : ℝ, σ₀ < a → σ₀ < b →
      IntervalIntegrable (fun x : ℝ ↦ f x) volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    refine hf.continuousOn.comp Complex.continuous_ofReal.continuousOn ?_
    intro x hx
    rw [Set.uIcc] at hx
    change σ₀ < (x : ℂ).re
    simp only [Complex.ofReal_re]
    exact lt_of_lt_of_le (lt_min ha hb) hx.1
  have heq_nhds :
      (fun w ↦ wedgeIntegral (2 : ℂ) w f) =ᶠ[𝓝 z]
        (fun w ↦ (∫ x in (2 : ℝ)..M, f x) + wedgeIntegral (M : ℂ) w f) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_mem] with w hw
    have hw_re : σ₀ < w.re := hball_sub hw
    unfold wedgeIntegral
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_zero, zero_mul, add_zero]
    rw [← add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (hint_real 2 M hσ₀ (by linarith))
        (hint_real M w.re (by linarith) hw_re)]
  exact (hderiv_M.const_add (∫ x in (2 : ℝ)..M, f x)).congr_of_eventuallyEq heq_nhds

/-- Given `L : ℂ → ℂ` non-vanishing and holomorphic on `{s : ℂ | σ₀ < s.re}` (`σ₀ < 2`) and a base
value `g₂ : ℂ` with `Complex.exp g₂ = L 2`, `G(s) := g₂ + wedgeIntegral 2 s (logDeriv L)` is
holomorphic on `{s : ℂ | σ₀ < s.re}` and satisfies `Complex.exp (G s) = L s` everywhere on
`{s : ℂ | σ₀ < s.re}`. -/
private theorem exists_holomorphic_log_halfPlane {σ₀ : ℝ} (hσ₀ : σ₀ < 2) {L : ℂ → ℂ}
    (hL_diff : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hL_ne : ∀ s : ℂ, σ₀ < s.re → L s ≠ 0)
    {g₂ : ℂ} (hg₂ : Complex.exp g₂ = L 2) :
    ∃ G : ℂ → ℂ,
      G 2 = g₂ ∧
      DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re} ∧
      ∀ s : ℂ, σ₀ < s.re → Complex.exp (G s) = L s := by
  have hU_open : IsOpen {s : ℂ | σ₀ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hld_diff : DifferentiableOn ℂ (logDeriv L) {s : ℂ | σ₀ < s.re} := by
    intro s hs
    have hda : DifferentiableAt ℂ L s := hL_diff.differentiableAt (hU_open.mem_nhds hs)
    have hderiv_diff : DifferentiableOn ℂ (deriv L) {z : ℂ | σ₀ < z.re} :=
      hL_diff.deriv hU_open
    exact ((hderiv_diff s hs).div hda.differentiableWithinAt (hL_ne s hs))
  obtain ⟨hw0, hw_deriv⟩ := hasDerivAt_wedgeIntegral_halfPlane hσ₀ hld_diff
  let G : ℂ → ℂ := fun s ↦ g₂ + wedgeIntegral (2 : ℂ) s (logDeriv L)
  have hG2 : G 2 = g₂ := by simp [G, hw0]
  have hG_deriv : ∀ s : ℂ, σ₀ < s.re → HasDerivAt G (logDeriv L s) s :=
    fun s hs ↦ (hw_deriv s hs).const_add g₂
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re} :=
    fun s hs ↦ (hG_deriv s hs).differentiableAt.differentiableWithinAt
  refine ⟨G, hG2, hG_diff, fun s hs ↦ ?_⟩
  let H : ℂ → ℂ := fun w ↦ L w * Complex.exp (-G w)
  have hH_deriv : ∀ w ∈ {z : ℂ | σ₀ < z.re}, HasDerivAt H 0 w := by
    intro w hw
    have hLw : HasDerivAt L (deriv L w) w :=
      (hL_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hGw : HasDerivAt (fun z ↦ Complex.exp (-G z))
        (Complex.exp (-G w) * (-logDeriv L w)) w := by
      simpa [mul_comm] using ((hG_deriv w hw).neg).cexp
    have hprod := hLw.mul hGw
    refine hprod.congr_deriv ?_
    rw [logDeriv_apply]
    have hne := hL_ne w hw
    field_simp [hne]
    ring
  have hH_diff : DifferentiableOn ℂ H {z : ℂ | σ₀ < z.re} :=
    fun w hw ↦ (hH_deriv w hw).differentiableAt.differentiableWithinAt
  have hH_const := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (convex_halfSpace_re_gt σ₀) hH_diff
    (fun w hw ↦ by
      rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hw)
        (hH_deriv w hw).differentiableAt]
      exact (hH_deriv w hw).hasFDerivAt.fderiv.trans (by ext; simp))
    hs (show (2 : ℂ) ∈ {z : ℂ | σ₀ < z.re} by change σ₀ < (2 : ℂ).re; simpa using hσ₀)
  have hH2 : H 2 = 1 := by
    dsimp [H]
    rw [hG2, ← hg₂, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero g₂)]
  rw [hH2] at hH_const
  dsimp [H] at hH_const
  rw [Complex.exp_neg] at hH_const
  exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero (G s))).mp hH_const).symm

/-! ## Section 2: Quadratic Dirichlet GRH via `QuadraticAlgebra ℚ d 0` and `dedekindZeta` -/

section QuadraticGRH

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Every rational place has degree-one residue field, so `(ones ℚ p).card = 1` for all primes `p`. -/
private theorem card_ones_rat (p : Nat.Primes) :
    (Prime.PIT.ones ℚ p).card = 1 := by
  have hfinrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hsum := sum_weight_pPlaces ℚ p
  have hf1 : ∀ v ∈ pPlaces ℚ p.val, v.f = 1 ∧ v.place.weight = 1 := by
    intro v _
    have hdeg : v.deg = 1 := v.place.rat_deg
    have hef : v.e = 1 ∧ v.f = 1 := mul_eq_one.mp hdeg
    refine ⟨hef.2, ?_⟩
    rw [Place.weight, Place.deg_fin, hdeg, hfinrank]
    norm_num
  have hones_eq : Prime.PIT.ones ℚ p = pPlaces ℚ p.val := by
    ext v
    simp only [Prime.PIT.ones, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hv ↦ (hf1 v hv).1
  rw [hones_eq]
  have hcard_real : ((pPlaces ℚ p.val).card : ℝ) = 1 := by
    calc ((pPlaces ℚ p.val).card : ℝ)
        = ∑ _v ∈ pPlaces ℚ p.val, (1 : ℝ) := by simp
      _ = ∑ v ∈ pPlaces ℚ p.val, v.place.weight :=
          Finset.sum_congr rfl fun v hv ↦ (hf1 v hv).2.symm
      _ = 1 := hsum
  exact_mod_cast hcard_real

private abbrev QuadField (d : ℤ) : Type := QuadraticAlgebra ℚ (d : ℚ) 0

/-- In `K = QuadraticAlgebra ℚ (d : ℚ) 0` (`¬IsSquare (d : ℚ)`), every odd unramified prime `p`
not dividing `d` satisfies `((ones K p).card : ℤ) - 1 = jacobiSym d p.val`. -/
private theorem card_ones_quadratic_sub_one {d : ℤ} [Fact (¬IsSquare (d : ℚ))]
    [NumberField (QuadField d)]
    (hfinrank : Module.finrank ℚ (QuadField d) = 2)
    (p : Nat.Primes) (hp2 : p.val ≠ 2) (hpd : ¬((p.val : ℤ) ∣ d))
    (hunram : ∀ v ∈ pPlaces (QuadField d) p.val, v.e = 1) :
    ((Prime.PIT.ones (QuadField d) p).card : ℤ) - 1 = jacobiSym d p.val := by
  let K := QuadField d
  have halg_re_im : ∀ q : ℚ, (algebraMap ℚ K q).re = q ∧ (algebraMap ℚ K q).im = 0 := by
    intro q
    change (QuadraticAlgebra.C (a := (d : ℚ)) (b := (0 : ℚ)) q).re = q ∧
      (QuadraticAlgebra.C (a := (d : ℚ)) (b := (0 : ℚ)) q).im = 0
    exact ⟨rfl, rfl⟩
  have hint_re_im : ∀ n : ℤ, ((n : K).re = (n : ℚ)) ∧ ((n : K).im = 0) := by
    intro n
    have : (n : K) = algebraMap ℚ K (n : ℚ) := (map_intCast (algebraMap ℚ K) n).symm
    rw [this]
    exact halg_re_im (n : ℚ)
  -- Conjugation ring automorphism σ : a + b ω ↦ a - b ω on K = QuadraticAlgebra ℚ d 0
  let σ : K →+* K :=
    { toFun := star
      map_one' := star_one K
      map_mul' := fun x y ↦ by rw [star_mul, mul_comm]
      map_zero' := star_zero K
      map_add' := star_add }
  -- Canonical integral generator ω_int ∈ 𝓞 K with ω_int ^ 2 = d
  have hω_sq_K : (QuadraticAlgebra.omega : K) ^ 2 = (d : K) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext
    · exact (hint_re_im d).1.symm
    · exact (hint_re_im d).2.symm
  have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : K) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      eq_intCast (algebraMap ℤ K) d, hω_sq_K, sub_self]
  let ωK : NumberField.RingOfIntegers K := ⟨QuadraticAlgebra.omega, hω_int⟩
  have hωK_sq : ωK ^ 2 = (d : NumberField.RingOfIntegers K) := by
    apply Subtype.ext
    change (QuadraticAlgebra.omega : K) ^ 2 = (d : K)
    exact hω_sq_K
  -- Every y ∈ 𝓞 K satisfies (2 * d : ℤ) * y = (d * a₁ : ℤ) + (a₂ : ℤ) * ωK for some a₁, a₂ : ℤ
  have hint_rat : ∀ q : ℚ, IsIntegral ℤ (algebraMap ℚ K q) → ∃ m : ℤ, (m : ℚ) = q := by
    intro q ⟨P, hP_monic, hP_eval⟩
    have hq_int : IsIntegral ℤ q := by
      refine ⟨P, hP_monic, ?_⟩
      apply (algebraMap ℚ K).injective
      rw [map_zero]
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
        RingHom.ext_int _ _
      have hev := Polynomial.hom_eval₂ P (Int.castRingHom ℚ) (algebraMap ℚ K) q
      rw [hcomp] at hev
      exact hev.trans hP_eval
    exact IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hspan_2d : ∀ y : NumberField.RingOfIntegers K,
      ∃ a₁ a₂ : ℤ, ((2 * d : ℤ) : NumberField.RingOfIntegers K) * y =
        ((d * a₁ : ℤ) : NumberField.RingOfIntegers K) +
          ((a₂ : ℤ) : NumberField.RingOfIntegers K) * ωK := by
    intro y
    have hy_bar : IsIntegral ℤ (σ y.1) := y.2.map σ.toIntAlgHom
    have h1_eq : y.1 + σ y.1 = algebraMap ℚ K (2 * y.1.re) := by
      change y.1 + star y.1 = _
      ext
      · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, (halg_re_im (2 * y.1.re)).1]; ring
      · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_star, (halg_re_im (2 * y.1.re)).2]; ring
    have h2_eq : (y.1 - σ y.1) * (QuadraticAlgebra.omega : K) =
        algebraMap ℚ K (2 * (d : ℚ) * y.1.im) := by
      change (y.1 - star y.1) * QuadraticAlgebra.omega = _
      ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega, (halg_re_im (2 * (d : ℚ) * y.1.im)).1]; ring
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega, (halg_re_im (2 * (d : ℚ) * y.1.im)).2]; ring
    obtain ⟨a₁, ha₁⟩ := hint_rat (2 * y.1.re) (h1_eq ▸ y.2.add hy_bar)
    obtain ⟨a₂, ha₂⟩ := hint_rat (2 * (d : ℚ) * y.1.im) (h2_eq ▸ (y.2.sub hy_bar).mul hω_int)
    refine ⟨a₁, a₂, Subtype.ext ?_⟩
    change ((2 * d : ℤ) : K) * y.1 = ((d * a₁ : ℤ) : K) + ((a₂ : ℤ) : K) * QuadraticAlgebra.omega
    ext
    · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        (hint_re_im (2 * d)).1, (hint_re_im (2 * d)).2,
        (hint_re_im (d * a₁)).1, (hint_re_im a₂).1, (hint_re_im a₂).2]
      push_cast
      change 2 * (d : ℚ) * y.1.re + (d : ℚ) * 0 * y.1.im =
        (d : ℚ) * (a₁ : ℚ) + ((a₂ : ℚ) * 0 + (d : ℚ) * 0 * 1)
      rw [ha₁]; ring
    · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        (hint_re_im (2 * d)).1, (hint_re_im (2 * d)).2,
        (hint_re_im (d * a₁)).2, (hint_re_im a₂).1, (hint_re_im a₂).2]
      push_cast
      change 2 * (d : ℚ) * y.1.im + 0 * y.1.re + 0 * 0 * y.1.im =
        0 + ((a₂ : ℚ) * 1 + 0 * 0 + 0 * 0 * 1)
      rw [ha₂]; ring
  set pv : ℕ := p.val
  have : Fact pv.Prime := ⟨p.property⟩
  have hp_odd : pv % 2 = 1 := p.property.eq_two_or_odd.resolve_left hp2
  have hjac_leg : jacobiSym d pv = legendreSym pv d :=
    (jacobiSym.legendreSym.to_jacobiSym pv d).symm
  have hd_zmod_ne : (d : ZMod pv) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hleg_dich : legendreSym pv d = 1 ∨ legendreSym pv d = -1 :=
    legendreSym.eq_one_or_neg_one pv hd_zmod_ne
  rw [hjac_leg]
  rcases hleg_dich with hleg1 | hleg_neg1
  · -- Split case: legendreSym p d = 1 ⟹ ∀ v ∈ pPlaces K p.val, v.f = 1 ⟹ (ones K p).card = 2
    rw [hleg1]
    obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff pv hd_zmod_ne).mp hleg1
    let c : ℤ := (r.val : ℤ)
    have hc_dvd : (pv : ℤ) ∣ c ^ 2 - d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hc_cast : (c : ZMod pv) = r := by
        dsimp [c]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      push_cast
      rw [hc_cast, sq, ← hr, sub_self]
    have hall_f1 : ∀ v ∈ pPlaces K p.val, v.f = 1 := by
      intro v hv
      have hvp : v.resPrime.val = p.val := (mem_pPlaces.mp hv)
      rw [← pow_fixed_iff v, hvp]
      -- In 𝓞 K ⧸ v.asIdeal, ωK ^ 2 = c ^ 2, so ωK ≡ c or ωK ≡ -c
      have hdiff_mem : (c : NumberField.RingOfIntegers K) ^ 2 - ωK ^ 2 ∈ v.asIdeal := by
        rw [hωK_sq, ← Int.cast_pow, ← Int.cast_sub, v.intCast_mem, hvp]
        exact hc_dvd
      have hfac : ((c : NumberField.RingOfIntegers K) - ωK) *
          ((c : NumberField.RingOfIntegers K) + ωK) ∈ v.asIdeal := by
        convert hdiff_mem using 1; ring
      have hc'_exists : ∃ c' : ℤ, ωK - (c' : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
        rcases v.isPrime.mem_or_mem hfac with h1 | h2
        · refine ⟨c, ?_⟩
          simpa using v.asIdeal.neg_mem h1
        · refine ⟨-c, ?_⟩
          rw [Int.cast_neg, sub_neg_eq_add, add_comm]
          exact h2
      obtain ⟨c', hc'⟩ := hc'_exists
      -- Fermat's Little Theorem in ℤ mod p: ∀ m : ℤ, (pv : ℤ) ∣ m - m ^ pv
      have hflt_int : ∀ m : ℤ, ((m : NumberField.RingOfIntegers K) -
          (m : NumberField.RingOfIntegers K) ^ pv) ∈ v.asIdeal := by
        intro m
        rw [← Int.cast_pow, ← Int.cast_sub, v.intCast_mem, hvp,
          ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card, sub_self]
      -- Check y - y ^ pv ∈ v.asIdeal using (2 * d) * y ≡ d * a₁ + a₂ * c'
      have h2d_not_mem : ((2 * d : ℤ) : NumberField.RingOfIntegers K) ∉ v.asIdeal := by
        rw [v.intCast_mem, hvp]
        intro hdvd
        have hp_int : Prime (pv : ℤ) := Nat.prime_iff_prime_int.mp p.property
        rcases hp_int.dvd_mul.mp hdvd with hp2_dvd | hpd_dvd
        · have : pv ∣ 2 := Int.natCast_dvd_natCast.mp hp2_dvd
          have : pv ≤ 2 := Nat.le_of_dvd (by decide) this
          have := p.property.two_le
          omega
        · exact hpd hpd_dvd
      intro y
      obtain ⟨a₁, a₂, hy_eq⟩ := hspan_2d y
      let m : ℤ := d * a₁ + a₂ * c'
      have h2dy_sub : ((2 * d : ℤ) : NumberField.RingOfIntegers K) * y -
          (m : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
        rw [hy_eq]
        have : ((d * a₁ : ℤ) : NumberField.RingOfIntegers K) + (a₂ : NumberField.RingOfIntegers K) * ωK -
            (m : NumberField.RingOfIntegers K) =
          (a₂ : NumberField.RingOfIntegers K) * (ωK - (c' : NumberField.RingOfIntegers K)) := by
          dsimp [m]; push_cast; ring
        rw [this]
        exact v.asIdeal.mul_mem_left _ hc'
      have hq_eq : Ideal.Quotient.mk v.asIdeal (((2 * d : ℤ) : NumberField.RingOfIntegers K) * y) =
          Ideal.Quotient.mk v.asIdeal (m : NumberField.RingOfIntegers K) :=
        Ideal.Quotient.eq.mpr h2dy_sub
      have hq_pow := congrArg (· ^ pv) hq_eq
      rw [map_mul, mul_pow, ← map_pow, ← map_pow, ← map_pow] at hq_pow
      have hflt_2d : Ideal.Quotient.mk v.asIdeal (((2 * d : ℤ) : NumberField.RingOfIntegers K) ^ pv) =
          Ideal.Quotient.mk v.asIdeal ((2 * d : ℤ) : NumberField.RingOfIntegers K) :=
        (Ideal.Quotient.eq.mpr (hflt_int (2 * d))).symm
      have hflt_m : Ideal.Quotient.mk v.asIdeal ((m : NumberField.RingOfIntegers K) ^ pv) =
          Ideal.Quotient.mk v.asIdeal (m : NumberField.RingOfIntegers K) :=
        (Ideal.Quotient.eq.mpr (hflt_int m)).symm
      rw [hflt_2d, hflt_m, ← hq_eq, map_mul] at hq_pow
      have hprod_mem : ((2 * d : ℤ) : NumberField.RingOfIntegers K) * (y - y ^ pv) ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, hq_pow, sub_self]
      exact (v.isPrime.mem_or_mem hprod_mem).resolve_left h2d_not_mem
    have hones_eq : Prime.PIT.ones K p = pPlaces K pv := by
      ext v
      simp only [Prime.PIT.ones, Finset.mem_filter]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall_f1 v h⟩⟩
    have hsum := sum_weight_pPlaces K p
    have hw_half : ∀ v ∈ pPlaces K pv, v.place.weight = (1 : ℝ) / 2 := by
      intro v hv
      rw [Place.weight, Place.deg_fin, FinPlace.deg, hunram v hv, hall_f1 v hv,
        show Module.finrank ℚ K = 2 from hfinrank]
      norm_num
    have hcard_two : (pPlaces K pv).card = 2 := by
      have hreal : ((pPlaces K pv).card : ℝ) * ((1 : ℝ) / 2) = 1 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hw_half]
        exact hsum
      have : ((pPlaces K pv).card : ℝ) = 2 := by linarith
      exact_mod_cast this
    rw [hones_eq, hcard_two]
    norm_num
  · -- Inert case: legendreSym p d = -1 ⟹ ∀ v ∈ pPlaces K p.val, v.f ≠ 1 ⟹ (ones K p).card = 0
    rw [hleg_neg1]
    have hones_empty : Prime.PIT.ones K p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hvp_mem, hvf1⟩ := Finset.mem_filter.mp hv
      have hvp : v.resPrime.val = pv := mem_pPlaces.mp hvp_mem
      have hfix := (pow_fixed_iff v).mpr hvf1 ωK
      rw [hvp] at hfix
      -- Compute ωK ^ pv = d ^ (pv / 2) * ωK
      have hp_decomp : pv = 2 * (pv / 2) + 1 := by omega
      have hω_pow : ωK ^ pv = ((d ^ (pv / 2) : ℤ) : NumberField.RingOfIntegers K) * ωK := by
        conv_lhs => rw [hp_decomp]
        rw [pow_add, pow_one, pow_mul, hωK_sq, ← Int.cast_pow]
      -- By Euler's criterion, pv ∣ d ^ (pv / 2) + 1 since legendreSym p d = -1
      have heuler : (pv : ℤ) ∣ d ^ (pv / 2) + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hpow := legendreSym.eq_pow pv d
        rw [hleg_neg1] at hpow
        rw [← hpow]
        simp
      have hsum_mem : ((d ^ (pv / 2) + 1 : ℤ) : NumberField.RingOfIntegers K) * ωK ∈ v.asIdeal :=
        v.asIdeal.mul_mem_right ωK ((v.intCast_mem _).mpr (hvp ▸ heuler))
      -- Adding ωK - ωK ^ pv ∈ v.asIdeal gives 2 * ωK ∈ v.asIdeal
      have h2ω_mem : ((2 : ℤ) : NumberField.RingOfIntegers K) * ωK ∈ v.asIdeal := by
        have hcomb : ((2 : ℤ) : NumberField.RingOfIntegers K) * ωK =
            (ωK - ωK ^ pv) + ((d ^ (pv / 2) + 1 : ℤ) : NumberField.RingOfIntegers K) * ωK := by
          rw [hω_pow]; push_cast; ring
        rw [hcomb]
        exact v.asIdeal.add_mem hfix hsum_mem
      -- Squaring gives (4 * d : ℤ) ∈ v.asIdeal, contradiction
      have h4d_mem : ((4 * d : ℤ) : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
        have hsq_mem := v.asIdeal.mul_mem_left (((2 : ℤ) : NumberField.RingOfIntegers K) * ωK) h2ω_mem
        have : (((2 : ℤ) : NumberField.RingOfIntegers K) * ωK) *
            (((2 : ℤ) : NumberField.RingOfIntegers K) * ωK) =
            ((4 * d : ℤ) : NumberField.RingOfIntegers K) := by
          calc _ = ((2 : ℤ) : NumberField.RingOfIntegers K) ^ 2 * ωK ^ 2 := by ring
            _ = ((4 * d : ℤ) : NumberField.RingOfIntegers K) := by rw [hωK_sq]; push_cast; ring
        rwa [this] at hsq_mem
      rw [v.intCast_mem, hvp] at h4d_mem
      have hp_int : Prime (pv : ℤ) := Nat.prime_iff_prime_int.mp p.property
      rcases hp_int.dvd_mul.mp h4d_mem with hp4 | hpd'
      · have hd4 : pv ∣ 4 := Int.natCast_dvd_natCast.mp hp4
        have hle4 : pv ≤ 4 := Nat.le_of_dvd (by decide) hd4
        have h2le : 2 ≤ pv := p.property.two_le
        rcases (by omega : pv = 3 ∨ pv = 4) with h3 | h4
        · rw [h3] at hd4; exact absurd hd4 (by decide)
        · have hpP : pv.Prime := p.property
          rw [h4] at hpP; exact absurd hpP (by decide)
      · exact hpd hpd'
    rw [hones_empty, Finset.card_empty]
    norm_num

/-- For any number field `K` (`Type 0`), the difference between the degree-1 prime residue function
of `K` and that of `ℚ` vanishes identically on `{s : ℂ | 1 / 2 < s.re}`. -/
private theorem hasResidues_quadratic_sub_rat (K : Type) [Field K] [NumberField K] :
    HasResidues
      (fun p : Nat.Primes ↦
        (((Prime.PIT.ones K p).card : ℂ) - ((Prime.PIT.ones ℚ p).card : ℂ)) * dLog p)
      (fun _ ↦ 0) := by
  have := TruthMines.Core.NumberTheory.Arith.Thesis.assemblyStepLTheory.{0}
  obtain ⟨gK, hgK_diff, hgK1, hgK_eq, hgK_line⟩ := dedekindZeta_criticalLine K
  obtain ⟨gQ, hgQ_diff, hgQ1, hgQ_eq, hgQ_line⟩ := dedekindZeta_criticalLine ℚ
  have hcK : IsContinuation K gK := ⟨hgK_diff, hgK1, hgK_eq⟩
  have hcQ : IsContinuation ℚ gQ := ⟨hgQ_diff, hgQ1, hgQ_eq⟩
  have hrK := zeta_hasResidues hcK
  have hrQ := zeta_hasResidues hcQ
  have hsub := hrK.add (hrQ.mul (-1))
  -- Show both residue functions vanish on (1/2, 1) and agree at s = 1 (and vanish on Re s ≥ 1, s ≠ 1)
  have hres_zero : ∀ {F : Type} [Field F] [NumberField F] {g : ℂ → ℂ} (hc : IsContinuation F g)
      (hline : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
      {s : ℂ}, 1 / 2 < s.re →
      -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ) = if s = 1 then 1 else 0 := by
    intro F _ _ g hc hline s hs
    by_cases hs1 : 1 ≤ s.re
    · rw [hc.meromorphicZeta_eq_L]
      simpa using hecke_residue (1 : CFT.Hecke F) hs1
    · have hs_lt1 : s.re < 1 := not_le.mp hs1
      have hs_ne1 : s ≠ 1 := by rintro rfl; simp at hs_lt1
      have hg_ne : g s ≠ 0 := fun hz ↦ by
        have := hline s (by linarith) hs_lt1 hz
        linarith
      have hm_ne : meromorphicZeta g s ≠ 0 :=
        mt (meromorphicZeta_zero_iff hs_ne1).mp hg_ne
      have hord0 : meromorphicOrderAt (meromorphicZeta g) s = 0 :=
        (hc.meromorphicNFAt s).meromorphicOrderAt_eq_zero_iff.mpr hm_ne
      simp [hord0, hs_ne1]
  obtain ⟨FK, hFK_an, hFK_sum⟩ := hsub
  refine ⟨FK, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hK_z := hres_zero hcK hgK_line hz
    have hQ_z := hres_zero hcQ hgQ_line hz
    have hcancel :
        -((meromorphicOrderAt (meromorphicZeta gK) z).untop₀ : ℂ) +
          (-1) * -((meromorphicOrderAt (meromorphicZeta gQ) z).untop₀ : ℂ) = 0 := by
      rw [hK_z, hQ_z]; ring
    have han := hFK_an z hz
    dsimp only at han ⊢
    rwa [hcancel] at han
  · obtain ⟨_, hsum⟩ := hFK_sum z hz
    refine ⟨rfl, ?_⟩
    have hfn : (fun p : Nat.Primes ↦
        ((Prime.PIT.ones K p).card * (dLog p : ℂ) +
          (-1) * ((Prime.PIT.ones ℚ p).card * (dLog p : ℂ))) *
        Complex.exp ((1 - z) * ↑(Real.log p.val))) =
      (fun p : Nat.Primes ↦
        (((Prime.PIT.ones K p).card : ℂ) - ((Prime.PIT.ones ℚ p).card : ℂ)) * (dLog p : ℂ) *
        Complex.exp ((1 - z) * ↑(Real.log p.val))) := by
      ext p; ring
    dsimp only at hsum
    rwa [hfn] at hsum

/-- The non-prime von Mangoldt series `∑_{¬n.Prime} |Λ(n)| n^{-σ}` converges for every `σ > 1 / 2`. -/
private theorem summable_nonprime_vonMangoldt {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun n : ℕ ↦
      (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ σ) := by
  let f : ℕ → ℝ := fun n ↦ if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
    dsimp [f]; split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hcheb : (fun n : ℕ ↦ Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) =O[atTop]
        fun n : ℕ ↦ Real.sqrt (n : ℝ) :=
      Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto tendsto_natCast_atTop_atTop
    refine (hcheb.congr' ?_ ?_)
    · refine Eventually.of_forall fun n ↦ ?_
      dsimp only
      unfold Chebyshev.psi Chebyshev.theta
      have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by ext k; simp; omega
      rw [Nat.floor_natCast, hI,
        ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 n) Nat.Prime]
      have hp_eq :
          (∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) =
            ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_congr rfl fun p hp ↦
          ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      rw [hp_eq, add_sub_cancel_left]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 n) Nat.Prime]
      have h0 : (∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, f p) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          dsimp [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hp).2 h
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp [f]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hk).2).symm
    · refine Eventually.of_forall fun n ↦ Real.sqrt_eq_rpow (n : ℝ)
  have hls := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO hf_nn
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (s := (σ : ℂ)) (by simpa using hσ)
  rw [LSeriesSummable] at hls
  have hnorm := hls.norm
  refine hnorm.congr fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · simp [f, Real.zero_rpow (by linarith : σ ≠ 0)]
  · simp only [LSeries.term, hn_pos.ne', ↓reduceIte, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hf_nn n)]
    congr 1
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn_pos), Complex.ofReal_re]

/-- For every non-trivial Dirichlet character `χ : DirichletCharacter ℂ N`, the prime series
`∑_p χ(p) dLog(p) p^{1 - s}` has `HasResidues` on `1 / 2 < s.re` given by
`z ↦ -((analyticOrderNatAt (LFunction χ) z : ℂ))`. -/
private theorem dirichlet_LFunction_hasResidues {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    HasResidues (fun p : Nat.Primes ↦ χ p.val * (dLog p : ℂ))
      (fun z ↦ -((analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℂ))) := by
  let L := DirichletCharacter.LFunction χ
  have hL_diff : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hL_an : ∀ z : ℂ, AnalyticAt ℂ L z := fun z ↦ hL_diff.analyticAt z
  have hL2_ne : L 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num : 1 ≤ (2 : ℂ).re)
  have hord_ne_top : ∀ z : ℂ, analyticOrderAt L z ≠ ⊤ := fun z ↦
    (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) (Set.mem_univ z)
      ((hL_an 2).analyticOrderAt_eq_zero.mpr hL2_ne ▸ ENat.zero_ne_top)
  -- Local regular part of -logDeriv L at every z : ℂ
  have hex_reg : ∀ z : ℂ, ∃ reg_z : ℂ,
      (∀ᶠ s in 𝓝[≠] z, L s ≠ 0) ∧
      AnalyticAt ℂ (fun s ↦ Function.update (-logDeriv L) z reg_z s -
        (-((analyticOrderNatAt L z : ℂ))) / (s - z)) z := by
    intro z
    obtain ⟨g, hg_an, hg_ne, hfg⟩ := (hL_an z).analyticOrderAt_ne_top.mp (hord_ne_top z)
    set m : ℕ := analyticOrderNatAt L z
    have hfg_mul : L =ᶠ[𝓝 z] fun w ↦ (w - z) ^ m * g w :=
      hfg.mono fun w hw ↦ by simpa only [smul_eq_mul] using hw
    have hg_ev_ne : ∀ᶠ s in 𝓝 z, g s ≠ 0 := hg_an.continuousAt.eventually_ne hg_ne
    have hiso : ∀ᶠ s in 𝓝[≠] z, L s ≠ 0 := by
      filter_upwards [(hfg_mul.and hg_ev_ne).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s ⟨hsL, hsg⟩ hsz
      rw [hsL]
      exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hsz)) hsg
    refine ⟨-logDeriv g z, hiso, ?_⟩
    have hld_g_an : AnalyticAt ℂ (fun s ↦ -logDeriv g s) z :=
      ((hg_an.deriv).div hg_an hg_ne).neg
    refine hld_g_an.congr ?_
    have hda_ev : ∀ᶠ s in 𝓝 z, HasDerivAt g (deriv g s) s :=
      (hg_an.eventually_analyticAt).mono fun s hs ↦ hs.differentiableAt.hasDerivAt
    filter_upwards [hfg_mul, hfg_mul.deriv, hg_ev_ne, hda_ev] with s hs_eq hs_deriv hgs_ne hgs_da
    by_cases hsz : s = z
    · subst hsz
      simp
    · have hsub_ne : s - z ≠ 0 := sub_ne_zero.mpr hsz
      simp only [Function.update_of_ne hsz, Pi.neg_apply, logDeriv_apply]
      have hpow_da : HasDerivAt (fun w : ℂ ↦ (w - z) ^ m)
          ((m : ℂ) * (s - z) ^ (m - 1)) s := by
        convert ((hasDerivAt_id' s).sub_const z).pow m using 1
        ring
      have hprod_da : HasDerivAt (fun w : ℂ ↦ (w - z) ^ m * g w)
          ((m : ℂ) * (s - z) ^ (m - 1) * g s + (s - z) ^ m * deriv g s) s :=
        hpow_da.mul hgs_da
      rw [hs_deriv, hprod_da.deriv, hs_eq]
      rcases m with _ | m'
      · simp
      · have hpow_succ : (s - z) ^ (m' + 1) = (s - z) * (s - z) ^ m' := pow_succ' _ _
        have hpow_ne : (s - z) ^ m' ≠ 0 := pow_ne_zero _ hsub_ne
        rw [Nat.add_sub_cancel, hpow_succ]
        field_simp [hsub_ne, hpow_ne, hgs_ne]
        ring
  -- Define F_main s := -logDeriv L s at L s ≠ 0 and Choose(hex_reg s) at zeros
  let F_main : ℂ → ℂ := fun s ↦
    if L s = 0 then Classical.choose (hex_reg s) else -logDeriv L s
  have hF_main_an : ∀ z : ℂ,
      AnalyticAt ℂ (fun s ↦ F_main s - (-((analyticOrderNatAt L z : ℂ))) / (s - z)) z := by
    intro z
    obtain ⟨hiso, hspec⟩ := Classical.choose_spec (hex_reg z)
    refine hspec.congr ?_
    rw [eventually_nhdsWithin_iff] at hiso
    filter_upwards [hiso] with s hs
    by_cases hsz : s = z
    · subst hsz
      by_cases hLz : L s = 0
      · simp [F_main, hLz]
      · have hm0 : analyticOrderNatAt L s = 0 := by
          simp [analyticOrderNatAt, (hL_an s).analyticOrderAt_eq_zero.mpr hLz]
        -- At L s ≠ 0, Choose(hex_reg s) equals -logDeriv L s by continuity at s
        have hcont := hspec.continuousAt
        have hev_eq : (fun w ↦ Function.update (-logDeriv L) s (Classical.choose (hex_reg s)) w -
            (-((analyticOrderNatAt L s : ℂ))) / (w - s)) =ᶠ[𝓝[≠] s] (fun w ↦ -logDeriv L w) := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          simp [Function.update_of_ne hw, hm0]
        have hld_cont : ContinuousAt (fun w ↦ -logDeriv L w) s :=
          (((hL_an s).deriv.div (hL_an s) hLz).neg).continuousAt
        have hlim1 : Tendsto (fun w ↦ -logDeriv L w) (𝓝[≠] s) (𝓝 (Classical.choose (hex_reg s))) := by
          have := (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_eq
          simpa [hm0] using this
        have hlim2 : Tendsto (fun w ↦ -logDeriv L w) (𝓝[≠] s) (𝓝 (-logDeriv L s)) :=
          hld_cont.tendsto.mono_left nhdsWithin_le_nhds
        have heq_val : Classical.choose (hex_reg s) = -logDeriv L s :=
          tendsto_nhds_unique hlim1 hlim2
        simp [F_main, hLz, heq_val]
    · have hLs : L s ≠ 0 := hs hsz
      simp [F_main, hLs, Function.update_of_ne hsz]
  -- Non-prime correction E_np(s) = ∑'_{n : ℕ} (if n.Prime then 0 else χ n * Λ n) * (n^{-s} - n^{-(s+1)})
  let term_np : ℕ → ℂ → ℂ := fun n s ↦
    if n = 0 ∨ n.Prime then 0
    else χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-s) - (n : ℂ) ^ (-(s + 1)))
  let E_np : ℂ → ℂ := fun s ↦ ∑' n : ℕ, term_np n s
  have hterm_np_bound : ∀ {σ : ℝ}, 1 / 2 < σ → ∀ n : ℕ, ∀ s : ℂ, σ ≤ s.re →
      ‖term_np n s‖ ≤ 2 * ((if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) /
        (n : ℝ) ^ σ) := by
    intro σ hσ n s hs
    dsimp [term_np]
    by_cases hn : n = 0 ∨ n.Prime
    · simp only [hn, ↓reduceIte, norm_zero]
      rcases hn with rfl | hpP
      · simp [Real.zero_rpow (by linarith : σ ≠ 0)]
      · simp [hpP]
    · rcases not_or.mp hn with ⟨hn0, hnotP⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      simp only [hn0, hnotP, or_self, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hχ1 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
      have hcpow1 : ‖(n : ℂ) ^ (-s)‖ ≤ ((n : ℝ) ^ σ)⁻¹ := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn_pos),
          Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg n)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) _)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) hs)
      have hcpow2 : ‖(n : ℂ) ^ (-(s + 1))‖ ≤ ((n : ℝ) ^ σ)⁻¹ := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn_pos),
          Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg n)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) _)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos)
            (by simp; linarith))
      have hsub_le : ‖(n : ℂ) ^ (-s) - (n : ℂ) ^ (-(s + 1))‖ ≤ 2 * ((n : ℝ) ^ σ)⁻¹ := by
        calc ‖(n : ℂ) ^ (-s) - (n : ℂ) ^ (-(s + 1))‖
            ≤ ‖(n : ℂ) ^ (-s)‖ + ‖(n : ℂ) ^ (-(s + 1))‖ := norm_sub_le _ _
          _ ≤ 2 * ((n : ℝ) ^ σ)⁻¹ := by linarith
      calc ‖χ n‖ * ArithmeticFunction.vonMangoldt n * ‖(n : ℂ) ^ (-s) - (n : ℂ) ^ (-(s + 1))‖
          ≤ (1 * ArithmeticFunction.vonMangoldt n) * (2 * ((n : ℝ) ^ σ)⁻¹) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hχ1 ArithmeticFunction.vonMangoldt_nonneg)
              hsub_le (norm_nonneg _) (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
        _ = 2 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
            rw [div_eq_mul_inv]; ring
  have hE_np_an : ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ E_np z := by
    intro z hz
    let σ : ℝ := (1 / 2 + z.re) / 2
    have hσ : 1 / 2 < σ := by dsimp [σ]; linarith
    have hzσ : σ < z.re := by dsimp [σ]; linarith
    have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmaj : Summable (fun n : ℕ ↦
        2 * ((if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ σ)) :=
      (summable_nonprime_vonMangoldt hσ).mul_left 2
    refine (Complex.differentiableOn_tsum_of_summable_norm hmaj ?_ hU ?_).analyticAt
      (hU.mem_nhds hzσ)
    · intro n
      dsimp [term_np]
      by_cases hn : n = 0 ∨ n.Prime
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by tauto)
        refine DifferentiableOn.const_mul ?_ _
        exact ((differentiable_id.neg.const_cpow (.inl hn0)).sub
          ((differentiable_id.add_const 1).neg.const_cpow (.inl hn0))).differentiableOn
    · intro n s (hs : σ < s.re)
      exact hterm_np_bound hσ n s hs.le
    -- Combined with F(s) := F_main s - F_main (s + 1) - E_np s
  let F : ℂ → ℂ := fun s ↦ F_main s - F_main (s + 1) - E_np s
  refine ⟨F, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · -- AnalyticAt of F s - r z / (s - z) at z (note L (z + 1) ≠ 0 since (z + 1).re > 3 / 2 ≥ 1)
    have hz1_ne : L (z + 1) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp; linarith)
    have hord1 : analyticOrderNatAt L (z + 1) = 0 := by
      simp [analyticOrderNatAt, (hL_an (z + 1)).analyticOrderAt_eq_zero.mpr hz1_ne]
    have hF1_an : AnalyticAt ℂ (fun s ↦ F_main (s + 1)) z := by
      have h := hF_main_an (z + 1)
      rw [hord1] at h
      have h' : AnalyticAt ℂ F_main (z + 1) := by simpa using h
      exact AnalyticAt.comp (g := F_main) (f := fun s : ℂ ↦ s + 1) h' (by fun_prop)
    have hrew : (fun s ↦ F s - (-((analyticOrderNatAt L z : ℂ))) / (s - z)) =
        (fun s ↦ (F_main s - (-((analyticOrderNatAt L z : ℂ))) / (s - z)) -
          F_main (s + 1) - E_np s) := by
      ext s; dsimp [F]; ring
    rw [hrew]
    exact ((hF_main_an z).sub hF1_an).sub (hE_np_an z hz)
  · -- On 1 < z.re, r z = 0 and HasSum over Nat.Primes equals F z
    have hLz_ne : L z ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hz.le
    have hLz1_ne : L (z + 1) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp; linarith)
    have hord0 : analyticOrderNatAt L z = 0 := by
      simp [analyticOrderNatAt, (hL_an z).analyticOrderAt_eq_zero.mpr hLz_ne]
    refine ⟨by change -((analyticOrderNatAt L z : ℂ)) = 0; simp [hord0], ?_⟩
    -- Express F_main z - F_main (z + 1) as tsum of LSeries terms
    have hz1_gt : 1 < (z + 1).re := by simp; linarith
    have hF_val : F_main z - F_main (z + 1) =
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) z -
          LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) := by
      simp only [F_main, hLz_ne, hLz1_ne, ↓reduceIte, logDeriv_apply]
      have heq1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz
      have heq2 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz1_gt
      rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz,
        ← DirichletCharacter.LFunction_eq_LSeries χ hz] at heq1
      rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz1_gt,
        ← DirichletCharacter.LFunction_eq_LSeries χ hz1_gt] at heq2
      change -(deriv L z / L z) - -(deriv L (z + 1) / L (z + 1)) = _
      rw [← neg_div, ← neg_div, ← heq1, ← heq2]
      rfl
    let t1 : ℕ → ℂ := fun n ↦
      LSeries.term (fun k ↦ χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) z n
    let t2 : ℕ → ℂ := fun n ↦
      LSeries.term (fun k ↦ χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) (z + 1) n
    let t3 : ℕ → ℂ := fun n ↦ term_np n z
    have hsum1 : Summable t1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz
    have hsum2 : Summable t2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz1_gt
    have hsum_np : Summable t3 :=
      Summable.of_norm_bounded
        ((summable_nonprime_vonMangoldt (by norm_num : (1 : ℝ) / 2 < 1)).mul_left 2)
        fun n ↦ hterm_np_bound (by norm_num) n z hz.le
    -- Subtracting E_np z leaves exactly the prime terms!
    let prime_term : ℕ → ℂ := fun n ↦ t1 n - t2 n - t3 n
    have hF_tsum : F z = ∑' n : ℕ, prime_term n := by
      have h12 : (∑' n : ℕ, t1 n) - (∑' n : ℕ, t2 n) = ∑' n : ℕ, (t1 n - t2 n) :=
        (hsum1.tsum_sub hsum2).symm
      have h123 : (∑' n : ℕ, (t1 n - t2 n)) - (∑' n : ℕ, t3 n) =
          ∑' n : ℕ, (t1 n - t2 n - t3 n) :=
        ((hsum1.sub hsum2).tsum_sub hsum_np).symm
      dsimp [F]
      rw [hF_val]
      change (∑' n : ℕ, t1 n) - (∑' n : ℕ, t2 n) - (∑' n : ℕ, t3 n) = ∑' n : ℕ, prime_term n
      rw [h12, h123]
    have hsum_pt : Summable prime_term := (hsum1.sub hsum2).sub hsum_np
    have hpt_vanish : ∀ n : ℕ, ¬n.Prime → prime_term n = 0 := by
      intro n hnotP
      dsimp [prime_term, t1, t2, t3, term_np]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [hn0, hnotP, or_self, ↓reduceIte, LSeries.term_of_ne_zero hn0,
          div_eq_mul_inv, ← Complex.cpow_neg]
        ring
    have hpt_prime : ∀ p : Nat.Primes,
        prime_term p.val =
          χ p.val * (dLog p : ℂ) * Complex.exp ((1 - z) * ↑(Real.log p.val)) := by
      intro p
      have hp0 : p.val ≠ 0 := p.property.ne_zero
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
      have hp_c0 : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      dsimp [prime_term, t1, t2, t3, term_np]
      simp only [hp0, p.property, or_true, ↓reduceIte, sub_zero, LSeries.term_of_ne_zero hp0,
        ArithmeticFunction.vonMangoldt_apply_prime p.property, dLog]
      have hexp1 : (p.val : ℂ) ^ (-z) = Complex.exp (-z * ↑(Real.log p.val)) := by
        rw [Complex.cpow_def_of_ne_zero hp_c0, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hp_pos.le]
        ring_nf
      have hexp2 : (p.val : ℂ) ^ (-(z + 1)) =
          Complex.exp (-z * ↑(Real.log p.val)) * (p.val : ℂ)⁻¹ := by
        rw [show -(z + 1) = -z + (-1 : ℂ) by ring, Complex.cpow_add _ _ hp_c0,
          hexp1, Complex.cpow_neg_one]
      have hexp3 : Complex.exp ((1 - z) * ↑(Real.log p.val)) =
          (p.val : ℂ) * Complex.exp (-z * ↑(Real.log p.val)) := by
        rw [show (1 - z) * (Real.log p.val : ℂ) = ↑(Real.log p.val) + (-z * ↑(Real.log p.val)) by ring,
          Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hp_pos, Complex.ofReal_natCast]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg,
        hexp1, hexp2, hexp3]
      push_cast
      field_simp [hp_c0]
    -- Restriction of hsum_pt.hasSum to Subtype Nat.Prime via Function.Injective.hasSum_iff
    have hinj : Function.Injective (Subtype.val : Nat.Primes → ℕ) := Subtype.val_injective
    have hhas : HasSum (fun p : Nat.Primes ↦ prime_term p.val) (F z) := by
      rw [hF_tsum]
      refine (hinj.hasSum_iff ?_).mpr hsum_pt.hasSum
      intro n hn
      have hnotP : ¬n.Prime := fun hpP ↦ hn ⟨⟨n, hpP⟩, rfl⟩
      exact hpt_vanish n hnotP
    have hfn : (fun p : Nat.Primes ↦ prime_term p.val) =
        (fun p : Nat.Primes ↦
          χ p.val * (dLog p : ℂ) * Complex.exp ((1 - z) * ↑(Real.log p.val))) :=
      funext hpt_prime
    rwa [hfn] at hhas

/-- **Quadratic Dirichlet GRH**:
Every non-trivial Dirichlet character `χ : DirichletCharacter ℂ N` that agrees on cofinitely many
primes with `p ↦ jacobiSym d p` for some non-square integer `d` (`¬IsSquare (d : ℚ)`) satisfies
`DirichletCharacter.LFunction χ s ≠ 0` for all `s : ℂ` with `1 / 2 < s.re`. -/
theorem LFunction_ne_zero_of_cofinite_jacobiSym {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {d : ℤ} (hd : ¬IsSquare (d : ℚ))
    (hco : ∀ᶠ p : Nat.Primes in cofinite, χ p.val = (jacobiSym d p.val : ℂ)) :
    ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  have : Fact (¬IsSquare (d : ℚ)) := ⟨hd⟩
  let K := QuadField d
  have : Module.Finite ℚ K := Module.Finite.of_basis (QuadraticAlgebra.basis (d : ℚ) 0)
  have : NumberField K := {}
  have hfinrank : Module.finrank ℚ K = 2 := by
    rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (d : ℚ) 0), Fintype.card_fin]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0, by simp⟩
  have hzeta_res : HasResidues
      (fun p : Nat.Primes ↦
        (((Prime.PIT.ones K p).card : ℂ) - ((Prime.PIT.ones ℚ p).card : ℂ)) * dLog p)
      (fun _ ↦ 0) :=
    hasResidues_quadratic_sub_rat K
  -- Show cofinite equality of prime weights
  have ht : Tendsto (fun p : Nat.Primes ↦ p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  have hev_p : ∀ᶠ p : Nat.Primes in cofinite,
      p.val ≠ 2 ∧ ¬((p.val : ℤ) ∣ d) := by
    filter_upwards [ht.eventually (eventually_gt_atTop (max 2 d.natAbs))] with p hp
    refine ⟨by omega, fun hdvd ↦ ?_⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natCast_dvd.mp hdvd)
    have : d.natAbs < p.val := lt_of_le_of_lt (le_max_right 2 d.natAbs) hp
    omega
  have hw_eq :
      (fun p : Nat.Primes ↦
        (((Prime.PIT.ones K p).card : ℂ) - ((Prime.PIT.ones ℚ p).card : ℂ)) * dLog p)
        =ᶠ[cofinite]
      (fun p : Nat.Primes ↦ χ p.val * (dLog p : ℂ)) := by
    filter_upwards [eventually_unramified K, hev_p, hco] with p hunram ⟨hp2, hpd⟩ hχp
    have honesK := card_ones_quadratic_sub_one hfinrank p hp2 hpd hunram
    have honesQ := card_ones_rat p
    rw [honesQ, Nat.cast_one, hχp]
    have hcast : ((Prime.PIT.ones K p).card : ℂ) - 1 = (jacobiSym d p.val : ℂ) := by
      exact_mod_cast honesK
    rw [hcast]
  have hχ_zero : HasResidues (fun p : Nat.Primes ↦ χ p.val * (dLog p : ℂ)) (fun _ ↦ 0) :=
    hzeta_res.congr_cofinite hw_eq
  have hχ_L := dirichlet_LFunction_hasResidues hχ
  intro s hs
  have hun := hχ_L.unique hχ_zero hs
  have hord0 : analyticOrderNatAt (DirichletCharacter.LFunction χ) s = 0 := by
    have : ((analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℂ)) = 0 := by
      simpa using neg_eq_zero.mp hun
    exact_mod_cast this
  have hL_an : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have hL2_ne : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num : 1 ≤ (2 : ℂ).re)
  have hne_top : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) (Set.mem_univ s)
      (((DirichletCharacter.differentiable_LFunction hχ).analyticAt 2).analyticOrderAt_eq_zero.mpr
        hL2_ne ▸ ENat.zero_ne_top)
  intro hLs0
  have hord_ne0 : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 :=
    hL_an.analyticOrderAt_ne_zero.mpr hLs0
  rw [← ENat.natCast_toNat_eq_self.mpr hne_top] at hord_ne0
  exact hord_ne0 (by simpa [analyticOrderNatAt] using hord0)

/-- Any Dirichlet character `χ : DirichletCharacter ℂ N` that agrees cofinitely on primes with
`p ↦ jacobiSym d p` for a non-square `d : ℤ` (`¬IsSquare (d : ℚ)`) is automatically non-trivial
(`χ ≠ 1`), because `χ = 1` would give residue `1` at `s = 1` whereas the quadratic Dedekind zeta
difference has residue `0` at `s = 1`. -/
theorem dirichletCharacter_ne_one_of_cofinite_jacobiSym {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {d : ℤ} (hd : ¬IsSquare (d : ℚ))
    (hco : ∀ᶠ p : Nat.Primes in cofinite, χ p.val = (jacobiSym d p.val : ℂ)) :
    χ ≠ 1 := by
  rintro rfl
  have : Fact (¬IsSquare (d : ℚ)) := ⟨hd⟩
  let K := QuadField d
  have : Module.Finite ℚ K := Module.Finite.of_basis (QuadraticAlgebra.basis (d : ℚ) 0)
  have : NumberField K := {}
  have hfinrank : Module.finrank ℚ K = 2 := by
    rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (d : ℚ) 0), Fintype.card_fin]
  have hd0 : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  have hzeta_res : HasResidues
      (fun p : Nat.Primes ↦
        (((Prime.PIT.ones K p).card : ℂ) - ((Prime.PIT.ones ℚ p).card : ℂ)) * dLog p)
      (fun _ ↦ 0) :=
    hasResidues_quadratic_sub_rat K
  have ht : Tendsto (fun p : Nat.Primes ↦ p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  have hev_p : ∀ᶠ p : Nat.Primes in cofinite,
      p.val ≠ 2 ∧ ¬((p.val : ℤ) ∣ d) ∧ N < p.val := by
    filter_upwards [ht.eventually (eventually_gt_atTop (max (max 2 d.natAbs) N))] with p hp
    have h1 : max 2 d.natAbs < p.val := lt_of_le_of_lt (le_max_left _ N) hp
    have h2 : N < p.val := lt_of_le_of_lt (le_max_right _ N) hp
    refine ⟨by omega, fun hdvd ↦ ?_, h2⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natCast_dvd.mp hdvd)
    have : d.natAbs < p.val := lt_of_le_of_lt (le_max_right 2 d.natAbs) h1
    omega
  have hw_eq :
      (fun p : Nat.Primes ↦
        (((Prime.PIT.ones K p).card : ℂ) - ((Prime.PIT.ones ℚ p).card : ℂ)) * dLog p)
        =ᶠ[cofinite]
      (fun p : Nat.Primes ↦ ((Prime.PIT.ones ℚ p).card : ℂ) * (dLog p : ℂ)) := by
    filter_upwards [eventually_unramified K, hev_p, hco] with p hunram ⟨hp2, hpd, hpN⟩ hχp
    have honesK := card_ones_quadratic_sub_one hfinrank p hp2 hpd hunram
    have honesQ := card_ones_rat p
    have hcop : Nat.Coprime p.val N :=
      p.property.coprime_iff_not_dvd.mpr fun hdvd ↦
        not_lt_of_ge (Nat.le_of_dvd (NeZero.pos N) hdvd) hpN
    have h1p : (1 : DirichletCharacter ℂ N) p.val = 1 := by
      have hu : IsUnit (p.val : ZMod N) := (ZMod.isUnit_iff_coprime p.val N).mpr hcop
      exact MulChar.one_apply hu
    rw [h1p] at hχp
    have hcast : ((Prime.PIT.ones K p).card : ℂ) - 1 = (jacobiSym d p.val : ℂ) := by
      exact_mod_cast honesK
    rw [honesQ, Nat.cast_one, hcast, ← hχp]
  have hQ_zero : HasResidues
      (fun p : Nat.Primes ↦ ((Prime.PIT.ones ℚ p).card : ℂ) * (dLog p : ℂ))
      (fun _ ↦ 0) :=
    hzeta_res.congr_cofinite hw_eq
  have := TruthMines.Core.NumberTheory.Arith.Thesis.assemblyStepLTheory.{0}
  obtain ⟨gQ, hgQ_diff, hgQ1, hgQ_eq, _⟩ := dedekindZeta_criticalLine ℚ
  have hcQ : IsContinuation ℚ gQ := ⟨hgQ_diff, hgQ1, hgQ_eq⟩
  have hrQ := zeta_hasResidues hcQ
  have hun := hrQ.unique hQ_zero (z := (1 : ℂ)) (by norm_num : (1 : ℝ) / 2 < (1 : ℂ).re)
  rw [hcQ.meromorphicZeta_eq_L] at hun
  have hhecke := hecke_residue (1 : CFT.Hecke ℚ) (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)] at hhecke
  rw [hhecke] at hun
  exact one_ne_zero hun

end QuadraticGRH

/-! ## Section 3: Discrete Abel Continuation, Holomorphic Log, and Sub-Polynomial Lindelöf -/

/-- Partial character sums of a non-trivial Dirichlet character `χ` mod `N` satisfy
`‖∑_{k=1}^m χ(k)‖ ≤ N` for every `m : ℕ`. -/
private theorem norm_sum_dirichlet_le {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (m : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 m, χ k‖ ≤ (N : ℝ) := by
  have hN_pos : 0 < N := NeZero.pos N
  -- Consecutive block of length N sums to 0
  have hblock_zero : ∀ M : ℕ, (∑ k ∈ Finset.Ioc M (M + N), χ k) = 0 := by
    intro M
    have hbij : (∑ k ∈ Finset.Ioc M (M + N), χ k) = ∑ a : ZMod N, χ a := by
      refine Finset.sum_bij (fun k _ ↦ (k : ZMod N)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        obtain ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp hk₁
        obtain ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp hk₂
        rw [ZMod.natCast_eq_natCast_iff'] at heq
        by_contra hne
        rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
        · have hdvd : N ∣ k₂ - k₁ := by
            rw [← Nat.modEq_iff_dvd' hlt.le]
            exact heq
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · exact hne h
        · have hdvd : N ∣ k₁ - k₂ := by
            rw [← Nat.modEq_iff_dvd' hgt.le]
            exact heq.symm
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
      · intro a _
        let j : ℕ := (a - ((M + 1 : ℕ) : ZMod N)).val
        have hj_lt : j < N := ZMod.val_lt _
        refine ⟨M + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp [j]
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      · intro _ _; rfl
    rw [hbij, χ.sum_eq_zero_of_ne_one hχ]
  -- Induction on q = m / N with r = m % N < N
  have hqr : ∀ q r : ℕ, r < N → ‖∑ k ∈ Finset.Icc 1 (N * q + r), χ k‖ ≤ (N : ℝ) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      rw [mul_zero, zero_add]
      calc ‖∑ k ∈ Finset.Icc 1 r, χ k‖
          ≤ ∑ k ∈ Finset.Icc 1 r, ‖χ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 r, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ DirichletCharacter.norm_le_one χ k
        _ = (r : ℝ) := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast hr.le
    | succ q ih =>
      intro r hr
      have hsplit : Finset.Icc 1 (N * (q + 1) + r) =
          Finset.Icc 1 (N * q + r) ∪ Finset.Ioc (N * q + r) ((N * q + r) + N) := by
        rw [Nat.mul_succ]
        ext k
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (N * q + r))
          (Finset.Ioc (N * q + r) ((N * q + r) + N)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_Icc.mp hk1).2
        have h2 := (Finset.mem_Ioc.mp hk2).1
        omega
      rw [hsplit, Finset.sum_union hdisj, hblock_zero (N * q + r), add_zero]
      exact ih r hr
  have hdecomp : N * (m / N) + m % N = m := Nat.div_add_mod m N
  rw [← hdecomp]
  exact hqr (m / N) (m % N) (Nat.mod_lt m hN_pos)

/-- For every `m ≥ 1` and `s : ℂ` with `0 < s.re`,
`‖(m : ℂ) ^ (-s) - ((m + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1))`. -/
private theorem norm_nat_cpow_sub_succ_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    ‖(m : ℂ) ^ (-s) - ((m + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let f : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s)
  let f' : ℝ → ℂ := fun u ↦ -s * (u : ℂ) ^ (-(s + 1))
  have hderiv : ∀ u ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ), HasDerivAt f (f' u) u := by
    intro u hu
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu.1
    have hlog_da : HasDerivAt (fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log hu_pos.ne').ofReal_comp
    have hexp_da : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * ((Real.log x : ℝ) : ℂ)))
        (Complex.exp (-s * ((Real.log u : ℝ) : ℂ)) * (-s * ((u⁻¹ : ℝ) : ℂ))) u := by
      simpa [mul_comm] using (hlog_da.const_mul (-s)).cexp
    have heq_ev : (fun x : ℝ ↦ Complex.exp (-s * ((Real.log x : ℝ) : ℂ))) =ᶠ[𝓝 u] f := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hu_pos] with x (hx : 0 < x)
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      dsimp [f]
      rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
      ring_nf
    refine (hexp_da.congr_of_eventuallyEq heq_ev.symm).congr_deriv ?_
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    dsimp [f']
    rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hu0, Complex.cpow_neg_one,
      Complex.cpow_def_of_ne_zero hu0, ← Complex.ofReal_log hu_pos.le, Complex.ofReal_inv]
    ring_nf
  have hint : IntervalIntegrable f' volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)]
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu.1
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [f']
    refine continuousAt_const.mul ?_
    exact (Complex.continuousAt_ofReal_cpow_const u (-(s + 1)) (.inr hu_pos.ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsub : (m : ℂ) ^ (-s) - ((m + 1 : ℕ) : ℂ) ^ (-s) =
      -(∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), f' u) := by
    dsimp [f] at hftc
    rw [hftc]; simp [Nat.cast_add, Nat.cast_one]
  rw [hsub, norm_neg]
  have hle_const : ∀ u ∈ Set.uIoc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      ‖f' u‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
    intro u hu
    rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ m)] at hu
    have hu_pos : 0 < u := lt_trans hm_pos hu.1
    dsimp [f']
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.neg_re,
      Complex.add_re, Complex.one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hm_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
      (Real.rpow_le_rpow hm_pos.le hu.1.le (by linarith))
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hle_const
  have hlen : |((m + 1 : ℕ) : ℝ) - (m : ℝ)| = 1 := by
    have : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [this]; norm_num
  rw [hlen, mul_one] at hint_norm
  exact hint_norm

/-- Coarse vertical growth bound on `DirichletCharacter.LFunction χ`:
for every non-trivial `χ : DirichletCharacter ℂ N` and every `s : ℂ` with `1 / 4 ≤ s.re`,
`‖LFunction χ s‖ ≤ 5 * (N : ℝ) * ‖s‖`. -/
private theorem norm_LFunction_le_of_quarter_le_re {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N : ℝ) * ‖s‖ := by
  let S_part : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, χ k
  let abelTerm : ℕ → ℂ → ℂ := fun m z ↦
    if m = 0 then 0 else S_part m * ((m : ℂ) ^ (-z) - ((m + 1 : ℕ) : ℂ) ^ (-z))
  let F_abel : ℂ → ℂ := fun z ↦ ∑' m : ℕ, abelTerm m z
  -- Differentiability of F_abel on {z : ℂ | 1 / 8 < z.re} via bounded balls
  have hU_open : IsOpen {z : ℂ | 1 / 8 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hterm_bound : ∀ {σ : ℝ}, 0 < σ → ∀ {B : ℝ}, ∀ m : ℕ, ∀ z : ℂ,
      σ ≤ z.re → ‖z‖ ≤ B →
      ‖abelTerm m z‖ ≤
        (N : ℝ) * B * (if m = 0 then 0 else (m : ℝ) ^ (-(σ + 1))) := by
    intro σ hσ B m z hz_re hz_B
    dsimp [abelTerm]
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · simp
    · simp only [hm_pos.ne', ↓reduceIte, norm_mul]
      have hS := norm_sum_dirichlet_le hχ m
      have hdiff := (norm_nat_cpow_sub_succ_le hm_pos (lt_of_lt_of_le hσ hz_re)).trans
        (mul_le_mul hz_B
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm_pos)
            (by linarith : -(z.re + 1) ≤ -(σ + 1)))
          (by positivity) (le_trans (norm_nonneg z) hz_B))
      calc ‖S_part m‖ * ‖(m : ℂ) ^ (-z) - ((m + 1 : ℕ) : ℂ) ^ (-z)‖
          ≤ (N : ℝ) * (B * (m : ℝ) ^ (-(σ + 1))) :=
            mul_le_mul hS hdiff (norm_nonneg _) (Nat.cast_nonneg N)
        _ = (N : ℝ) * B * (m : ℝ) ^ (-(σ + 1)) := by ring
  have hsum_rpow : ∀ {σ : ℝ}, 0 < σ →
      Summable (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else (m : ℝ) ^ (-(σ + 1))) := by
    intro σ hσ
    refine (Real.summable_nat_rpow.mpr (by linarith : -(σ + 1) < -1)).congr fun m ↦ ?_
    rcases m.eq_zero_or_pos with rfl | hm
    · simp only [Nat.cast_zero, ↓reduceIte]
      exact Real.zero_rpow (by linarith : -(σ + 1) ≠ 0)
    · simp [hm.ne']
  have hF_diff : DifferentiableOn ℂ F_abel {z : ℂ | 1 / 8 < z.re} := by
    intro z₀ hz₀
    let r : ℝ := (z₀.re - 1 / 8) / 2
    have hr_pos : 0 < r := by change 1 / 8 < z₀.re at hz₀; dsimp [r]; linarith
    let σ : ℝ := 1 / 8 + r
    have hσ_gt : 1 / 8 < σ := by dsimp [σ]; linarith
    have hball_sub : Metric.ball z₀ r ⊆ {z : ℂ | σ < z.re} := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
      have : z₀.re - r < z.re := by linarith [(abs_lt.mp (lt_of_le_of_lt hre hz)).1]
      change σ < z.re; dsimp [σ, r] at this ⊢; linarith
    let B : ℝ := ‖z₀‖ + r + 1
    have hmaj : Summable (fun m : ℕ ↦
        (N : ℝ) * B * (if m = 0 then 0 else (m : ℝ) ^ (-(σ + 1)))) :=
      (hsum_rpow (by linarith : 0 < σ)).mul_left ((N : ℝ) * B)
    have hdiff_ball : DifferentiableOn ℂ F_abel (Metric.ball z₀ r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hmaj ?_ Metric.isOpen_ball ?_
      · intro m
        dsimp [abelTerm]
        rcases m.eq_zero_or_pos with rfl | hm_pos
        · simp
        · simp only [hm_pos.ne', ↓reduceIte]
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          exact ((differentiable_id.neg.const_cpow (.inl hm0)).sub
            (differentiable_id.neg.const_cpow (.inl hm1))).const_mul (S_part m)
            |>.differentiableOn
      · intro m z hz
        have hz_re : σ ≤ z.re := (hball_sub hz).le
        have hz_B : ‖z‖ ≤ B := by
          rw [Metric.mem_ball, Complex.dist_eq] at hz
          have := norm_sub_norm_le z z₀
          dsimp [B]; linarith
        exact hterm_bound (by linarith) m z hz_re hz_B
    exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)))
      |>.differentiableWithinAt
  -- Show F_abel agrees with LFunction χ on {z : ℂ | 1 < z.re} by partial-sum telescoping
  have hF_eq_L : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = F_abel z := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hL_sum : LSeriesSummable (fun n ↦ χ n) z :=
      LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ DirichletCharacter.norm_le_one χ n) hz
    have hA_sum : Summable (fun m : ℕ ↦ abelTerm m z) :=
      Summable.of_norm_bounded
        ((hsum_rpow (by norm_num : (0 : ℝ) < 1)).mul_left ((N : ℝ) * ‖z‖))
        fun m ↦ hterm_bound (by norm_num) m z hz.le le_rfl
    -- Partial sums over Finset.range (M + 1) telescope:
    -- ∑_{m=0}^M LSeries.term χ z m = ∑_{m=0}^{M-1} abelTerm m z + S_part M * M^{-z}
    have htele : ∀ M : ℕ, 1 ≤ M →
        (∑ m ∈ Finset.range (M + 1), LSeries.term (fun n ↦ χ n) z m) =
          (∑ m ∈ Finset.range M, abelTerm m z) + S_part M * (M : ℂ) ^ (-z) := by
      intro M hM
      induction M with
      | zero => omega
      | succ M ih =>
        rcases M.eq_zero_or_pos with rfl | hM_pos
        · simp only [Finset.range_one, Finset.sum_singleton, Finset.sum_range_succ, abelTerm,
            ↓reduceIte, zero_add, LSeries.term_zero]
          have hS1 : S_part 1 = χ 1 := by simp [S_part]
          rw [hS1, LSeries.term_of_ne_zero one_ne_zero]
          simp
        · rw [Finset.sum_range_succ, ih hM_pos, Finset.sum_range_succ _ M]
          have hM_ne : M ≠ 0 := hM_pos.ne'
          have hM1_ne : M + 1 ≠ 0 := Nat.succ_ne_zero M
          have hS_succ : S_part (M + 1) = S_part M + χ ((M + 1 : ℕ) : ZMod N) := by
            dsimp [S_part]
            have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : M + 1 ∉ Finset.Icc 1 M := fun h ↦ by
              have := (Finset.mem_Icc.mp h).2; omega
            rw [hIcc, Finset.sum_insert hnot, add_comm]
          dsimp [abelTerm]
          simp only [hM_ne, ↓reduceIte, LSeries.term_of_ne_zero hM1_ne, hS_succ,
            div_eq_mul_inv, ← Complex.cpow_neg]
          ring
    -- Take limit M → ∞: S_part M * M^{-z} → 0 since ‖S_part M‖ ≤ N and z.re > 1 > 0
    have hrem_zero : Tendsto (fun M : ℕ ↦ S_part M * (M : ℂ) ^ (-z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hzero_lim : Tendsto (fun M : ℕ ↦ (N : ℝ) * (M : ℝ) ^ (-z.re)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-z.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp tendsto_natCast_atTop_atTop
        simpa only [mul_zero] using hcomp.const_mul (N : ℝ)
      refine squeeze_zero_norm' ?_ hzero_lim
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul,
        ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hM), Complex.neg_re]
      exact mul_le_mul_of_nonneg_right (norm_sum_dirichlet_le hχ M) (by positivity)
    have hL_tend : Tendsto
        (fun M : ℕ ↦ ∑ m ∈ Finset.range (M + 1), LSeries.term (fun n ↦ χ n) z m)
        atTop (𝓝 (LSeries (fun n ↦ χ n) z)) :=
      (hL_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hR_tend : Tendsto
        (fun M : ℕ ↦ (∑ m ∈ Finset.range M, abelTerm m z) + S_part M * (M : ℂ) ^ (-z))
        atTop (𝓝 (F_abel z)) := by
      simpa only [add_zero] using (hA_sum.hasSum.tendsto_sum_nat).add hrem_zero
    have hL_tend' : Tendsto
        (fun M : ℕ ↦ (∑ m ∈ Finset.range M, abelTerm m z) + S_part M * (M : ℂ) ^ (-z))
        atTop (𝓝 (LSeries (fun n ↦ χ n) z)) :=
      hL_tend.congr' (by filter_upwards [eventually_ge_atTop 1] with M hM; exact htele M hM)
    exact tendsto_nhds_unique hL_tend' hR_tend
  -- Identity theorem on the open convex half-plane {z : ℂ | 1 / 8 < z.re}
  have hL_an_U : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 1 / 8 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
  have hF_an_U : AnalyticOnNhd ℂ F_abel {z : ℂ | 1 / 8 < z.re} :=
    hF_diff.analyticOnNhd hU_open
  have hU_pre : IsPreconnected {z : ℂ | 1 / 8 < z.re} :=
    (convex_halfSpace_re_gt (1 / 8)).isPreconnected
  have hev2 : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] F_abel := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hF_eq_L z hz
  have hEqOn := hL_an_U.eqOn_of_preconnected_of_eventuallyEq hF_an_U hU_pre
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 / 8 < z.re}) hev2
  have hs_mem : s ∈ {z : ℂ | 1 / 8 < z.re} := by change (1 : ℝ) / 8 < s.re; linarith
  rw [hEqOn hs_mem]
  -- Bound ∑' m, ‖abelTerm m s‖ ≤ 5 * N * ‖s‖
  have hA_norm_sum : Summable (fun m : ℕ ↦ ‖abelTerm m s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ hterm_bound (by norm_num : (0 : ℝ) < 1 / 4) m s hs le_rfl)
      ((hsum_rpow (by norm_num : (0 : ℝ) < 1 / 4)).mul_left ((N : ℝ) * ‖s‖))
  have hrpow_54_le :
      (∑' m : ℕ, (if m = 0 then (0 : ℝ) else (m : ℝ) ^ (-((1 : ℝ) / 4 + 1)))) ≤ 5 := by
    refine Real.tsum_le_of_sum_range_le
      (fun m ↦ by split_ifs <;> positivity)
      (fun M ↦ ?_)
    -- By induction on M, ∑_{m < M} (m = 0 ? 0 : m^{-5/4}) ≤ 5 - 4 * (max 1 (M - 1))^{-1/4}
    have hind : ∀ K : ℕ,
        (∑ m ∈ Finset.range K,
          (if m = 0 then (0 : ℝ) else (m : ℝ) ^ (-((1 : ℝ) / 4 + 1)))) ≤
        if K ≤ 1 then 0 else 5 - 4 * ((K - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rcases K with _ | M'
        · simp
        · rcases M' with _ | k
          · rw [Finset.sum_range_succ, Finset.sum_range_one]
            norm_num
          · -- Step from k + 2 to k + 3 (new term is m = k + 2 ≥ 2)
            rw [Finset.sum_range_succ]
            have hk1 : ¬(k + 2 ≤ 1) := by omega
            have hk2 : ¬(k + 3 ≤ 1) := by omega
            simp only [hk1, ↓reduceIte] at ih
            simp only [hk2, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
              Nat.add_sub_cancel]
            -- Show ((k + 2 : ℕ) : ℝ) ^ (-5/4) ≤ 4 * (k + 1)^{-1/4} - 4 * (k + 2)^{-1/4}
            -- via FTC on u ↦ -4 * u^{-1/4} over [k + 1, k + 2]
            let a : ℝ := ((k + 1 : ℕ) : ℝ)
            let b : ℝ := ((k + 2 : ℕ) : ℝ)
            have ha_pos : 0 < a := by dsimp [a]; positivity
            have hab : a ≤ b := by dsimp [a, b]; exact_mod_cast Nat.le_succ (k + 1)
            have hderiv_u : ∀ u ∈ Set.uIcc a b,
                HasDerivAt (fun x : ℝ ↦ -4 * x ^ (-(1 : ℝ) / 4))
                  (u ^ (-((1 : ℝ) / 4 + 1))) u := by
              intro u hu
              rw [Set.uIcc_of_le hab] at hu
              have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
              convert (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 4) (.inl hu_pos.ne')).const_mul (-4)
                using 1
              ring_nf
            have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (-((1 : ℝ) / 4 + 1))) volume a b := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le hab]
              intro u hu
              have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
              exact (Real.continuousAt_rpow_const _ _ (.inl hu_pos.ne')).continuousWithinAt
            have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u
            have hlower : b ^ (-((1 : ℝ) / 4 + 1)) ≤
                ∫ u in a..b, u ^ (-((1 : ℝ) / 4 + 1)) := by
              have hconst : ∫ _u in a..b, b ^ (-((1 : ℝ) / 4 + 1)) = b ^ (-((1 : ℝ) / 4 + 1)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                dsimp [a, b]; push_cast; ring
              rw [← hconst]
              refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_u ?_
              intro u hu
              rw [Real.rpow_neg (lt_of_lt_of_le ha_pos hu.1).le,
                Real.rpow_neg (lt_of_lt_of_le ha_pos hab).le]
              exact inv_anti₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le ha_pos hu.1) _)
                (Real.rpow_le_rpow (lt_of_lt_of_le ha_pos hu.1).le hu.2 (by norm_num))
            rw [hftc_u] at hlower
            have hstep : ((k + 2 : ℕ) : ℝ) ^ (-((1 : ℝ) / 4 + 1)) ≤
                4 * ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) -
                  4 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
              dsimp [a, b] at hlower; linarith
            have hsub1 : k + 2 - 1 = k + 1 := by omega
            rw [hsub1] at ih
            linarith
    have hM := hind M
    split_ifs at hM with hle
    · linarith
    · have hnn : 0 ≤ 4 * ((M - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
      linarith
  calc ‖F_abel s‖
      ≤ ∑' m : ℕ, ‖abelTerm m s‖ := norm_tsum_le_tsum_norm hA_norm_sum
    _ ≤ ∑' m : ℕ, (N : ℝ) * ‖s‖ *
          (if m = 0 then (0 : ℝ) else (m : ℝ) ^ (-((1 : ℝ) / 4 + 1))) :=
        hA_norm_sum.tsum_le_tsum
          (fun m ↦ hterm_bound (by norm_num : (0 : ℝ) < 1 / 4) m s hs le_rfl)
          ((hsum_rpow (by norm_num : (0 : ℝ) < 1 / 4)).mul_left ((N : ℝ) * ‖s‖))
    _ = (N : ℝ) * ‖s‖ *
          ∑' m : ℕ, (if m = 0 then (0 : ℝ) else (m : ℝ) ^ (-((1 : ℝ) / 4 + 1))) :=
        tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * 5 :=
        mul_le_mul_of_nonneg_left hrpow_54_le (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg s))
    _ = 5 * (N : ℝ) * ‖s‖ := by ring

/-- Auxiliary series bound `∑' p : Nat.Primes, (p.val : ℝ) ^ (-5/4) ≤ 5`. -/
private theorem tsum_primes_rpow_neg_five_quarters_le :
    (∑' p : Nat.Primes, (p.val : ℝ) ^ (-(5 : ℝ) / 4)) ≤ 5 := by
  let f : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (m : ℝ) ^ (-(5 : ℝ) / 4)
  have hf_sum : Summable f := by
    refine (Real.summable_nat_rpow.mpr (by norm_num : -(5 : ℝ) / 4 < -1)).congr fun m ↦ ?_
    rcases m.eq_zero_or_pos with rfl | hm
    · simp only [f, Nat.cast_zero, ↓reduceIte]
      exact Real.zero_rpow (by norm_num)
    · simp [f, hm.ne']
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ by dsimp [f]; split_ifs <;> positivity
  have hle_all : (∑' p : Nat.Primes, (p.val : ℝ) ^ (-(5 : ℝ) / 4)) ≤ ∑' m : ℕ, f m := by
    let fp : ℕ → ℝ := fun m ↦ if m.Prime then (m : ℝ) ^ (-(5 : ℝ) / 4) else 0
    have hfp_le : ∀ m : ℕ, fp m ≤ f m := fun m ↦ by
      dsimp [fp, f]
      by_cases hp : m.Prime
      · simp [hp, hp.ne_zero]
      · simp only [hp, ↓reduceIte]; split_ifs <;> positivity
    have hfp_sum : Summable fp :=
      Summable.of_nonneg_of_le (fun m ↦ by dsimp [fp]; split_ifs <;> positivity) hfp_le hf_sum
    have hhas_p : HasSum (fun p : Nat.Primes ↦ (p.val : ℝ) ^ (-(5 : ℝ) / 4)) (∑' m : ℕ, fp m) := by
      have h1 : HasSum (fun p : Nat.Primes ↦ fp p.val) (∑' m : ℕ, fp m) :=
        (Subtype.val_injective.hasSum_iff fun m hm ↦ by
          have : ¬m.Prime := fun hp ↦ hm ⟨⟨m, hp⟩, rfl⟩
          simp [fp, this]).mpr hfp_sum.hasSum
      exact h1.congr_fun fun p ↦ by simp [fp, p.property]
    rw [hhas_p.tsum_eq]
    exact hfp_sum.tsum_le_tsum hfp_le hf_sum
  refine hle_all.trans (Real.tsum_le_of_sum_range_le hf_nn fun M ↦ ?_)
  have hind : ∀ K : ℕ,
      (∑ m ∈ Finset.range K, f m) ≤
        if K ≤ 1 then 0 else 5 - 4 * ((K - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
    intro K
    induction K with
    | zero => simp [f]
    | succ K ih =>
      rcases K with _ | M'
      · simp [f]
      · rcases M' with _ | k
        · rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [f]
        · rw [Finset.sum_range_succ]
          have hk1 : ¬(k + 2 ≤ 1) := by omega
          have hk2 : ¬(k + 3 ≤ 1) := by omega
          have hfk : f (k + 2) = ((k + 2 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) := by simp [f]
          simp only [hk1, ↓reduceIte] at ih
          simp only [hk2, ↓reduceIte, Nat.add_sub_cancel, hfk]
          let a : ℝ := ((k + 1 : ℕ) : ℝ)
          let b : ℝ := ((k + 2 : ℕ) : ℝ)
          have ha_pos : 0 < a := by dsimp [a]; positivity
          have hab : a ≤ b := by dsimp [a, b]; exact_mod_cast Nat.le_succ (k + 1)
          have hderiv_u : ∀ u ∈ Set.uIcc a b,
              HasDerivAt (fun x : ℝ ↦ -4 * x ^ (-(1 : ℝ) / 4))
                (u ^ (-(5 : ℝ) / 4)) u := by
            intro u hu
            rw [Set.uIcc_of_le hab] at hu
            have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
            convert (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 4) (.inl hu_pos.ne')).const_mul (-4)
              using 1
            ring_nf
          have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(5 : ℝ) / 4)) volume a b := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hab]
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
            exact (Real.continuousAt_rpow_const _ _ (.inl hu_pos.ne')).continuousWithinAt
          have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u
          have hlower : b ^ (-(5 : ℝ) / 4) ≤ ∫ u in a..b, u ^ (-(5 : ℝ) / 4) := by
            have hconst : ∫ _u in a..b, b ^ (-(5 : ℝ) / 4) = b ^ (-(5 : ℝ) / 4) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              dsimp [a, b]; push_cast; ring
            rw [← hconst]
            refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_u ?_
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
            rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg hu_pos.le,
              Real.rpow_neg (lt_of_lt_of_le ha_pos hab).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _)
              (Real.rpow_le_rpow hu_pos.le hu.2 (by norm_num))
          rw [hftc_u] at hlower
          have hstep : ((k + 2 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) ≤
              4 * ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) -
                4 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
            dsimp [a, b] at hlower; linarith
          have hsub1 : k + 2 - 1 = k + 1 := by omega
          rw [hsub1] at ih
          linarith
  have hM := hind M
  split_ifs at hM with hle
  · linarith
  · have hnn : 0 ≤ 4 * ((M - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
    linarith

/-- **Holomorphic Logarithm and Sub-Polynomial Lindelöf Bound for Quadratic `LFunction`s**:
There exists an absolute constant `C_L > 0` such that for every `N ≥ 1`, every non-square `d : ℤ`
(`¬IsSquare (d : ℚ)`), and every `χ : DirichletCharacter ℂ N` agreeing cofinitely on primes with
`p ↦ jacobiSym d p`, `DirichletCharacter.LFunction χ` admits a global holomorphic logarithm
`G : ℂ → ℂ` on `{s : ℂ | 1 / 2 < s.re}` agreeing with the prime-log Euler series on `{s | 1 < s.re}`
and satisfying `Real.exp ((G s).re) ≤ C_L · N^{1/64} · (1 + |s.im|)^{1/64}` uniformly across
`5 / 8 ≤ s.re ≤ 2`. -/
theorem exists_holomorphic_log_LFunction_strip_le :
    ∃ C_L : ℝ, 1 ≤ C_L ∧
      ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {d : ℤ},
        ¬IsSquare (d : ℚ) →
        (∀ᶠ p : Nat.Primes in cofinite, χ p.val = (jacobiSym d p.val : ℂ)) →
        ∃ G : ℂ → ℂ,
          DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
          (∀ s : ℂ, 1 < s.re →
            G s = ∑' p : Nat.Primes, -Complex.log (1 - χ p.val * (p.val : ℂ) ^ (-s))) ∧
          (∀ s : ℂ, 1 / 2 < s.re → Complex.exp (G s) = DirichletCharacter.LFunction χ s) ∧
          (∀ s : ℂ, 5 / 8 ≤ s.re → s.re ≤ 2 →
            Real.exp ((G s).re) ≤
              C_L * (N : ℝ) ^ ((1 : ℝ) / 64) * (1 + |s.im|) ^ ((1 : ℝ) / 64)) := by
  let θ : ℝ := Real.log (13 / 2) / Real.log (53 / 8)
  have hlog_den_pos : 0 < Real.log (53 / 8) := Real.log_pos (by norm_num)
  have hθ_pos : 0 < θ := div_pos (Real.log_pos (by norm_num)) hlog_den_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hlog_den_pos).mpr
    (Real.log_lt_log (by norm_num) (by norm_num : (13 : ℝ) / 2 < 53 / 8))
  let K_thr : ℝ := max 1 ((512 * (1024 : ℝ) ^ θ) ^ ((1 - θ)⁻¹))
  let C_θ : ℝ := 8 * (1024 * K_thr) ^ θ
  let C_L : ℝ := max 1 (Real.exp C_θ * (30 : ℝ) ^ ((1 : ℝ) / 64))
  refine ⟨C_L, le_max_left _ _, ?_⟩
  intro N _ χ d hd hco
  have hχ : χ ≠ 1 := dirichletCharacter_ne_one_of_cofinite_jacobiSym hd hco
  have hL_ne : ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 :=
    LFunction_ne_zero_of_cofinite_jacobiSym hχ hd hco
  -- Euler prime-log series g_eul on {s : ℂ | 1 < s.re}
  let eulTerm : Nat.Primes → ℂ → ℂ := fun p s ↦
    -Complex.log (1 - χ p.val * (p.val : ℂ) ^ (-s))
  let g_eul : ℂ → ℂ := fun s ↦ ∑' p : Nat.Primes, eulTerm p s
  have heul_term_le : ∀ {σ : ℝ}, 1 < σ → ∀ p : Nat.Primes, ∀ s : ℂ, σ ≤ s.re →
      ‖eulTerm p s‖ ≤ (3 / 2 : ℝ) * (p.val : ℝ) ^ (-σ) ∧
        1 - χ p.val * (p.val : ℂ) ^ (-s) ∈ Complex.slitPlane := by
    intro σ hσ p s hs_re
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
    have hz_norm : ‖-χ p.val * (p.val : ℂ) ^ (-s)‖ ≤ (p.val : ℝ) ^ (-σ) := by
      rw [norm_mul, norm_neg, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
      calc ‖χ p.val‖ * (p.val : ℝ) ^ (-s.re)
          ≤ 1 * (p.val : ℝ) ^ (-σ) := mul_le_mul (DirichletCharacter.norm_le_one χ p.val)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (by positivity) zero_le_one
        _ = (p.val : ℝ) ^ (-σ) := one_mul _
    have hz_half : ‖-χ p.val * (p.val : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      refine hz_norm.trans ?_
      calc (p.val : ℝ) ^ (-σ)
          ≤ (2 : ℝ) ^ (-σ) := by
            rw [Real.rpow_neg hp_pos.le, Real.rpow_neg zero_le_two]
            exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _)
              (Real.rpow_le_rpow zero_le_two hp2 (by linarith))
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 1 / 2 := by norm_num
    refine ⟨?_, ?_⟩
    · dsimp [eulTerm]
      rw [norm_neg, show 1 - χ p.val * (p.val : ℂ) ^ (-s) = 1 + (-χ p.val * (p.val : ℂ) ^ (-s)) by ring]
      exact (Complex.norm_log_one_add_half_le_self hz_half).trans
        (mul_le_mul_of_nonneg_left hz_norm (by norm_num))
    · rw [Complex.mem_slitPlane_iff]
      left
      have hre_le : ‖χ p.val * (p.val : ℂ) ^ (-s)‖ ≤ 1 / 2 := by simpa using hz_half
      have habs : |(χ p.val * (p.val : ℂ) ^ (-s)).re| ≤ 1 / 2 :=
        (Complex.abs_re_le_norm _).trans hre_le
      simp only [Complex.sub_re, Complex.one_re]
      linarith [(abs_le.mp habs).2]
  have hsum_prime_rpow : ∀ {σ : ℝ}, 1 < σ →
      Summable (fun p : Nat.Primes ↦ (3 / 2 : ℝ) * (p.val : ℝ) ^ (-σ)) := by
    intro σ hσ
    refine Summable.mul_left _ ?_
    let f : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (m : ℝ) ^ (-σ)
    have hf : Summable f := by
      refine (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).congr fun m ↦ ?_
      rcases m.eq_zero_or_pos with rfl | hm
      · simp only [f, Nat.cast_zero, ↓reduceIte]; exact Real.zero_rpow (by linarith)
      · simp [f, hm.ne']
    exact (hf.subtype {m : ℕ | m.Prime}).congr fun p ↦ by simp [f, p.property.ne_zero]
  have hg_eul_cont : ContinuousOn g_eul {s : ℂ | 1 < s.re} := by
    have hg_diff : DifferentiableOn ℂ g_eul {s : ℂ | 1 < s.re} := by
      intro z₀ hz₀
      let σ : ℝ := (1 + z₀.re) / 2
      have hσ1 : 1 < σ := by change 1 < z₀.re at hz₀; dsimp [σ]; linarith
      have hzσ : σ < z₀.re := by change 1 < z₀.re at hz₀; dsimp [σ]; linarith
      have hV : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiff_V : DifferentiableOn ℂ g_eul {s : ℂ | σ < s.re} := by
        refine Complex.differentiableOn_tsum_of_summable_norm (hsum_prime_rpow hσ1) ?_ hV ?_
        · intro p s (hs : σ < s.re)
          have hp0 : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
          have hsub_da : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - χ p.val * (p.val : ℂ) ^ (-w)) s :=
            differentiableAt_const 1 |>.sub
              ((differentiable_id.neg.const_cpow (.inl hp0)).const_mul (χ p.val) s)
          exact ((hsub_da.clog (heul_term_le hσ1 p s hs.le).2).neg).differentiableWithinAt
        · intro p s (hs : σ < s.re)
          exact (heul_term_le hσ1 p s hs.le).1
      exact (hdiff_V.differentiableAt (hV.mem_nhds hzσ)).differentiableWithinAt
    exact hg_diff.continuousOn
  have hg_eul_exp : ∀ s : ℂ, 1 < s.re → Complex.exp (g_eul s) = DirichletCharacter.LFunction χ s := by
    intro s hs
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_eulerProduct_exp_log χ hs
  -- Construct global holomorphic logarithm G on {s : ℂ | 1 / 2 < s.re} anchored at g₂ = g_eul 2
  obtain ⟨G, hG2, hG_diff, hG_exp⟩ := exists_holomorphic_log_halfPlane
    (by norm_num : (1 : ℝ) / 2 < 2)
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    hL_ne
    (hg_eul_exp 2 (by norm_num : (1 : ℝ) < (2 : ℂ).re))
  -- Show G = g_eul on {s : ℂ | 1 < s.re} via clopenness along clamped segment γ : ℝ → {1 < re}
  have hG_eq_eul : ∀ s : ℂ, 1 < s.re → G s = g_eul s := by
    intro s hs
    let φ : ℝ → ℝ := fun τ ↦ min 1 (max 0 τ)
    let γ : ℝ → ℂ := fun τ ↦ ((1 - φ τ : ℝ) : ℂ) * 2 + ((φ τ : ℝ) : ℂ) * s
    have hφ_cont : Continuous φ := continuous_const.min (continuous_const.max continuous_id)
    have hγ_cont : Continuous γ := by
      dsimp [γ]; fun_prop
    have hγ_re : ∀ τ : ℝ, 1 < (γ τ).re := by
      intro τ
      have h0 : 0 ≤ φ τ := le_min zero_le_one (le_max_left 0 τ)
      have h1 : φ τ ≤ 1 := min_le_left 1 _
      dsimp [γ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero]
      change 1 < s.re at hs
      by_cases hφ0 : φ τ = 0
      · rw [hφ0]; norm_num
      · have hφ_pos : 0 < φ τ := lt_of_le_of_ne h0 (Ne.symm hφ0)
        nlinarith
    let D : ℝ → ℂ := fun τ ↦ G (γ τ) - g_eul (γ τ)
    have hD_cont : Continuous D := by
      have hG_c : Continuous (fun τ ↦ G (γ τ)) :=
        hG_diff.continuousOn.comp_continuous hγ_cont fun τ ↦ by
          change (1 : ℝ) / 2 < (γ τ).re; linarith [hγ_re τ]
      have hg_c : Continuous (fun τ ↦ g_eul (γ τ)) :=
        hg_eul_cont.comp_continuous hγ_cont hγ_re
      exact hG_c.sub hg_c
    have hD_exp : ∀ τ : ℝ, Complex.exp (D τ) = 1 := by
      intro τ
      dsimp [D]
      rw [Complex.exp_sub, hG_exp (γ τ) (by linarith [hγ_re τ]), hg_eul_exp (γ τ) (hγ_re τ),
        div_self (hL_ne (γ τ) (by linarith [hγ_re τ]))]
    let Z : Set ℝ := {τ : ℝ | D τ = 0}
    have hZ_closed : IsClosed Z := isClosed_eq hD_cont continuous_const
    have hZ_open : IsOpen Z := by
      rw [Metric.isOpen_iff]
      intro τ₀ (hτ₀ : D τ₀ = 0)
      have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (D τ₀) := by
        rw [hτ₀]; exact Metric.ball_mem_nhds 0 zero_lt_one
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hD_cont.continuousAt hball)
      refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
      have hlt1 : ‖D τ‖ < 1 := by simpa using hδ_sub hτ
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hD_exp τ)
      change D τ = 0
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hn]
      · exfalso
        have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
          exact_mod_cast this
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hnorm_ge : (6 : ℝ) < ‖D τ‖ := by
          rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
          nlinarith
        linarith
    have hZ_univ : Z = Set.univ := IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩
      ⟨0, by change G (γ 0) - g_eul (γ 0) = 0; simp [γ, φ, hG2, g_eul]⟩
    have h1_mem : (1 : ℝ) ∈ Z := by rw [hZ_univ]; trivial
    change G (γ 1) - g_eul (γ 1) = 0 at h1_mem
    have hγ1 : γ 1 = s := by simp [γ, φ]
    rw [hγ1] at h1_mem
    exact sub_eq_zero.mp h1_mem
  -- Uniform bound ‖G s‖ ≤ 8 on {s : ℂ | 7 / 4 ≤ s.re}
  have hG_le_eight : ∀ s : ℂ, 7 / 4 ≤ s.re → ‖G s‖ ≤ 8 := by
    intro s hs
    rw [hG_eq_eul s (by linarith)]
    have hsum74 := hsum_prime_rpow (by norm_num : (1 : ℝ) < 7 / 4)
    have hsum_norm : Summable (fun p : Nat.Primes ↦ ‖eulTerm p s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ (heul_term_le (by norm_num) p s hs).1) hsum74
    calc ‖g_eul s‖
        ≤ ∑' p : Nat.Primes, ‖eulTerm p s‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' p : Nat.Primes, (3 / 2 : ℝ) * (p.val : ℝ) ^ (-(7 : ℝ) / 4) :=
          hsum_norm.tsum_le_tsum
            (fun p ↦ by simpa [neg_div] using (heul_term_le (by norm_num) p s hs).1)
            (by simpa [neg_div] using hsum74)
      _ ≤ ∑' p : Nat.Primes, (3 / 2 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 4) := by
          refine Summable.tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le) (by norm_num))
            (by norm_num))
            (by simpa [neg_div] using hsum74)
            (by simpa [neg_div] using hsum_prime_rpow (by norm_num : (1 : ℝ) < 5 / 4))
      _ = (3 / 2 : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-(5 : ℝ) / 4) := tsum_mul_left
      _ ≤ (3 / 2 : ℝ) * 5 := mul_le_mul_of_nonneg_left tsum_primes_rpow_neg_five_quarters_le (by norm_num)
      _ ≤ 8 := by norm_num
  refine ⟨G, hG_diff, hG_eq_eul, hG_exp, ?_⟩
  -- Sub-polynomial Lindelöf bound on 5/8 ≤ s.re ≤ 2 via Borel–Carathéodory + Hadamard Three-Lines
  intro s hs_lo hs_hi
  let t : ℝ := s.im
  let s₀ : ℂ := (9 / 4 : ℂ) + (t : ℂ) * Complex.I
  have hs₀_re : s₀.re = 9 / 4 := by simp [s₀]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  let U_arg : ℝ := 30 * (N : ℝ) * (1 + |t|)
  have hU_ge30 : 30 ≤ U_arg := by
    dsimp [U_arg]
    have : (1 : ℝ) ≤ (N : ℝ) * (1 + |t|) :=
      one_le_mul_of_one_le_of_one_le hN_ge1 (by linarith [abs_nonneg t])
    linarith
  let M : ℝ := Real.log U_arg
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    have h1 : Real.exp 1 ≤ U_arg := by
      have := Real.exp_one_lt_d9.le
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr h1
  -- Step 1: Borel–Carathéodory on B(0, 27 / 16) centered at s₀ = 9 / 4 + i t
  let f_bc : ℂ → ℂ := fun z ↦ G (s₀ + z)
  have hf_bc_diff : DifferentiableOn ℂ f_bc (Metric.ball 0 (27 / 16)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : 1 / 2 < (s₀ + z).re := by
      have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      simp only [Complex.add_re, hs₀_re]
      linarith [(abs_le.mp habs).1]
    exact ((hG_diff.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).comp z
      (differentiableAt_id.const_add s₀)).differentiableWithinAt
  have hf_bc_re : Set.MapsTo f_bc (Metric.ball 0 (27 / 16)) {w : ℂ | w.re ≤ M} := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre_half : 1 / 2 < (s₀ + z).re := by
      have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      simp only [Complex.add_re, hs₀_re]
      linarith [(abs_le.mp habs).1]
    have hexp_norm : Real.exp ((f_bc z).re) = ‖DirichletCharacter.LFunction χ (s₀ + z)‖ := by
      dsimp [f_bc]
      rw [← Complex.norm_exp, hG_exp (s₀ + z) hre_half]
    have hcoarse := norm_LFunction_le_of_quarter_le_re hχ (s := s₀ + z) (by linarith)
    have hnorm_s0z : ‖s₀ + z‖ ≤ 6 * (1 + |t|) := by
      have h1 : ‖s₀ + z‖ ≤ ‖(9 / 4 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ + ‖z‖ := by
        calc ‖s₀ + z‖ ≤ ‖s₀‖ + ‖z‖ := norm_add_le _ _
          _ ≤ ‖(9 / 4 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ + ‖z‖ := by
              dsimp [s₀]; linarith [norm_add_le (9 / 4 : ℂ) ((t : ℂ) * Complex.I)]
      have h2 : ‖(9 / 4 : ℂ)‖ = 9 / 4 := by norm_num
      have h3 : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
      rw [h2, h3] at h1
      linarith [abs_nonneg t, hz]
    have hexp_le : Real.exp ((f_bc z).re) ≤ U_arg := by
      rw [hexp_norm]
      calc ‖DirichletCharacter.LFunction χ (s₀ + z)‖
          ≤ 5 * (N : ℝ) * ‖s₀ + z‖ := hcoarse
        _ ≤ 5 * (N : ℝ) * (6 * (1 + |t|)) :=
            mul_le_mul_of_nonneg_left hnorm_s0z (by positivity)
        _ = U_arg := by dsimp [U_arg]; ring
    change (f_bc z).re ≤ M
    dsimp [M]
    exact (Real.exp_le_exp.mp (hexp_le.trans (Real.exp_log (by linarith)).symm.le))
  have hf_bc_ball : ∀ z : ℂ, ‖z‖ ≤ 53 / 32 → ‖G (s₀ + z)‖ ≤ 1024 * M := by
    intro z hz
    have hz_mem : z ∈ Metric.ball 0 (27 / 16) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory (by linarith : 0 < M) hf_bc_diff hf_bc_re
      (by norm_num : (0 : ℝ) < 27 / 16) hz_mem
    have hf0 : ‖f_bc 0‖ ≤ 8 := by
      dsimp [f_bc]; rw [add_zero]; exact hG_le_eight s₀ (by rw [hs₀_re]; norm_num)
    have hden_pos : (1 : ℝ) / 32 ≤ 27 / 16 - ‖z‖ := by linarith
    have hnum1 : 2 * M * ‖z‖ / (27 / 16 - ‖z‖) ≤ 106 * M := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg z]
    have hnum2 : ‖f_bc 0‖ * (27 / 16 + ‖z‖) / (27 / 16 - ‖z‖) ≤ 900 * M := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg z]
    dsimp [f_bc] at hbc
    linarith
  -- Step 2: Hadamard Three-Lines on H(w) := G(s₀ + exp w) across [log(1/4), log(53/32)]
  let l : ℝ := Real.log (1 / 4)
  let u : ℝ := Real.log (53 / 32)
  have hul : l < u := Real.log_lt_log (by norm_num) (by norm_num)
  let H : ℂ → ℂ := fun w ↦ G (s₀ + Complex.exp w)
  have hH_diff_open : DifferentiableOn ℂ H {w : ℂ | w.re < Real.log (27 / 16)} := by
    intro w hw
    change w.re < Real.log (27 / 16) at hw
    have hexp_lt : ‖Complex.exp w‖ < 27 / 16 := by
      rw [Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log (by norm_num))
    have hre : 1 / 2 < (s₀ + Complex.exp w).re := by
      have habs := Complex.abs_re_le_norm (Complex.exp w)
      simp only [Complex.add_re, hs₀_re]
      linarith [(abs_le.mp habs).1]
    exact ((hG_diff.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).comp w
      (Complex.differentiableAt_exp.const_add s₀)).differentiableWithinAt
  have hstrip_sub : Complex.HadamardThreeLines.verticalClosedStrip l u ⊆
      {w : ℂ | w.re < Real.log (27 / 16)} := by
    intro w hw
    have hwu : w.re ≤ u := hw.2
    have hu_lt : u < Real.log (27 / 16) := Real.log_lt_log (by norm_num) (by norm_num)
    change w.re < Real.log (27 / 16)
    linarith
  have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip l u) ⊆
      {w : ℂ | w.re < Real.log (27 / 16)} := by
    refine Subset.trans (closure_minimal ?_ ?_) hstrip_sub
    · intro w hw
      exact ⟨hw.1.le, hw.2.le⟩
    · exact isClosed_Icc.preimage Complex.continuous_re
  have hH_dc : DiffContOnCl ℂ H (Complex.HadamardThreeLines.verticalStrip l u) :=
    ⟨hH_diff_open.mono (Subset.trans subset_closure hcl_sub),
      hH_diff_open.continuousOn.mono hcl_sub⟩
  have hH_le_strip : ∀ w ∈ Complex.HadamardThreeLines.verticalClosedStrip l u,
      ‖H w‖ ≤ 1024 * M := by
    intro w hw
    have hwu : w.re ≤ u := hw.2
    have hexp_le : ‖Complex.exp w‖ ≤ 53 / 32 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr hwu).trans_eq (Real.exp_log (by norm_num))
    exact hf_bc_ball (Complex.exp w) hexp_le
  have hH_bdd : BddAbove ((norm ∘ H) '' Complex.HadamardThreeLines.verticalClosedStrip l u) := by
    refine ⟨1024 * M, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    exact hH_le_strip w hw
  have hH_left : ∀ w ∈ Complex.re ⁻¹' {l}, ‖H w‖ ≤ 8 := by
    intro w hw
    have hw_re : w.re = l := hw
    have hexp_norm : ‖Complex.exp w‖ = 1 / 4 := by
      rw [Complex.norm_exp, hw_re]
      exact Real.exp_log (by norm_num)
    have hre_ge : 7 / 4 ≤ (s₀ + Complex.exp w).re := by
      have habs := Complex.abs_re_le_norm (Complex.exp w)
      rw [hexp_norm] at habs
      simp only [Complex.add_re, hs₀_re]
      linarith [(abs_le.mp habs).1]
    exact hG_le_eight (s₀ + Complex.exp w) hre_ge
  have hH_right : ∀ w ∈ Complex.re ⁻¹' {u}, ‖H w‖ ≤ 1024 * M := by
    intro w hw
    exact hH_le_strip w ⟨hul.le.trans_eq hw.symm, le_of_eq hw⟩
  -- Evaluate H at w₀ = log(9/4 - s.re) + π I, so s₀ + exp w₀ = s
  let w₀ : ℂ := ((Real.log (9 / 4 - s.re) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I
  have hw₀_re : w₀.re = Real.log (9 / 4 - s.re) := by simp [w₀]
  have hw₀_mem : w₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip l u := by
    constructor
    · change l ≤ w₀.re
      rw [hw₀_re]; exact Real.log_le_log (by norm_num) (by linarith)
    · change w₀.re ≤ u
      rw [hw₀_re]; exact Real.log_le_log (by linarith) (by linarith)
  have hs_eq : s₀ + Complex.exp w₀ = s := by
    dsimp [s₀, w₀, t]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith),
      Complex.exp_pi_mul_I]
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hul hw₀_mem hH_dc hH_bdd hH_left hH_right
  have hHw₀ : H w₀ = G s := by dsimp [H]; rw [hs_eq]
  rw [hHw₀] at hhad
  -- Bound 8 ^ (1 - α) * (1024 * M) ^ α ≤ 8 * (1024 * M) ^ θ
  set α : ℝ := (w₀.re - l) / (u - l)
  have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.mpr hw₀_mem.1) (sub_pos.mpr hul).le
  have hα_le_θ : α ≤ θ := by
    dsimp [α, θ]
    have hden_eq : u - l = Real.log (53 / 8) := by
      dsimp [u, l]
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hden_eq]
    refine div_le_div_of_nonneg_right ?_ hlog_den_pos.le
    have hnum_le : w₀.re - l ≤ Real.log (13 / 2) := by
      rw [hw₀_re]; dsimp [l]
      rw [← Real.log_div (by linarith) (by norm_num)]
      refine Real.log_le_log (by linarith) ?_
      linarith
    exact hnum_le
  have h8_pow : (8 : ℝ) ^ (1 - α) ≤ 8 := by
    calc (8 : ℝ) ^ (1 - α) ≤ (8 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := Real.rpow_one 8
  have hB_pow : (1024 * M) ^ α ≤ (1024 * M) ^ θ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le_θ
  have hBM_nn : 0 ≤ (1024 * M) ^ α := Real.rpow_nonneg (by linarith) α
  have hG_le_θ : ‖G s‖ ≤ 8 * (1024 * M) ^ θ := by
    refine hhad.trans ?_
    exact mul_le_mul h8_pow hB_pow hBM_nn (by norm_num)
  -- Elementary threshold split M ≤ K_thr vs K_thr < M: 8 * (1024 * M) ^ θ ≤ (1 / 64) * M + C_θ
  have hθ_linear : 8 * (1024 * M) ^ θ ≤ (1 / 64 : ℝ) * M + C_θ := by
    by_cases hMK : M ≤ K_thr
    · have hmono : 8 * (1024 * M) ^ θ ≤ C_θ := by
        dsimp [C_θ]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) (by linarith) hθ_pos.le) (by norm_num)
      linarith
    · have hKM : K_thr < M := not_le.mp hMK
      have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
      have hbase_pos : 0 < 512 * (1024 : ℝ) ^ θ :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) θ)
      have hK_pos : 0 < K_thr := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hK_pow : 512 * (1024 : ℝ) ^ θ ≤ K_thr ^ (1 - θ) := by
        have hbase_le : (512 * (1024 : ℝ) ^ θ) ^ ((1 - θ)⁻¹) ≤ K_thr := le_max_right _ _
        calc 512 * (1024 : ℝ) ^ θ
            = ((512 * (1024 : ℝ) ^ θ) ^ ((1 - θ)⁻¹)) ^ (1 - θ) := by
                rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ h1θ_pos.ne', Real.rpow_one]
          _ ≤ K_thr ^ (1 - θ) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hbase_le h1θ_pos.le
      have hM_pow : 512 * (1024 : ℝ) ^ θ ≤ M ^ (1 - θ) :=
        hK_pow.trans (Real.rpow_le_rpow hK_pos.le hKM.le h1θ_pos.le)
      have hmul_M : 8 * (1024 * M) ^ θ ≤ (1 / 64 : ℝ) * M := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        have hM_split : M ^ (1 - θ) * M ^ θ = M := by
          rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
        have h1 := mul_le_mul_of_nonneg_right hM_pow
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (Real.rpow_nonneg (by linarith : 0 ≤ M) θ))
        calc 8 * ((1024 : ℝ) ^ θ * M ^ θ)
            = (512 * (1024 : ℝ) ^ θ) * ((1 / 64 : ℝ) * M ^ θ) := by ring
          _ ≤ M ^ (1 - θ) * ((1 / 64 : ℝ) * M ^ θ) := h1
          _ = (1 / 64 : ℝ) * (M ^ (1 - θ) * M ^ θ) := by ring
          _ = (1 / 64 : ℝ) * M := by rw [hM_split]
      have hC_nn : 0 ≤ C_θ := by
        dsimp [C_θ]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left 1 _))) θ)
      linarith
  -- Exponentiate (G s).re ≤ ‖G s‖ ≤ (1 / 64) * M + C_θ
  have hre_le : (G s).re ≤ (1 / 64 : ℝ) * M + C_θ :=
    (le_abs_self (G s).re).trans ((Complex.abs_re_le_norm (G s)).trans (hG_le_θ.trans hθ_linear))
  calc Real.exp ((G s).re)
      ≤ Real.exp ((1 / 64 : ℝ) * M + C_θ) := Real.exp_le_exp.mpr hre_le
    _ = Real.exp C_θ * Real.exp (M * ((1 : ℝ) / 64)) := by rw [add_comm, Real.exp_add]; ring_nf
    _ = Real.exp C_θ * U_arg ^ ((1 : ℝ) / 64) := by
          dsimp [M]; rw [← Real.rpow_def_of_pos (by linarith)]
    _ = (Real.exp C_θ * (30 : ℝ) ^ ((1 : ℝ) / 64)) *
          (N : ℝ) ^ ((1 : ℝ) / 64) * (1 + |t|) ^ ((1 : ℝ) / 64) := by
          dsimp [U_arg]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity)]
          ring
    _ ≤ C_L * (N : ℝ) ^ ((1 : ℝ) / 64) * (1 + |s.im|) ^ ((1 : ℝ) / 64) := by
          dsimp [t]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            (by positivity)

/-! ### Section 3c: Universal Trapezoid-Smoothed Perron Prefix Bound -/

/-- Exact Laplace–Fourier inversion formula for the ramp kernel:
for every `c : ℝ`,
`∫ w : ℝ, exp (c * (2 + 2 π i w)) / (2 + 2 π i w)^2 = max c 0`. -/
private theorem fourier_laplace_ramp (c : ℝ) :
    (∫ w : ℝ,
      Complex.exp ((c : ℂ) * (2 + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I)) /
        (2 + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I) ^ 2) =
      ((max c 0 : ℝ) : ℂ) := by
  let f₀ : ℝ → ℂ := fun v ↦ ((max v 0 : ℝ) : ℂ) * ((Real.exp (-2 * v) : ℝ) : ℂ)
  have hf₀_cont : Continuous f₀ := by dsimp [f₀]; fun_prop
  -- Elementary bound: v * exp(-2 v) ≤ (1 + v^2)⁻¹ for all v ≥ 0
  have hv_exp_le : ∀ v : ℝ, 0 ≤ v → v * Real.exp (-2 * v) ≤ (1 + v ^ 2)⁻¹ := by
    intro v hv
    have h1 : 1 + v / 2 ≤ Real.exp (v / 2) := by
      linarith [Real.add_one_le_exp (v / 2)]
    have hpow4 : (1 + v / 2) ^ 4 ≤ Real.exp (2 * v) := by
      calc (1 + v / 2) ^ 4 ≤ (Real.exp (v / 2)) ^ 4 :=
            pow_le_pow_left₀ (by linarith) h1 4
        _ = Real.exp (4 * (v / 2)) := (Real.exp_nat_mul (v / 2) 4).symm
        _ = Real.exp (2 * v) := by ring_nf
    have hpoly : v * (1 + v ^ 2) ≤ (1 + v / 2) ^ 4 := by
      have hdiff : (1 + v / 2) ^ 4 - v * (1 + v ^ 2) =
          1 + v + v ^ 2 * ((v - 4) ^ 2 + 8) / 16 := by ring
      have hnn : 0 ≤ v ^ 2 * ((v - 4) ^ 2 + 8) / 16 := by positivity
      linarith
    have hmul : v * (1 + v ^ 2) ≤ Real.exp (2 * v) := hpoly.trans hpow4
    rw [show -2 * v = -(2 * v) by ring, Real.exp_neg, inv_eq_one_div, mul_one_div,
      div_le_iff₀ (Real.exp_pos (2 * v)), inv_eq_one_div, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity : 0 < 1 + v ^ 2)]
    exact hmul
  have hf₀_norm_le : ∀ v : ℝ, ‖f₀ v‖ ≤ (1 + v ^ 2)⁻¹ := by
    intro v
    dsimp [f₀]
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_max_right v 0), Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hv : 0 ≤ v
    · rw [max_eq_left hv]; exact hv_exp_le v hv
    · rw [max_eq_right (le_of_not_ge hv), zero_mul]; positivity
  have hf₀_int : Integrable f₀ volume :=
    integrable_inv_one_add_sq.mono' hf₀_cont.aestronglyMeasurable
      (Eventually.of_forall hf₀_norm_le)
  -- Evaluate Fourier transform 𝓕 f₀ w = 1 / (2 + 2 π w I)^2
  let s₂ : ℝ → ℂ := fun w ↦ 2 + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I
  have hs₂_re : ∀ w : ℝ, (s₂ w).re = 2 := fun w ↦ by
    dsimp [s₂]; simp
  have hs₂_ne : ∀ w : ℝ, s₂ w ≠ 0 := fun w hw ↦ by
    have := hs₂_re w; rw [hw] at this; simp at this
  have h𝓕_eval : ∀ w : ℝ, FourierTransform.fourier f₀ w = 1 / (s₂ w) ^ 2 := by
    intro w
    rw [Real.fourier_eq]
    have hset : (∫ v : ℝ, Real.fourierChar (-inner ℝ v w) • f₀ v) =
        ∫ v in Set.Ioi (0 : ℝ), Real.fourierChar (-inner ℝ v w) • f₀ v := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_
      have hv0 : v ≤ 0 := not_lt.mp hv
      dsimp [f₀]
      rw [max_eq_right hv0]; simp
    rw [hset]
    have hcongr_Ioi : Set.EqOn
        (fun v : ℝ ↦ Real.fourierChar (-inner ℝ v w) • f₀ v)
        (fun v : ℝ ↦ (v : ℂ) * Complex.exp (-s₂ w * (v : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
      intro v (hv : 0 < v)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      dsimp [f₀, s₂]
      simp only [max_eq_left hv.le, Complex.ofReal_exp, RCLike.conj_to_real]
      push_cast
      rw [← mul_assoc, mul_right_comm _ (v : ℂ), ← Complex.exp_add, mul_comm _ (v : ℂ)]
      congr 2; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr_Ioi]
    let Φ : ℝ → ℂ := fun v ↦ -(((v : ℂ) / s₂ w + 1 / (s₂ w) ^ 2) * Complex.exp (-s₂ w * (v : ℂ)))
    have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
    have hΦ_deriv : ∀ v ∈ Set.Ioi (0 : ℝ),
        HasDerivAt Φ ((v : ℂ) * Complex.exp (-s₂ w * (v : ℂ))) v := by
      intro v _
      have hd1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) / s₂ w + 1 / (s₂ w) ^ 2) (1 / s₂ w) v := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).div_const (s₂ w)).add_const
          (1 / (s₂ w) ^ 2)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s₂ w * (x : ℂ)))
          (Complex.exp (-s₂ w * (v : ℂ)) * (-s₂ w)) v := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -s₂ w * (x : ℂ)) (-s₂ w) v := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-s₂ w)
        simpa [mul_comm] using hlin.cexp
      refine (hd1.mul hd2).neg.congr_deriv ?_
      have hne := hs₂_ne w
      field_simp [hne]; ring
    have hf'_int : IntegrableOn (fun v : ℝ ↦ (v : ℂ) * Complex.exp (-s₂ w * (v : ℂ)))
        (Set.Ioi (0 : ℝ)) volume := by
      have h1 : Integrable (fun v : ℝ ↦ Real.fourierChar (-inner ℝ v w) • f₀ v) volume := by
        refine hf₀_int.norm.mono' ?_ ?_
        · exact ((Real.continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg).smul hf₀_cont).aestronglyMeasurable
        · refine Eventually.of_forall fun v ↦ ?_
          rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      exact h1.integrableOn.congr_fun hcongr_Ioi measurableSet_Ioi
    have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_inv : Tendsto (fun v : ℝ ↦ (1 + v ^ 2)⁻¹) atTop (𝓝 0) := by
        refine Tendsto.inv_tendsto_atTop ?_
        exact Filter.tendsto_atTop_add_const_left _ 1
          (tendsto_pow_atTop (by decide : 2 ≠ 0))
      refine squeeze_zero_norm' ?_ hlim_inv
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      have hs_ge2 : (2 : ℝ) ≤ ‖s₂ w‖ := by
        have := Complex.abs_re_le_norm (s₂ w)
        rw [hs₂_re w] at this; norm_num at this; exact this
      have hexp_norm : ‖Complex.exp (-s₂ w * (v : ℂ))‖ = Real.exp (-2 * v) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, hs₂_re w]
      dsimp [Φ]
      rw [abs_of_nonneg (norm_nonneg _), norm_neg, norm_mul, hexp_norm]
      have hfrac_le : ‖(v : ℂ) / s₂ w + 1 / (s₂ w) ^ 2‖ ≤ v := by
        calc ‖(v : ℂ) / s₂ w + 1 / (s₂ w) ^ 2‖
            ≤ ‖(v : ℂ) / s₂ w‖ + ‖1 / (s₂ w) ^ 2‖ := norm_add_le _ _
          _ = v / ‖s₂ w‖ + 1 / ‖s₂ w‖ ^ 2 := by
              rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg (by linarith)]
          _ ≤ v / 2 + 1 / 4 := add_le_add
              (div_le_div_of_nonneg_left (by linarith) zero_lt_two hs_ge2)
              (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))
          _ ≤ v := by linarith
      calc ‖(v : ℂ) / s₂ w + 1 / (s₂ w) ^ 2‖ * Real.exp (-2 * v)
          ≤ v * Real.exp (-2 * v) := mul_le_mul_of_nonneg_right hfrac_le (Real.exp_pos _).le
        _ ≤ (1 + v ^ 2)⁻¹ := hv_exp_le v (by linarith)
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hΦ_cont.continuousWithinAt
      hΦ_deriv hf'_int hΦ_tend]
    dsimp [Φ]; simp
  have hs₂_sq_ge : ∀ w : ℝ, 1 + w ^ 2 ≤ ‖s₂ w‖ ^ 2 := by
    intro w
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hsim : (s₂ w).im = 2 * Real.pi * w := by dsimp [s₂]; simp
    rw [hs₂_re w, hsim]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h6 : 6 * |w| ≤ 2 * Real.pi * |w| := by nlinarith [abs_nonneg w]
    have h36 : (6 * |w|) ^ 2 ≤ (2 * Real.pi * |w|) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    rw [mul_pow, mul_pow, sq_abs] at h36
    nlinarith [sq_nonneg w]
  have h𝓕_int : Integrable (FourierTransform.fourier f₀) volume := by
    refine integrable_inv_one_add_sq.mono' ?_ ?_
    · have hcont : Continuous (fun w : ℝ ↦ 1 / (s₂ w) ^ 2) := by
        refine continuous_const.div ((by dsimp [s₂]; fun_prop : Continuous s₂).pow 2) ?_
        exact fun w ↦ pow_ne_zero 2 (hs₂_ne w)
      exact (hcont.congr fun w ↦ (h𝓕_eval w).symm).aestronglyMeasurable
    · refine Eventually.of_forall fun w ↦ ?_
      rw [h𝓕_eval w, norm_div, norm_one, norm_pow, one_div]
      exact inv_anti₀ (by positivity) (hs₂_sq_ge w)
  have hinv := congr_fun (hf₀_cont.fourierInv_fourier_eq hf₀_int h𝓕_int) c
  rw [Real.fourierInv_eq] at hinv
  -- Multiply both sides by exp(2 * c)
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp (2 * (c : ℂ)) * z) hinv
  rw [← MeasureTheory.integral_const_mul] at hmul
  have hlhs :
      (∫ w : ℝ, Complex.exp (2 * (c : ℂ)) *
        (Real.fourierChar (inner ℝ w c) • FourierTransform.fourier f₀ w)) =
      ∫ w : ℝ, Complex.exp ((c : ℂ) * s₂ w) / (s₂ w) ^ 2 := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [h𝓕_eval w, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.inner_apply]
    dsimp [s₂]
    push_cast
    rw [← mul_assoc, ← Complex.exp_add, mul_one_div]
    congr 2; ring
  have hrhs : Complex.exp (2 * (c : ℂ)) * f₀ c = ((max c 0 : ℝ) : ℂ) := by
    dsimp [f₀]
    rw [Complex.ofReal_exp]
    push_cast
    rw [mul_comm ((max c 0 : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add,
      show 2 * (c : ℂ) + -2 * (c : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul

set_option maxHeartbeats 600000 in
/-- **Universal Trapezoid-Smoothed Perron Prefix Bound**:
There exists an absolute constant `C_P > 0` such that for any arithmetic sequence `a : ℕ → ℂ`
with `‖a n‖ ≤ 1`, any `F : ℂ → ℂ` holomorphic on `{s : ℂ | 9 / 16 < s.re}` agreeing with
`LSeries a` on `{s : ℂ | 1 < s.re}`, any `B ≥ 1` bounding `‖F s‖ ≤ B · (1 + |s.im|)^{1/32}` across
`5 / 8 ≤ s.re ≤ 2`, and any `Y ≥ 1`,
`‖∑_{n=1}^Y a(n)‖ ≤ C_P · B · Y^{13/16}`. -/
theorem abs_prefix_sum_of_holomorphic_lseries_le :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ (a : ℕ → ℂ) (F : ℂ → ℂ) (B : ℝ) (Y : ℕ),
        (∀ n : ℕ, ‖a n‖ ≤ 1) →
        1 ≤ B →
        1 ≤ Y →
        DifferentiableOn ℂ F {s : ℂ | 9 / 16 < s.re} →
        (∀ s : ℂ, 1 < s.re → F s = LSeries a s) →
        (∀ s : ℂ, 5 / 8 ≤ s.re → s.re ≤ 2 →
          ‖F s‖ ≤ B * (1 + |s.im|) ^ ((1 : ℝ) / 32)) →
        ‖∑ n ∈ Finset.Icc 1 Y, a n‖ ≤ C_P * B * (Y : ℝ) ^ ((13 : ℝ) / 16) := by
  -- Integrability of the fixed decay profile w ↦ (1 + |w|)^{-63/32} on ℝ
  let wMaj : ℝ → ℝ := fun w ↦ (1 + |w|) ^ (-(63 : ℝ) / 32)
  have hwMaj_cont : Continuous wMaj := by
    refine Continuous.rpow_const (continuous_const.add continuous_abs) fun w ↦ .inl ?_
    linarith [abs_nonneg w]
  have hwMaj_nn : ∀ w : ℝ, 0 ≤ wMaj w := fun w ↦ by
    dsimp [wMaj]; exact Real.rpow_nonneg (by linarith [abs_nonneg w]) _
  have hwMaj_int : Integrable wMaj volume := by
    have hIoi : IntegrableOn wMaj (Set.Ioi 1) volume := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(63 : ℝ) / 32 < -1) zero_lt_one).mono'
        hwMaj_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
      rw [Real.norm_of_nonneg (hwMaj_nn w)]
      dsimp [wMaj]
      rw [abs_of_pos (lt_trans zero_lt_one hw),
        show -(63 : ℝ) / 32 = -((63 : ℝ) / 32) by ring,
        Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
    have hIic1 : IntegrableOn wMaj (Set.Icc (-1) 1) volume := hwMaj_cont.integrableOn_Icc
    have hIio : IntegrableOn wMaj (Set.Iio (-1)) volume := by
      have hcomp : IntegrableOn (fun w : ℝ ↦ wMaj (-w)) (Set.Iio (-1)) volume := by
        have h1 := hIoi.comp_neg
        simpa [Set.preimage] using h1
      exact hcomp.congr_fun (fun w _ ↦ by dsimp [wMaj]; rw [abs_neg]) measurableSet_Iio
    have hunion : (Set.Iio (-1) ∪ Set.Icc (-1) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
      rcases lt_or_ge w (-1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt w 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    rw [← MeasureTheory.integrableOn_univ, ← hunion]
    exact (hIio.union hIic1).union hIoi
  let I₀ : ℝ := ∫ w : ℝ, wMaj w
  have hI₀_nn : 0 ≤ I₀ := MeasureTheory.integral_nonneg hwMaj_nn
  refine ⟨2 + 64 * I₀, by linarith, ?_⟩
  intro a F B Y ha hB hY hF_diff hF_eq hF_bound
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY
  let δ : ℝ := min (1 / 2) ((Y : ℝ) ^ (-(3 : ℝ) / 16))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hY_pos _)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_rpow : δ ≤ (Y : ℝ) ^ (-(3 : ℝ) / 16) := min_le_right _ _
  have hδ_inv_le : δ⁻¹ ≤ 2 * (Y : ℝ) ^ ((3 : ℝ) / 16) := by
    dsimp only [δ]
    rcases min_cases (1 / 2 : ℝ) ((Y : ℝ) ^ (-(3 : ℝ) / 16)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; norm_num
      have : (1 : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 16) :=
        Real.one_le_rpow (by exact_mod_cast hY) (by norm_num)
      linarith
    · rw [hmin, show -(3 : ℝ) / 16 = -((3 : ℝ) / 16) by ring, Real.rpow_neg hY_pos.le, inv_inv]
      linarith [Real.rpow_pos_of_pos hY_pos ((3 : ℝ) / 16)]
  -- Smoothed trapezoid weight ψ(c) = (max(c + δ) 0 - max c 0) / δ
  let ψ : ℝ → ℝ := fun c ↦ (max (c + δ) 0 - max c 0) / δ
  have hψ_bounds : ∀ c : ℝ, 0 ≤ ψ c ∧ ψ c ≤ 1 := by
    intro c; dsimp [ψ]
    rw [div_nonneg_iff, div_le_one hδ_pos]
    refine ⟨.inl ⟨sub_nonneg.mpr (max_le_max_right 0 (by linarith)), hδ_pos.le⟩, ?_⟩
    rcases le_total 0 c with hc | hc
    · rw [max_eq_left (by linarith), max_eq_left hc]; linarith
    · rw [max_eq_right hc, sub_zero]; exact max_le (by linarith) hδ_pos.le
  have hψ_one : ∀ n : ℕ, 1 ≤ n → n ≤ Y → ψ (Real.log ((Y : ℝ) / n)) = 1 := by
    intro n hn1 hnY
    have hc_nn : 0 ≤ Real.log ((Y : ℝ) / n) :=
      Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hn1)).mpr (by exact_mod_cast hnY))
    dsimp [ψ]
    rw [max_eq_left (by linarith), max_eq_left hc_nn, add_sub_cancel_left, div_self hδ_pos.ne']
  have hexp_half_lt2 : Real.exp δ < 2 := by
    have hb := Real.exp_bound' hδ_pos.le (by linarith : δ ≤ 1) (n := 2) (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    nlinarith
  have hψ_zero_gt : ∀ n : ℕ, 2 * Y < n → ψ (Real.log ((Y : ℝ) / n)) = 0 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_lt : (Y : ℝ) / n < Real.exp (-δ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ hn_pos (Real.exp_pos δ)]
      have : 2 * (Y : ℝ) < (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hlog_lt : Real.log ((Y : ℝ) / n) < -δ :=
      (Real.log_lt_log (div_pos hY_pos hn_pos) hdiv_lt).trans_eq (Real.log_exp (-δ))
    dsimp [ψ]
    rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, zero_div]
  -- Step 1: Compare ∑_{n=1}^{2Y} a(n) ψ(log(Y/n)) with ∑_{n=1}^Y a(n)
  have hsmooth_diff :
      ‖(∑ n ∈ Finset.Icc 1 (2 * Y), a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)) -
        ∑ n ∈ Finset.Icc 1 Y, a n‖ ≤ 2 * δ * (Y : ℝ) := by
    have hsplit : Finset.Icc 1 (2 * Y) = Finset.Icc 1 Y ∪ Finset.Ioc Y (2 * Y) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y (2 * Y)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst : (∑ n ∈ Finset.Icc 1 Y, a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 Y, a n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
      rw [hψ_one n hn1 hnY, Complex.ofReal_one, mul_one]
    rw [hfirst, add_sub_cancel_left]
    -- Every nonzero term in Ioc Y (2 * Y) satisfies n ≤ Y + ⌊2 * δ * Y⌋₊
    have hexp_δ_le : Real.exp δ ≤ 1 + 2 * δ := by
      have hb := Real.exp_bound' hδ_pos.le (by linarith : δ ≤ 1) (n := 1) (by decide)
      rw [Finset.sum_range_one] at hb
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, mul_one] at hb
      linarith
    let K_δ : ℕ := ⌊2 * δ * (Y : ℝ)⌋₊
    have hzero_above : ∀ n ∈ Finset.Ioc Y (2 * Y),
        n ∉ Finset.Ioc Y (Y + K_δ) →
        a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ) = 0 := by
      intro n hn hnot
      have hnY : Y < n := (Finset.mem_Ioc.mp hn).1
      have hgt : Y + K_δ < n := by
        by_contra hle; exact hnot (Finset.mem_Ioc.mpr ⟨hnY, not_lt.mp hle⟩)
      have hn_real : (Y : ℝ) + 2 * δ * (Y : ℝ) < (n : ℝ) := by
        have hfl : 2 * δ * (Y : ℝ) < (K_δ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hnat : (Y : ℝ) + (K_δ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le : (Y : ℝ) / n ≤ Real.exp (-δ) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hn_pos (Real.exp_pos δ), one_mul]
        calc (Y : ℝ) * Real.exp δ ≤ (Y : ℝ) * (1 + 2 * δ) :=
              mul_le_mul_of_nonneg_left hexp_δ_le hY_pos.le
          _ = (Y : ℝ) + 2 * δ * (Y : ℝ) := by ring
          _ ≤ (n : ℝ) := hn_real.le
      have hlog_le : Real.log ((Y : ℝ) / n) ≤ -δ :=
        (Real.log_le_log (div_pos hY_pos hn_pos) hdiv_le).trans_eq (Real.log_exp (-δ))
      have hψ0 : ψ (Real.log ((Y : ℝ) / n)) = 0 := by
        dsimp [ψ]; rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, zero_div]
      rw [hψ0, Complex.ofReal_zero, mul_zero]
    have hsum_sub :
        (∑ n ∈ Finset.Ioc Y (2 * Y), a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)) =
        ∑ n ∈ (Finset.Ioc Y (2 * Y)).filter (fun n ↦ n ∈ Finset.Ioc Y (Y + K_δ)),
          a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc Y (2 * Y))
        (fun n ↦ n ∈ Finset.Ioc Y (Y + K_δ))]
      have h0 : (∑ n ∈ (Finset.Ioc Y (2 * Y)).filter (fun n ↦ n ∉ Finset.Ioc Y (Y + K_δ)),
          a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ hzero_above n (Finset.mem_filter.mp hn).1
          (Finset.mem_filter.mp hn).2
      rw [h0, add_zero]
    rw [hsum_sub]
    calc ‖∑ n ∈ (Finset.Ioc Y (2 * Y)).filter (fun n ↦ n ∈ Finset.Ioc Y (Y + K_δ)),
            a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ (Finset.Ioc Y (2 * Y)).filter (fun n ↦ n ∈ Finset.Ioc Y (Y + K_δ)),
            ‖a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (Finset.Ioc Y (2 * Y)).filter (fun n ↦ n ∈ Finset.Ioc Y (Y + K_δ)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hψ_bounds _).1]
          calc ‖a n‖ * ψ (Real.log ((Y : ℝ) / n))
              ≤ 1 * 1 := mul_le_mul (ha n) (hψ_bounds _).2 (hψ_bounds _).1 zero_le_one
            _ = 1 := mul_one 1
      _ ≤ ∑ _n ∈ Finset.Ioc Y (Y + K_δ), (1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ zero_le_one)
          intro n hn; exact (Finset.mem_filter.mp hn).2
      _ = (K_δ : ℝ) := by simp
      _ ≤ 2 * δ * (Y : ℝ) := Nat.floor_le (by positivity)
  -- Step 2: Express ∑_{n=1}^{2Y} a(n) ψ(log(Y/n)) as the Re s = 2 Perron integral
  let kerP : ℂ → ℂ := fun s ↦
    (Y : ℂ) ^ s * ((Complex.exp ((δ : ℂ) * s) - 1) / ((δ : ℂ) * s ^ 2))
  let s₂ : ℝ → ℂ := fun w ↦ 2 + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I
  let s₅ : ℝ → ℂ := fun w ↦ (5 / 8 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I
  have hs₂_re : ∀ w : ℝ, (s₂ w).re = 2 := fun w ↦ by dsimp [s₂]; simp
  have hs₅_re : ∀ w : ℝ, (s₅ w).re = 5 / 8 := fun w ↦ by dsimp [s₅]; simp
  have hs₂_sq_ge : ∀ w : ℝ, 1 + w ^ 2 ≤ ‖s₂ w‖ ^ 2 := by
    intro w
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hsim : (s₂ w).im = 2 * Real.pi * w := by dsimp [s₂]; simp
    rw [hs₂_re w, hsim]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h6 : 6 * |w| ≤ 2 * Real.pi * |w| := by nlinarith [abs_nonneg w]
    have h36 : (6 * |w|) ^ 2 ≤ (2 * Real.pi * |w|) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    rw [mul_pow, mul_pow, sq_abs] at h36
    nlinarith [sq_nonneg w]
  have hkerP_s₂_le : ∀ w : ℝ, ‖kerP (s₂ w)‖ ≤ 4 * (Y : ℝ) ^ 2 * δ⁻¹ * (1 + w ^ 2)⁻¹ := by
    intro w
    dsimp [kerP]
    rw [norm_mul, norm_div, norm_mul, norm_pow,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hs₂_re w,
      Real.rpow_ofNat, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hexp_le4 : ‖Complex.exp ((δ : ℂ) * s₂ w) - 1‖ ≤ 4 := by
      calc ‖Complex.exp ((δ : ℂ) * s₂ w) - 1‖
          ≤ ‖Complex.exp ((δ : ℂ) * s₂ w)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp (2 * δ) + 1 := by
            rw [Complex.norm_exp, norm_one]; congr 2
            simp [Complex.mul_re, hs₂_re w]; ring
        _ ≤ Real.exp 1 + 1 := by gcongr; linarith
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9.le]
    calc (Y : ℝ) ^ 2 * (‖Complex.exp ((δ : ℂ) * s₂ w) - 1‖ / (δ * ‖s₂ w‖ ^ 2))
        ≤ (Y : ℝ) ^ 2 * (4 / (δ * (1 + w ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖Complex.exp ((δ : ℂ) * s₂ w) - 1‖ / (δ * ‖s₂ w‖ ^ 2)
              ≤ 4 / (δ * ‖s₂ w‖ ^ 2) :=
                div_le_div_of_nonneg_right hexp_le4 (by positivity)
            _ ≤ 4 / (δ * (1 + w ^ 2)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_mul_of_nonneg_left (hs₂_sq_ge w) hδ_pos.le)
      _ = 4 * (Y : ℝ) ^ 2 * δ⁻¹ * (1 + w ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
  have hterm_int_s₂ : ∀ n : ℕ,
      Integrable (fun w : ℝ ↦ LSeries.term a (s₂ w) n * kerP (s₂ w)) volume ∧
        (∫ w : ℝ, LSeries.term a (s₂ w) n * kerP (s₂ w)) =
          if n = 0 then 0 else a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ) := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · simp [LSeries.term_zero]
    · have hn0 : n ≠ 0 := hn_pos.ne'
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      let c_n : ℝ := Real.log ((Y : ℝ) / n)
      have hrew : ∀ w : ℝ, LSeries.term a (s₂ w) n * kerP (s₂ w) =
          (a n / (δ : ℂ)) *
            (Complex.exp (((c_n + δ : ℝ) : ℂ) * s₂ w) / (s₂ w) ^ 2 -
              Complex.exp ((c_n : ℂ) * s₂ w) / (s₂ w) ^ 2) := by
        intro w
        rw [LSeries.term_of_ne_zero hn0]
        dsimp [kerP, c_n]
        have hY_c : (Y : ℂ) ^ (s₂ w) = Complex.exp (↑(Real.log (Y : ℝ)) * s₂ w) := by
          rw [← Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY_pos.ne'),
            ← Complex.ofReal_log hY_pos.le]
        have hn_c : (n : ℂ) ^ (s₂ w) = Complex.exp (↑(Real.log (n : ℝ)) * s₂ w) := by
          rw [← Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_rpos.ne'),
            ← Complex.ofReal_log hn_rpos.le]
        rw [Complex.ofReal_add, hY_c, hn_c, Real.log_div hY_pos.ne' hn_rpos.ne',
          Complex.ofReal_sub,
          div_eq_mul_inv (a n), ← Complex.exp_neg,
          show -(↑(Real.log (n : ℝ)) * s₂ w) = -(↑(Real.log (n : ℝ))) * s₂ w by ring]
        have hexp1 : Complex.exp ((↑(Real.log (Y : ℝ)) - ↑(Real.log (n : ℝ)) + (δ : ℂ)) * s₂ w) =
            Complex.exp (-(↑(Real.log (n : ℝ))) * s₂ w) *
              Complex.exp (↑(Real.log (Y : ℝ)) * s₂ w) *
              Complex.exp ((δ : ℂ) * s₂ w) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        have hexp2 : Complex.exp ((↑(Real.log (Y : ℝ)) - ↑(Real.log (n : ℝ))) * s₂ w) =
            Complex.exp (-(↑(Real.log (n : ℝ))) * s₂ w) *
              Complex.exp (↑(Real.log (Y : ℝ)) * s₂ w) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp1, hexp2]
        have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
        field_simp [hδ_ne]
      have hcont_n : Continuous (fun w : ℝ ↦ LSeries.term a (s₂ w) n * kerP (s₂ w)) := by
        have h1 : Continuous (fun w : ℝ ↦
            (a n / (δ : ℂ)) *
              (Complex.exp (((c_n + δ : ℝ) : ℂ) * s₂ w) / (s₂ w) ^ 2 -
                Complex.exp ((c_n : ℂ) * s₂ w) / (s₂ w) ^ 2)) := by
          have hs_c : Continuous s₂ := by dsimp [s₂]; fun_prop
          have hs_ne : ∀ w : ℝ, (s₂ w) ^ 2 ≠ 0 := fun w ↦ pow_ne_zero 2 (by
            intro h0; have := hs₂_re w; rw [h0] at this; simp at this)
          refine continuous_const.mul (Continuous.sub ?_ ?_)
          · exact (Complex.continuous_exp.comp (continuous_const.mul hs_c)).div (hs_c.pow 2) hs_ne
          · exact (Complex.continuous_exp.comp (continuous_const.mul hs_c)).div (hs_c.pow 2) hs_ne
        exact h1.congr fun w ↦ (hrew w).symm
      have hint_n : Integrable (fun w : ℝ ↦ LSeries.term a (s₂ w) n * kerP (s₂ w)) volume := by
        refine (integrable_inv_one_add_sq.const_mul (4 * (Y : ℝ) ^ 2 * δ⁻¹)).mono'
          hcont_n.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
        rw [norm_mul]
        have hlt1 : ‖LSeries.term a (s₂ w) n‖ ≤ 1 := by
          rw [LSeries.term_of_ne_zero hn0, norm_div, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_rpos, hs₂_re w]
          exact div_le_one_of_le₀
            ((ha n).trans (by exact_mod_cast Nat.one_le_pow 2 n hn_pos))
            (by positivity)
        calc ‖LSeries.term a (s₂ w) n‖ * ‖kerP (s₂ w)‖
            ≤ 1 * (4 * (Y : ℝ) ^ 2 * δ⁻¹ * (1 + w ^ 2)⁻¹) :=
              mul_le_mul hlt1 (hkerP_s₂_le w) (norm_nonneg _) zero_le_one
          _ = (4 * (Y : ℝ) ^ 2 * δ⁻¹) * (1 + w ^ 2)⁻¹ := by ring
      refine ⟨hint_n, ?_⟩
      simp only [hn0, ↓reduceIte]
      have hint_exp : ∀ c : ℝ,
          Integrable (fun w : ℝ ↦ Complex.exp ((c : ℂ) * s₂ w) / (s₂ w) ^ 2) volume := by
        intro c
        have hs_c : Continuous s₂ := by dsimp [s₂]; fun_prop
        have hs_ne : ∀ w : ℝ, (s₂ w) ^ 2 ≠ 0 := fun w ↦ pow_ne_zero 2 (by
          intro h0; have := hs₂_re w; rw [h0] at this; simp at this)
        refine (integrable_inv_one_add_sq.const_mul (Real.exp (2 * c))).mono'
          ((Complex.continuous_exp.comp (continuous_const.mul hs_c)).div
            (hs_c.pow 2) hs_ne).aestronglyMeasurable
          (Eventually.of_forall fun w ↦ ?_)
        rw [norm_div, Complex.norm_exp, norm_pow]
        have hre : ((c : ℂ) * s₂ w).re = 2 * c := by
          simp [Complex.mul_re, hs₂_re w]; ring
        rw [hre, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hs₂_sq_ge w))
          (Real.exp_pos _).le
      have hcongr_int : (∫ w : ℝ, LSeries.term a (s₂ w) n * kerP (s₂ w)) =
          (a n / (δ : ℂ)) *
            ((∫ w : ℝ, Complex.exp (((c_n + δ : ℝ) : ℂ) * s₂ w) / (s₂ w) ^ 2) -
              ∫ w : ℝ, Complex.exp ((c_n : ℂ) * s₂ w) / (s₂ w) ^ 2) := by
        rw [MeasureTheory.integral_congr_ae (Eventually.of_forall hrew),
          MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub (hint_exp (c_n + δ)) (hint_exp c_n)]
      rw [hcongr_int, fourier_laplace_ramp (c_n + δ), fourier_laplace_ramp c_n]
      dsimp [ψ, c_n]
      have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
      push_cast; field_simp [hδ_ne]
  -- Dominated convergence for partial sums ∑_{n < M} LSeries.term a (s₂ w) n * kerP (s₂ w)
  have hsum_L2 : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 : ℝ))) := by
    refine (Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).congr fun n ↦ ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.cast_zero, ↓reduceIte]; exact Real.zero_rpow (by norm_num)
    · simp [hn.ne']
  let S₂_tot : ℝ := ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 : ℝ)))
  have hperron_line2 :
      (∑ n ∈ Finset.Icc 1 (2 * Y), a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)) =
        ∫ w : ℝ, F (s₂ w) * kerP (s₂ w) := by
    let partF : ℕ → ℝ → ℂ := fun M w ↦
      (∑ n ∈ Finset.range M, LSeries.term a (s₂ w) n) * kerP (s₂ w)
    let maj : ℝ → ℝ := fun w ↦ (S₂_tot * (4 * (Y : ℝ) ^ 2 * δ⁻¹)) * (1 + w ^ 2)⁻¹
    have htend_int : Tendsto (fun M : ℕ ↦ ∫ w : ℝ, partF M w) atTop
        (𝓝 (∫ w : ℝ, F (s₂ w) * kerP (s₂ w))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence maj ?_ ?_ ?_ ?_
      · intro M
        have hsum_eq : partF M = fun w ↦ ∑ n ∈ Finset.range M, LSeries.term a (s₂ w) n * kerP (s₂ w) := by
          ext w; dsimp [partF]; rw [Finset.sum_mul]
        rw [hsum_eq]
        exact Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hterm_int_s₂ n).1.aestronglyMeasurable
      · exact integrable_inv_one_add_sq.const_mul _
      · intro M
        refine Eventually.of_forall fun w ↦ ?_
        dsimp [partF, maj]
        rw [norm_mul]
        have hpart_le : ‖∑ n ∈ Finset.range M, LSeries.term a (s₂ w) n‖ ≤ S₂_tot := by
          calc ‖∑ n ∈ Finset.range M, LSeries.term a (s₂ w) n‖
              ≤ ∑ n ∈ Finset.range M, ‖LSeries.term a (s₂ w) n‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.range M, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 : ℝ))) := by
                refine Finset.sum_le_sum fun n _ ↦ ?_
                rcases n.eq_zero_or_pos with rfl | hn
                · simp
                · simp only [hn.ne', ↓reduceIte, LSeries.term_of_ne_zero hn.ne', norm_div,
                    ← Complex.ofReal_natCast,
                    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn), hs₂_re w,
                    Real.rpow_neg (Nat.cast_nonneg n)]
                  rw [div_eq_mul_inv]
                  exact mul_le_of_le_one_left (by positivity) (ha n)
            _ ≤ S₂_tot := hsum_L2.sum_le_tsum (Finset.range M) (fun n _ ↦ by split_ifs <;> positivity)
        calc ‖∑ n ∈ Finset.range M, LSeries.term a (s₂ w) n‖ * ‖kerP (s₂ w)‖
            ≤ S₂_tot * (4 * (Y : ℝ) ^ 2 * δ⁻¹ * (1 + w ^ 2)⁻¹) :=
              mul_le_mul hpart_le (hkerP_s₂_le w) (norm_nonneg _)
                (tsum_nonneg fun n ↦ by split_ifs <;> positivity)
          _ = S₂_tot * (4 * (Y : ℝ) ^ 2 * δ⁻¹) * (1 + w ^ 2)⁻¹ := by ring
      · refine Eventually.of_forall fun w ↦ ?_
        have hLs : LSeriesSummable a (s₂ w) :=
          LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ ha n)
            (by rw [hs₂_re w]; norm_num)
        rw [hF_eq (s₂ w) (by rw [hs₂_re w]; norm_num)]
        exact hLs.hasSum.tendsto_sum_nat.mul_const (kerP (s₂ w))
    -- For M > 2 * Y, ∫ partF M w equals the constant target sum ∑_{n=1}^{2Y} a(n) ψ(...)
    have hev_const : ∀ᶠ M : ℕ in atTop,
        (∫ w : ℝ, partF M w) =
          ∑ n ∈ Finset.Icc 1 (2 * Y), a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ) := by
      filter_upwards [eventually_gt_atTop (2 * Y + 1)] with M hM
      have hsum_eq : (fun w ↦ partF M w) =
          fun w ↦ ∑ n ∈ Finset.range M, LSeries.term a (s₂ w) n * kerP (s₂ w) := by
        ext w; dsimp [partF]; rw [Finset.sum_mul]
      rw [hsum_eq, integral_finsetSum _ fun n _ ↦ (hterm_int_s₂ n).1]
      have heval : (∑ n ∈ Finset.range M, ∫ w : ℝ, LSeries.term a (s₂ w) n * kerP (s₂ w)) =
          ∑ n ∈ Finset.range M,
            (if n = 0 then 0 else a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun n _ ↦ (hterm_int_s₂ n).2
      rw [heval]
      have hsplitM : Finset.range M =
          {0} ∪ Finset.Icc 1 (2 * Y) ∪ Finset.Ico (2 * Y + 1) M := by
        ext n
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Icc, Finset.mem_Ico]
        omega
      have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 (2 * Y)) := by
        simp [Finset.mem_Icc]
      have hd2 : Disjoint ({0} ∪ Finset.Icc 1 (2 * Y)) (Finset.Ico (2 * Y + 1) M) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at h1
        have := (Finset.mem_Ico.mp h2).1
        rcases h1 with rfl | ⟨_, _⟩ <;> omega
      rw [hsplitM, Finset.sum_union hd2, Finset.sum_union hd1]
      have hz0 : (∑ n ∈ ({0} : Finset ℕ),
          (if n = 0 then (0 : ℂ) else a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ))) = 0 := by simp
      have hz_tail : (∑ n ∈ Finset.Ico (2 * Y + 1) M,
          (if n = 0 then (0 : ℂ) else a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ))) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hn_gt : 2 * Y < n := by have := (Finset.mem_Ico.mp hn).1; omega
        have hn0 : n ≠ 0 := by omega
        simp [hn0, hψ_zero_gt n hn_gt]
      rw [hz0, zero_add, hz_tail, add_zero]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [hn0]
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr' (hev_const.mono fun M h ↦ h.symm)) htend_int
  -- Step 3: Shift the vertical integral from Re s = 2 to Re s = 5/8 via Cauchy–Goursat
  let Φ_P : ℂ → ℂ := fun s ↦ F s * kerP s
  have hΦ_diff : DifferentiableOn ℂ Φ_P {s : ℂ | 9 / 16 < s.re} := by
    intro s hs
    have hs_re : 9 / 16 < s.re := hs
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; norm_num at hs_re
    have hU : IsOpen {z : ℂ | 9 / 16 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hF_da : DifferentiableAt ℂ F s := hF_diff.differentiableAt (hU.mem_nhds hs)
    have hY_c0 : (Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hker_da : DifferentiableAt ℂ kerP s := by
      dsimp [kerP]
      refine (differentiableAt_id.const_cpow (.inl hY_c0)).mul ?_
      refine ((differentiableAt_id.const_mul (δ : ℂ)).cexp.sub (differentiableAt_const 1)).div
        ((differentiableAt_id.pow 2).const_mul (δ : ℂ)) ?_
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') (pow_ne_zero 2 hs_ne0)
    exact (hF_da.mul hker_da).differentiableWithinAt
  -- Bound ‖Φ_P (s₅ w)‖ on Re s = 5/8
  have hΦ_s₅_le : ∀ w : ℝ,
      ‖Φ_P (s₅ w)‖ ≤ (32 * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8)) * wMaj w := by
    intro w
    dsimp [Φ_P, kerP]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hs₅_re w,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hsim : (s₅ w).im = 2 * Real.pi * w := by dsimp [s₅]; simp
    have hF_le : ‖F (s₅ w)‖ ≤ B * (1 + |2 * Real.pi * w|) ^ ((1 : ℝ) / 32) := by
      simpa [hsim] using hF_bound (s₅ w) (by rw [hs₅_re w]) (by rw [hs₅_re w]; norm_num)
    have hexp_le4 : ‖Complex.exp ((δ : ℂ) * s₅ w) - 1‖ ≤ 4 := by
      calc ‖Complex.exp ((δ : ℂ) * s₅ w) - 1‖
          ≤ ‖Complex.exp ((δ : ℂ) * s₅ w)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp (5 / 8 * δ) + 1 := by
            rw [Complex.norm_exp, norm_one]; congr 2
            simp [Complex.mul_re, hs₅_re w]; ring
        _ ≤ Real.exp 1 + 1 := by gcongr; linarith
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9.le]
    -- Quadratic lower bound (5/8)^2 + y^2 ≥ (1/8) * (1 + |y|)^2
    have hs₅_sq_ge : (1 / 8 : ℝ) * (1 + |2 * Real.pi * w|) ^ 2 ≤ ‖s₅ w‖ ^ 2 := by
      have hnorm_eq : ‖s₅ w‖ ^ 2 = (5 / 8 : ℝ) ^ 2 + (2 * Real.pi * w) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hs₅_re w, hsim]; ring
      rw [hnorm_eq]
      set y : ℝ := |2 * Real.pi * w|
      have hy_sq : y ^ 2 = (2 * Real.pi * w) ^ 2 := sq_abs _
      rw [← hy_sq]
      have hdiff_pos : (5 / 8 : ℝ) ^ 2 + y ^ 2 - (1 / 8 : ℝ) * (1 + y) ^ 2 =
          (7 / 8 : ℝ) * (y - 1 / 7) ^ 2 + 111 / 448 := by ring
      nlinarith [sq_nonneg (y - 1 / 7)]
    have hratio :
        (1 + |2 * Real.pi * w|) ^ ((1 : ℝ) / 32) / ‖s₅ w‖ ^ 2 ≤ 8 * wMaj w := by
      have h1 : 1 + |w| ≤ 1 + |2 * Real.pi * w| := by
        rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
        have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [abs_nonneg w]
      calc (1 + |2 * Real.pi * w|) ^ ((1 : ℝ) / 32) / ‖s₅ w‖ ^ 2
          ≤ (1 + |2 * Real.pi * w|) ^ ((1 : ℝ) / 32) /
              ((1 / 8 : ℝ) * (1 + |2 * Real.pi * w|) ^ 2) :=
            div_le_div_of_nonneg_left
              (Real.rpow_nonneg (by positivity) _)
              (by positivity) hs₅_sq_ge
        _ = 8 * ((1 + |2 * Real.pi * w|) ^ ((1 : ℝ) / 32) *
              ((1 + |2 * Real.pi * w|) ^ (-(2 : ℝ)))) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
            field_simp
        _ = 8 * (1 + |2 * Real.pi * w|) ^ (-(63 : ℝ) / 32) := by
            rw [← Real.rpow_add (by positivity)]
            norm_num
        _ ≤ 8 * wMaj w := by
            dsimp [wMaj]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [show -(63 : ℝ) / 32 = -((63 : ℝ) / 32) by ring,
              Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
    calc ‖F (s₅ w)‖ * ((Y : ℝ) ^ ((5 : ℝ) / 8) *
          (‖Complex.exp ((δ : ℂ) * s₅ w) - 1‖ / (δ * ‖s₅ w‖ ^ 2)))
        ≤ (B * (1 + |2 * Real.pi * w|) ^ ((1 : ℝ) / 32)) *
            ((Y : ℝ) ^ ((5 : ℝ) / 8) * (4 / (δ * ‖s₅ w‖ ^ 2))) := by
          refine mul_le_mul hF_le ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hexp_le4 (by positivity)) (by positivity)
      _ = (4 * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8)) *
            ((1 + |2 * Real.pi * w|) ^ ((1 : ℝ) / 32) / ‖s₅ w‖ ^ 2) := by
          field_simp
      _ ≤ (4 * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8)) * (8 * wMaj w) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (32 * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8)) * wMaj w := by ring
  have hΦ_s₂_int : Integrable (fun w : ℝ ↦ Φ_P (s₂ w)) volume := by
    have hcont : Continuous (fun w : ℝ ↦ Φ_P (s₂ w)) :=
      hΦ_diff.continuousOn.comp_continuous (by dsimp [s₂]; fun_prop) fun w ↦ by
        change (9 : ℝ) / 16 < (s₂ w).re; rw [hs₂_re w]; norm_num
    refine (integrable_inv_one_add_sq.const_mul
      (S₂_tot * (4 * (Y : ℝ) ^ 2 * δ⁻¹))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    dsimp [Φ_P]
    rw [norm_mul, hF_eq (s₂ w) (by rw [hs₂_re w]; norm_num)]
    have hLs_le : ‖LSeries a (s₂ w)‖ ≤ S₂_tot := by
      have hLs : LSeriesSummable a (s₂ w) :=
        LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ ha n)
          (by rw [hs₂_re w]; norm_num)
      calc ‖∑' n : ℕ, LSeries.term a (s₂ w) n‖
          ≤ ∑' n : ℕ, ‖LSeries.term a (s₂ w) n‖ := norm_tsum_le_tsum_norm hLs.norm
        _ ≤ S₂_tot := hLs.norm.tsum_le_tsum (fun n ↦ by
            rcases n.eq_zero_or_pos with rfl | hn
            · simp
            · simp only [hn.ne', ↓reduceIte, LSeries.term_of_ne_zero hn.ne', norm_div,
                ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn), hs₂_re w,
                Real.rpow_neg (Nat.cast_nonneg n)]
              rw [div_eq_mul_inv]
              exact mul_le_of_le_one_left (by positivity) (ha n)) hsum_L2
    calc ‖LSeries a (s₂ w)‖ * ‖kerP (s₂ w)‖
        ≤ S₂_tot * (4 * (Y : ℝ) ^ 2 * δ⁻¹ * (1 + w ^ 2)⁻¹) :=
          mul_le_mul hLs_le (hkerP_s₂_le w) (norm_nonneg _)
            (tsum_nonneg fun n ↦ by split_ifs <;> positivity)
      _ = S₂_tot * (4 * (Y : ℝ) ^ 2 * δ⁻¹) * (1 + w ^ 2)⁻¹ := by ring
  have hΦ_s₅_int : Integrable (fun w : ℝ ↦ Φ_P (s₅ w)) volume := by
    have hcont : Continuous (fun w : ℝ ↦ Φ_P (s₅ w)) :=
      hΦ_diff.continuousOn.comp_continuous (by dsimp [s₅]; fun_prop) fun w ↦ by
        change (9 : ℝ) / 16 < (s₅ w).re; rw [hs₅_re w]; norm_num
    exact (hwMaj_int.const_mul (32 * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall hΦ_s₅_le)
  -- Helper: intervalIntegral on [-(T+1), T+1] converges to integral over ℝ
  have hlim_interval : ∀ {g : ℝ → ℂ}, Integrable g volume →
      Tendsto (fun T : ℕ ↦ ∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), g w)
        atTop (𝓝 (∫ w : ℝ, g w)) := by
    intro g hg
    have hrew_ind : ∀ T : ℕ,
        (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), g w) =
          ∫ w : ℝ, Set.indicator (Set.Ioc (-((T + 1 : ℕ) : ℝ)) ((T + 1 : ℕ) : ℝ)) g w := by
      intro T
      have hle_T : -((T + 1 : ℕ) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := Nat.cast_nonneg (T + 1)
        linarith
      rw [intervalIntegral.integral_of_le hle_T,
        MeasureTheory.integral_indicator measurableSet_Ioc]
    simp_rw [hrew_ind]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun w ↦ ‖g w‖)
      (fun T ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
      hg.norm
      (fun T ↦ Eventually.of_forall fun w ↦ norm_indicator_le_norm_self _ _)
      (Eventually.of_forall fun w ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌊|w|⌋₊] with T hT
    have hw_lt : |w| < ((T + 1 : ℕ) : ℝ) := by
      have h1 : |w| < (⌊|w|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |w|
      have hnat : ⌊|w|⌋₊ + 1 ≤ T + 1 := by omega
      have h2 : ((⌊|w|⌋₊ + 1 : ℕ) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have h3 : (⌊|w|⌋₊ : ℝ) + 1 = ((⌊|w|⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
      linarith
    have hw_mem : w ∈ Set.Ioc (-((T + 1 : ℕ) : ℝ)) ((T + 1 : ℕ) : ℝ) :=
      ⟨by linarith [(abs_lt.mp hw_lt).1], (abs_lt.mp hw_lt).2.le⟩
    exact (Set.indicator_of_mem hw_mem g).symm
  -- Horizontal contour bound on [5/8, 2] at height ± 2 π (T + 1)
  have hhoriz_le : ∀ (T : ℕ) (sgn : ℝ), |sgn| = 1 →
      ‖∫ x in (5 / 8 : ℝ)..2,
        Φ_P ((x : ℂ) + ((sgn * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤
        (16 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by
    intro T sgn hsgn
    let H_T : ℝ := 2 * Real.pi * ((T + 1 : ℕ) : ℝ)
    have hT1_ge1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
    have hHT_ge6 : 6 * ((T + 1 : ℕ) : ℝ) ≤ H_T := by
      dsimp [H_T]; nlinarith [Real.pi_gt_three]
    have hHT_pos : 0 < H_T := by linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        (8 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32)) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      let z : ℂ := (x : ℂ) + ((sgn * H_T : ℝ) : ℂ) * Complex.I
      have hz_re : z.re = x := by dsimp [z]; simp
      have hz_im : |z.im| = H_T := by
        dsimp [z]; simp [abs_mul, hsgn, abs_of_pos hHT_pos]
      have hz_norm_ge : H_T ≤ ‖z‖ := by
        calc H_T = |z.im| := hz_im.symm
          _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hF_z : ‖F z‖ ≤ B * (2 * H_T) ^ ((1 : ℝ) / 32) := by
        calc ‖F z‖ ≤ B * (1 + |z.im|) ^ ((1 : ℝ) / 32) :=
              hF_bound z (by rw [hz_re]; exact hx.1.le) (by rw [hz_re]; exact hx.2)
          _ ≤ B * (2 * H_T) ^ ((1 : ℝ) / 32) := by
              rw [hz_im]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by positivity)
      have hY_z : ‖(Y : ℂ) ^ z‖ ≤ (Y : ℝ) ^ 2 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hz_re,
          ← Real.rpow_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) hx.2
      have hexp_z : ‖Complex.exp ((δ : ℂ) * z) - 1‖ ≤ 4 := by
        calc ‖Complex.exp ((δ : ℂ) * z) - 1‖
            ≤ ‖Complex.exp ((δ : ℂ) * z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = Real.exp (δ * x) + 1 := by
              rw [Complex.norm_exp, norm_one]; congr 2
              simp [Complex.mul_re, hz_re]
          _ ≤ Real.exp 1 + 1 := by
              gcongr; nlinarith [hx.2]
          _ ≤ 4 := by linarith [Real.exp_one_lt_d9.le]
      dsimp [Φ_P, kerP]
      change ‖F z * ((Y : ℂ) ^ z * ((Complex.exp ((δ : ℂ) * z) - 1) / ((δ : ℂ) * z ^ 2)))‖ ≤ _
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]
      have hHT_rpow : (2 * H_T) ^ ((1 : ℝ) / 32) / H_T ^ 2 ≤
          2 * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by
        have h2le : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ 2 := by
          calc (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc (2 * H_T) ^ ((1 : ℝ) / 32) / H_T ^ 2
            = (2 : ℝ) ^ ((1 : ℝ) / 32) * (H_T ^ ((1 : ℝ) / 32) * H_T ^ (-(2 : ℝ))) := by
              rw [Real.mul_rpow zero_le_two hHT_pos.le, Real.rpow_neg hHT_pos.le, Real.rpow_ofNat]
              ring
          _ = (2 : ℝ) ^ ((1 : ℝ) / 32) * H_T ^ (-(63 : ℝ) / 32) := by
              rw [← Real.rpow_add hHT_pos]; norm_num
          _ ≤ 2 * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by
              refine mul_le_mul h2le ?_ (by positivity) zero_le_two
              rw [show -(63 : ℝ) / 32 = -((63 : ℝ) / 32) by ring,
                Real.rpow_neg hHT_pos.le, Real.rpow_neg (by positivity)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      have hz_sq : H_T ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hHT_pos.le hz_norm_ge 2
      calc ‖F z‖ * (‖(Y : ℂ) ^ z‖ * (‖Complex.exp ((δ : ℂ) * z) - 1‖ / (δ * ‖z‖ ^ 2)))
          ≤ (B * (2 * H_T) ^ ((1 : ℝ) / 32)) *
              ((Y : ℝ) ^ 2 * (4 / (δ * H_T ^ 2))) := by
            refine mul_le_mul hF_z ?_ (by positivity) (by positivity)
            refine mul_le_mul hY_z ?_ (by positivity) (by positivity)
            calc ‖Complex.exp ((δ : ℂ) * z) - 1‖ / (δ * ‖z‖ ^ 2)
                ≤ 4 / (δ * ‖z‖ ^ 2) := div_le_div_of_nonneg_right hexp_z (by positivity)
              _ ≤ 4 / (δ * H_T ^ 2) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity)
                    (mul_le_mul_of_nonneg_left hz_sq hδ_pos.le)
        _ = (4 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((2 * H_T) ^ ((1 : ℝ) / 32) / H_T ^ 2) := by
            field_simp
        _ ≤ (4 * B * (Y : ℝ) ^ 2 * δ⁻¹) * (2 * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_left hHT_rpow (by positivity)
        _ = (8 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by ring
    · have hlen : |(2 : ℝ) - 5 / 8| ≤ 2 := by norm_num
      have hnn : 0 ≤ (8 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by
        positivity
      nlinarith
  -- Apply Cauchy–Goursat on [5/8, 2] × [-2 π (T+1), 2 π (T+1)] and pass to T → ∞
  have hshift_eq : (∫ w : ℝ, Φ_P (s₂ w)) = ∫ w : ℝ, Φ_P (s₅ w) := by
    have hrect_T : ∀ T : ℕ,
        (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₂ w)) -
          (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₅ w)) =
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
          ((∫ x in (5 / 8 : ℝ)..2,
              Φ_P ((x : ℂ) + ((1 * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)) -
            (∫ x in (5 / 8 : ℝ)..2,
              Φ_P ((x : ℂ) + (((-1) * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I))) := by
      intro T
      let H_T : ℝ := 2 * Real.pi * ((T + 1 : ℕ) : ℝ)
      let z_bl : ℂ := (5 / 8 : ℂ) + ((-H_T : ℝ) : ℂ) * Complex.I
      let w_tr : ℂ := (2 : ℂ) + ((H_T : ℝ) : ℂ) * Complex.I
      have hbl_re : z_bl.re = 5 / 8 := by dsimp [z_bl]; simp
      have hbl_im : z_bl.im = -H_T := by dsimp [z_bl]; simp
      have htr_re : w_tr.re = 2 := by dsimp [w_tr]; simp
      have htr_im : w_tr.im = H_T := by dsimp [w_tr]; simp
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ_P z_bl w_tr
        (hΦ_diff.mono fun s hs ↦ by
          have hs_re : s.re ∈ Set.uIcc z_bl.re w_tr.re := hs.1
          rw [hbl_re, htr_re, Set.uIcc_of_le (by norm_num)] at hs_re
          change (9 : ℝ) / 16 < s.re; linarith [hs_re.1])
      rw [hbl_re, hbl_im, htr_re, htr_im] at hcauchy
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_pos.ne'
      have hcomp2 :
          (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₂ w)) =
            (2 * Real.pi)⁻¹ • ∫ y in (-H_T)..H_T, Φ_P ((2 : ℂ) + (y : ℂ) * Complex.I) := by
        have h1 := intervalIntegral.integral_comp_mul_left
          (a := -((T + 1 : ℕ) : ℝ)) (b := ((T + 1 : ℕ) : ℝ)) (c := 2 * Real.pi)
          (fun y : ℝ ↦ Φ_P ((2 : ℂ) + (y : ℂ) * Complex.I)) hpi_ne
        have ha : (2 * Real.pi) * (-((T + 1 : ℕ) : ℝ)) = -H_T := by dsimp [H_T]; ring
        have hb : (2 * Real.pi) * ((T + 1 : ℕ) : ℝ) = H_T := by dsimp [H_T]
        rw [ha, hb] at h1
        refine Eq.trans ?_ h1
        refine intervalIntegral.integral_congr fun w _ ↦ ?_
        dsimp [s₂]; push_cast; ring_nf
      have hcomp5 :
          (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₅ w)) =
            (2 * Real.pi)⁻¹ • ∫ y in (-H_T)..H_T, Φ_P ((5 / 8 : ℂ) + (y : ℂ) * Complex.I) := by
        have h1 := intervalIntegral.integral_comp_mul_left
          (a := -((T + 1 : ℕ) : ℝ)) (b := ((T + 1 : ℕ) : ℝ)) (c := 2 * Real.pi)
          (fun y : ℝ ↦ Φ_P ((5 / 8 : ℂ) + (y : ℂ) * Complex.I)) hpi_ne
        have ha : (2 * Real.pi) * (-((T + 1 : ℕ) : ℝ)) = -H_T := by dsimp [H_T]; ring
        have hb : (2 * Real.pi) * ((T + 1 : ℕ) : ℝ) = H_T := by dsimp [H_T]
        rw [ha, hb] at h1
        refine Eq.trans ?_ h1
        refine intervalIntegral.integral_congr fun w _ ↦ ?_
        dsimp [s₅]; push_cast; ring_nf
      rw [hcomp2, hcomp5, Complex.real_smul, Complex.real_smul]
      rw [smul_eq_mul, smul_eq_mul] at hcauchy
      have h1_pos : (1 : ℝ) * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) = H_T := one_mul H_T
      have h1_neg : (-1 : ℝ) * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) = -H_T := neg_one_mul H_T
      rw [h1_pos, h1_neg]
      have h58 : ((5 / 8 : ℝ) : ℂ) = (5 / 8 : ℂ) := by norm_num
      have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [h58, h2c] at hcauchy
      set I_bot : ℂ := ∫ x in (5 / 8 : ℝ)..2, Φ_P ((x : ℂ) + ((-H_T : ℝ) : ℂ) * Complex.I)
      set I_top : ℂ := ∫ x in (5 / 8 : ℝ)..2, Φ_P ((x : ℂ) + ((H_T : ℝ) : ℂ) * Complex.I)
      set I_2 : ℂ := ∫ y in (-H_T)..H_T, Φ_P ((2 : ℂ) + (y : ℂ) * Complex.I)
      set I_5 : ℂ := ∫ y in (-H_T)..H_T, Φ_P ((5 / 8 : ℂ) + (y : ℂ) * Complex.I)
      have hinv_r : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by push_cast; rfl
      rw [hinv_r]
      have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hI_c : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [h2_ne, hpi_c, hI_c]
      linear_combination hcauchy
    have hdiff_tend1 : Tendsto
        (fun T : ℕ ↦
          (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₂ w)) -
            (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₅ w)))
        atTop (𝓝 ((∫ w : ℝ, Φ_P (s₂ w)) - ∫ w : ℝ, Φ_P (s₅ w))) :=
      (hlim_interval hΦ_s₂_int).sub (hlim_interval hΦ_s₅_int)
    have hdiff_tend0 : Tendsto
        (fun T : ℕ ↦
          (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₂ w)) -
            (∫ w in (-((T + 1 : ℕ) : ℝ))..((T + 1 : ℕ) : ℝ), Φ_P (s₅ w)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrpow_zero : Tendsto
          (fun T : ℕ ↦
            (32 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-((63 : ℝ) / 32))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 63 / 32)).comp
            tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun T : ℕ ↦ ((T + 1 : ℕ) : ℝ) ^ (-((63 : ℝ) / 32))) atTop (𝓝 0) :=
          h1.comp (tendsto_add_atTop_nat 1)
        have hc : Tendsto (fun T : ℕ ↦ ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32)) atTop (𝓝 0) := by
          simpa only [neg_div] using h2
        simpa only [mul_zero] using hc.const_mul (32 * B * (Y : ℝ) ^ 2 * δ⁻¹)
      refine squeeze_zero_norm' (Eventually.of_forall fun T ↦ ?_) hrpow_zero
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hrect_T T, norm_mul]
      have hinv_le1 : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have hsub_le :
          ‖(∫ x in (5 / 8 : ℝ)..2,
              Φ_P ((x : ℂ) + ((1 * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)) -
            (∫ x in (5 / 8 : ℝ)..2,
              Φ_P ((x : ℂ) + (((-1) * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ≤
          32 * B * (Y : ℝ) ^ 2 * δ⁻¹ * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by
        calc _ ≤ ‖∫ x in (5 / 8 : ℝ)..2,
                  Φ_P ((x : ℂ) + ((1 * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)‖ +
                ‖∫ x in (5 / 8 : ℝ)..2,
                  Φ_P ((x : ℂ) + (((-1) * (2 * Real.pi * ((T + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)‖ :=
              norm_sub_le _ _
          _ ≤ (16 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) +
              (16 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) :=
              add_le_add (hhoriz_le T 1 (by norm_num)) (hhoriz_le T (-1) (by norm_num))
          _ = 32 * B * (Y : ℝ) ^ 2 * δ⁻¹ * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by ring
      calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * _
          ≤ 1 * (32 * B * (Y : ℝ) ^ 2 * δ⁻¹ * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32)) :=
            mul_le_mul hinv_le1 hsub_le (norm_nonneg _) zero_le_one
        _ = (32 * B * (Y : ℝ) ^ 2 * δ⁻¹) * ((T + 1 : ℕ) : ℝ) ^ (-(63 : ℝ) / 32) := by ring
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_tend1 hdiff_tend0)
  -- Step 4: Combine Re s = 5/8 integral bound with smoothing bound
  have hline5_norm : ‖∫ w : ℝ, Φ_P (s₅ w)‖ ≤ 32 * I₀ * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8) := by
    calc ‖∫ w : ℝ, Φ_P (s₅ w)‖
        ≤ ∫ w : ℝ, ‖Φ_P (s₅ w)‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℝ, (32 * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8)) * wMaj w :=
          MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hwMaj_int.const_mul _) (Eventually.of_forall hΦ_s₅_le)
      _ = (32 * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8)) * I₀ :=
          MeasureTheory.integral_const_mul _ _
      _ = 32 * I₀ * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8) := by ring
  let S_sm : ℂ := ∑ n ∈ Finset.Icc 1 (2 * Y), a n * ((ψ (Real.log ((Y : ℝ) / n)) : ℝ) : ℂ)
  have hS_sm_eq : S_sm = ∫ w : ℝ, Φ_P (s₅ w) := by
    dsimp [S_sm, Φ_P]; rw [hperron_line2]; exact hshift_eq
  have h13_a : 2 * δ * (Y : ℝ) ≤ 2 * B * (Y : ℝ) ^ ((13 : ℝ) / 16) := by
    have hY_comb : (Y : ℝ) ^ (-(3 : ℝ) / 16) * (Y : ℝ) = (Y : ℝ) ^ ((13 : ℝ) / 16) := by
      calc (Y : ℝ) ^ (-(3 : ℝ) / 16) * (Y : ℝ)
          = (Y : ℝ) ^ (-(3 : ℝ) / 16) * (Y : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Y : ℝ) ^ ((13 : ℝ) / 16) := by rw [← Real.rpow_add hY_pos]; norm_num
    calc 2 * δ * (Y : ℝ)
        ≤ 2 * (Y : ℝ) ^ (-(3 : ℝ) / 16) * (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le_rpow zero_le_two) hY_pos.le
      _ = 2 * 1 * (Y : ℝ) ^ ((13 : ℝ) / 16) := by rw [mul_assoc, hY_comb]; ring
      _ ≤ 2 * B * (Y : ℝ) ^ ((13 : ℝ) / 16) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB zero_le_two) (by positivity)
  have h13_b : 32 * I₀ * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8) ≤
      64 * I₀ * B * (Y : ℝ) ^ ((13 : ℝ) / 16) := by
    have hY_comb : (Y : ℝ) ^ ((3 : ℝ) / 16) * (Y : ℝ) ^ ((5 : ℝ) / 8) =
        (Y : ℝ) ^ ((13 : ℝ) / 16) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    calc 32 * I₀ * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8)
        ≤ 32 * I₀ * B * (2 * (Y : ℝ) ^ ((3 : ℝ) / 16)) * (Y : ℝ) ^ ((5 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδ_inv_le (by positivity)) (by positivity)
      _ = 64 * I₀ * B * ((Y : ℝ) ^ ((3 : ℝ) / 16) * (Y : ℝ) ^ ((5 : ℝ) / 8)) := by ring
      _ = 64 * I₀ * B * (Y : ℝ) ^ ((13 : ℝ) / 16) := by rw [hY_comb]
  have hS_norm : ‖S_sm‖ ≤ 32 * I₀ * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8) := by
    rw [hS_sm_eq]; exact hline5_norm
  have hring_fin : ∀ x y z : ℝ, 64 * x * y * z + 2 * y * z = (2 + 64 * x) * y * z :=
    fun _ _ _ ↦ by ring
  calc ‖∑ n ∈ Finset.Icc 1 Y, a n‖
      = ‖S_sm - (S_sm - ∑ n ∈ Finset.Icc 1 Y, a n)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖S_sm‖ + ‖S_sm - ∑ n ∈ Finset.Icc 1 Y, a n‖ := norm_sub_le _ _
    _ ≤ 32 * I₀ * B * δ⁻¹ * (Y : ℝ) ^ ((5 : ℝ) / 8) + 2 * δ * (Y : ℝ) :=
        add_le_add hS_norm hsmooth_diff
    _ ≤ 64 * I₀ * B * (Y : ℝ) ^ ((13 : ℝ) / 16) + 2 * B * (Y : ℝ) ^ ((13 : ℝ) / 16) :=
        add_le_add h13_b h13_a
    _ = (2 + 64 * I₀) * B * (Y : ℝ) ^ ((13 : ℝ) / 16) :=
        hring_fin I₀ B ((Y : ℝ) ^ ((13 : ℝ) / 16))

/-! ## Section 4: Unified `4^{-ω}` Jacobi Character Interval Bound on `AdmissibleAll` -/

private theorem if_true_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem if_false_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

/-- If `Nat.Coprime c Q` and `¬IsSquare Q`, then `¬IsSquare (c * Q)`. -/
private theorem not_isSquare_mul_of_coprime {c Q : ℕ} (hcop : Nat.Coprime c Q)
    (hQ : ¬IsSquare Q) : ¬IsSquare (c * Q) := by
  rintro ⟨k, hk⟩
  apply hQ
  rcases eq_or_ne Q 0 with rfl | hQ0
  · exact ⟨0, by simp⟩
  · let g : ℕ := Nat.gcd k Q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (Nat.pos_of_ne_zero hQ0)
    let k₁ : ℕ := k / g
    let Q₁ : ℕ := Q / g
    have hk_eq : k = g * k₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k Q)).symm
    have hQ_eq : Q = g * Q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k Q)).symm
    have hcop1 : Nat.Coprime k₁ Q₁ := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_sq : Nat.Coprime (k₁ * k₁) (Q₁ * Q₁) :=
      (hcop1.mul_left hcop1).mul_right (hcop1.mul_left hcop1)
    have hgcd_lhs : Nat.gcd (c * Q) (Q * Q) = Q := by
      have h1 : Nat.gcd (Q * c) (Q * Q) = Q * Nat.gcd c Q := Nat.gcd_mul_left Q c Q
      rw [mul_comm c Q, h1, hcop.gcd_eq_one, mul_one]
    have hgcd_rhs : Nat.gcd (k * k) (Q * Q) = g * g := by
      have hkk : k * k = (g * g) * (k₁ * k₁) := by
        calc k * k = (g * k₁) * (g * k₁) := by rw [← hk_eq]
          _ = (g * g) * (k₁ * k₁) := by ring
      have hQQ : Q * Q = (g * g) * (Q₁ * Q₁) := by
        calc Q * Q = (g * Q₁) * (g * Q₁) := by rw [← hQ_eq]
          _ = (g * g) * (Q₁ * Q₁) := by ring
      rw [hkk, hQQ, Nat.gcd_mul_left, hcop_sq.gcd_eq_one, mul_one]
    exact ⟨g, by rw [← hgcd_lhs, hk, hgcd_rhs]⟩

/-- A natural non-square remains a non-square in `ℚ`, and every negative integer is a non-square
in `ℚ`. -/
private theorem not_isSquare_rat_of_sgn_mul {c Q : ℕ} (hc_pos : 1 ≤ c) (hQ_pos : 1 ≤ Q)
    (hcop : Nat.Coprime c Q) (hQ : ¬IsSquare Q) {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ¬IsSquare (((sgn * (c : ℤ) * (Q : ℤ) : ℤ) : ℚ)) := by
  rcases hsgn with rfl | rfl
  · rintro ⟨r, hr⟩
    apply not_isSquare_mul_of_coprime hcop hQ
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hnum_div : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have hclear_q : ((c * Q : ℕ) : ℚ) * ((r.den : ℚ) * (r.den : ℚ)) =
        (r.num : ℚ) * (r.num : ℚ) := by
      have h1 : ((1 * (c : ℤ) * (Q : ℤ) : ℤ) : ℚ) = ((c * Q : ℕ) : ℚ) := by push_cast; ring
      have hr_num : (r.num : ℚ) = r * (r.den : ℚ) := (div_eq_iff hden_ne).mp hnum_div
      rw [← h1, hr, hr_num]
      ring
    have hclear_z : ((c * Q : ℕ) : ℤ) * ((r.den : ℤ) * (r.den : ℤ)) = r.num * r.num := by
      exact_mod_cast hclear_q
    have hclear_n : (c * Q) * (r.den * r.den) = r.num.natAbs * r.num.natAbs := by
      have h := congrArg Int.natAbs hclear_z
      simpa [Int.natAbs_mul] using h
    have hdvd : r.den ∣ r.num.natAbs * r.num.natAbs :=
      ⟨(c * Q) * r.den, by linarith [show (c * Q) * (r.den * r.den) = r.den * ((c * Q) * r.den) by ring]⟩
    have hcop_r : Nat.Coprime r.den (r.num.natAbs * r.num.natAbs) :=
      r.reduced.symm.mul_right r.reduced.symm
    have hden1 : r.den = 1 := by
      have hgcd1 : Nat.gcd r.den (r.num.natAbs * r.num.natAbs) = 1 := hcop_r.gcd_eq_one
      have hgcd_d : Nat.gcd r.den (r.num.natAbs * r.num.natAbs) = r.den :=
        Nat.gcd_eq_left hdvd
      omega
    rw [hden1, mul_one, mul_one] at hclear_n
    exact ⟨r.num.natAbs, hclear_n⟩
  · rintro ⟨r, hr⟩
    have hneg : ((((-1 : ℤ) * (c : ℤ) * (Q : ℤ) : ℤ) : ℚ)) < 0 := by
      have hc_q : (0 : ℚ) < (c : ℚ) := by positivity
      have hQ_q : (0 : ℚ) < (Q : ℚ) := by positivity
      push_cast; nlinarith
    have hnn : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    linarith

/-- Periodicity modulo `24 * Q` of `m ↦ jacobiSym (sgn * c * Q) m` on naturals coprime to
`24 * Q`, for `Odd Q`, `sgn ∈ {1, -1}`, and `c ∈ {1, 2, 3, 6}`. -/
private theorem jacobiSym_congr_mod24Q {Q : ℕ} (hQ_odd : Odd Q)
    {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    {c : ℕ} (hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6)
    {m₁ m₂ : ℕ} (hcop₁ : Nat.Coprime m₁ (24 * Q))
    (hmod : m₁ % (24 * Q) = m₂ % (24 * Q)) :
    jacobiSym (sgn * (c : ℤ) * (Q : ℤ)) m₁ =
      jacobiSym (sgn * (c : ℤ) * (Q : ℤ)) m₂ := by
  have hm_eq : Nat.ModEq (24 * Q) m₁ m₂ := hmod
  have hm24 : m₁ % 24 = m₂ % 24 := hm_eq.of_dvd (dvd_mul_right 24 Q)
  have hmQ : m₁ % Q = m₂ % Q := hm_eq.of_dvd (dvd_mul_left Q 24)
  have hm4 : m₁ % 4 = m₂ % 4 := by omega
  have hm8 : m₁ % 8 = m₂ % 8 := by omega
  have hm3 : m₁ % 3 = m₂ % 3 := by omega
  have hm₁_odd : Odd m₁ := by
    have hcop2 : Nat.Coprime m₁ 2 := hcop₁.coprime_dvd_right (by omega : 2 ∣ 24 * Q)
    exact Nat.odd_iff.mpr (by
      have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm
      omega)
  have hm₁_mod2 : m₁ % 2 = 1 := Nat.odd_iff.mp hm₁_odd
  have hm₂_mod2 : m₂ % 2 = 1 := by omega
  have hm₂_odd : Odd m₂ := Nat.odd_iff.mpr hm₂_mod2
  have hQ_mod2 : Q % 2 = 1 := Nat.odd_iff.mp hQ_odd
  -- Split jacobiSym (sgn * c * Q) m = jacobiSym sgn m * jacobiSym c m * jacobiSym Q m
  conv_lhs => rw [jacobiSym.mul_left, jacobiSym.mul_left]
  conv_rhs => rw [jacobiSym.mul_left, jacobiSym.mul_left]
  have hsgn_eq : jacobiSym sgn m₁ = jacobiSym sgn m₂ := by
    rcases hsgn with rfl | rfl
    · simp
    · rw [jacobiSym.at_neg_one hm₁_odd, jacobiSym.at_neg_one hm₂_odd]
      have hz4 : (m₁ : ZMod 4) = (m₂ : ZMod 4) := (ZMod.natCast_eq_natCast_iff m₁ m₂ 4).mpr hm4
      rw [hz4]
  have h2_eq : jacobiSym 2 m₁ = jacobiSym 2 m₂ := by
    rw [jacobiSym.at_two hm₁_odd, jacobiSym.at_two hm₂_odd]
    have hz8 : (m₁ : ZMod 8) = (m₂ : ZMod 8) := (ZMod.natCast_eq_natCast_iff m₁ m₂ 8).mpr hm8
    rw [hz8]
  have h3_eq : jacobiSym 3 m₁ = jacobiSym 3 m₂ := by
    change jacobiSym ((3 : ℕ) : ℤ) m₁ = jacobiSym ((3 : ℕ) : ℤ) m₂
    rw [← jacobiSym.quadratic_reciprocity_if (by decide : 3 % 2 = 1) hm₁_mod2,
      ← jacobiSym.quadratic_reciprocity_if (by decide : 3 % 2 = 1) hm₂_mod2]
    have hj3 : jacobiSym (m₁ : ℤ) 3 = jacobiSym (m₂ : ℤ) 3 := by
      rw [jacobiSym.mod_left (m₁ : ℤ) 3, jacobiSym.mod_left (m₂ : ℤ) 3]
      have : (m₁ : ℤ) % ((3 : ℕ) : ℤ) = (m₂ : ℤ) % ((3 : ℕ) : ℤ) := by exact_mod_cast hm3
      rw [this]
    rw [hj3, hm4]
  have hc_eq : jacobiSym (c : ℤ) m₁ = jacobiSym (c : ℤ) m₂ := by
    rcases hc with rfl | rfl | rfl | rfl
    · simp
    · exact h2_eq
    · exact h3_eq
    · have h6 : ((6 : ℕ) : ℤ) = 2 * 3 := by norm_num
      rw [h6, jacobiSym.mul_left, jacobiSym.mul_left, h2_eq, h3_eq]
  have hQ_eq : jacobiSym (Q : ℤ) m₁ = jacobiSym (Q : ℤ) m₂ := by
    rw [← jacobiSym.quadratic_reciprocity_if hQ_mod2 hm₁_mod2,
      ← jacobiSym.quadratic_reciprocity_if hQ_mod2 hm₂_mod2]
    have hjQ : jacobiSym (m₁ : ℤ) Q = jacobiSym (m₂ : ℤ) Q := by
      rw [jacobiSym.mod_left (m₁ : ℤ) Q, jacobiSym.mod_left (m₂ : ℤ) Q]
      have : (m₁ : ℤ) % (Q : ℤ) = (m₂ : ℤ) % (Q : ℤ) := by exact_mod_cast hmQ
      rw [this]
    rw [hjQ, hm4]
  rw [hsgn_eq, hc_eq, hQ_eq]

/-- Quadratic Dirichlet character modulo `24 * Q` representing `n ↦ jacobiSym (sgn * c * Q) n`
on all integers coprime to `24 * Q`. -/
private noncomputable def jacobiDirichletChar (Q : ℕ) (hQ : Nat.Coprime Q 6)
    (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1)
    (c : ℕ) (hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6) :
    DirichletCharacter ℂ (24 * Q) := by
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hQ; exact absurd hQ (by decide)
  have hM_pos : 0 < 24 * Q := Nat.mul_pos (by decide) hQ_pos
  letI : NeZero (24 * Q) := ⟨hM_pos.ne'⟩
  have hQ_odd : Odd Q := Nat.odd_iff.mpr (by
    have hc2 : Nat.Coprime Q 2 := hQ.coprime_dvd_right (by decide : 2 ∣ 6)
    have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hc2.symm
    omega)
  let d : ℤ := sgn * (c : ℤ) * (Q : ℤ)
  have hpm1 : ∀ m : ℕ, Nat.Coprime m (24 * Q) →
      jacobiSym d m = 1 ∨ jacobiSym d m = -1 := by
    intro m hm_cop
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hm_cop; omega
    have hd_dvd : d.natAbs ∣ 24 * Q := by
      dsimp [d]
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have hs1 : sgn.natAbs = 1 := by rcases hsgn with rfl | rfl <;> rfl
      rw [hs1, one_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hc24 : c ∣ 24 := by rcases hc with rfl | rfl | rfl | rfl <;> decide
      exact Nat.mul_dvd_mul hc24 (dvd_refl Q)
    have hcop_dm : Nat.Coprime d.natAbs m := hm_cop.symm.coprime_dvd_left hd_dvd
    have hne0 : jacobiSym d m ≠ 0 := by
      rw [ne_eq, jacobiSym.eq_zero_iff, not_and]
      intro _
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact fun hne ↦ hne hcop_dm.gcd_eq_one
    rcases jacobiSym.trichotomy d m with h0 | h1 | hm1
    · exact absurd h0 hne0
    · exact Or.inl h1
    · exact Or.inr hm1
  let toUnit : ℕ → ℂˣ := fun m ↦ if jacobiSym d m = 1 then 1 else -1
  have htoUnit_coe : ∀ m : ℕ, Nat.Coprime m (24 * Q) →
      ((toUnit m : ℂˣ) : ℂ) = (jacobiSym d m : ℂ) := by
    intro m hm
    dsimp [toUnit]
    rcases hpm1 m hm with h1 | hm1
    · simp [h1]
    · simp [hm1]
  refine MulChar.ofUnitHom
    { toFun := fun u ↦ toUnit (u : ZMod (24 * Q)).val
      map_one' := by
        dsimp [toUnit]
        have hval1 : ((1 : ZMod (24 * Q))).val = 1 :=
          @ZMod.val_one (24 * Q) ⟨by omega⟩
        simp [hval1]
      map_mul' := fun u₁ u₂ ↦ by
        apply Units.ext
        have hc₁ : Nat.Coprime (u₁ : ZMod (24 * Q)).val (24 * Q) := ZMod.val_coe_unit_coprime u₁
        have hc₂ : Nat.Coprime (u₂ : ZMod (24 * Q)).val (24 * Q) := ZMod.val_coe_unit_coprime u₂
        have hc₁₂ : Nat.Coprime (((u₁ * u₂ : (ZMod (24 * Q))ˣ) : ZMod (24 * Q)).val) (24 * Q) :=
          ZMod.val_coe_unit_coprime (u₁ * u₂)
        change ((toUnit (((u₁ * u₂ : (ZMod (24 * Q))ˣ) : ZMod (24 * Q)).val) : ℂˣ) : ℂ) =
          ((toUnit (u₁ : ZMod (24 * Q)).val : ℂˣ) : ℂ) *
            ((toUnit (u₂ : ZMod (24 * Q)).val : ℂˣ) : ℂ)
        rw [htoUnit_coe _ hc₁₂, htoUnit_coe _ hc₁, htoUnit_coe _ hc₂]
        have hmod : (((u₁ * u₂ : (ZMod (24 * Q))ˣ) : ZMod (24 * Q)).val) % (24 * Q) =
            ((u₁ : ZMod (24 * Q)).val * (u₂ : ZMod (24 * Q)).val) % (24 * Q) := by
          rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Units.val_mul, ZMod.val_mul]
        have hcong := jacobiSym_congr_mod24Q hQ_odd hsgn hc hc₁₂ hmod
        have hm₁_ne0 : (u₁ : ZMod (24 * Q)).val ≠ 0 := fun h0 ↦ by
          rw [h0, Nat.coprime_zero_left] at hc₁; omega
        have hm₂_ne0 : (u₂ : ZMod (24 * Q)).val ≠ 0 := fun h0 ↦ by
          rw [h0, Nat.coprime_zero_left] at hc₂; omega
        dsimp [d] at hcong ⊢
        rw [hcong, jacobiSym.mul_right' _ hm₁_ne0 hm₂_ne0]
        push_cast; rfl }

private theorem jacobiDirichletChar_apply_of_coprime {Q : ℕ} (hQ : Nat.Coprime Q 6)
    {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    {c : ℕ} (hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6)
    {n : ℕ} (hn : Nat.Coprime n (24 * Q)) :
    jacobiDirichletChar Q hQ sgn hsgn c hc n =
      (jacobiSym (sgn * (c : ℤ) * (Q : ℤ)) n : ℂ) := by
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hQ; exact absurd hQ (by decide)
  have hM_pos : 0 < 24 * Q := Nat.mul_pos (by decide) hQ_pos
  have _ : NeZero (24 * Q) := ⟨hM_pos.ne'⟩
  have hQ_odd : Odd Q := Nat.odd_iff.mpr (by
    have hc2 : Nat.Coprime Q 2 := hQ.coprime_dvd_right (by decide : 2 ∣ 6)
    have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hc2.symm
    omega)
  have hu : IsUnit (n : ZMod (24 * Q)) := (ZMod.isUnit_iff_coprime n (24 * Q)).mpr hn
  obtain ⟨u, hu_eq⟩ := hu
  have hu_cop : Nat.Coprime (u : ZMod (24 * Q)).val (24 * Q) := ZMod.val_coe_unit_coprime u
  have hmod : (u : ZMod (24 * Q)).val % (24 * Q) = n % (24 * Q) := by
    rw [hu_eq, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.val_natCast]
  rw [← hu_eq]
  unfold jacobiDirichletChar
  rw [MulChar.ofUnitHom_coe]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  have hcong := jacobiSym_congr_mod24Q hQ_odd hsgn hc hu_cop hmod
  let d : ℤ := sgn * (c : ℤ) * (Q : ℤ)
  have hd_dvd : d.natAbs ∣ 24 * Q := by
    dsimp [d]
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have hs1 : sgn.natAbs = 1 := by rcases hsgn with rfl | rfl <;> rfl
    rw [hs1, one_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hc24 : c ∣ 24 := by rcases hc with rfl | rfl | rfl | rfl <;> decide
    exact Nat.mul_dvd_mul hc24 (dvd_refl Q)
  have hne0 : jacobiSym d n ≠ 0 := by
    rw [ne_eq, jacobiSym.eq_zero_iff, not_and]
    intro _
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact fun hne ↦ hne (hn.symm.coprime_dvd_left hd_dvd).gcd_eq_one
  change ((if jacobiSym d (u : ZMod (24 * Q)).val = 1 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) =
    (jacobiSym d n : ℂ)
  rw [hcong]
  rcases jacobiSym.trichotomy d n with h0 | h1 | hm1
  · exact absurd h0 hne0
  · rw [h1]; simp
  · rw [hm1]; simp

/-- Prime-divisor bound `∑_{p ∈ P.primeFactors} (3 / 8) · p^{-5/8} ≤ #P.primeFactors · log 2`
for every `P : ℕ`. -/
private theorem sum_primeFactors_rpow_neg_five_eighths_le (P : ℕ) :
    (∑ p ∈ P.primeFactors, (3 / 8 : ℝ) * (p : ℝ) ^ (-(5 : ℝ) / 8)) ≤
      (P.primeFactors.card : ℝ) * Real.log 2 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ 2) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      norm_num; linarith [Real.exp_one_lt_d9]
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  calc (∑ p ∈ P.primeFactors, (3 / 8 : ℝ) * (p : ℝ) ^ (-(5 : ℝ) / 8))
      ≤ ∑ _p ∈ P.primeFactors, Real.log 2 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have hrp : (p : ℝ) ^ (-(5 : ℝ) / 8) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
        linarith
    _ = (P.primeFactors.card : ℝ) * Real.log 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Unified `4^{-ω}` Jacobi Character Interval Bound on `AdmissibleAll`**:
There exists an absolute constant `C_J > 0` such that for every `Q` coprime to `6` with
`¬IsSquare Q`, every `P ≥ 1`, every residue class `r : ZMod 24`, and every interval `[L, U]`
(`1 ≤ U`, `L ≤ U`),
`|∑_{n ∈ [L, U], AdmissibleAll n, Coprime n P, n ≡ r (24)} 4^{-ω(n)} J(Q | n)| ≤
  C_J · Q^{1/64} · 2^{ω(P)} · U^{13/16}`. -/
theorem abs_sum_admissibleAll_jacobiSym_interval_le :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ (Q P : ℕ) (r : ZMod 24) (L U : ℕ),
        Nat.Coprime Q 6 → ¬IsSquare Q → 1 ≤ P → L ≤ U → 1 ≤ U →
        |∑ n ∈ (Finset.Icc L U).filter
            (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r),
          ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)| ≤
        C_J * (Q : ℝ) ^ ((1 : ℝ) / 64) *
          ((2 : ℝ) ^ P.primeFactors.card) *
          (U : ℝ) ^ ((13 : ℝ) / 16) := by
  obtain ⟨C_L, hCL_ge1, hCL_spec⟩ := exists_holomorphic_log_LFunction_strip_le
  obtain ⟨C_P, hCP_pos, hCP_spec⟩ := abs_prefix_sum_of_holomorphic_lseries_le
  let B_base : ℝ := C_L * (24 : ℝ) ^ ((1 : ℝ) / 64) * Real.exp 7
  refine ⟨2 * C_P * B_base, by dsimp [B_base]; positivity, ?_⟩
  intro Q P r L U hQ6 hQ_sq hP hLU hU
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hQ6; exact absurd hQ6 (by decide)
  -- Prefix-sum bound for fixed c ∈ {1, 2, 3, 6} and any 1 ≤ Y ≤ U
  have hprefix_c : ∀ c : ℕ, (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6) → ∀ Y : ℕ, 1 ≤ Y →
      |∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
        ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ)| ≤
      C_P * (B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
        ((2 : ℝ) ^ P.primeFactors.card)) *
        (Y : ℝ) ^ ((13 : ℝ) / 16) := by
    intro c hc Y hY
    have hc_pos : 1 ≤ c := by rcases hc with rfl | rfl | rfl | rfl <;> omega
    have hc_cop : Nat.Coprime c Q := by
      have hc6 : c ∣ 6 := by rcases hc with rfl | rfl | rfl | rfl <;> decide
      exact hQ6.symm.coprime_dvd_left hc6
    have _ : NeZero (24 * Q) := ⟨(Nat.mul_pos (by decide) hQ_pos).ne'⟩
    let χ₁ := jacobiDirichletChar Q hQ6 1 (.inl rfl) c hc
    let χ₂ := jacobiDirichletChar Q hQ6 (-1) (.inr rfl) c hc
    let d₁ : ℤ := 1 * (c : ℤ) * (Q : ℤ)
    let d₂ : ℤ := (-1) * (c : ℤ) * (Q : ℤ)
    have hd₁_nsq : ¬IsSquare (d₁ : ℚ) := not_isSquare_rat_of_sgn_mul hc_pos hQ_pos hc_cop hQ_sq (.inl rfl)
    have hd₂_nsq : ¬IsSquare (d₂ : ℚ) := not_isSquare_rat_of_sgn_mul hc_pos hQ_pos hc_cop hQ_sq (.inr rfl)
    have ht : Tendsto (fun p : Nat.Primes ↦ p.val) cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact Subtype.val_injective.tendsto_cofinite
    have hco₁ : ∀ᶠ p : Nat.Primes in cofinite, χ₁ p.val = (jacobiSym d₁ p.val : ℂ) := by
      filter_upwards [ht.eventually (eventually_gt_atTop (24 * Q))] with p hp
      have hcop : Nat.Coprime p.val (24 * Q) :=
        p.property.coprime_iff_not_dvd.mpr fun hdvd ↦
          not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos (by decide) hQ_pos) hdvd) hp
      exact jacobiDirichletChar_apply_of_coprime hQ6 (.inl rfl) hc hcop
    have hco₂ : ∀ᶠ p : Nat.Primes in cofinite, χ₂ p.val = (jacobiSym d₂ p.val : ℂ) := by
      filter_upwards [ht.eventually (eventually_gt_atTop (24 * Q))] with p hp
      have hcop : Nat.Coprime p.val (24 * Q) :=
        p.property.coprime_iff_not_dvd.mpr fun hdvd ↦
          not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos (by decide) hQ_pos) hdvd) hp
      exact jacobiDirichletChar_apply_of_coprime hQ6 (.inr rfl) hc hcop
    obtain ⟨G₁, hG₁_diff, hG₁_eul, _, hG₁_strip⟩ := hCL_spec hd₁_nsq hco₁
    obtain ⟨G₂, hG₂_diff, hG₂_eul, _, hG₂_strip⟩ := hCL_spec hd₂_nsq hco₂
    -- Define sequence a(n) and its prime-by-prime correction uTerm
    let a : ℕ → ℂ := fun n ↦
      if AdmissibleAll n ∧ Nat.Coprime n P then
        ((4 : ℂ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℂ)
      else 0
    have ha_norm : ∀ n : ℕ, ‖a n‖ ≤ 1 := by
      intro n; dsimp [a]; split_ifs with hn
      · rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
        have h1 : ((4 : ℝ)⁻¹) ^ n.primeFactors.card ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : ‖(jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℂ)‖ ≤ 1 := by
          rcases jacobiSym.trichotomy ((c : ℤ) * (Q : ℤ)) n with h | h | h <;> (rw [h]; simp)
        calc ((4 : ℝ)⁻¹) ^ n.primeFactors.card * ‖(jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℂ)‖
            ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      · simp
    let eulA : Nat.Primes → ℂ → ℂ := fun p s ↦
      if p.val % 4 = 1 ∧ ¬(p.val ∣ P) then
        Complex.log (1 + (4 : ℂ)⁻¹ * χ₁ p.val * (p.val : ℂ) ^ (-s))
      else 0
    let uTerm : Nat.Primes → ℂ → ℂ := fun p s ↦
      eulA p s + (8 : ℂ)⁻¹ * Complex.log (1 - χ₁ p.val * (p.val : ℂ) ^ (-s)) +
        (8 : ℂ)⁻¹ * Complex.log (1 - χ₂ p.val * (p.val : ℂ) ^ (-s))
    -- Vanishing of χ₁, χ₂ at primes dividing 24 * Q (p = 2, p = 3, or p ∣ Q)
    have hχ_zero_dvd : ∀ p : Nat.Primes, p.val ∣ 24 * Q → χ₁ p.val = 0 ∧ χ₂ p.val = 0 := by
      intro p hdvd
      have hnu : ¬IsUnit (p.val : ZMod (24 * Q)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hcop ↦ p.property.not_dvd_one (by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd (dvd_refl p.val) hdvd)
      exact ⟨MulChar.map_nonunit χ₁ hnu, MulChar.map_nonunit χ₂ hnu⟩
    -- Pointwise bound on uTerm p s for σ ≤ s.re with 9 / 16 < σ
    have huTerm_bound : ∀ {σ : ℝ}, 9 / 16 < σ → ∀ p : Nat.Primes, ∀ s : ℂ, σ ≤ s.re →
        ‖uTerm p s‖ ≤ (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-σ)
          else (p.val : ℝ) ^ (-(2 * σ))) ∧
        DifferentiableAt ℂ (fun w ↦ uTerm p w) s := by
      intro σ hσ p s hs_re
      by_cases hdvd24Q : p.val ∣ 24 * Q
      · obtain ⟨h10, h20⟩ := hχ_zero_dvd p hdvd24Q
        have hzero_fn : (fun w ↦ uTerm p w) = fun _ ↦ 0 := by
          ext w; dsimp [uTerm, eulA]; rw [h10, h20]; split_ifs <;> simp
        have hzero_s : uTerm p s = 0 := congrFun hzero_fn s
        rw [hzero_fn, hzero_s, norm_zero]
        refine ⟨?_, differentiableAt_const 0⟩
        by_cases hP_dvd : p.val ∣ P
        · rw [if_true_of hP_dvd]
          exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · rw [if_false_of hP_dvd]
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · have hcop24Q : Nat.Coprime p.val (24 * Q) :=
          p.property.coprime_iff_not_dvd.mpr hdvd24Q
        have hp_ge5 : 5 ≤ p.val := by
          have hp2 : p.val ≠ 2 := fun h2 ↦ hdvd24Q (h2 ▸ by omega)
          have hp3 : p.val ≠ 3 := fun h3 ↦ hdvd24Q (h3 ▸ by omega)
          have hp4 : p.val ≠ 4 := fun h4 ↦ absurd (h4 ▸ p.property) (by decide)
          have := p.property.two_le; omega
        have hp_rpos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
        have hp_c0 : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
        -- Since p ≥ 5 and s.re ≥ σ > 9/16 > 1/2, p^{-s.re} ≤ 5^{-1/2} < 1/2
        have hp_pow_le : (p.val : ℝ) ^ (-s.re) ≤ (p.val : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le) (by linarith)
        have h5_half : (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
          rw [Real.rpow_neg (by norm_num), one_div,
            inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_two]
          have hsq : (4 : ℝ) ≤ ((5 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast ((5 : ℝ) ^ ((1 : ℝ) / 2)) 2,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) ((1 : ℝ) / 2)]
        have hp_half : (p.val : ℝ) ^ (-σ) ≤ 1 / 2 := by
          calc (p.val : ℝ) ^ (-σ)
              ≤ (5 : ℝ) ^ (-σ) := by
                rw [Real.rpow_neg hp_rpos.le, Real.rpow_neg (by norm_num)]
                exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                  (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp_ge5) (by linarith))
            _ ≤ (5 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ ≤ 1 / 2 := h5_half
        -- Slit-plane membership & differentiability of each log piece at any w with s.re = ...
        have hslit : ∀ (α : ℂ), ‖α‖ ≤ 1 → ∀ w : ℂ, (1 / 2 : ℝ) < w.re →
            1 + α * (p.val : ℂ) ^ (-w) ∈ Complex.slitPlane := by
          intro α hα w hw
          rw [Complex.mem_slitPlane_iff]; left
          have hnw : ‖α * (p.val : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
            rw [norm_mul, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.neg_re]
            have hpw : (p.val : ℝ) ^ (-w.re) ≤ 1 / 2 := by
              calc (p.val : ℝ) ^ (-w.re) ≤ (5 : ℝ) ^ (-w.re) := by
                    rw [Real.rpow_neg hp_rpos.le, Real.rpow_neg (by norm_num)]
                    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp_ge5) (by linarith))
                _ ≤ (5 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ ≤ 1 / 2 := h5_half
            calc ‖α‖ * (p.val : ℝ) ^ (-w.re) ≤ 1 * (1 / 2) :=
                  mul_le_mul hα hpw (Real.rpow_nonneg hp_rpos.le _) zero_le_one
              _ = 1 / 2 := one_mul _
          have habs := (Complex.abs_re_le_norm _).trans hnw
          simp only [Complex.add_re, Complex.one_re]
          linarith [(abs_le.mp habs).1]
        have hda_u : DifferentiableAt ℂ (fun w ↦ uTerm p w) s := by
          have hs_half : (1 / 2 : ℝ) < s.re := by linarith
          have hlog_da : ∀ (α : ℂ), ‖α‖ ≤ 1 →
              DifferentiableAt ℂ (fun w ↦ Complex.log (1 + α * (p.val : ℂ) ^ (-w))) s := by
            intro α hα
            exact ((differentiableAt_const 1).add
              ((differentiable_id.neg.const_cpow (.inl hp_c0)).const_mul α s)).clog
              (hslit α hα s hs_half)
          dsimp [uTerm, eulA]
          have h1 : DifferentiableAt ℂ
              (fun w ↦ if p.val % 4 = 1 ∧ ¬(p.val ∣ P) then
                Complex.log (1 + (4 : ℂ)⁻¹ * χ₁ p.val * (p.val : ℂ) ^ (-w)) else 0) s := by
            by_cases hcond : p.val % 4 = 1 ∧ ¬(p.val ∣ P)
            · simp only [if_true_of hcond]
              exact hlog_da ((4 : ℂ)⁻¹ * χ₁ p.val) (by
                rw [norm_mul, norm_inv, Complex.norm_ofNat]
                calc (4 : ℝ)⁻¹ * ‖χ₁ p.val‖ ≤ (4 : ℝ)⁻¹ * 1 :=
                      mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _) (by norm_num)
                  _ ≤ 1 := by norm_num)
            · simp only [if_false_of hcond]; exact differentiableAt_const 0
          have h2 : DifferentiableAt ℂ
              (fun w ↦ (8 : ℂ)⁻¹ * Complex.log (1 - χ₁ p.val * (p.val : ℂ) ^ (-w))) s := by
            have := (hlog_da (-χ₁ p.val) (by rw [norm_neg]; exact DirichletCharacter.norm_le_one _ _)).const_mul (8 : ℂ)⁻¹
            simpa [sub_eq_add_neg, neg_mul] using this
          have h3 : DifferentiableAt ℂ
              (fun w ↦ (8 : ℂ)⁻¹ * Complex.log (1 - χ₂ p.val * (p.val : ℂ) ^ (-w))) s := by
            have := (hlog_da (-χ₂ p.val) (by rw [norm_neg]; exact DirichletCharacter.norm_le_one _ _)).const_mul (8 : ℂ)⁻¹
            simpa [sub_eq_add_neg, neg_mul] using this
          exact (h1.add h2).add h3
        refine ⟨?_, hda_u⟩
        by_cases hdvdP : p.val ∣ P
        · simp only [hdvdP, ↓reduceIte]
          dsimp [uTerm, eulA]
          simp only [hdvdP, not_true_eq_false, and_false, ↓reduceIte, zero_add]
          have hlog1 : ‖Complex.log (1 - χ₁ p.val * (p.val : ℂ) ^ (-s))‖ ≤
              (3 / 2 : ℝ) * (p.val : ℝ) ^ (-σ) := by
            have hzn : ‖-χ₁ p.val * (p.val : ℂ) ^ (-s)‖ ≤ (p.val : ℝ) ^ (-σ) := by
              rw [norm_mul, norm_neg, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.neg_re]
              calc ‖χ₁ p.val‖ * (p.val : ℝ) ^ (-s.re) ≤ 1 * (p.val : ℝ) ^ (-σ) :=
                    mul_le_mul (DirichletCharacter.norm_le_one _ _) hp_pow_le (by positivity) zero_le_one
                _ = (p.val : ℝ) ^ (-σ) := one_mul _
            rw [show 1 - χ₁ p.val * (p.val : ℂ) ^ (-s) = 1 + (-χ₁ p.val * (p.val : ℂ) ^ (-s)) by ring]
            exact (Complex.norm_log_one_add_half_le_self (hzn.trans hp_half)).trans
              (mul_le_mul_of_nonneg_left hzn (by norm_num))
          have hlog2 : ‖Complex.log (1 - χ₂ p.val * (p.val : ℂ) ^ (-s))‖ ≤
              (3 / 2 : ℝ) * (p.val : ℝ) ^ (-σ) := by
            have hzn : ‖-χ₂ p.val * (p.val : ℂ) ^ (-s)‖ ≤ (p.val : ℝ) ^ (-σ) := by
              rw [norm_mul, norm_neg, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.neg_re]
              calc ‖χ₂ p.val‖ * (p.val : ℝ) ^ (-s.re) ≤ 1 * (p.val : ℝ) ^ (-σ) :=
                    mul_le_mul (DirichletCharacter.norm_le_one _ _) hp_pow_le (by positivity) zero_le_one
                _ = (p.val : ℝ) ^ (-σ) := one_mul _
            rw [show 1 - χ₂ p.val * (p.val : ℂ) ^ (-s) = 1 + (-χ₂ p.val * (p.val : ℂ) ^ (-s)) by ring]
            exact (Complex.norm_log_one_add_half_le_self (hzn.trans hp_half)).trans
              (mul_le_mul_of_nonneg_left hzn (by norm_num))
          calc ‖(8 : ℂ)⁻¹ * Complex.log (1 - χ₁ p.val * (p.val : ℂ) ^ (-s)) +
                (8 : ℂ)⁻¹ * Complex.log (1 - χ₂ p.val * (p.val : ℂ) ^ (-s))‖
              ≤ ‖(8 : ℂ)⁻¹ * Complex.log (1 - χ₁ p.val * (p.val : ℂ) ^ (-s))‖ +
                ‖(8 : ℂ)⁻¹ * Complex.log (1 - χ₂ p.val * (p.val : ℂ) ^ (-s))‖ := norm_add_le _ _
            _ ≤ (8 : ℝ)⁻¹ * ((3 / 2 : ℝ) * (p.val : ℝ) ^ (-σ)) +
                (8 : ℝ)⁻¹ * ((3 / 2 : ℝ) * (p.val : ℝ) ^ (-σ)) := by
                rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat]
                exact add_le_add (mul_le_mul_of_nonneg_left hlog1 (by norm_num))
                  (mul_le_mul_of_nonneg_left hlog2 (by norm_num))
            _ = (3 / 8 : ℝ) * (p.val : ℝ) ^ (-σ) := by ring
        · -- Neither p ∣ 24*Q nor p ∣ P: linear terms cancel identically!
          simp only [hdvdP, ↓reduceIte]
          have hχ₁_val : χ₁ p.val = (jacobiSym d₁ p.val : ℂ) :=
            jacobiDirichletChar_apply_of_coprime hQ6 (.inl rfl) hc hcop24Q
          have hχ₂_val : χ₂ p.val = (jacobiSym (-1) p.val : ℂ) * χ₁ p.val := by
            rw [jacobiDirichletChar_apply_of_coprime hQ6 (.inr rfl) hc hcop24Q, hχ₁_val]
            dsimp [d₁, d₂]
            have hneg : (-1 : ℤ) * (c : ℤ) * (Q : ℤ) = (-1 : ℤ) * (1 * (c : ℤ) * (Q : ℤ)) := by ring
            rw [hneg, jacobiSym.mul_left (-1)]
            push_cast; rfl
          have hp_odd : Odd p.val := p.property.odd_of_ne_two (by omega)
          have hmod4_cases : p.val % 4 = 1 ∨ p.val % 4 = 3 := by
            have := Nat.odd_iff.mp hp_odd; omega
          have hlin_cancel :
              (if p.val % 4 = 1 then (4 : ℂ)⁻¹ * χ₁ p.val * (p.val : ℂ) ^ (-s) else 0) +
                (8 : ℂ)⁻¹ * (-χ₁ p.val * (p.val : ℂ) ^ (-s)) +
                (8 : ℂ)⁻¹ * (-χ₂ p.val * (p.val : ℂ) ^ (-s)) = 0 := by
            rcases hmod4_cases with h1 | h3
            · have hj_neg1 : jacobiSym (-1) p.val = 1 := by
                rw [jacobiSym.at_neg_one hp_odd]
                have hz4 : (p.val : ZMod 4) = 1 := by
                  have : p.val % 4 = 1 % 4 := h1
                  exact (ZMod.natCast_eq_natCast_iff p.val 1 4).mpr this
                rw [hz4]; decide
              rw [hχ₂_val, hj_neg1]; simp [h1]; ring
            · have hj_neg1 : jacobiSym (-1) p.val = -1 := by
                rw [jacobiSym.at_neg_one hp_odd]
                have hz4 : (p.val : ZMod 4) = 3 := by
                  have : p.val % 4 = 3 % 4 := h3
                  exact (ZMod.natCast_eq_natCast_iff p.val 3 4).mpr this
                rw [hz4]; decide
              rw [hχ₂_val, hj_neg1]; simp [h3]
          -- Quadratic bound ‖log(1 + z) - z‖ ≤ ‖z‖^2 for ‖z‖ ≤ 1/2
          have hquad_log : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
            intro z hz
            have h1 := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz (by norm_num))
            refine h1.trans ?_
            have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
              rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
            have : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 * 2 / 2 := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)) zero_le_two
            linarith
          let z₁ : ℂ := -χ₁ p.val * (p.val : ℂ) ^ (-s)
          let z₂ : ℂ := -χ₂ p.val * (p.val : ℂ) ^ (-s)
          let z₀ : ℂ := (4 : ℂ)⁻¹ * χ₁ p.val * (p.val : ℂ) ^ (-s)
          have hz₁_le : ‖z₁‖ ≤ (p.val : ℝ) ^ (-σ) := by
            dsimp [z₁]; rw [norm_mul, norm_neg, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.neg_re]
            calc ‖χ₁ p.val‖ * (p.val : ℝ) ^ (-s.re) ≤ 1 * (p.val : ℝ) ^ (-σ) :=
                  mul_le_mul (DirichletCharacter.norm_le_one _ _) hp_pow_le (by positivity) zero_le_one
              _ = _ := one_mul _
          have hz₂_le : ‖z₂‖ ≤ (p.val : ℝ) ^ (-σ) := by
            dsimp [z₂]; rw [norm_mul, norm_neg, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.neg_re]
            calc ‖χ₂ p.val‖ * (p.val : ℝ) ^ (-s.re) ≤ 1 * (p.val : ℝ) ^ (-σ) :=
                  mul_le_mul (DirichletCharacter.norm_le_one _ _) hp_pow_le (by positivity) zero_le_one
              _ = _ := one_mul _
          have hz₀_le : ‖z₀‖ ≤ (p.val : ℝ) ^ (-σ) := by
            dsimp [z₀]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat,
              ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.neg_re]
            calc (4 : ℝ)⁻¹ * ‖χ₁ p.val‖ * (p.val : ℝ) ^ (-s.re)
                ≤ 1 * 1 * (p.val : ℝ) ^ (-σ) :=
                  mul_le_mul (mul_le_mul (by norm_num) (DirichletCharacter.norm_le_one _ _)
                    (norm_nonneg _) zero_le_one) hp_pow_le (by positivity) (by norm_num)
              _ = _ := by ring
          have hu_decomp : uTerm p s =
              (if p.val % 4 = 1 then Complex.log (1 + z₀) - z₀ else 0) +
                (8 : ℂ)⁻¹ * (Complex.log (1 + z₁) - z₁) +
                (8 : ℂ)⁻¹ * (Complex.log (1 + z₂) - z₂) := by
            dsimp [uTerm, eulA, z₀, z₁, z₂]
            simp only [hdvdP, not_false_eq_true, and_true]
            have hlin := hlin_cancel
            by_cases h41 : p.val % 4 = 1 <;> simp only [h41, ↓reduceIte] at hlin ⊢
            · rw [show 1 - χ₁ p.val * (p.val : ℂ) ^ (-s) = 1 + -χ₁ p.val * (p.val : ℂ) ^ (-s) by ring,
                show 1 - χ₂ p.val * (p.val : ℂ) ^ (-s) = 1 + -χ₂ p.val * (p.val : ℂ) ^ (-s) by ring]
              linear_combination hlin
            · rw [show 1 - χ₁ p.val * (p.val : ℂ) ^ (-s) = 1 + -χ₁ p.val * (p.val : ℂ) ^ (-s) by ring,
                show 1 - χ₂ p.val * (p.val : ℂ) ^ (-s) = 1 + -χ₂ p.val * (p.val : ℂ) ^ (-s) by ring]
              linear_combination hlin
          have hsq_eq : ((p.val : ℝ) ^ (-σ)) ^ 2 = (p.val : ℝ) ^ (-(2 * σ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_rpos.le]; ring_nf
          have hb0 : ‖if p.val % 4 = 1 then Complex.log (1 + z₀) - z₀ else 0‖ ≤
              (p.val : ℝ) ^ (-(2 * σ)) := by
            split_ifs
            · exact (hquad_log z₀ (hz₀_le.trans hp_half)).trans
                ((pow_le_pow_left₀ (norm_nonneg _) hz₀_le 2).trans_eq hsq_eq)
            · rw [norm_zero]; positivity
          have hb1 : ‖(8 : ℂ)⁻¹ * (Complex.log (1 + z₁) - z₁)‖ ≤
              (8 : ℝ)⁻¹ * (p.val : ℝ) ^ (-(2 * σ)) := by
            rw [norm_mul, norm_inv, Complex.norm_ofNat]
            exact mul_le_mul_of_nonneg_left
              ((hquad_log z₁ (hz₁_le.trans hp_half)).trans
                ((pow_le_pow_left₀ (norm_nonneg _) hz₁_le 2).trans_eq hsq_eq)) (by norm_num)
          have hb2 : ‖(8 : ℂ)⁻¹ * (Complex.log (1 + z₂) - z₂)‖ ≤
              (8 : ℝ)⁻¹ * (p.val : ℝ) ^ (-(2 * σ)) := by
            rw [norm_mul, norm_inv, Complex.norm_ofNat]
            exact mul_le_mul_of_nonneg_left
              ((hquad_log z₂ (hz₂_le.trans hp_half)).trans
                ((pow_le_pow_left₀ (norm_nonneg _) hz₂_le 2).trans_eq hsq_eq)) (by norm_num)
          -- Tighten z₀ by (1/4)^2 = 1/16 so 1/16 + 1/8 + 1/8 ≤ 1!
          have hz₀_le4 : ‖z₀‖ ≤ (4 : ℝ)⁻¹ * (p.val : ℝ) ^ (-σ) := by
            dsimp [z₀]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat,
              ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.neg_re]
            calc (4 : ℝ)⁻¹ * ‖χ₁ p.val‖ * (p.val : ℝ) ^ (-s.re)
                ≤ (4 : ℝ)⁻¹ * 1 * (p.val : ℝ) ^ (-σ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _) (by norm_num))
                    hp_pow_le (by positivity) (by norm_num)
              _ = _ := by ring
          have hb0' : ‖if p.val % 4 = 1 then Complex.log (1 + z₀) - z₀ else 0‖ ≤
              (16 : ℝ)⁻¹ * (p.val : ℝ) ^ (-(2 * σ)) := by
            split_ifs
            · calc ‖Complex.log (1 + z₀) - z₀‖ ≤ ‖z₀‖ ^ 2 :=
                    hquad_log z₀ (hz₀_le.trans hp_half)
                _ ≤ ((4 : ℝ)⁻¹ * (p.val : ℝ) ^ (-σ)) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hz₀_le4 2
                _ = (16 : ℝ)⁻¹ * ((p.val : ℝ) ^ (-σ)) ^ 2 := by ring
                _ = (16 : ℝ)⁻¹ * (p.val : ℝ) ^ (-(2 * σ)) := by rw [hsq_eq]
            · rw [norm_zero]; positivity
          rw [hu_decomp]
          calc ‖(if p.val % 4 = 1 then Complex.log (1 + z₀) - z₀ else 0) +
                (8 : ℂ)⁻¹ * (Complex.log (1 + z₁) - z₁) +
                (8 : ℂ)⁻¹ * (Complex.log (1 + z₂) - z₂)‖
              ≤ ‖if p.val % 4 = 1 then Complex.log (1 + z₀) - z₀ else 0‖ +
                ‖(8 : ℂ)⁻¹ * (Complex.log (1 + z₁) - z₁)‖ +
                ‖(8 : ℂ)⁻¹ * (Complex.log (1 + z₂) - z₂)‖ := by
                linarith [norm_add_le
                  ((if p.val % 4 = 1 then Complex.log (1 + z₀) - z₀ else 0) +
                    (8 : ℂ)⁻¹ * (Complex.log (1 + z₁) - z₁))
                  ((8 : ℂ)⁻¹ * (Complex.log (1 + z₂) - z₂)),
                  norm_add_le (if p.val % 4 = 1 then Complex.log (1 + z₀) - z₀ else 0)
                    ((8 : ℂ)⁻¹ * (Complex.log (1 + z₁) - z₁))]
            _ ≤ ((16 : ℝ)⁻¹ + (8 : ℝ)⁻¹ + (8 : ℝ)⁻¹) * (p.val : ℝ) ^ (-(2 * σ)) := by linarith
            _ ≤ (p.val : ℝ) ^ (-(2 * σ)) := by
                have hpos_p : 0 ≤ (p.val : ℝ) ^ (-(2 * σ)) := by positivity
                nlinarith
    -- Finite set of Nat.Primes dividing P
    let embP : {x : ℕ // x ∈ P.primeFactors} ↪ Nat.Primes :=
      ⟨fun q ↦ ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩,
       fun q₁ q₂ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ p.val) h)⟩
    let sP : Finset Nat.Primes := P.primeFactors.attach.map embP
    have hmem_sP : ∀ p : Nat.Primes, p ∈ sP ↔ p.val ∣ P := by
      intro p
      simp only [sP, embP, Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨q, hq⟩, h⟩
        have hpq : q = p.val := congrArg (fun r : Nat.Primes ↦ r.val) h
        exact hpq ▸ Nat.dvd_of_mem_primeFactors hq
      · intro hd
        have hpf : p.val ∈ P.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨p.property, hd, by omega⟩
        exact ⟨⟨p.val, hpf⟩, Subtype.ext rfl⟩
    -- Summability of the majorant for uTerm on any σ > 9/16
    have hu_maj_sum : ∀ {σ : ℝ}, 9 / 16 < σ →
        Summable (fun p : Nat.Primes ↦
          if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-σ) else (p.val : ℝ) ^ (-(2 * σ))) := by
      intro σ hσ
      have h1 : Summable (fun p : Nat.Primes ↦ (p.val : ℝ) ^ (-(2 * σ))) := by
        let f : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (m : ℝ) ^ (-(2 * σ))
        have hf : Summable f := by
          refine (Real.summable_nat_rpow.mpr (by linarith : -(2 * σ) < -1)).congr fun m ↦ ?_
          rcases m.eq_zero_or_pos with rfl | hm
          · simp only [f, Nat.cast_zero, ↓reduceIte]; exact Real.zero_rpow (by linarith)
          · simp [f, hm.ne']
        exact (hf.subtype {m : ℕ | m.Prime}).congr fun p ↦ by simp [f, p.property.ne_zero]
      have h2 : Summable (fun p : Nat.Primes ↦
          if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-σ) else 0) := by
        refine summable_of_ne_finset_zero (s := sP) fun p hp ↦ ?_
        have hnd : ¬(p.val ∣ P) := fun hd ↦ hp ((hmem_sP p).mpr hd)
        exact if_false_of hnd
      refine Summable.of_nonneg_of_le
        (fun p ↦ by
          by_cases hd : p.val ∣ P
          · rw [if_true_of hd]
            exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · rw [if_false_of hd]
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun p ↦ by
          change (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-σ) else (p.val : ℝ) ^ (-(2 * σ))) ≤
            (p.val : ℝ) ^ (-(2 * σ)) +
              (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-σ) else 0)
          by_cases hd : p.val ∣ P
          · rw [if_true_of hd, if_true_of hd]
            linarith [Real.rpow_nonneg (Nat.cast_nonneg p.val) (-(2 * σ))]
          · rw [if_false_of hd, if_false_of hd]; linarith)
        (h1.add h2)
    -- Holomorphic continuation F(s) := exp((1/8) G₁ s + (1/8) G₂ s + ∑' p, uTerm p s)
    let U_corr : ℂ → ℂ := fun s ↦ ∑' p : Nat.Primes, uTerm p s
    let F : ℂ → ℂ := fun s ↦ Complex.exp ((8 : ℂ)⁻¹ * G₁ s + (8 : ℂ)⁻¹ * G₂ s + U_corr s)
    have hU_diff : DifferentiableOn ℂ U_corr {s : ℂ | 9 / 16 < s.re} := by
      intro z₀ hz₀
      let σ : ℝ := (9 / 16 + z₀.re) / 2
      have hσ : 9 / 16 < σ := by change 9 / 16 < z₀.re at hz₀; dsimp [σ]; linarith
      have hzσ : σ < z₀.re := by change 9 / 16 < z₀.re at hz₀; dsimp [σ]; linarith
      have hV : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiff_V : DifferentiableOn ℂ U_corr {s : ℂ | σ < s.re} := by
        refine Complex.differentiableOn_tsum_of_summable_norm (hu_maj_sum hσ) ?_ hV ?_
        · intro p s (hs : σ < s.re)
          exact (huTerm_bound hσ p s hs.le).2.differentiableWithinAt
        · intro p s (hs : σ < s.re)
          exact (huTerm_bound hσ p s hs.le).1
      exact (hdiff_V.differentiableAt (hV.mem_nhds hzσ)).differentiableWithinAt
    have hF_diff : DifferentiableOn ℂ F {s : ℂ | 9 / 16 < s.re} := by
      have hsub : {s : ℂ | 9 / 16 < s.re} ⊆ {s : ℂ | 1 / 2 < s.re} := fun s hs ↦ by
        change (1 : ℝ) / 2 < s.re; change (9 : ℝ) / 16 < s.re at hs; linarith
      exact (((hG₁_diff.mono hsub).const_mul (8 : ℂ)⁻¹).add
        ((hG₂_diff.mono hsub).const_mul (8 : ℂ)⁻¹) |>.add hU_diff).cexp
    -- Agreement F s = LSeries a s on 1 < s.re via EulerProduct.eulerProduct_hasProd
    have hF_eq : ∀ s : ℂ, 1 < s.re → F s = LSeries a s := by
      intro s hs
      have hG₁_s := hG₁_eul s hs
      have hG₂_s := hG₂_eul s hs
      have hsum_log : ∀ (χ : DirichletCharacter ℂ (24 * Q)),
          Summable (fun p : Nat.Primes ↦ -Complex.log (1 - χ p.val * (p.val : ℂ) ^ (-s))) := by
        intro χ
        let maj_p : Nat.Primes → ℝ := fun p ↦ (3 / 2 : ℝ) * (p.val : ℝ) ^ (-s.re)
        have hmaj : Summable maj_p := by
          let f : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (m : ℝ) ^ (-s.re)
          have hf : Summable f := by
            refine (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).congr fun m ↦ ?_
            rcases m.eq_zero_or_pos with rfl | hm
            · simp only [f, Nat.cast_zero, ↓reduceIte]; exact Real.zero_rpow (by linarith)
            · simp [f, hm.ne']
          exact ((hf.subtype {m : ℕ | m.Prime}).congr fun p ↦ by
            simp [f, p.property.ne_zero]).mul_left (3 / 2 : ℝ)
        refine Summable.of_norm_bounded hmaj fun p ↦ ?_
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
        have hzn : ‖-χ p.val * (p.val : ℂ) ^ (-s)‖ ≤ (p.val : ℝ) ^ (-s.re) := by
          rw [norm_mul, norm_neg, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
          calc ‖χ p.val‖ * (p.val : ℝ) ^ (-s.re) ≤ 1 * (p.val : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
            _ = _ := one_mul _
        have hzh : ‖-χ p.val * (p.val : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
          refine hzn.trans ?_
          calc (p.val : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) := by
                rw [Real.rpow_neg hp_pos.le, Real.rpow_neg zero_le_two]
                exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _)
                  (Real.rpow_le_rpow zero_le_two (by exact_mod_cast p.property.two_le) (by linarith))
            _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 1 / 2 := by norm_num
        rw [norm_neg, show 1 - χ p.val * (p.val : ℂ) ^ (-s) = 1 + (-χ p.val * (p.val : ℂ) ^ (-s)) by ring]
        exact (Complex.norm_log_one_add_half_le_self hzh).trans
          (mul_le_mul_of_nonneg_left hzn (by norm_num))
      have hu_sum : Summable (fun p : Nat.Primes ↦ uTerm p s) :=
        Summable.of_norm_bounded (hu_maj_sum (by norm_num : (9 : ℝ) / 16 < 1))
          fun p ↦ (huTerm_bound (by norm_num) p s hs.le).1
      have hcomb_tsum : (8 : ℂ)⁻¹ * G₁ s + (8 : ℂ)⁻¹ * G₂ s + U_corr s =
          ∑' p : Nat.Primes, eulA p s := by
        dsimp [U_corr]
        rw [hG₁_s, hG₂_s, ← tsum_mul_left, ← tsum_mul_left,
          ← ((hsum_log χ₁).mul_left (8 : ℂ)⁻¹).tsum_add ((hsum_log χ₂).mul_left (8 : ℂ)⁻¹),
          ← (((hsum_log χ₁).mul_left (8 : ℂ)⁻¹).add ((hsum_log χ₂).mul_left (8 : ℂ)⁻¹)).tsum_add
            hu_sum]
        congr 1; ext p; dsimp [uTerm]; ring
      have heulA_sum : Summable (fun p : Nat.Primes ↦ eulA p s) := by
        have h1 := (((hsum_log χ₁).mul_left (8 : ℂ)⁻¹).add
          ((hsum_log χ₂).mul_left (8 : ℂ)⁻¹)).add hu_sum
        exact h1.congr fun p ↦ by dsimp [uTerm]; ring
      dsimp [F]
      rw [hcomb_tsum]
      -- Match HasProd of exp(eulA p s) with EulerProduct.eulerProduct_hasProd of LSeries.term a s
      let f : ℕ → ℂ := LSeries.term a s
      have hf0 : f 0 = 0 := LSeries.term_zero a s
      have hf1 : f 1 = 1 := by
        dsimp [f]; rw [LSeries.term_of_ne_zero one_ne_zero]
        have hadm1 : AdmissibleAll 1 := ⟨squarefree_one, fun p hp hd ↦ absurd hd hp.not_dvd_one⟩
        simp [a, hadm1]
      have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
        intro m n hmn
        rcases eq_or_ne m 0 with rfl | hm0
        · simp [f]
        · rcases eq_or_ne n 0 with rfl | hn0
          · simp [f]
          · have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
            dsimp [f]
            rw [LSeries.term_of_ne_zero hmn0, LSeries.term_of_ne_zero hm0,
              LSeries.term_of_ne_zero hn0]
            have hadm_iff : (AdmissibleAll (m * n) ∧ Nat.Coprime (m * n) P) ↔
                (AdmissibleAll m ∧ Nat.Coprime m P) ∧ (AdmissibleAll n ∧ Nat.Coprime n P) := by
              constructor
              · rintro ⟨hadm, hcopP⟩
                exact ⟨⟨hadm.of_dvd (dvd_mul_right m n), (Nat.coprime_mul_iff_left.mp hcopP).1⟩,
                  ⟨hadm.of_dvd (dvd_mul_left n m), (Nat.coprime_mul_iff_left.mp hcopP).2⟩⟩
              · rintro ⟨⟨ham, hcm⟩, ⟨han, hcn⟩⟩
                exact ⟨ham.mul han hmn, Nat.coprime_mul_iff_left.mpr ⟨hcm, hcn⟩⟩
            have hcpow : ((m * n : ℕ) : ℂ) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s := by
              push_cast
              exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s
            dsimp [a]
            by_cases hcond : AdmissibleAll (m * n) ∧ Nat.Coprime (m * n) P
            · obtain ⟨hm_c, hn_c⟩ := hadm_iff.mp hcond
              rw [if_true_of hcond, if_true_of hm_c, if_true_of hn_c]
              have hpf_card : (m * n).primeFactors.card =
                  m.primeFactors.card + n.primeFactors.card := by
                rw [hmn.primeFactors_mul, Finset.card_union_of_disjoint hmn.disjoint_primeFactors]
              rw [hpf_card, pow_add, jacobiSym.mul_right' _ hm0 hn0, hcpow,
                Int.cast_mul, div_mul_div_comm]
              congr 1; ring
            · rw [if_false_of hcond, zero_div]
              rw [hadm_iff, not_and_or] at hcond
              rcases hcond with hnm | hnn
              · rw [if_false_of hnm, zero_div, zero_mul]
              · rw [if_false_of hnn, zero_div, mul_zero]
      have hL_sum : Summable (fun n : ℕ ↦ ‖f n‖) :=
        (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ ha_norm n) hs).norm
      have heul_prod := EulerProduct.eulerProduct_hasProd hf1 hmul hL_sum hf0
      -- Evaluate ∑' e, f (p ^ e) = Complex.exp (eulA p s) for every p : Nat.Primes
      have hfactor_eq : ∀ p : Nat.Primes, (∑' e : ℕ, f (p.val ^ e)) = Complex.exp (eulA p s) := by
        intro p
        have he_ge2 : ∀ e : ℕ, 2 ≤ e → f (p.val ^ e) = 0 := by
          intro e he
          have hnsq : ¬Squarefree (p.val ^ e) := by
            intro hsq
            obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
            have hdvd : p.val * p.val ∣ p.val ^ (k + 2) := ⟨p.val ^ k, by ring⟩
            exact p.property.not_isUnit (hsq p.val hdvd)
          have hna : ¬(AdmissibleAll (p.val ^ e) ∧ Nat.Coprime (p.val ^ e) P) :=
            fun h ↦ hnsq h.1.1
          dsimp [f, LSeries.term]
          split_ifs with h0
          · rfl
          · simp [a, hna]
        have htsum_2 : (∑' e : ℕ, f (p.val ^ e)) = f 1 + f p.val := by
          rw [tsum_eq_sum (s := {0, 1}) fun e he ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
            exact he_ge2 e (by omega)]
          rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one]
        rw [htsum_2, hf1]
        -- Compare 1 + f p.val with Complex.exp (eulA p s)
        dsimp [eulA, f]
        rw [LSeries.term_of_ne_zero p.property.ne_zero]
        dsimp [a]
        have hadm_p_iff : AdmissibleAll p.val ↔ p.val % 4 = 1 := by
          constructor
          · intro ha; exact ha.2 p.val p.property (dvd_refl _)
          · intro h4
            refine ⟨p.property.squarefree, fun q hq hqd ↦ ?_⟩
            have hqe : q = p.val := ((Nat.dvd_prime p.property).mp hqd).resolve_left hq.ne_one
            rwa [hqe]
        have hcop_p_iff : Nat.Coprime p.val P ↔ ¬(p.val ∣ P) := p.property.coprime_iff_not_dvd
        by_cases hcond : p.val % 4 = 1 ∧ ¬(p.val ∣ P)
        · have hcond' : AdmissibleAll p.val ∧ Nat.Coprime p.val P :=
            ⟨hadm_p_iff.mpr hcond.1, hcop_p_iff.mpr hcond.2⟩
          rw [if_true_of hcond', if_true_of hcond]
          have hpf1 : p.val.primeFactors.card = 1 := by
            rw [p.property.primeFactors, Finset.card_singleton]
          rw [hpf1, pow_one]
          -- Match χ₁ p.val with jacobiSym (c * Q) p.val (even when p ∣ Q, both are 0!)
          have hχ₁_p : χ₁ p.val = (jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ) := by
            by_cases hd24 : p.val ∣ 24 * Q
            · rw [(hχ_zero_dvd p hd24).1]
              have hpQ : p.val ∣ Q := by
                rcases p.property.dvd_mul.mp hd24 with hp24 | hpQ
                · have hle24 : p.val ≤ 24 := Nat.le_of_dvd (by decide) hp24
                  have h41 := hcond.1
                  have hp_ge2 := p.property.two_le
                  -- Only numbers in [2, 24] with % 4 = 1 are 5, 9, 13, 17, 21, none dividing 24!
                  have : ¬(p.val ∣ 24) := by
                    intro hd
                    have : p.val = 5 ∨ p.val = 9 ∨ p.val = 13 ∨ p.val = 17 ∨ p.val = 21 := by omega
                    rcases this with h | h | h | h | h <;> rw [h] at hd <;>
                      exact absurd hd (by decide)
                  exact absurd hp24 this
                · exact hpQ
              have hj0 : jacobiSym ((c : ℤ) * (Q : ℤ)) p.val = 0 := by
                rw [ ← Nat.cast_mul, jacobiSym.eq_zero_iff]
                refine ⟨p.property.ne_zero, ?_⟩
                rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
                have hd_cq : p.val ∣ c * Q := dvd_mul_of_dvd_right hpQ c
                rw [Nat.gcd_eq_right hd_cq]
                exact p.property.ne_one
              rw [hj0]; simp
            · have hcop24 : Nat.Coprime p.val (24 * Q) :=
                p.property.coprime_iff_not_dvd.mpr hd24
              rw [jacobiDirichletChar_apply_of_coprime hQ6 (.inl rfl) hc hcop24]
              congr 2; ring
          rw [hχ₁_p]
          have hterm_eq :
              (4 : ℂ)⁻¹ * (jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ) / (p.val : ℂ) ^ s =
                (4 : ℂ)⁻¹ * (jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ) * (p.val : ℂ) ^ (-s) := by
            rw [div_eq_mul_inv, ← Complex.cpow_neg]
          rw [hterm_eq]
          have hne0 : 1 + (4 : ℂ)⁻¹ * (jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ) *
              (p.val : ℂ) ^ (-s) ≠ 0 := by
            intro h0
            have hn_lt1 : ‖(4 : ℂ)⁻¹ * (jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ) *
                (p.val : ℂ) ^ (-s)‖ < 1 := by
              rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.property.pos),
                Complex.neg_re]
              have hj1 : ‖(jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ)‖ ≤ 1 := by
                rcases jacobiSym.trichotomy ((c : ℤ) * (Q : ℤ)) p.val with h | h | h <;>
                  (rw [h]; simp)
              have hp1 : (p.val : ℝ) ^ (-s.re) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.property.one_lt.le)
                  (by linarith)
              calc (4 : ℝ)⁻¹ * ‖(jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ)‖ * (p.val : ℝ) ^ (-s.re)
                  ≤ (4 : ℝ)⁻¹ * 1 * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left hj1 (by norm_num)) hp1 (by positivity) (by norm_num)
                _ < 1 := by norm_num
            have h1_eq : (1 : ℂ) = -((4 : ℂ)⁻¹ * (jacobiSym ((c : ℤ) * (Q : ℤ)) p.val : ℂ) *
                (p.val : ℂ) ^ (-s)) := eq_neg_of_add_eq_zero_left h0
            have := congrArg norm h1_eq
            rw [norm_one, norm_neg] at this
            linarith
          exact (Complex.exp_log hne0).symm
        · have hcond' : ¬(AdmissibleAll p.val ∧ Nat.Coprime p.val P) := fun h ↦
            hcond ⟨hadm_p_iff.mp h.1, hcop_p_iff.mp h.2⟩
          rw [if_false_of hcond', if_false_of hcond,
            zero_div, add_zero, Complex.exp_zero]
      -- Compare limits of finite partial products via tendsto_nhds_unique
      have hsum_tend : Tendsto (fun S : Finset Nat.Primes ↦ ∑ p ∈ S, eulA p s)
          (SummationFilter.unconditional Nat.Primes).filter
          (𝓝 (∑' p : Nat.Primes, eulA p s)) := heulA_sum.hasSum
      have htend_exp : Tendsto (fun S : Finset Nat.Primes ↦ Complex.exp (∑ p ∈ S, eulA p s))
          (SummationFilter.unconditional Nat.Primes).filter
          (𝓝 (Complex.exp (∑' p : Nat.Primes, eulA p s))) :=
        (Complex.continuous_exp.continuousAt).tendsto.comp hsum_tend
      have htend_eul : Tendsto (fun S : Finset Nat.Primes ↦ Complex.exp (∑ p ∈ S, eulA p s))
          (SummationFilter.unconditional Nat.Primes).filter
          (𝓝 (LSeries a s)) := by
        have h1 := (by unfold HasProd at heul_prod; exact heul_prod)
        refine h1.congr fun S ↦ ?_
        dsimp only
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hp ih =>
          rw [Finset.prod_insert hp, Finset.sum_insert hp, Complex.exp_add, hfactor_eq p, ih]
      have _ : (SummationFilter.unconditional Nat.Primes).filter.NeBot := by
        rw [SummationFilter.unconditional_filter]; infer_instance
      exact tendsto_nhds_unique htend_exp htend_eul
    -- Strip bound on 5/8 ≤ s.re ≤ 2
    let B : ℝ := B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) * ((2 : ℝ) ^ P.primeFactors.card)
    have hB_ge1 : 1 ≤ B := by
      dsimp [B, B_base]
      have h1 : (1 : ℝ) ≤ (24 : ℝ) ^ ((1 : ℝ) / 64) := Real.one_le_rpow (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
      have h3 : (1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 64) :=
        Real.one_le_rpow (by exact_mod_cast hQ_pos) (by norm_num)
      have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ P.primeFactors.card :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hCL_ge1 h1) h2) h3) h4
    have hF_strip : ∀ s : ℂ, 5 / 8 ≤ s.re → s.re ≤ 2 →
        ‖F s‖ ≤ B * (1 + |s.im|) ^ ((1 : ℝ) / 32) := by
      intro s hs_lo hs_hi
      dsimp [F]
      rw [Complex.norm_exp, Complex.add_re, Complex.add_re]
      have hre1 : ((8 : ℂ)⁻¹ * G₁ s).re = (1 / 8 : ℝ) * (G₁ s).re := by
        have : (8 : ℂ)⁻¹ = ((1 / 8 : ℝ) : ℂ) := by push_cast; norm_num
        rw [this, Complex.mul_re]; simp
      have hre2 : ((8 : ℂ)⁻¹ * G₂ s).re = (1 / 8 : ℝ) * (G₂ s).re := by
        have : (8 : ℂ)⁻¹ = ((1 / 8 : ℝ) : ℂ) := by push_cast; norm_num
        rw [this, Complex.mul_re]; simp
      rw [hre1, hre2, Real.exp_add, Real.exp_add]
      -- Bound exp((1/8) G₁.re) * exp((1/8) G₂.re)
      let L_bnd : ℝ := C_L * ((24 * Q : ℕ) : ℝ) ^ ((1 : ℝ) / 64) *
        (1 + |s.im|) ^ ((1 : ℝ) / 64)
      have hLb_pos : 0 < L_bnd := by dsimp [L_bnd]; positivity
      have hexp_G1 : Real.exp ((1 / 8 : ℝ) * (G₁ s).re) ≤ L_bnd ^ ((1 : ℝ) / 8) := by
        rw [mul_comm (1 / 8 : ℝ), Real.exp_mul]
        exact Real.rpow_le_rpow (Real.exp_pos _).le (hG₁_strip s hs_lo hs_hi) (by norm_num)
      have hexp_G2 : Real.exp ((1 / 8 : ℝ) * (G₂ s).re) ≤ L_bnd ^ ((1 : ℝ) / 8) := by
        rw [mul_comm (1 / 8 : ℝ), Real.exp_mul]
        exact Real.rpow_le_rpow (Real.exp_pos _).le (hG₂_strip s hs_lo hs_hi) (by norm_num)
      have hG12_prod :
          Real.exp ((1 / 8 : ℝ) * (G₁ s).re) * Real.exp ((1 / 8 : ℝ) * (G₂ s).re) ≤
            C_L * (24 : ℝ) ^ ((1 : ℝ) / 64) * (Q : ℝ) ^ ((1 : ℝ) / 64) *
              (1 + |s.im|) ^ ((1 : ℝ) / 32) := by
        calc Real.exp ((1 / 8 : ℝ) * (G₁ s).re) * Real.exp ((1 / 8 : ℝ) * (G₂ s).re)
            ≤ L_bnd ^ ((1 : ℝ) / 8) * L_bnd ^ ((1 : ℝ) / 8) :=
              mul_le_mul hexp_G1 hexp_G2 (Real.exp_pos _).le (by positivity)
          _ = L_bnd ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hLb_pos]; norm_num
          _ ≤ L_bnd ^ (1 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num)
              dsimp [L_bnd]
              have h24Q : (1 : ℝ) ≤ ((24 * Q : ℕ) : ℝ) ^ ((1 : ℝ) / 64) :=
                Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 24 * Q)) (by norm_num)
              have him1 : (1 : ℝ) ≤ (1 + |s.im|) ^ ((1 : ℝ) / 64) :=
                Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
              nlinarith [mul_le_mul h24Q him1 zero_le_one (by positivity)]
          _ = C_L * (24 : ℝ) ^ ((1 : ℝ) / 64) * (Q : ℝ) ^ ((1 : ℝ) / 64) *
                (1 + |s.im|) ^ ((1 : ℝ) / 64) := by
              rw [Real.rpow_one]; dsimp [L_bnd]
              push_cast; rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
          _ ≤ C_L * (24 : ℝ) ^ ((1 : ℝ) / 64) * (Q : ℝ) ^ ((1 : ℝ) / 64) *
                (1 + |s.im|) ^ ((1 : ℝ) / 32) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by norm_num)
      -- Bound (U_corr s).re ≤ ‖U_corr s‖ ≤ 7 + #P.primeFactors * log 2
      have hU_re_le : (U_corr s).re ≤ 7 + (P.primeFactors.card : ℝ) * Real.log 2 := by
        have hmaj58 := hu_maj_sum (by norm_num : (9 : ℝ) / 16 < 5 / 8)
        have hnorm_sum : Summable (fun p : Nat.Primes ↦ ‖uTerm p s‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun p ↦ (huTerm_bound (by norm_num) p s hs_lo).1) hmaj58
        have h1 : (U_corr s).re ≤ ∑' p : Nat.Primes,
            (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 8)
              else (p.val : ℝ) ^ (-(2 * ((5 : ℝ) / 8)))) :=
          (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
            ((norm_tsum_le_tsum_norm hnorm_sum).trans
              (hnorm_sum.tsum_le_tsum (fun p ↦ by
                simpa [neg_div] using (huTerm_bound (by norm_num) p s hs_lo).1)
                (by simpa [neg_div] using hmaj58))))
        -- Split majorant into p^(-5/4) + (p ∣ P ? (3/8) p^(-5/8) : 0)
        have h54_sum : Summable (fun p : Nat.Primes ↦ (p.val : ℝ) ^ (-(5 : ℝ) / 4)) := by
          let f : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (m : ℝ) ^ (-(5 : ℝ) / 4)
          have hf : Summable f := by
            refine (Real.summable_nat_rpow.mpr (by norm_num : -(5 : ℝ) / 4 < -1)).congr fun m ↦ ?_
            rcases m.eq_zero_or_pos with rfl | hm
            · simp only [f, Nat.cast_zero, ↓reduceIte]; exact Real.zero_rpow (by norm_num)
            · simp [f, hm.ne']
          exact (hf.subtype {m : ℕ | m.Prime}).congr fun p ↦ by simp [f, p.property.ne_zero]
        have hP_fin_sum : Summable (fun p : Nat.Primes ↦
            if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 8) else 0) := by
          refine summable_of_ne_finset_zero (s := sP) fun p hp ↦ ?_
          have hnd : ¬(p.val ∣ P) := fun hd ↦ hp ((hmem_sP p).mpr hd)
          exact if_false_of hnd
        have hP_eval : (∑' p : Nat.Primes,
            (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 8) else 0)) =
            ∑ p ∈ P.primeFactors, (3 / 8 : ℝ) * (p : ℝ) ^ (-(5 : ℝ) / 8) := by
          rw [tsum_eq_sum (s := sP) fun p hp ↦ by
            have hnd : ¬(p.val ∣ P) := fun hd ↦ hp ((hmem_sP p).mpr hd)
            exact if_false_of hnd]
          refine Finset.sum_bij (fun p _ ↦ p.val) ?_ ?_ ?_ ?_
          · intro p hp
            exact Nat.mem_primeFactors.mpr ⟨p.property, (hmem_sP p).mp hp, by omega⟩
          · intro p₁ _ p₂ _ h; exact Subtype.ext h
          · intro q hq
            have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
            exact ⟨⟨q, hqP⟩, (hmem_sP ⟨q, hqP⟩).mpr (Nat.dvd_of_mem_primeFactors hq), rfl⟩
          · intro p hp
            rw [if_true_of ((hmem_sP p).mp hp)]
        have hle_split :
            (∑' p : Nat.Primes,
              (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 8)
                else (p.val : ℝ) ^ (-(2 * ((5 : ℝ) / 8))))) ≤
            (∑' p : Nat.Primes, (p.val : ℝ) ^ (-(5 : ℝ) / 4)) +
              (∑' p : Nat.Primes,
                (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 8) else 0)) := by
          rw [← h54_sum.tsum_add hP_fin_sum]
          refine Summable.tsum_le_tsum (fun p ↦ ?_) (by simpa [neg_div] using hmaj58)
            (h54_sum.add hP_fin_sum)
          change (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 8)
              else (p.val : ℝ) ^ (-(2 * ((5 : ℝ) / 8)))) ≤
            (p.val : ℝ) ^ (-(5 : ℝ) / 4) +
              (if p.val ∣ P then (3 / 8 : ℝ) * (p.val : ℝ) ^ (-(5 : ℝ) / 8) else 0)
          have h258 : -(2 * ((5 : ℝ) / 8)) = -(5 : ℝ) / 4 := by norm_num
          rw [h258]
          by_cases hd : p.val ∣ P
          · rw [if_true_of hd, if_true_of hd]
            linarith [Real.rpow_nonneg (Nat.cast_nonneg p.val) (-(5 : ℝ) / 4)]
          · rw [if_false_of hd, if_false_of hd]; linarith
        have h5_le := tsum_primes_rpow_neg_five_quarters_le
        have hP_le := sum_primeFactors_rpow_neg_five_eighths_le P
        rw [hP_eval] at hle_split
        linarith
      calc Real.exp ((1 / 8 : ℝ) * (G₁ s).re) * Real.exp ((1 / 8 : ℝ) * (G₂ s).re) *
            Real.exp ((U_corr s).re)
          ≤ (C_L * (24 : ℝ) ^ ((1 : ℝ) / 64) * (Q : ℝ) ^ ((1 : ℝ) / 64) *
              (1 + |s.im|) ^ ((1 : ℝ) / 32)) *
            Real.exp (7 + (P.primeFactors.card : ℝ) * Real.log 2) :=
            mul_le_mul hG12_prod (Real.exp_le_exp.mpr hU_re_le) (Real.exp_pos _).le (by positivity)
        _ = B * (1 + |s.im|) ^ ((1 : ℝ) / 32) := by
            dsimp [B, B_base]
            rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log zero_lt_two]
            ring
    -- Apply Perron prefix theorem to a and F
    have hperron := hCP_spec a F B Y ha_norm hB_ge1 hY hF_diff hF_eq hF_strip
    have hcast_sum :
        ((∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
          ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
            (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 Y, a n := by
      rw [Finset.sum_filter, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [a]
      by_cases hn : AdmissibleAll n ∧ Nat.Coprime n P
      · rw [if_true_of hn, if_true_of hn]; push_cast; rfl
      · rw [if_false_of hn, if_false_of hn, Complex.ofReal_zero]
    have hnorm_real :
        |∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
          ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ)| =
        ‖∑ n ∈ Finset.Icc 1 Y, a n‖ := by
      rw [← hcast_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_real]
    exact hperron
  -- Now deduce the residue-class interval bound via the 4-character Hadamard identity on {1,5,13,17}
  have hadm_zmod24 : ∀ n : ℕ, AdmissibleAll n →
      (n : ZMod 24) = 1 ∨ (n : ZMod 24) = 5 ∨ (n : ZMod 24) = 13 ∨ (n : ZMod 24) = 17 := by
    intro n hn
    have h4 : n % 4 = 1 := by
      have hprod : ∏ p ∈ n.primeFactors, p = n :=
        Nat.prod_primeFactors_of_squarefree hn.1
      rw [← hprod]
      have hsub : ∀ S : Finset ℕ, (∀ p ∈ S, p % 4 = 1) → (∏ p ∈ S, p) % 4 = 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert p S hpS ih =>
          intro hS
          rw [Finset.prod_insert hpS, Nat.mul_mod,
            hS p (Finset.mem_insert_self p S),
            ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))]
      exact hsub n.primeFactors fun p hp ↦
        hn.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hnot3 : ¬(3 ∣ n) := fun hd3 ↦ by
      have := hn.2 3 Nat.prime_three hd3; omega
    have hmod24 : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 13 ∨ n % 24 = 17 := by omega
    rcases hmod24 with h | h | h | h
    · left; exact (ZMod.natCast_eq_natCast_iff n 1 24).mpr h
    · right; left; exact (ZMod.natCast_eq_natCast_iff n 5 24).mpr h
    · right; right; left; exact (ZMod.natCast_eq_natCast_iff n 13 24).mpr h
    · right; right; right; exact (ZMod.natCast_eq_natCast_iff n 17 24).mpr h
  -- Prefix sum with residue-class filter (n : ZMod 24) = r for any 1 ≤ Y ≤ U
  have hprefix_r : ∀ Y : ℕ, 1 ≤ Y → Y ≤ U →
      |∑ n ∈ (Finset.Icc 1 Y).filter
          (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r),
        ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)| ≤
      C_P * B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
        ((2 : ℝ) ^ P.primeFactors.card) *
        (U : ℝ) ^ ((13 : ℝ) / 16) := by
    intro Y hY hYU
    by_cases hr_mem : r = 1 ∨ r = 5 ∨ r = 13 ∨ r = 17
    · -- Express 1_{(n : ZMod 24) = r} as (1/4) ∑_{c ∈ {1,2,3,6}} jacobiSym c r.val * jacobiSym c n
      let C4 : Finset ℕ := {1, 2, 3, 6}
      have hadm_ind : ∀ n : ℕ, AdmissibleAll n →
          (if (n : ZMod 24) = r then (1 : ℝ) else 0) =
            (4 : ℝ)⁻¹ * ∑ c ∈ C4, (jacobiSym (c : ℤ) r.val : ℝ) * (jacobiSym (c : ℤ) n : ℝ) := by
        intro n hn
        have hn_cop24 : Nat.Coprime n (24 * 1) := by
          rw [mul_one]
          have h2 : ¬(2 ∣ n) := fun hd ↦ by have := hn.2 2 Nat.prime_two hd; omega
          have h3 : ¬(3 ∣ n) := fun hd ↦ by have := hn.2 3 Nat.prime_three hd; omega
          have hc2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr h2
          have hc3 : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr h3
          have hc24 : Nat.Coprime (2 ^ 3 * 3) n := (hc2.pow_left 3).mul_left hc3
          exact hc24.symm
        have hj_c : ∀ c ∈ C4, jacobiSym (c : ℤ) n = jacobiSym (c : ℤ) (n % 24) := by
          intro c hc_mem
          have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6 := by
            simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hc_mem; exact hc_mem
          have h := jacobiSym_congr_mod24Q (Q := 1) odd_one (sgn := 1) (.inl rfl) hc_cases
            hn_cop24 (by rw [mul_one, Nat.mod_mod])
          simpa using h
        have hcongr_sum : (∑ c ∈ C4, (jacobiSym (c : ℤ) r.val : ℝ) * (jacobiSym (c : ℤ) n : ℝ)) =
            (((∑ c ∈ C4, jacobiSym (c : ℤ) r.val * jacobiSym (c : ℤ) (n % 24) : ℤ)) : ℝ) := by
          push_cast
          exact Finset.sum_congr rfl fun c hc_mem ↦ by rw [hj_c c hc_mem]
        rw [hcongr_sum]
        have hj2_3 : jacobiSym 2 3 = -1 := by
          rw [jacobiSym.at_two (by decide : Odd 3)]; decide
        have hj2_5 : jacobiSym 2 5 = -1 := by
          rw [jacobiSym.at_two (by decide : Odd 5)]; decide
        have hj2_13 : jacobiSym 2 13 = -1 := by
          rw [jacobiSym.at_two (by decide : Odd 13)]; decide
        have hj2_17 : jacobiSym 2 17 = 1 := by
          rw [jacobiSym.at_two (by decide : Odd 17)]; decide
        have hj3_5 : jacobiSym 3 5 = -1 := by
          change jacobiSym ((3 : ℕ) : ℤ) 5 = -1
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by decide),
            jacobiSym.mod_left]
          exact hj2_3
        have hj3_13 : jacobiSym 3 13 = 1 := by
          change jacobiSym ((3 : ℕ) : ℤ) 13 = 1
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by decide),
            jacobiSym.mod_left]
          exact jacobiSym.one_left 3
        have hj3_17 : jacobiSym 3 17 = -1 := by
          change jacobiSym ((3 : ℕ) : ℤ) 17 = -1
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by decide),
            jacobiSym.mod_left]
          exact hj2_3
        have h6_split : ∀ m : ℕ, jacobiSym 6 m = jacobiSym 2 m * jacobiSym 3 m := fun m ↦ by
          rw [show (6 : ℤ) = 2 * 3 by norm_num, jacobiSym.mul_left]
        have horth : ∀ a b : ℕ,
            (a = 1 ∨ a = 5 ∨ a = 13 ∨ a = 17) →
            (b = 1 ∨ b = 5 ∨ b = 13 ∨ b = 17) →
            jacobiSym 1 a * jacobiSym 1 b + jacobiSym 2 a * jacobiSym 2 b +
              jacobiSym 3 a * jacobiSym 3 b + jacobiSym 6 a * jacobiSym 6 b =
              if b = a then 4 else 0 := by
          intro a b ha hb
          rcases ha with rfl | rfl | rfl | rfl <;>
            rcases hb with rfl | rfl | rfl | rfl <;>
            (simp only [jacobiSym.one_left, jacobiSym.one_right, h6_split,
              hj2_5, hj2_13, hj2_17, hj3_5, hj3_13, hj3_17]; norm_num)
        have hr_val_cases : r.val = 1 ∨ r.val = 5 ∨ r.val = 13 ∨ r.val = 17 := by
          rcases hr_mem with rfl | rfl | rfl | rfl <;> decide
        have hn_val_cases : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 13 ∨ n % 24 = 17 := by
          have hnv : n % 24 = ((n : ZMod 24)).val := (ZMod.val_natCast (n := 24) n).symm
          rw [hnv]
          rcases hadm_zmod24 n hn with h | h | h | h <;> rw [h] <;> decide
        have hC4_expand :
            (∑ c ∈ C4, jacobiSym (c : ℤ) r.val * jacobiSym (c : ℤ) (n % 24)) =
              jacobiSym 1 r.val * jacobiSym 1 (n % 24) +
                jacobiSym 2 r.val * jacobiSym 2 (n % 24) +
                jacobiSym 3 r.val * jacobiSym 3 (n % 24) +
                jacobiSym 6 r.val * jacobiSym 6 (n % 24) := by
          dsimp [C4]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num; ring
        rw [hC4_expand, horth r.val (n % 24) hr_val_cases hn_val_cases]
        have heq_iff : ((n : ZMod 24) = r) ↔ (n % 24 = r.val) := by
          constructor
          · intro h; rw [← ZMod.val_natCast (n := 24) n, h]
          · intro h
            apply ZMod.val_injective
            rw [ZMod.val_natCast (n := 24) n, h]
        by_cases hnr : (n : ZMod 24) = r
        · have hnr' := heq_iff.mp hnr
          simp [hnr, hnr']
        · have hnr' : ¬(n % 24 = r.val) := fun h ↦ hnr (heq_iff.mpr h)
          simp [hnr, hnr']
      -- Rewrite filtered sum as (1/4) ∑_{c ∈ C4} jacobiSym c r.val * S_c(Y)
      have hrew_r :
          (∑ n ∈ (Finset.Icc 1 Y).filter
              (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r),
            ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)) =
          (4 : ℝ)⁻¹ * ∑ c ∈ C4, (jacobiSym (c : ℤ) r.val : ℝ) *
            (∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
              ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ)) := by
        have h1 :
            (∑ n ∈ (Finset.Icc 1 Y).filter
                (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r),
              ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)) =
            ∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
              (if (n : ZMod 24) = r then (1 : ℝ) else 0) *
                (((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases haP : AdmissibleAll n ∧ Nat.Coprime n P
          · rw [if_true_of haP]
            by_cases hnr : (n : ZMod 24) = r
            · have hall : AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r :=
                ⟨haP.1, haP.2, hnr⟩
              rw [if_true_of hall, if_true_of hnr, one_mul]
            · have hnall : ¬(AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) :=
                fun h ↦ hnr h.2.2
              rw [if_false_of hnall, if_false_of hnr, zero_mul]
          · have hnall : ¬(AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) :=
              fun h ↦ haP ⟨h.1, h.2.1⟩
            rw [if_false_of hnall, if_false_of haP]
        rw [h1]
        have h2 :
            (∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
              (if (n : ZMod 24) = r then (1 : ℝ) else 0) *
                (((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ))) =
            ∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
              ∑ c ∈ C4, (4 : ℝ)⁻¹ * (jacobiSym (c : ℤ) r.val : ℝ) *
                (((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ)) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hadm : AdmissibleAll n := (Finset.mem_filter.mp hn).2.1
          rw [hadm_ind n hadm, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [jacobiSym.mul_left, Int.cast_mul]; ring
        rw [h2, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hrew_r, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
      have hC4_card : C4.card = 4 := by decide
      let M_U : ℝ := C_P * (B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
        ((2 : ℝ) ^ P.primeFactors.card)) *
        (U : ℝ) ^ ((13 : ℝ) / 16)
      calc (4 : ℝ)⁻¹ * |∑ c ∈ C4, (jacobiSym (c : ℤ) r.val : ℝ) *
              (∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
                ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ))|
          ≤ (4 : ℝ)⁻¹ * ∑ c ∈ C4, |(jacobiSym (c : ℤ) r.val : ℝ) *
              (∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
                ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (4 : ℝ)⁻¹ * ∑ _c ∈ C4, M_U := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc_mem ↦ ?_) (by norm_num)
            rw [abs_mul]
            have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6 := by
              simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hc_mem; exact hc_mem
            have hj1 : |(jacobiSym (c : ℤ) r.val : ℝ)| ≤ 1 := by
              rcases jacobiSym.trichotomy (c : ℤ) r.val with h | h | h <;> (rw [h]; simp)
            have hYU_r : (Y : ℝ) ≤ (U : ℝ) := by exact_mod_cast hYU
            have hSY : |∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P),
                ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym ((c : ℤ) * (Q : ℤ)) n : ℝ)| ≤ M_U :=
              (hprefix_c c hc_cases Y hY).trans
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg Y) hYU_r (by norm_num))
                  (by dsimp [B_base]; positivity))
            calc |(jacobiSym (c : ℤ) r.val : ℝ)| * _
                ≤ 1 * M_U := mul_le_mul hj1 hSY (abs_nonneg _) zero_le_one
              _ = M_U := one_mul M_U
        _ = (4 : ℝ)⁻¹ * ((C4.card : ℝ) * M_U) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = C_P * B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
              ((2 : ℝ) ^ P.primeFactors.card) *
              (U : ℝ) ^ ((13 : ℝ) / 16) := by
            rw [hC4_card]; dsimp [M_U]; ring
    · -- When r ∉ {1, 5, 13, 17}, the filtered set is empty!
      have hempty : (Finset.Icc 1 Y).filter
          (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n _ ⟨hadm, _, hnr⟩
        apply hr_mem
        rw [← hnr]
        exact hadm_zmod24 n hadm
      rw [hempty, Finset.sum_empty, abs_zero]
      dsimp [B_base]; positivity
  -- Finally, pass from prefix sums Icc 1 Y to interval Icc L U
  rcases L with _ | L'
  · -- L = 0: 0 is not AdmissibleAll (¬Squarefree 0), so Icc 0 U filter equals Icc 1 U filter
    have h0_eq : (Finset.Icc 0 U).filter
        (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) =
        (Finset.Icc 1 U).filter
        (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hnU⟩, hadm, hrest⟩
        have hn0 : n ≠ 0 := fun h0 ↦ not_squarefree_zero (h0 ▸ hadm.1)
        exact ⟨⟨by omega, hnU⟩, hadm, hrest⟩
      · rintro ⟨⟨hn1, hnU⟩, hrest⟩
        exact ⟨⟨by omega, hnU⟩, hrest⟩
    rw [h0_eq]
    refine (hprefix_r U hU le_rfl).trans ?_
    have : 0 ≤ C_P * B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
        ((2 : ℝ) ^ P.primeFactors.card) *
        (U : ℝ) ^ ((13 : ℝ) / 16) := by dsimp [B_base]; positivity
    linarith
  · rcases L'.eq_zero_or_pos with rfl | hL'_pos
    · -- L = 1
      refine (hprefix_r U hU le_rfl).trans ?_
      have : 0 ≤ C_P * B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
          ((2 : ℝ) ^ P.primeFactors.card) *
          (U : ℝ) ^ ((13 : ℝ) / 16) := by dsimp [B_base]; positivity
      linarith
    · -- L = L' + 1 with 1 ≤ L' < U: split Icc 1 U = Icc 1 L' ∪ Icc (L' + 1) U
      have hsplit :
          (Finset.Icc 1 U).filter
            (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) =
          (Finset.Icc 1 L').filter
            (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) ∪
          (Finset.Icc (L' + 1) U).filter
            (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hP_n⟩
          rcases le_or_gt n L' with hle | hgt
          · exact Or.inl ⟨⟨h1, hle⟩, hP_n⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hP_n⟩
        · rintro (⟨⟨h1, h2⟩, hP_n⟩ | ⟨⟨h1, h2⟩, hP_n⟩)
          · exact ⟨⟨h1, by omega⟩, hP_n⟩
          · exact ⟨⟨by omega, h2⟩, hP_n⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 L').filter
            (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r))
          ((Finset.Icc (L' + 1) U).filter
            (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
      have hdiff_sum :
          (∑ n ∈ (Finset.Icc (L' + 1) U).filter
              (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r),
            ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)) =
          (∑ n ∈ (Finset.Icc 1 U).filter
              (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r),
            ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)) -
          (∑ n ∈ (Finset.Icc 1 L').filter
              (fun n ↦ AdmissibleAll n ∧ Nat.Coprime n P ∧ (n : ZMod 24) = r),
            ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ)) := by
        rw [hsplit, Finset.sum_union hdisj]; ring
      rw [hdiff_sum]
      calc |_ - _|
          ≤ |∑ n ∈ (Finset.Icc 1 U).filter _, _| + |∑ n ∈ (Finset.Icc 1 L').filter _, _| :=
            abs_sub _ _
        _ ≤ C_P * B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
              ((2 : ℝ) ^ P.primeFactors.card) *
              (U : ℝ) ^ ((13 : ℝ) / 16) +
            C_P * B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
              ((2 : ℝ) ^ P.primeFactors.card) *
              (U : ℝ) ^ ((13 : ℝ) / 16) :=
            add_le_add (hprefix_r U hU le_rfl) (hprefix_r L' hL'_pos (by omega))
        _ = 2 * C_P * B_base * (Q : ℝ) ^ ((1 : ℝ) / 64) *
              ((2 : ℝ) ^ P.primeFactors.card) *
              (U : ℝ) ^ ((13 : ℝ) / 16) := by ring

end TruthMines.Results.Pi3CongruentSelmerAsymptotics
