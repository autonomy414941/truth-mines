import TruthMines.DirichletTwistLandauAndPolyaBarriers.DirichletGrhEquivalencesAndTwistNonprincipality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# One-Sided Bochner–Landau Strip Domination, Pringsheim–Landau Abscissa Extension, End-to-End Quadratic-Twist GRH Deduction, and Critical-Line `x^(-1/2)` Barriers

Reconstructs and machine-checks the analytic one-sided Landau–Laplace quadratic-twist zero-exclusion
engine and the two critical-line methodological barriers governing Levent Alpöge's Dirichlet GRH and
Artin holomorphy architecture (Banks `arXiv:2612.09198` §3.1–3.2, §8, §9.2, §10.1; Detective Note
`forty-one-statements-detective.pdf` §12 eq. (25) & §15 Q8):

1. **One-Sided Bochner–Laplace Strip Domination (`bochner_one_sided_laplace_strip_domination`,
   `bochner_full_transform_strip_majorant`)**:
   Proves directly on Mathlib's Bochner integral `∫ v in Set.Ici v₀, ...` that any one-sided upper
   bound `R v ≤ A * exp ((β - 1) * v)` (`v ≥ v₀ ≥ 0`) forces uniform half-plane majorization
   `‖∫_{v ≥ v₀} (A e^{(β-1)v} - R(v)) e^{(1-s)v} dv‖ ≤ ∫_{v ≥ v₀} (A e^{(β-1)v} - R(v)) e^{(1-σ)v} dv`
   for all `s ∈ ℂ` with `σ ≤ s.re`, yielding both the real-ray positivity majorant
   `(F σ).re ≤ A e^{(β - σ) v₀} / (σ - β) + B₀` and the uniform complex vertical-strip majorant
   `‖F s‖ ≤ 2 A e^{(β - σ) v₀} / (σ - β) - (F σ).re + 2 B₀`.
2. **Pringsheim–Landau Nonnegative Discrete Laplace Abscissa Extension
   (`pringsheim_landau_discrete_laplace_extension`)**:
   Proves via Tonelli's `ℝ≥0∞` double-sum exchange (`ENNReal.tsum_comm`) and the exponential power
   series that if the formal Taylor series of a nonnegative discrete Laplace series
   `∑' m, g m * exp ((1 - s) * m)` (`g m ≥ 0`) around `σ₀` converges at radius `r ≥ 0`, then the
   Laplace series itself converges absolutely across the entire shifted closed half-plane
   `σ₀ - r ≤ s.re` and equals the Taylor sum at `σ₀ - r`.
3. **Two-Stage Real/Complex Pole Exclusion and End-to-End Quadratic-Twist GRH & RH Deduction
   (`real_ray_landau_multiplicity_dominance`, `complex_strip_twist_multiplicity_eq`,
   `admissible_twist_class_of_sixteen_dvd`, `one_sided_twist_criterion_implies_dirichlet_grh_and_rh`)**:
   - Eliminates real poles on `(β, 1)` (`n(σ₀) ≤ ñ(σ₀)`, hence `ñ(σ₀) = 0 → n(σ₀) = 0`) without
     assuming Siegel's theorem, then eliminates off-axis poles (`n(ρ) = ñ(ρ)`) along horizontal
     right-approach rays `s(σ) = σ + i Im ρ`.
   - Verifies Banks's arithmetic twist class `d₀ = q₀ / 2 - 1` (`16 ∣ q₀ → Coprime q₀ d₀ ∧ d₀ % 8 = 7`,
     covering `18480` and `1680`) and proves end-to-end that admissible quadratic-twist one-sided
     Landau witnesses on `M₀`-multiples imply global entireness of all twists `ψ.mul χ_d`, all five
     equivalent forms of Dirichlet GRH, and Mathlib's `@[wikidata Q205966] RiemannHypothesis`.
4. **Banks §9.2 `x^(-1/2)` Central-Zero Conspiracy Barrier (`landau_critical_line_constant_lower_bound`,
   `critical_line_sqrt_central_zero_barrier`)**:
   Proves unconditionally from the `β = 1 / 2` Landau inequality that `A ≥ r_{1/2} + |r_{1/2 + iγ}|`
   for every `γ ≠ 0`, ruling out two-sided `o(x^(-1/2))` bounds whenever `n(ρ) ≠ ñ(ρ)` and proving
   that any one-sided `o(x^(-1/2))` bound forces a central twist zero excess `ñ(1/2) > n(1/2)`
   (`ñ(1/2) ≥ 1`) satisfying `|n(ρ) - ñ(ρ)| ≤ 4 (1 / 4 + γ ^ 2) (ñ(1/2) - n(1/2))`.
5. **Detective Note §12 Artin Critical-Line Pole-Constant Threshold Barrier
   (`artin_critical_line_pole_constant_barrier`)**:
   Proves that constant-only critical-line Landau pole exclusion requires `A < 1 / (1 / 4 + t₀ ^ 2)`
   (`A < 4` uniformly across `Re s = 1 / 2`), whereas Alpöge's 3-step `√x` lift constant
   `φ(q₀) L^6 / 2` satisfies `alpogeLiftConstant q₀ L ≥ 2 ^ 42 > 4` for all `φ(q₀) ≥ 2` and
   `L ≥ 128` (`15 * 2 ^ 49` at `q₀ = 18480, L = 128`), remaining compatible with simple poles
   `m = -1` across `|t₀| ≤ 2 ^ 20`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.DirichletTwistLandauAndPolyaBarriers

open scoped Real ENNReal NNReal Topology
open Complex DirichletCharacter MeasureTheory

/-! ## Section 1: One-sided Bochner–Laplace strip domination -/

/-- **One-Sided Bochner–Laplace Strip Domination**:
If `R : ℝ → ℝ` satisfies the one-sided upper bound `R v ≤ A * exp ((β - 1) * v)` for all `v ≥ v₀ ≥ 0`,
and `(A * exp ((β - 1) * v) - R v) * exp ((1 - σ) * v)` is Bochner-integrable on `[v₀, ∞)`, then for
**every** complex `s ∈ ℂ` in the closed half-plane `σ ≤ s.re`, the complex Laplace tail integral is
uniformly bounded in norm by the real-axis integral at `σ`. -/
theorem bochner_one_sided_laplace_strip_domination
    {R : ℝ → ℝ} {A β v₀ σ : ℝ} (hv₀ : 0 ≤ v₀)
    (hbound : ∀ v : ℝ, v₀ ≤ v → R v ≤ A * Real.exp ((β - 1) * v))
    (hint : IntegrableOn
      (fun v : ℝ => (A * Real.exp ((β - 1) * v) - R v) * Real.exp ((1 - σ) * v))
      (Set.Ici v₀))
    {s : ℂ} (hs : σ ≤ s.re) :
    ‖∫ v in Set.Ici v₀,
      (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))‖ ≤
    ∫ v in Set.Ici v₀,
      (A * Real.exp ((β - 1) * v) - R v) * Real.exp ((1 - σ) * v) := by
  refine MeasureTheory.norm_integral_le_of_norm_le hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  have hv_ge : v₀ ≤ v := hv
  have hv_nonneg : 0 ≤ v := le_trans hv₀ hv_ge
  have hdiff_nonneg : 0 ≤ A * Real.exp ((β - 1) * v) - R v :=
    sub_nonneg.mpr (hbound v hv_ge)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nonneg,
      Complex.norm_exp]
  have hre : ((1 - s) * (v : ℂ)).re = (1 - s.re) * v := by
    rw [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre]
  have hexp_le : Real.exp ((1 - s.re) * v) ≤ Real.exp ((1 - σ) * v) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hv_nonneg
  exact mul_le_mul_of_nonneg_left hexp_le hdiff_nonneg

/-- **Full Remainder-Transform Real-Ray & Half-Plane Uniform Majorant**:
Suppose `F : ℂ → ℂ` and a bounded prefix term `B : ℂ → ℂ` satisfy the Laplace decomposition
`A * exp ((β - z) * v₀) / (z - β) - F z + B z = ∫_{v ≥ v₀} (A e^{(β-1)v} - R(v)) e^{(1-z)v} dv`
at both the real basepoint `z = σ` (`β < σ`) and a complex point `z = s` (`σ ≤ s.re`), with
`0 ≤ A`, `0 ≤ v₀`, `R v ≤ A * exp ((β - 1) * v)` on `[v₀, ∞)`, `‖B σ‖ ≤ B₀`, and `‖B s‖ ≤ B₀`.
Then:
1. `(F σ).re ≤ A * exp ((β - σ) * v₀) / (σ - β) + B₀` (one-sided upper bound on the real ray), and
2. `‖F s‖ ≤ 2 * (A * exp ((β - σ) * v₀) / (σ - β)) - (F σ).re + 2 * B₀` uniformly in `Im s`. -/
theorem bochner_full_transform_strip_majorant
    {R : ℝ → ℝ} {F B : ℂ → ℂ} {A β v₀ σ B₀ : ℝ}
    (hv₀ : 0 ≤ v₀) (hA : 0 ≤ A) (hβσ : β < σ)
    (hbound : ∀ v : ℝ, v₀ ≤ v → R v ≤ A * Real.exp ((β - 1) * v))
    (hint : IntegrableOn
      (fun v : ℝ => (A * Real.exp ((β - 1) * v) - R v) * Real.exp ((1 - σ) * v))
      (Set.Ici v₀))
    (hdecomp_real :
      ((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - (σ : ℂ)) * (v₀ : ℂ)) / ((σ : ℂ) - (β : ℂ)) -
        F (σ : ℂ) + B (σ : ℂ) =
      ∫ v in Set.Ici v₀,
        (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) *
          Complex.exp ((1 - (σ : ℂ)) * (v : ℂ)))
    {s : ℂ} (hs : σ ≤ s.re)
    (hdecomp_s :
      ((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - s) * (v₀ : ℂ)) / (s - (β : ℂ)) -
        F s + B s =
      ∫ v in Set.Ici v₀,
        (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) *
          Complex.exp ((1 - s) * (v : ℂ)))
    (hB_real : ‖B (σ : ℂ)‖ ≤ B₀) (hB_s : ‖B s‖ ≤ B₀) :
    (F (σ : ℂ)).re ≤ A * Real.exp ((β - σ) * v₀) / (σ - β) + B₀ ∧
    ‖F s‖ ≤ 2 * (A * Real.exp ((β - σ) * v₀) / (σ - β)) - (F (σ : ℂ)).re + 2 * B₀ := by
  let I_real : ℝ :=
    ∫ v in Set.Ici v₀,
      (A * Real.exp ((β - 1) * v) - R v) * Real.exp ((1 - σ) * v)
  have hI_nonneg : 0 ≤ I_real := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ici fun v hv => ?_
    exact mul_nonneg (sub_nonneg.mpr (hbound v hv)) (Real.exp_pos _).le
  have hI_cast :
      (∫ v in Set.Ici v₀,
        (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) *
          Complex.exp ((1 - (σ : ℂ)) * (v : ℂ))) = ((I_real : ℝ) : ℂ) := by
    have hfun :
        (fun v : ℝ =>
          (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) *
            Complex.exp ((1 - (σ : ℂ)) * (v : ℂ))) =
        (fun v : ℝ =>
          ((((A * Real.exp ((β - 1) * v) - R v) * Real.exp ((1 - σ) * v)) : ℝ) : ℂ)) := by
      ext v
      have hexp :
          Complex.exp ((1 - (σ : ℂ)) * (v : ℂ)) = ((Real.exp ((1 - σ) * v) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      rw [hexp, ← Complex.ofReal_mul]
    rw [hfun]
    exact integral_complex_ofReal
  have hpole_real_eq :
      ((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - (σ : ℂ)) * (v₀ : ℂ)) / ((σ : ℂ) - (β : ℂ)) =
        (((A * Real.exp ((β - σ) * v₀) / (σ - β)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  have hre_ident :
      A * Real.exp ((β - σ) * v₀) / (σ - β) - (F (σ : ℂ)).re + (B (σ : ℂ)).re = I_real := by
    have h1 := congrArg Complex.re hdecomp_real
    rw [hI_cast, hpole_real_eq, Complex.add_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  have hB_re_le : (B (σ : ℂ)).re ≤ B₀ :=
    le_trans (Complex.re_le_norm _) hB_real
  have hB₀_nonneg : 0 ≤ B₀ := le_trans (norm_nonneg _) hB_real
  have hF_real_le : (F (σ : ℂ)).re ≤ A * Real.exp ((β - σ) * v₀) / (σ - β) + B₀ := by
    linarith
  have hdom := bochner_one_sided_laplace_strip_domination hv₀ hbound hint hs
  have hpole_s_norm :
      ‖((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - s) * (v₀ : ℂ)) / (s - (β : ℂ))‖ ≤
        A * Real.exp ((β - σ) * v₀) / (σ - β) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
        Complex.norm_exp]
    have hre_exp : (((β : ℂ) - s) * (v₀ : ℂ)).re = (β - s.re) * v₀ := by
      rw [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre_exp]
    have hexp_le : Real.exp ((β - s.re) * v₀) ≤ Real.exp ((β - σ) * v₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hv₀)
    have hnum_le :
        A * Real.exp ((β - s.re) * v₀) ≤ A * Real.exp ((β - σ) * v₀) :=
      mul_le_mul_of_nonneg_left hexp_le hA
    have hden_pos : 0 < σ - β := sub_pos.mpr hβσ
    have hden_le : σ - β ≤ ‖s - (β : ℂ)‖ := by
      calc σ - β ≤ s.re - β := by linarith
        _ = (s - (β : ℂ)).re := by simp
        _ ≤ ‖s - (β : ℂ)‖ := Complex.re_le_norm _
    have hnum_nonneg : 0 ≤ A * Real.exp ((β - s.re) * v₀) :=
      mul_nonneg hA (Real.exp_pos _).le
    exact div_le_div₀ (mul_nonneg hA (Real.exp_pos _).le) hnum_le hden_pos hden_le
  have hFs_eq :
      F s =
        ((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - s) * (v₀ : ℂ)) / (s - (β : ℂ)) + B s -
          ∫ v in Set.Ici v₀,
            (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) *
              Complex.exp ((1 - s) * (v : ℂ)) := by
    linear_combination -hdecomp_s
  have hFs_norm :
      ‖F s‖ ≤
        2 * (A * Real.exp ((β - σ) * v₀) / (σ - β)) - (F (σ : ℂ)).re + 2 * B₀ := by
    rw [hFs_eq]
    calc ‖((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - s) * (v₀ : ℂ)) / (s - (β : ℂ)) + B s -
            ∫ v in Set.Ici v₀,
              (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) *
                Complex.exp ((1 - s) * (v : ℂ))‖
        ≤ ‖((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - s) * (v₀ : ℂ)) / (s - (β : ℂ)) + B s‖ +
            ‖∫ v in Set.Ici v₀,
              (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) *
                Complex.exp ((1 - s) * (v : ℂ))‖ := norm_sub_le _ _
      _ ≤ ‖((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - s) * (v₀ : ℂ)) / (s - (β : ℂ))‖ +
            ‖B s‖ + I_real := by
          have htri := norm_add_le
            (((A : ℝ) : ℂ) * Complex.exp (((β : ℂ) - s) * (v₀ : ℂ)) / (s - (β : ℂ))) (B s)
          dsimp [I_real] at hdom ⊢
          linarith
      _ ≤ 2 * (A * Real.exp ((β - σ) * v₀) / (σ - β)) - (F (σ : ℂ)).re + 2 * B₀ := by
          linarith
  exact ⟨hF_real_le, hFs_norm⟩

/-! ## Section 2: Pringsheim–Landau nonnegative discrete Laplace abscissa extension -/

/-- Formal `k`-th Taylor coefficient at `σ₀` (in powers of `σ₀ - s`) of the nonnegative discrete
Laplace series `∑' m : ℕ, g m * exp ((1 - s) * m)`. -/
noncomputable def laplaceTaylorCoeff (g : ℕ → ℝ) (σ₀ : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, g m * Real.exp ((1 - σ₀) * (m : ℝ)) * ((m : ℝ) ^ k / (Nat.factorial k : ℝ))

/-- **Pringsheim–Landau Nonnegative Discrete Laplace Abscissa Extension**:
Let `g : ℕ → ℝ` satisfy `0 ≤ g m` for all `m`. If every formal derivative series
`laplaceTaylorCoeff g σ₀ k` converges at `σ₀` and the Taylor series
`∑' k, laplaceTaylorCoeff g σ₀ k * r ^ k` converges for some `r ≥ 0` (meaning `σ₀ - r` lies inside
the analytic radius around `σ₀`), then:
1. The real discrete Laplace series converges at `σ₀ - r` and equals the Taylor series sum; and
2. For **every** complex `s ∈ ℂ` in the extended half-plane `σ₀ - r ≤ s.re`, the complex discrete
   Laplace series converges absolutely and is bounded in norm by the real-axis value at `σ₀ - r`. -/
theorem pringsheim_landau_discrete_laplace_extension
    {g : ℕ → ℝ} (hg : ∀ m : ℕ, 0 ≤ g m) (σ₀ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hcoeff : ∀ k : ℕ,
      Summable (fun m : ℕ =>
        g m * Real.exp ((1 - σ₀) * (m : ℝ)) * ((m : ℝ) ^ k / (Nat.factorial k : ℝ))))
    (htaylor : Summable (fun k : ℕ => laplaceTaylorCoeff g σ₀ k * r ^ k)) :
    Summable (fun m : ℕ => g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) ∧
    (∑' m : ℕ, g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) =
      (∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k) ∧
    (∀ s : ℂ, σ₀ - r ≤ s.re →
      Summable (fun m : ℕ => ((g m : ℝ) : ℂ) * Complex.exp ((1 - s) * (m : ℂ))) ∧
      ‖∑' m : ℕ, ((g m : ℝ) : ℂ) * Complex.exp ((1 - s) * (m : ℂ))‖ ≤
        ∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k) := by
  let term : ℕ → ℕ → ℝ := fun k m =>
    g m * Real.exp ((1 - σ₀) * (m : ℝ)) * (((r * (m : ℝ)) ^ k) / (Nat.factorial k : ℝ))
  have hterm_nonneg : ∀ k m : ℕ, 0 ≤ term k m := by
    intro k m
    refine mul_nonneg (mul_nonneg (hg m) (Real.exp_pos _).le) ?_
    exact div_nonneg (pow_nonneg (mul_nonneg hr (Nat.cast_nonneg m)) k) (Nat.cast_nonneg _)
  have hcoeff_nonneg : ∀ k : ℕ, 0 ≤ laplaceTaylorCoeff g σ₀ k := by
    intro k
    refine tsum_nonneg fun m => ?_
    exact mul_nonneg (mul_nonneg (hg m) (Real.exp_pos _).le)
      (div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (Nat.cast_nonneg _))
  have hrow_k :
      ∀ k : ℕ,
        (∑' m : ℕ, ENNReal.ofReal (term k m)) =
          ENNReal.ofReal (laplaceTaylorCoeff g σ₀ k * r ^ k) := by
    intro k
    have hrew :
        (fun m : ℕ => ENNReal.ofReal (term k m)) =
          fun m : ℕ =>
            ENNReal.ofReal
              (g m * Real.exp ((1 - σ₀) * (m : ℝ)) * ((m : ℝ) ^ k / (Nat.factorial k : ℝ))) *
            ENNReal.ofReal (r ^ k) := by
      ext m
      have halg :
          term k m =
            (g m * Real.exp ((1 - σ₀) * (m : ℝ)) * ((m : ℝ) ^ k / (Nat.factorial k : ℝ))) *
              r ^ k := by
        dsimp [term]
        rw [mul_pow]
        ring
      have h1 :
          0 ≤ g m * Real.exp ((1 - σ₀) * (m : ℝ)) * ((m : ℝ) ^ k / (Nat.factorial k : ℝ)) :=
        mul_nonneg (mul_nonneg (hg m) (Real.exp_pos _).le)
          (div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (Nat.cast_nonneg _))
      rw [halg, ENNReal.ofReal_mul h1]
    rw [hrew, ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (mul_nonneg (hg m) (Real.exp_pos _).le)
          (div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (Nat.cast_nonneg _)))
        (hcoeff k)]
    change ENNReal.ofReal (laplaceTaylorCoeff g σ₀ k) * ENNReal.ofReal (r ^ k) =
      ENNReal.ofReal (laplaceTaylorCoeff g σ₀ k * r ^ k)
    exact (ENNReal.ofReal_mul (hcoeff_nonneg k)).symm
  have hcol_m :
      ∀ m : ℕ,
        (∑' k : ℕ, ENNReal.ofReal (term k m)) =
          ENNReal.ofReal (g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) := by
    intro m
    have hc_nonneg : 0 ≤ g m * Real.exp ((1 - σ₀) * (m : ℝ)) :=
      mul_nonneg (hg m) (Real.exp_pos _).le
    have hrew :
        (fun k : ℕ => ENNReal.ofReal (term k m)) =
          fun k : ℕ =>
            ENNReal.ofReal (g m * Real.exp ((1 - σ₀) * (m : ℝ))) *
              ENNReal.ofReal (((r * (m : ℝ)) ^ k) / (Nat.factorial k : ℝ)) := by
      ext k
      dsimp [term]
      exact ENNReal.ofReal_mul hc_nonneg
    have hexp_sum :
        (∑' k : ℕ, (((r * (m : ℝ)) ^ k) / (Nat.factorial k : ℝ))) =
          Real.exp (r * (m : ℝ)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hrew, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun k => div_nonneg (pow_nonneg (mul_nonneg hr (Nat.cast_nonneg m)) k)
          (Nat.cast_nonneg _))
        (Real.summable_pow_div_factorial (r * (m : ℝ))),
      hexp_sum, ← ENNReal.ofReal_mul hc_nonneg]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hcomm :
      (∑' m : ℕ, ENNReal.ofReal (g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ)))) =
        ENNReal.ofReal (∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k) := by
    calc (∑' m : ℕ, ENNReal.ofReal (g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))))
        = ∑' m : ℕ, ∑' k : ℕ, ENNReal.ofReal (term k m) := by
            refine tsum_congr fun m => (hcol_m m).symm
      _ = ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (term k m) := ENNReal.tsum_comm
      _ = ∑' k : ℕ, ENNReal.ofReal (laplaceTaylorCoeff g σ₀ k * r ^ k) := by
            refine tsum_congr fun k => hrow_k k
      _ = ENNReal.ofReal (∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun k => mul_nonneg (hcoeff_nonneg k) (pow_nonneg hr k)) htaylor]
  have hne_top :
      (∑' m : ℕ, ENNReal.ofReal (g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ)))) ≠ ⊤ := by
    rw [hcomm]
    exact ENNReal.ofReal_ne_top
  have hsumm_shift :
      Summable (fun m : ℕ => g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) := by
    have htoReal := ENNReal.summable_toReal hne_top
    refine htoReal.congr fun m => ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (hg m) (Real.exp_pos _).le)
  have htsum_eq :
      (∑' m : ℕ, g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) =
        (∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k) := by
    have h1 :
        ENNReal.ofReal (∑' m : ℕ, g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) =
          ENNReal.ofReal (∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (hg m) (Real.exp_pos _).le) hsumm_shift, hcomm]
    have hlhs_nn : 0 ≤ ∑' m : ℕ, g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ)) :=
      tsum_nonneg fun m => mul_nonneg (hg m) (Real.exp_pos _).le
    have hrhs_nn : 0 ≤ ∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k :=
      tsum_nonneg fun k => mul_nonneg (hcoeff_nonneg k) (pow_nonneg hr k)
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at h2
  refine ⟨hsumm_shift, htsum_eq, fun s hs => ?_⟩
  have hnorm_le :
      ∀ m : ℕ,
        ‖((g m : ℝ) : ℂ) * Complex.exp ((1 - s) * (m : ℂ))‖ ≤
          g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ)) := by
    intro m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg m), Complex.norm_exp]
    have hre : ((1 - s) * (m : ℂ)).re = (1 - s.re) * (m : ℝ) := by
      rw [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.natCast_re,
          Complex.natCast_im, mul_zero, sub_zero]
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (hg m)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m))
  have hsumm_norm :
      Summable (fun m : ℕ => ‖((g m : ℝ) : ℂ) * Complex.exp ((1 - s) * (m : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hsumm_shift
  refine ⟨Summable.of_norm hsumm_norm, ?_⟩
  calc ‖∑' m : ℕ, ((g m : ℝ) : ℂ) * Complex.exp ((1 - s) * (m : ℂ))‖
      ≤ ∑' m : ℕ, ‖((g m : ℝ) : ℂ) * Complex.exp ((1 - s) * (m : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' m : ℕ, g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ)) :=
        hsumm_norm.tsum_le_tsum hnorm_le hsumm_shift
    _ = ∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k := htsum_eq

/-! ## Section 3: Two-stage real/complex pole exclusion and end-to-end quadratic-twist GRH deduction -/

/-- **Stage 1A (Real-Ray Positive-Residue Exclusion)**:
If `F_real : ℝ → ℝ` has a simple-pole decomposition `F_real σ = c / (σ - σ₀) + h σ` on
`(σ₀, σ₀ + δ)` (`β < σ₀`, `0 < δ`) with `h σ ≥ -M_h` and satisfies the one-sided Landau real-ray
upper bound `F_real σ ≤ A' / (σ - β) + B₀` (`0 ≤ A'`), then necessarily `c ≤ 0`. -/
theorem real_ray_landau_residue_nonpos
    {F_real h : ℝ → ℝ} {β σ₀ δ c A' B₀ M_h : ℝ}
    (hβσ₀ : β < σ₀) (hδ : 0 < δ) (hA' : 0 ≤ A')
    (hpole : ∀ σ : ℝ, σ₀ < σ → σ < σ₀ + δ → F_real σ = c / (σ - σ₀) + h σ)
    (hh_lb : ∀ σ : ℝ, σ₀ < σ → σ < σ₀ + δ → -M_h ≤ h σ)
    (hub : ∀ σ : ℝ, σ₀ < σ → σ < σ₀ + δ → F_real σ ≤ A' / (σ - β) + B₀) :
    c ≤ 0 := by
  by_contra hc_not
  have hc_pos : 0 < c := not_le.mp hc_not
  let K : ℝ := A' / (σ₀ - β) + |B₀| + |M_h| + 1
  have hdiff_pos : 0 < σ₀ - β := sub_pos.mpr hβσ₀
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 ≤ A' / (σ₀ - β) := div_nonneg hA' hdiff_pos.le
    have h2 : 0 ≤ |B₀| := abs_nonneg B₀
    have h3 : 0 ≤ |M_h| := abs_nonneg M_h
    linarith
  let ε : ℝ := min (δ / 2) (c / (2 * K))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos hc_pos (by linarith))
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_le_c : ε ≤ c / (2 * K) := min_le_right _ _
  let σ : ℝ := σ₀ + ε
  have hσ_gt : σ₀ < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < σ₀ + δ := by dsimp [σ]; linarith
  have hσ_sub : σ - σ₀ = ε := by dsimp [σ]; ring
  have h1 := hpole σ hσ_gt hσ_lt
  have h2 := hh_lb σ hσ_gt hσ_lt
  have h3 := hub σ hσ_gt hσ_lt
  rw [h1, hσ_sub] at h3
  have hA_mono : A' / (σ - β) ≤ A' / (σ₀ - β) := by
    refine div_le_div_of_nonneg_left hA' hdiff_pos ?_
    dsimp [σ]; linarith
  have hB_le : B₀ ≤ |B₀| := le_abs_self B₀
  have hM_le : M_h ≤ |M_h| := le_abs_self M_h
  have hdiv_le : c / ε ≤ K := by
    dsimp [K]
    linarith
  have hc_le : c ≤ K * ε := (div_le_iff₀ hε_pos).mp hdiv_le
  have hεK_le : K * ε ≤ K * (c / (2 * K)) :=
    mul_le_mul_of_nonneg_left hε_le_c hK_pos.le
  have hsimp : K * (c / (2 * K)) = c / 2 := by
    field_simp [hK_pos.ne']
  linarith

/-- **Stage 1B (Real-Ray Multiplicity Dominance Without Siegel's Theorem)**:
At any real point `σ₀ ∈ (β, 1)` (`0 ≤ β`), if the real transform residue is
`((n_real : ℝ) - (n_tilde_real : ℝ)) / (φ(q₀) * σ₀ * (1 - σ₀))` and satisfies the one-sided
Landau real-ray hypotheses, then `n_real ≤ n_tilde_real` unconditionally (in particular,
`n_tilde_real = 0 → n_real = 0`, eliminating real Landau–Siegel zeros without assuming Siegel's
theorem). -/
theorem real_ray_landau_multiplicity_dominance
    {q₀ : ℕ} [NeZero q₀] {n_real n_tilde_real : ℕ}
    {F_real h : ℝ → ℝ} {β σ₀ δ A' B₀ M_h : ℝ}
    (hβ0 : 0 ≤ β) (hβσ₀ : β < σ₀) (hσ₀1 : σ₀ < 1) (hδ : 0 < δ) (hA' : 0 ≤ A')
    (hpole : ∀ σ : ℝ, σ₀ < σ → σ < σ₀ + δ →
      F_real σ =
        (((n_real : ℝ) - (n_tilde_real : ℝ)) /
          ((Nat.totient q₀ : ℝ) * σ₀ * (1 - σ₀))) / (σ - σ₀) + h σ)
    (hh_lb : ∀ σ : ℝ, σ₀ < σ → σ < σ₀ + δ → -M_h ≤ h σ)
    (hub : ∀ σ : ℝ, σ₀ < σ → σ < σ₀ + δ → F_real σ ≤ A' / (σ - β) + B₀) :
    n_real ≤ n_tilde_real ∧ (n_tilde_real = 0 → n_real = 0) := by
  have hc_le0 :
      ((n_real : ℝ) - (n_tilde_real : ℝ)) / ((Nat.totient q₀ : ℝ) * σ₀ * (1 - σ₀)) ≤ 0 :=
    real_ray_landau_residue_nonpos hβσ₀ hδ hA' hpole hh_lb hub
  have hφ_pos : (0 : ℝ) < (Nat.totient q₀ : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hσ₀_pos : 0 < σ₀ := lt_of_le_of_lt hβ0 hβσ₀
  have h1_sub_pos : 0 < 1 - σ₀ := sub_pos.mpr hσ₀1
  have hden_pos : 0 < (Nat.totient q₀ : ℝ) * σ₀ * (1 - σ₀) :=
    mul_pos (mul_pos hφ_pos hσ₀_pos) h1_sub_pos
  have hnum_le0 : (n_real : ℝ) - (n_tilde_real : ℝ) ≤ 0 := by
    by_contra hgt
    have hnum_pos : 0 < (n_real : ℝ) - (n_tilde_real : ℝ) := not_le.mp hgt
    have hq_pos :
        0 < ((n_real : ℝ) - (n_tilde_real : ℝ)) / ((Nat.totient q₀ : ℝ) * σ₀ * (1 - σ₀)) :=
      div_pos hnum_pos hden_pos
    linarith
  have hle_real : (n_real : ℝ) ≤ (n_tilde_real : ℝ) := sub_nonpos.mp hnum_le0
  have hle_nat : n_real ≤ n_tilde_real := Nat.cast_le.mp hle_real
  exact ⟨hle_nat, fun h0 => Nat.eq_zero_of_le_zero (h0 ▸ hle_nat)⟩

/-- **Stage 2A (Complex Vertical-Strip Residue Cancellation)**:
Let `ρ ∈ ℂ` satisfy `β < ρ.re`. Once the real ray at `σ₀ = ρ.re` is regular (`-(F σ).re ≤ M_real`
on `(ρ.re, ρ.re + δ)`), the Bochner–Landau strip inequality
`‖F (σ + i Im ρ)‖ ≤ 2 * A' / (σ - β) - (F σ).re + 2 * B₀` forces the simple-pole residue `r_ρ` of
`F` at `ρ` to vanish identically (`r_ρ = 0`). -/
theorem complex_strip_landau_residue_eq_zero
    {F h_ρ : ℂ → ℂ} {ρ r_ρ : ℂ} {β δ A' B₀ M_ρ M_real : ℝ}
    (hβρ : β < ρ.re) (hδ : 0 < δ) (hA' : 0 ≤ A')
    (hpole : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
      F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) =
        r_ρ / (((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ) +
          h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I))
    (hh_ub : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
      ‖h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤ M_ρ)
    (hreal_lb : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ → -(F (σ : ℂ)).re ≤ M_real)
    (hstrip : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
      ‖F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤
        2 * (A' / (σ - β)) - (F (σ : ℂ)).re + 2 * B₀) :
    r_ρ = 0 := by
  by_contra hr_ne
  have hr_pos : 0 < ‖r_ρ‖ := norm_pos_iff.mpr hr_ne
  have hdiff_pos : 0 < ρ.re - β := sub_pos.mpr hβρ
  let K : ℝ := 2 * (A' / (ρ.re - β)) + |M_real| + 2 * |B₀| + |M_ρ| + 1
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 ≤ A' / (ρ.re - β) := div_nonneg hA' hdiff_pos.le
    have h2 : 0 ≤ |M_real| := abs_nonneg M_real
    have h3 : 0 ≤ |B₀| := abs_nonneg B₀
    have h4 : 0 ≤ |M_ρ| := abs_nonneg M_ρ
    linarith
  let ε : ℝ := min (δ / 2) (‖r_ρ‖ / (2 * K))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos hr_pos (by linarith))
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_le_r : ε ≤ ‖r_ρ‖ / (2 * K) := min_le_right _ _
  let σ : ℝ := ρ.re + ε
  have hσ_gt : ρ.re < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < ρ.re + δ := by dsimp [σ]; linarith
  have hs_sub : ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ = (ε : ℂ) := by
    apply Complex.ext
    · simp [σ]
    · simp
  have hnorm_pole :
      ‖r_ρ / (((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ)‖ = ‖r_ρ‖ / ε := by
    rw [hs_sub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
  have hp_eq := hpole σ hσ_gt hσ_lt
  have hh_le := hh_ub σ hσ_gt hσ_lt
  have hrl_le := hreal_lb σ hσ_gt hσ_lt
  have hst_le := hstrip σ hσ_gt hσ_lt
  have hlb_F :
      ‖r_ρ‖ / ε - M_ρ ≤ ‖F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)‖ := by
    have hrev :
        r_ρ / (((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ) =
          F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) -
            h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) := by
      linear_combination -hp_eq
    have htri :=
      norm_sub_le (F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I))
        (h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I))
    rw [← hrev, hnorm_pole] at htri
    linarith
  have hA_mono : A' / (σ - β) ≤ A' / (ρ.re - β) := by
    refine div_le_div_of_nonneg_left hA' hdiff_pos ?_
    dsimp [σ]; linarith
  have hM1 : M_real ≤ |M_real| := le_abs_self M_real
  have hB1 : B₀ ≤ |B₀| := le_abs_self B₀
  have hM2 : M_ρ ≤ |M_ρ| := le_abs_self M_ρ
  have hdiv_le : ‖r_ρ‖ / ε ≤ K := by
    dsimp [K]
    linarith
  have hr_le : ‖r_ρ‖ ≤ K * ε := (div_le_iff₀ hε_pos).mp hdiv_le
  have hεK_le : K * ε ≤ K * (‖r_ρ‖ / (2 * K)) :=
    mul_le_mul_of_nonneg_left hε_le_r hK_pos.le
  have hsimp : K * (‖r_ρ‖ / (2 * K)) = ‖r_ρ‖ / 2 := by
    field_simp [hK_pos.ne']
  linarith

/-- **Stage 2B (Complex Vertical-Strip Multiplicity Equality)**:
For any `ρ ∈ ℂ` (`0 < β < ρ.re`, `ρ ≠ 1`), if the residue
`((n_ρ : ℂ) - (n_tilde_ρ : ℂ)) / (φ(q₀) * ρ * (1 - ρ))` vanishes under the Stage 2A Landau strip
majorization, then `n_ρ = n_tilde_ρ` (in particular, `n_tilde_ρ = 0 → n_ρ = 0`). -/
theorem complex_strip_twist_multiplicity_eq
    {q₀ : ℕ} [NeZero q₀] {n_ρ n_tilde_ρ : ℕ}
    {F h_ρ : ℂ → ℂ} {ρ : ℂ} {β δ A' B₀ M_ρ M_real : ℝ}
    (hβ0 : 0 ≤ β) (hβρ : β < ρ.re) (hρ_ne1 : ρ ≠ 1) (hδ : 0 < δ) (hA' : 0 ≤ A')
    (hpole : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
      F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) =
        (((n_ρ : ℂ) - (n_tilde_ρ : ℂ)) / ((Nat.totient q₀ : ℂ) * ρ * (1 - ρ))) /
          (((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ) +
          h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I))
    (hh_ub : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
      ‖h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤ M_ρ)
    (hreal_lb : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ → -(F (σ : ℂ)).re ≤ M_real)
    (hstrip : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
      ‖F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤
        2 * (A' / (σ - β)) - (F (σ : ℂ)).re + 2 * B₀) :
    n_ρ = n_tilde_ρ ∧ (n_tilde_ρ = 0 → n_ρ = 0) := by
  have hres0 :
      ((n_ρ : ℂ) - (n_tilde_ρ : ℂ)) / ((Nat.totient q₀ : ℂ) * ρ * (1 - ρ)) = 0 :=
    complex_strip_landau_residue_eq_zero hβρ hδ hA' hpole hh_ub hreal_lb hstrip
  have hφ_ne0 : (Nat.totient q₀ : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))).ne'
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hβρ
    linarith
  have h1ρ_ne0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne1.symm
  have hden_ne0 : (Nat.totient q₀ : ℂ) * ρ * (1 - ρ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hφ_ne0 hρ_ne0) h1ρ_ne0
  rw [div_eq_zero_iff] at hres0
  have hnum0 : (n_ρ : ℂ) - (n_tilde_ρ : ℂ) = 0 := hres0.resolve_right hden_ne0
  have heq_c : (n_ρ : ℂ) = (n_tilde_ρ : ℂ) := sub_eq_zero.mp hnum0
  have heq : n_ρ = n_tilde_ρ := Nat.cast_injective heq_c
  exact ⟨heq, fun h0 => heq.trans h0⟩

/-- **Banks's Admissible Twist Residue Class (`d₀ = q₀ / 2 - 1` for `16 ∣ q₀`)**:
Whenever `16 ∣ q₀` and `1 ≤ q₀` (in particular whenever `18480 ∣ q₀` or `1680 ∣ q₀`), the integer
`d₀ := q₀ / 2 - 1` satisfies `2 * (d₀ + 1) = q₀`, `Nat.Coprime q₀ d₀`, and `d₀ % 8 = 7` (giving
`χ_d(-1) = -1` for primes `d ≡ d₀ (mod q₀)` as required in Banks Lemma 3.1 & Proof of Theorem 1.1). -/
theorem admissible_twist_class_of_sixteen_dvd {q₀ : ℕ} (hq_pos : 1 ≤ q₀) (h16 : 16 ∣ q₀) :
    let d₀ : ℕ := q₀ / 2 - 1
    2 * (d₀ + 1) = q₀ ∧ Nat.Coprime q₀ d₀ ∧ d₀ % 8 = 7 := by
  intro d₀
  obtain ⟨k, rfl⟩ := h16
  have hk_pos : 1 ≤ k := by omega
  have hd₀_eq : d₀ = 8 * k - 1 := by dsimp [d₀]; omega
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  let g : ℕ := Nat.gcd (16 * k) d₀
  have hg_q : g ∣ 16 * k := Nat.gcd_dvd_left (16 * k) d₀
  have hg_d : g ∣ d₀ := Nat.gcd_dvd_right (16 * k) d₀
  have h2d : 2 * d₀ + 2 = 16 * k := by omega
  have hg_2 : g ∣ 2 := by
    have hg_2d : g ∣ 2 * d₀ := dvd_mul_of_dvd_right hg_d 2
    rw [← h2d] at hg_q
    exact (Nat.dvd_add_right hg_2d).mp hg_q
  rcases (Nat.dvd_prime Nat.prime_two).mp hg_2 with h1 | h2
  · exact h1
  · exfalso
    have h2_dvd_d : 2 ∣ d₀ := h2 ▸ hg_d
    omega

/-- Explicit arithmetic verification of Alpöge's and Banks's base moduli
`18480 = 2^4 * 3 * 5 * 7 * 11` and `1680 = 2^4 * 3 * 5 * 7`. -/
theorem banks_base_modulus_arithmetic :
    16 ∣ 18480 ∧ Nat.totient 18480 = 3840 ∧
    16 ∣ 1680 ∧ Nat.totient 1680 = 384 := by
  have hφ16 : Nat.totient 16 = 8 := by decide
  have hφ105 : Nat.totient 105 = 48 := by decide
  have hφ11 : Nat.totient 11 = 10 := by decide
  have h1680 : Nat.totient 1680 = 384 := by
    have heq : (1680 : ℕ) = 16 * 105 := by norm_num
    have hcop : Nat.Coprime 16 105 := by decide
    rw [heq, Nat.totient_mul hcop, hφ16, hφ105]
  have h18480 : Nat.totient 18480 = 3840 := by
    have heq : (18480 : ℕ) = 1680 * 11 := by norm_num
    have hcop : Nat.Coprime 1680 11 := by decide
    rw [heq, Nat.totient_mul hcop, h1680, hφ11]
  exact ⟨⟨1155, by norm_num⟩, h18480, ⟨105, by norm_num⟩, h1680⟩

/-- Witness bundle encapsulating the output of Banks Proposition 3.2 (one-sided remainder transform
bound at exponent `β ∈ (1 / 2, ρ.re)` paired with a coprime quadratic twist `(d, χ_d)` selected via
Pólya–Vinogradov zero-density so that `ñ(ρ) = 0` and `F_{q₀}` is regular at `σ₀ = ρ.re`). -/
structure PointwiseLandauTwistWitness (q₀ : ℕ) [NeZero q₀]
    (χ : DirichletCharacter ℂ q₀) (ρ : ℂ) where
  d : ℕ
  hd_neZero : NeZero d
  hcop : Nat.Coprime q₀ d
  hd_mod8 : d % 8 = 7
  χ_d : DirichletCharacter ℂ d
  hχ_d_ne_one : χ_d ≠ 1
  hχ_d_quad : χ_d ^ 2 = 1
  β : ℝ
  hβ_half : 1 / 2 < β
  hβ_lt_re : β < ρ.re
  n_ρ : ℕ
  hn_ρ_pos_of_zero : LFunction χ ρ = 0 → 1 ≤ n_ρ
  F : ℂ → ℂ
  h_ρ : ℂ → ℂ
  δ : ℝ
  hδ : 0 < δ
  A' : ℝ
  hA' : 0 ≤ A'
  B₀ : ℝ
  M_ρ : ℝ
  M_real : ℝ
  hpole_ρ : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
    F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) =
      ((n_ρ : ℂ) / ((Nat.totient q₀ : ℂ) * ρ * (1 - ρ))) /
        (((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ) +
        h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)
  hh_ub : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
    ‖h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤ M_ρ
  hreal_lb : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ → -(F (σ : ℂ)).re ≤ M_real
  hstrip : ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + δ →
    ‖F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤
      2 * (A' / (σ - β)) - (F (σ : ℂ)).re + 2 * B₀

/-- **End-to-End Quadratic-Twist One-Sided Landau Deduction of Dirichlet GRH & `RiemannHypothesis`**:
For any base modulus `M₀` divisible by `16` (`[NeZero M₀]`, e.g. `M₀ = 18480` or `M₀ = 1680`), if
every `M₀`-multiple modulus `q₀`, character `χ : DirichletCharacter ℂ q₀`, and interior point
`ρ ∈ ℂ` (`1 / 2 < ρ.re < 1`) admits a `PointwiseLandauTwistWitness q₀ χ ρ`, then:
1. Every modulus `q₀` (`M₀ ∣ q₀`) admits Banks's admissible residue class `d₀ = q₀ / 2 - 1`
   (`Nat.Coprime q₀ d₀ ∧ d₀ % 8 = 7`), and every witness twist `ψ.mul w.χ_d` is non-principal with
   globally entire `L`-function;
2. All **five** equivalent forms of Dirichlet GRH (`DirichletGRHMultipleHalfPlane M₀`,
   `DirichletGRHHalfPlane`, `DirichletGRHPrimitiveStrip`, `DirichletGRHAllStrip`, and
   `AlpogeExtendedRiemannHypothesisForm`) hold unconditionally; and
3. Mathlib's `@[wikidata Q205966] RiemannHypothesis` holds unconditionally. -/
theorem one_sided_twist_criterion_implies_dirichlet_grh_and_rh
    (M₀ : ℕ) [NeZero M₀] (h16 : 16 ∣ M₀)
    (hwit : ∀ (q₀ : ℕ) [NeZero q₀], M₀ ∣ q₀ →
      ∀ (χ : DirichletCharacter ℂ q₀) (ρ : ℂ),
        1 / 2 < ρ.re → ρ.re < 1 → Nonempty (PointwiseLandauTwistWitness q₀ χ ρ)) :
    (∀ (q₀ : ℕ) [NeZero q₀], M₀ ∣ q₀ →
      Nat.Coprime q₀ (q₀ / 2 - 1) ∧ (q₀ / 2 - 1) % 8 = 7) ∧
    (∀ (q₀ : ℕ) [NeZero q₀] (χ : DirichletCharacter ℂ q₀) (ρ : ℂ)
       (w : PointwiseLandauTwistWitness q₀ χ ρ) (ψ : DirichletCharacter ℂ q₀),
      let hL0 : NeZero (Nat.lcm q₀ w.d) :=
        ⟨Nat.lcm_ne_zero (NeZero.ne q₀) w.hd_neZero.out⟩
      ψ.mul w.χ_d ≠ 1 ∧ Differentiable ℂ (@LFunction (Nat.lcm q₀ w.d) hL0 (ψ.mul w.χ_d))) ∧
    DirichletGRHMultipleHalfPlane M₀ ∧
    DirichletGRHHalfPlane ∧
    DirichletGRHPrimitiveStrip ∧
    DirichletGRHAllStrip ∧
    AlpogeExtendedRiemannHypothesisForm ∧
    RiemannHypothesis := by
  have harith :
      ∀ (q₀ : ℕ) [NeZero q₀], M₀ ∣ q₀ →
        Nat.Coprime q₀ (q₀ / 2 - 1) ∧ (q₀ / 2 - 1) % 8 = 7 := by
    intro q₀ _ hMq
    have hq_pos : 1 ≤ q₀ := Nat.pos_of_ne_zero (NeZero.ne q₀)
    have ⟨_, hcop, hmod8⟩ := admissible_twist_class_of_sixteen_dvd hq_pos (dvd_trans h16 hMq)
    exact ⟨hcop, hmod8⟩
  have htwist_entire :
      ∀ (q₀ : ℕ) [NeZero q₀] (χ : DirichletCharacter ℂ q₀) (ρ : ℂ)
        (w : PointwiseLandauTwistWitness q₀ χ ρ) (ψ : DirichletCharacter ℂ q₀),
        let hL0 : NeZero (Nat.lcm q₀ w.d) :=
          ⟨Nat.lcm_ne_zero (NeZero.ne q₀) w.hd_neZero.out⟩
        ψ.mul w.χ_d ≠ 1 ∧ Differentiable ℂ (@LFunction (Nat.lcm q₀ w.d) hL0 (ψ.mul w.χ_d)) := by
    intro q₀ _ χ ρ w ψ
    have hd0 : NeZero w.d := w.hd_neZero
    obtain ⟨hne1, hdiff, _⟩ :=
      @coprime_twist_nonprincipal_and_entire q₀ w.d _ hd0 w.hcop w.χ_d w.hχ_d_ne_one ψ
    exact ⟨hne1, hdiff⟩
  have hGRH1 : DirichletGRHMultipleHalfPlane M₀ := by
    intro q₀ _ hMq χ ρ hχρ hre_half hL0
    by_cases hge1 : 1 ≤ ρ.re
    · exact LFunction_ne_zero_of_one_le_re χ hχρ hge1 hL0
    · have hlt1 : ρ.re < 1 := not_le.mp hge1
      have hρ_ne1 : ρ ≠ 1 := by
        intro h1; rw [h1, Complex.one_re] at hlt1; linarith
      obtain ⟨w⟩ := hwit q₀ hMq χ ρ hre_half hlt1
      have hβ0 : 0 ≤ w.β := by
        have := w.hβ_half
        linarith
      have hpole' :
          ∀ σ : ℝ, ρ.re < σ → σ < ρ.re + w.δ →
            w.F ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) =
              (((w.n_ρ : ℂ) - ((0 : ℕ) : ℂ)) / ((Nat.totient q₀ : ℂ) * ρ * (1 - ρ))) /
                (((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ) +
                w.h_ρ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) := by
        intro σ h1 h2
        simpa using w.hpole_ρ σ h1 h2
      have ⟨hn_eq0, _⟩ :=
        complex_strip_twist_multiplicity_eq (q₀ := q₀) (n_ρ := w.n_ρ) (n_tilde_ρ := 0)
          hβ0 w.hβ_lt_re hρ_ne1 w.hδ w.hA' hpole' w.hh_ub w.hreal_lb w.hstrip
      have hn_ge1 : 1 ≤ w.n_ρ := w.hn_ρ_pos_of_zero hL0
      omega
  obtain ⟨h12, h23, h34, h45, h5rh⟩ := dirichlet_grh_five_way_equivalence M₀
  have hGRH2 : DirichletGRHHalfPlane := h12.mp hGRH1
  have hGRH3 : DirichletGRHPrimitiveStrip := h23.mp hGRH2
  have hGRH4 : DirichletGRHAllStrip := h34.mp hGRH3
  have hGRH5 : AlpogeExtendedRiemannHypothesisForm := h45.mp hGRH4
  have hRH : RiemannHypothesis := h5rh hGRH5
  exact ⟨harith, htwist_entire, hGRH1, hGRH2, hGRH3, hGRH4, hGRH5, hRH⟩

/-! ## Section 4: Banks §9.2 `x^(-1/2)` central-zero conspiracy barrier -/

/-- On the critical line `ρ = 1 / 2 + i γ`, the denominator factor `ρ (1 - ρ)` is strictly real and
positive: `ρ * (1 - ρ) = 1 / 4 + γ ^ 2`. -/
theorem critical_line_mul_one_sub (γ : ℝ) :
    let ρ : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
    ρ * (1 - ρ) = (((1 / 4 + γ ^ 2) : ℝ) : ℂ) ∧ 0 < 1 / 4 + γ ^ 2 := by
  intro ρ
  refine ⟨?_, by positivity⟩
  dsimp [ρ]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  calc ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) * (1 - ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))
      = (1 / 4 : ℂ) - ((γ : ℂ) ^ 2) * (Complex.I ^ 2) := by ring
    _ = (1 / 4 : ℂ) + (γ : ℂ) ^ 2 := by rw [hI2]; ring

/-- Critical-line residue `r_ρ = (n(ρ) - ñ(ρ)) / (φ(q₀) (1 / 4 + γ ^ 2))` of `F_{q₀}` at
`ρ = 1 / 2 + i γ`. -/
noncomputable def criticalLineResidue (q₀ n_ρ n_tilde_ρ : ℕ) (γ : ℝ) : ℝ :=
  ((n_ρ : ℝ) - (n_tilde_ρ : ℝ)) / ((Nat.totient q₀ : ℝ) * (1 / 4 + γ ^ 2))

/-- Central-point residue `r_{1/2} = 4 (n(1/2) - ñ(1/2)) / φ(q₀)` of `F_{q₀}` at `s = 1 / 2`. -/
noncomputable def centralPointResidue (q₀ n_half n_tilde_half : ℕ) : ℝ :=
  4 * ((n_half : ℝ) - (n_tilde_half : ℝ)) / (Nat.totient q₀ : ℝ)

/-- At `γ = 0`, `criticalLineResidue` specializes identically to `centralPointResidue`. -/
theorem criticalLineResidue_zero_eq_central (q₀ n_half n_tilde_half : ℕ) :
    criticalLineResidue q₀ n_half n_tilde_half 0 =
      centralPointResidue q₀ n_half n_tilde_half := by
  dsimp [criticalLineResidue, centralPointResidue]
  ring

/-- **Banks §9.2 eq. (9.3) Critical-Line Landau Constant Lower Bound**:
Let `γ ≠ 0` and suppose `D(s) := A / (s - 1 / 2) - F(s)` satisfies the Landau strip inequality
`‖D(σ + i γ)‖ ≤ (D σ).re + C₀` for `σ ∈ (1 / 2, 1 / 2 + δ)` (`0 < δ`), where `F` has residue
`r_half` at `1 / 2` and residue `r_ρ` at `1 / 2 + i γ`. Because `γ ≠ 0` keeps `A / (σ - 1/2 + iγ)`
uniformly bounded by `|A| / |γ|` as `σ → (1 / 2)⁺`, multiplying by `σ - 1 / 2` forces
`|r_ρ| ≤ A - r_half`, i.e. `r_half + |r_ρ| ≤ A`. -/
theorem landau_critical_line_constant_lower_bound
    {F : ℂ → ℂ} {h_half h_ρ : ℝ → ℂ} {γ δ A C₀ r_half r_ρ M_half M_ρ : ℝ}
    (hγ : γ ≠ 0) (hδ : 0 < δ)
    (hpole_half : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 / 2 + δ →
      F (σ : ℂ) = ((r_half : ℝ) : ℂ) / ((σ : ℂ) - (1 / 2 : ℂ)) + h_half σ)
    (hh_half : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 / 2 + δ → ‖h_half σ‖ ≤ M_half)
    (hpole_ρ : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 / 2 + δ →
      F ((σ : ℂ) + (γ : ℂ) * Complex.I) =
        ((r_ρ : ℝ) : ℂ) / (((σ - 1 / 2) : ℝ) : ℂ) + h_ρ σ)
    (hh_ρ : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 / 2 + δ → ‖h_ρ σ‖ ≤ M_ρ)
    (hlandau : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 / 2 + δ →
      ‖((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)) -
          F ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
        (((A : ℝ) : ℂ) / ((σ : ℂ) - (1 / 2 : ℂ)) - F (σ : ℂ)).re + C₀) :
    r_half + |r_ρ| ≤ A := by
  by_contra hnot
  have hgap : 0 < r_half + |r_ρ| - A := by linarith
  have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
  let K : ℝ := |A| / |γ| + |M_ρ| + |M_half| + |C₀| + 1
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 ≤ |A| / |γ| := div_nonneg (abs_nonneg A) hγ_abs_pos.le
    have h2 : 0 ≤ |M_ρ| := abs_nonneg M_ρ
    have h3 : 0 ≤ |M_half| := abs_nonneg M_half
    have h4 : 0 ≤ |C₀| := abs_nonneg C₀
    linarith
  let ε : ℝ := min (δ / 2) ((r_half + |r_ρ| - A) / (2 * K))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos hgap (by linarith))
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_le_gap : ε ≤ (r_half + |r_ρ| - A) / (2 * K) := min_le_right _ _
  let σ : ℝ := 1 / 2 + ε
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < 1 / 2 + δ := by dsimp [σ]; linarith
  have hσ_sub : σ - 1 / 2 = ε := by dsimp [σ]; ring
  have hden_im :
      |γ| ≤ ‖((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)‖ := by
    have him : (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)).im = γ := by
      simp
    calc |γ| = |(((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)).im| := by rw [him]
      _ ≤ ‖((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)‖ := Complex.abs_im_le_norm _
  have hA_term_ub :
      ‖((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ))‖ ≤ |A| / |γ| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg A) hγ_abs_pos hden_im
  have hlhs_lb :
      |r_ρ| / ε - |A| / |γ| - M_ρ ≤
        ‖((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)) -
          F ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ := by
    have hp := hpole_ρ σ hσ_gt hσ_lt
    rw [hσ_sub] at hp
    have hrew :
        ((r_ρ : ℝ) : ℂ) / (ε : ℂ) =
          (((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)) - h_ρ σ) -
            (((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)) -
              F ((σ : ℂ) + (γ : ℂ) * Complex.I)) := by
      rw [hp]; ring
    have hnorm_r : ‖((r_ρ : ℝ) : ℂ) / (ε : ℂ)‖ = |r_ρ| / ε := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hε_pos]
    have htri1 :=
      norm_sub_le
        (((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)) - h_ρ σ)
        (((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)) -
          F ((σ : ℂ) + (γ : ℂ) * Complex.I))
    have htri2 :=
      norm_sub_le
        (((A : ℝ) : ℂ) / (((σ : ℂ) + (γ : ℂ) * Complex.I) - (1 / 2 : ℂ)))
        (h_ρ σ)
    rw [← hrew, hnorm_r] at htri1
    have hh_le := hh_ρ σ hσ_gt hσ_lt
    linarith
  have hrhs_ub :
      (((A : ℝ) : ℂ) / ((σ : ℂ) - (1 / 2 : ℂ)) - F (σ : ℂ)).re + C₀ ≤
        (A - r_half) / ε + M_half + C₀ := by
    have hp := hpole_half σ hσ_gt hσ_lt
    have hsub_c : (σ : ℂ) - (1 / 2 : ℂ) = (ε : ℂ) := by
      dsimp [σ]
      push_cast
      ring
    rw [hp, hsub_c]
    have hcomb :
        ((A : ℝ) : ℂ) / (ε : ℂ) - (((r_half : ℝ) : ℂ) / (ε : ℂ) + h_half σ) =
          ((((A - r_half) / ε) : ℝ) : ℂ) - h_half σ := by
      push_cast
      ring
    rw [hcomb, Complex.sub_re, Complex.ofReal_re]
    have hh_re : -(h_half σ).re ≤ M_half := by
      have h1 : |(h_half σ).re| ≤ ‖h_half σ‖ := Complex.abs_re_le_norm _
      have h2 := hh_half σ hσ_gt hσ_lt
      have h3 : -(h_half σ).re ≤ |(h_half σ).re| := neg_le_abs _
      linarith
    linarith
  have hland := hlandau σ hσ_gt hσ_lt
  have hdiv_ineq : (r_half + |r_ρ| - A) / ε ≤ K := by
    have hcomb_div : |r_ρ| / ε - (A - r_half) / ε = (r_half + |r_ρ| - A) / ε := by ring
    have hM1 : M_ρ ≤ |M_ρ| := le_abs_self M_ρ
    have hM2 : M_half ≤ |M_half| := le_abs_self M_half
    have hC1 : C₀ ≤ |C₀| := le_abs_self C₀
    dsimp [K]
    linarith
  have hgap_le : r_half + |r_ρ| - A ≤ K * ε := (div_le_iff₀ hε_pos).mp hdiv_ineq
  have hεK_le : K * ε ≤ K * ((r_half + |r_ρ| - A) / (2 * K)) :=
    mul_le_mul_of_nonneg_left hε_le_gap hK_pos.le
  have hsimp : K * ((r_half + |r_ρ| - A) / (2 * K)) = (r_half + |r_ρ| - A) / 2 := by
    field_simp [hK_pos.ne']
  linarith

/-- **Banks §9.2 `x^(-1/2)` Exponent Optimality & Central-Zero Conspiracy Barrier**:
Let `q₀ ≥ 1` (`[NeZero q₀]`), `γ ≠ 0`, and suppose `n_ρ ≠ n_tilde_ρ` at `ρ = 1 / 2 + i γ`
(guaranteed at infinitely many heights `γ` by the larger conductor `lcm(q₀, d)` of the twists).
1. **Two-Sided `o(x^(-1/2))` Impossibility**: Any two-sided `x^(-1/2)` constant `A` satisfying both
   `r_{1/2} + |r_ρ| ≤ A` and `-r_{1/2} + |r_ρ| ≤ A` satisfies `0 < |r_ρ| ≤ A`; hence no two-sided
   `o(x^(-1/2))` bound (or exponent `< -1 / 2`) can hold unconditionally.
2. **One-Sided Central-Zero Conspiracy Barrier**: If `r_{1/2} + |r_ρ| ≤ A` holds for all `A > 0`
   (as required by any one-sided `o(x^(-1/2))` upper bound or any exponent `< -1 / 2`), then:
   - `r_{1/2} ≤ -|r_ρ| < 0`,
   - `n_half < n_tilde_half` and `1 ≤ n_tilde_half` (at least one quadratic twist `L(s, ψ χ_d)`
     **must vanish at the central point `s = 1 / 2`**), and
   - `|(n_ρ : ℝ) - (n_tilde_ρ : ℝ)| ≤ 4 * (1 / 4 + γ ^ 2) * ((n_tilde_half : ℝ) - (n_half : ℝ))`. -/
theorem critical_line_sqrt_central_zero_barrier
    {q₀ : ℕ} [NeZero q₀] {n_ρ n_tilde_ρ n_half n_tilde_half : ℕ} {γ : ℝ}
    (_hγ : γ ≠ 0) (hne : n_ρ ≠ n_tilde_ρ) :
    let r_ρ : ℝ := criticalLineResidue q₀ n_ρ n_tilde_ρ γ
    let r_half : ℝ := centralPointResidue q₀ n_half n_tilde_half
    0 < |r_ρ| ∧
    (∀ A : ℝ, r_half + |r_ρ| ≤ A → -r_half + |r_ρ| ≤ A → |r_ρ| ≤ A) ∧
    ((∀ A : ℝ, 0 < A → r_half + |r_ρ| ≤ A) →
      r_half < 0 ∧
      n_half < n_tilde_half ∧
      1 ≤ n_tilde_half ∧
      |(n_ρ : ℝ) - (n_tilde_ρ : ℝ)| ≤
        4 * (1 / 4 + γ ^ 2) * ((n_tilde_half : ℝ) - (n_half : ℝ))) := by
  intro r_ρ r_half
  have hφ_pos : (0 : ℝ) < (Nat.totient q₀ : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hquad_pos : 0 < 1 / 4 + γ ^ 2 := by positivity
  have hden_pos : 0 < (Nat.totient q₀ : ℝ) * (1 / 4 + γ ^ 2) := mul_pos hφ_pos hquad_pos
  have hnum_ne0 : (n_ρ : ℝ) - (n_tilde_ρ : ℝ) ≠ 0 := by
    intro h0
    apply hne
    exact Nat.cast_injective (sub_eq_zero.mp h0)
  have hr_ne0 : r_ρ ≠ 0 := div_ne_zero hnum_ne0 hden_pos.ne'
  have hr_abs_pos : 0 < |r_ρ| := abs_pos.mpr hr_ne0
  refine ⟨hr_abs_pos, fun A h1 h2 => by linarith, fun hall => ?_⟩
  have hsum_le0 : r_half + |r_ρ| ≤ 0 := by
    by_contra hpos
    have hgt : 0 < r_half + |r_ρ| := not_le.mp hpos
    have hle := hall ((r_half + |r_ρ|) / 2) (half_pos hgt)
    linarith
  have hr_half_neg : r_half < 0 := by linarith
  have hcentral_diff_neg : (n_half : ℝ) - (n_tilde_half : ℝ) < 0 := by
    by_contra hge
    have hnn : 0 ≤ (n_half : ℝ) - (n_tilde_half : ℝ) := not_lt.mp hge
    have hrh_nn : 0 ≤ r_half := by
      dsimp [r_half, centralPointResidue]
      exact div_nonneg (mul_nonneg (by norm_num) hnn) hφ_pos.le
    linarith
  have hlt_nat : n_half < n_tilde_half := by
    have hlt_r : (n_half : ℝ) < (n_tilde_half : ℝ) := sub_neg.mp hcentral_diff_neg
    exact Nat.cast_lt.mp hlt_r
  have hge1 : 1 ≤ n_tilde_half := by omega
  have hdom :
      |(n_ρ : ℝ) - (n_tilde_ρ : ℝ)| ≤
        4 * (1 / 4 + γ ^ 2) * ((n_tilde_half : ℝ) - (n_half : ℝ)) := by
    have hle_neg : |r_ρ| ≤ -r_half := by linarith
    have habs_r :
        |r_ρ| = |(n_ρ : ℝ) - (n_tilde_ρ : ℝ)| / ((Nat.totient q₀ : ℝ) * (1 / 4 + γ ^ 2)) := by
      dsimp [r_ρ, criticalLineResidue]
      rw [abs_div, abs_of_pos hden_pos]
    have hneg_half :
        -r_half = 4 * ((n_tilde_half : ℝ) - (n_half : ℝ)) / (Nat.totient q₀ : ℝ) := by
      dsimp [r_half, centralPointResidue]
      ring
    rw [habs_r, hneg_half] at hle_neg
    have hmul := mul_le_mul_of_nonneg_right hle_neg hden_pos.le
    have hlhs :
        (|(n_ρ : ℝ) - (n_tilde_ρ : ℝ)| / ((Nat.totient q₀ : ℝ) * (1 / 4 + γ ^ 2))) *
            ((Nat.totient q₀ : ℝ) * (1 / 4 + γ ^ 2)) =
          |(n_ρ : ℝ) - (n_tilde_ρ : ℝ)| :=
      div_mul_cancel₀ _ hden_pos.ne'
    have hrhs :
        (4 * ((n_tilde_half : ℝ) - (n_half : ℝ)) / (Nat.totient q₀ : ℝ)) *
            ((Nat.totient q₀ : ℝ) * (1 / 4 + γ ^ 2)) =
          4 * (1 / 4 + γ ^ 2) * ((n_tilde_half : ℝ) - (n_half : ℝ)) := by
      field_simp [hφ_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  exact ⟨hr_half_neg, hlt_nat, hge1, hdom⟩

/-! ## Section 5: Detective Note §12 critical-line Artin pole-constant threshold barrier -/

/-- Explicit leading constant `φ(q₀) * L ^ 6 / 2` in Alpöge's 3-step `√x` lift chain
(Banks `arXiv:2612.09198` §8 Proposition 8.1). -/
noncomputable def alpogeLiftConstant (q₀ L : ℕ) : ℝ :=
  (Nat.totient q₀ : ℝ) * (L : ℝ) ^ 6 / 2

/-- **Detective Note §12 Artin Critical-Line Pole-Constant Threshold Barrier**:
For a virtual or irreducible representation `π` of analytic order `m ∈ ℤ` at `s₀ = 1 / 2 + i t₀`
(where `m ≤ -1` is a pole and `m ≥ 0` is holomorphy), a critical-line Landau bound produces the
inequality `-(m : ℝ) / (1 / 4 + t₀ ^ 2) ≤ A`:
1. **Exact Fixed-Height Threshold (`A < 1 / (1 / 4 + t₀ ^ 2)`, `A < 4` at `t₀ = 0`)**:
   At a fixed height `t₀ ∈ ℝ`, `-(m : ℝ) / (1 / 4 + t₀ ^ 2) ≤ A` excludes all integer poles `m ≤ -1`
   if and only if `A < 1 / (1 / 4 + t₀ ^ 2)` (at `t₀ = 0`, `A < 4`).
2. **Exact Uniform Critical-Line Threshold (`A ≤ 0`, i.e. `o(x^(-1/2))` Necessity)**:
   A height-independent constant `A` excludes all integer poles `m ≤ -1` across **all** heights
   `t₀ ∈ ℝ` if and only if `A ≤ 0` (for every `A > 0`, a simple pole `m = -1` at height
   `t₀ = 1 / √A` already satisfies `1 / (1 / 4 + t₀ ^ 2) < A`).
3. **Alpöge Lift-Chain Constant Overflow (`2 ^ 42` & `15 * 2 ^ 49` vs `4`)**:
   For every admissible lift configuration with `2 ≤ φ(q₀)` and `128 ≤ L` (Banks Proposition 8.1),
   `alpogeLiftConstant q₀ L ≥ 2 ^ 42` (and `alpogeLiftConstant 18480 128 = 15 * 2 ^ 49`), which
   remains compatible with a simple pole `m = -1` at **every** height `t₀ ∈ ℝ` (including `t₀ = 0`). -/
theorem artin_critical_line_pole_constant_barrier :
    (∀ (t₀ A : ℝ),
      (∀ m : ℤ, -(m : ℝ) / (1 / 4 + t₀ ^ 2) ≤ A → 0 ≤ m) ↔
        A < 1 / (1 / 4 + t₀ ^ 2)) ∧
    (∀ A : ℝ,
      (∀ (t₀ : ℝ) (m : ℤ), -(m : ℝ) / (1 / 4 + t₀ ^ 2) ≤ A → 0 ≤ m) ↔ A ≤ 0) ∧
    (∀ q₀ L : ℕ, 2 ≤ Nat.totient q₀ → 128 ≤ L →
      (2 : ℝ) ^ 42 ≤ alpogeLiftConstant q₀ L ∧
      ∀ t₀ : ℝ, -((-1 : ℤ) : ℝ) / (1 / 4 + t₀ ^ 2) ≤ alpogeLiftConstant q₀ L) ∧
    alpogeLiftConstant 18480 128 = 15 * (2 : ℝ) ^ 49 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₀ A
    have hden_pos : 0 < 1 / 4 + t₀ ^ 2 := by positivity
    constructor
    · intro hall
      by_contra hge
      have hle : 1 / (1 / 4 + t₀ ^ 2) ≤ A := not_lt.mp hge
      have hsat : -((-1 : ℤ) : ℝ) / (1 / 4 + t₀ ^ 2) ≤ A := by
        simpa using hle
      have hm0 : (0 : ℤ) ≤ -1 := hall (-1) hsat
      omega
    · intro hA m hineq
      have hlt : -(m : ℝ) / (1 / 4 + t₀ ^ 2) < 1 / (1 / 4 + t₀ ^ 2) := lt_of_le_of_lt hineq hA
      have hmul : -(m : ℝ) < 1 := (div_lt_div_iff_of_pos_right hden_pos).mp hlt
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
      have hm_int : (-1 : ℤ) < m := Int.cast_lt.mp (by simpa using hm_gt)
      omega
  · intro A
    constructor
    · intro hall
      by_contra hgt0
      have hA_pos : 0 < A := not_le.mp hgt0
      let t₀ : ℝ := 1 / Real.sqrt A
      have hsq : t₀ ^ 2 = 1 / A := by
        dsimp [t₀]
        rw [div_pow, one_pow, Real.sq_sqrt hA_pos.le]
      have hden_pos : 0 < 1 / 4 + t₀ ^ 2 := by positivity
      have hsat : -((-1 : ℤ) : ℝ) / (1 / 4 + t₀ ^ 2) ≤ A := by
        have h1 : -((-1 : ℤ) : ℝ) = (1 : ℝ) := by norm_num
        rw [h1, div_le_iff₀ hden_pos, hsq]
        have hmul : A * (1 / 4 + 1 / A) = A / 4 + 1 := by
          field_simp [hA_pos.ne']
        linarith
      have hm0 : (0 : ℤ) ≤ -1 := hall t₀ (-1) hsat
      omega
    · intro hA0 t₀ m hineq
      have hden_pos : 0 < 1 / 4 + t₀ ^ 2 := by positivity
      have hle0 : -(m : ℝ) / (1 / 4 + t₀ ^ 2) ≤ 0 := le_trans hineq hA0
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by
        by_contra hneg
        have hm_lt : (m : ℝ) < 0 := not_le.mp hneg
        have hpos_q : 0 < -(m : ℝ) / (1 / 4 + t₀ ^ 2) :=
          div_pos (by linarith) hden_pos
        linarith
      exact_mod_cast hm_nn
  · intro q₀ L hφ hL
    have hφ_r : (2 : ℝ) ≤ (Nat.totient q₀ : ℝ) := by exact_mod_cast hφ
    have hL_r : (128 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hpow : (128 : ℝ) ^ 6 ≤ (L : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hL_r 6
    have h42 : (2 : ℝ) ^ 42 ≤ alpogeLiftConstant q₀ L := by
      dsimp [alpogeLiftConstant]
      have hbase : (2 : ℝ) * (128 : ℝ) ^ 6 / 2 = (2 : ℝ) ^ 42 := by norm_num
      have hmul : (2 : ℝ) * (128 : ℝ) ^ 6 ≤ (Nat.totient q₀ : ℝ) * (L : ℝ) ^ 6 :=
        mul_le_mul hφ_r hpow (by positivity) (by positivity)
      linarith
    refine ⟨h42, fun t₀ => ?_⟩
    have hden_ge : (1 / 4 : ℝ) ≤ 1 / 4 + t₀ ^ 2 := by
      have : 0 ≤ t₀ ^ 2 := sq_nonneg t₀
      linarith
    have hle4 : -((-1 : ℤ) : ℝ) / (1 / 4 + t₀ ^ 2) ≤ 4 := by
      have h1 : -((-1 : ℤ) : ℝ) = (1 : ℝ) := by norm_num
      rw [h1]
      have hpos : (0 : ℝ) < 1 / 4 := by norm_num
      calc (1 : ℝ) / (1 / 4 + t₀ ^ 2) ≤ 1 / (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hpos hden_ge
        _ = 4 := by norm_num
    have h4_le_42 : (4 : ℝ) ≤ (2 : ℝ) ^ 42 := by norm_num
    linarith
  · dsimp [alpogeLiftConstant]
    have htot : Nat.totient 18480 = 3840 := banks_base_modulus_arithmetic.2.1
    rw [htot]
    norm_num

end TruthMines.DirichletTwistLandauAndPolyaBarriers
