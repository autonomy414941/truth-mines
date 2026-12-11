import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpened Critical-Space `L² ∩ L³` A Posteriori Stability and Multi-Window Global Strong Solutions

In *"A posteriori existence of strong solutions to the Navier–Stokes equations in 3D"*
(`arXiv:2509.25105v1`, September 29, 2025 / August 24, 2026), Aaron Brunk, Jan Giesselmann, and
Tabea Tscherpel established the first computable a posteriori strong-solution existence criterion
for the 3D periodic incompressible Navier–Stokes equations in the scaling-critical space
`L^∞(0, T'; L³(𝕋³))` (based on Iskauriaza–Serëgin–Šverák 2003 / Albritton–Barker 2020).

Two central bottlenecks remain open in `arXiv:2509.25105v1` (highlighted in Section 1
"Perspectives", Remark 16, Section 7, and Truth Mines frontier problem
`navier-stokes-3d-a-posteriori-strong-solutions`):

1. **Sub-optimal nonlinear Gronwall constants**: Lemma 14 and Theorem 15 Condition (42) require
   `8 (1 + T') (B₁ (8 A M)^(2/3) + B₂ (8 A M)^(1/3)) ≤ 1`,
   imposing a prefactor `8 · 8^(2/3) = 32` on the critical `L³` nonlinear term `B₁ (A M)^(2/3)` and
   `8 · 8^(1/3) = 16` on `B₂ (A M)^(1/3)`.
2. **Exponential-in-`T` single-shot barrier vs. global (`[0, ∞)`) strong solutions for large data**:
   In a single shot on `[0, T]`, `M = exp(∫_0^T α(s) ds)` grows exponentially in `T`, preventing
   direct long-time certification (`arXiv:2509.25105v1`, Remark 16).

This module proves three main results (with explicit regularity and PDE-abstraction scope):

1. **Dissipation-Absorption Nonlinear Gronwall Estimate for Continuous `(g₁, α)` and Integrable `g₂`
   (`sharpened_bgt_envelope_gronwall` and `sharpened_bgt_two_factor_criterion`)**:
   By absorbing `Φ(R) ∫_0^t g₂(s) ds` directly into the viscous dissipation term on the left-hand
   side and grouping `Φ(R) ∫_0^t g₁(s) ds` into the linear Gronwall exponent `α(s) + Φ(R)`, we
   prove under `ContinuousOn g₁ [0, T']`, `IntegrableOn g₂ [0, T']`, and `ContinuousOn α [0, T']`
   (note: BGT Lemma 14 works more generally for integrable `g₂` and essentially bounded
   `α ∈ L^∞(0, T')`) that the `2`-factor algebraic threshold
   `2 (1 + T') (B₁ (2 A M)^(2/3) + B₂ (2 A M)^(1/3)) ≤ 1`
   (and more generally any envelope `R > 0` with `Φ(R) < 1` and `A M exp(T' Φ(R)) < R`), tightening
   the critical `L³` threshold by `2^(10/3) > 10` (over `32×` larger allowable residual `A M`),
   tightening the `W^(1,2)` coupling term by `2^(8/3) > 6.34` (`256×` larger `A M`), and recovering
   exact weak-strong uniqueness (`g₁ ≡ 0`, `∫ g₂ = 0`) at `A = 0` with zero condition on `B₁, B₂`.
2. **Conditional Multi-Window Restarting + Leray Dissipation Globalisation on Abstract Trajectories
   and Refutation of Uncoupled Universal Certifiability
   (`multiwindow_aposteriori_global_strong_solution`, `not_abstract_multiwindow_certifiability`)**:
   Conditional on an abstract `UnforcedPeriodicNSTrajectory` record (which takes `IsStrongUpTo`,
   critical-`L³` continuation `hcritical_l3_continuation`, and small-enstrophy globalization
   `hsmall_enstrophy_global` as axiomatized trajectory fields rather than proving them from the PDE)
   with arbitrary finite initial kinetic energy `E₀ ≥ 0`, covering `[0, T_hor]` for any
   `T_hor > E₀ / (ν · ε_crit)` by `K` certified continuous-`(g₁, α)` / integrable-`g₂` windows
   `[t_k, t_{k+1}]` implies `∀ T ≥ 0, traj.IsStrongUpTo T` without smallness assumptions on `E₀`.
   Conversely, universal multi-window certifiability over arbitrary `UnforcedPeriodicNSTrajectory`
   records is false (`not_abstract_multiwindow_certifiability`): because the abstract record does
   not couple `l3NormCube` to `l2NormSq` and `gradL2NormSq` through a common velocity field,
   `uncoupledInverseL3Counterexample` (`E₀ = 0`, `l2NormSq ≡ 0`, `gradL2NormSq ≡ 0`,
   `l3NormCube t = t⁻¹`) satisfies all record fields while forcing every certified window starting
   at `0` to satisfy `t₁ = 0`.
3. **Direct A Posteriori Enstrophy Handover Certificate (`aposteriori_enstrophy_handover_certificate`)**:
   Uses the sharpened dissipation error bound `∫_{t₀}^{t₁} g₂ ≤ 2 √e A M` (`g₂ = (ν/4) ‖∇e‖_{L²}²`)
   to certify `∃ t_* ∈ [t₀, t₁], ‖∇u(t_*)‖_{L²}² ≤ ε_crit` directly from a single verified window
   whenever `(2 / (t₁ - t₀)) ∫_{t₀}^{t₁} ‖∇û‖_{L²}² + (16 √e / (ν (t₁ - t₀))) A M ≤ ε_crit`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.NavierStokes3DOrbitAndAPosteriori

/-! ## Continuous Linear Integral Gronwall Inequality on `[t₀, t₁]` -/

private def clampIcc (t₀ t₁ x : ℝ) : ℝ :=
  max t₀ (min t₁ x)

private theorem clampIcc_mem {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (x : ℝ) :
    clampIcc t₀ t₁ x ∈ Set.Icc t₀ t₁ :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private theorem clampIcc_eq_of_mem {t₀ t₁ x : ℝ} (hx : x ∈ Set.Icc t₀ t₁) :
    clampIcc t₀ t₁ x = x := by
  dsimp [clampIcc]
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem continuous_clampIcc (t₀ t₁ : ℝ) : Continuous (clampIcc t₀ t₁) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Continuous integral Gronwall inequality on `[t₀, t₁]`:
if `g(t) ≤ C + ∫_{t₀}^t α(s) g(s) ds` on `[t₀, t₁]` with `C ≥ 0` and `α ≥ 0`, then
`g(t) ≤ C · exp(∫_{t₀}^t α(s) ds)` for every `t ∈ [t₀, t₁]`. -/
theorem continuousOn_linear_gronwall {t₀ t₁ C : ℝ} {g α : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (_hC : 0 ≤ C)
    (hg : ContinuousOn g (Set.Icc t₀ t₁))
    (hα : ContinuousOn α (Set.Icc t₀ t₁))
    (hα_nn : ∀ s ∈ Set.Icc t₀ t₁, 0 ≤ α s)
    (hineq : ∀ t ∈ Set.Icc t₀ t₁, g t ≤ C + ∫ s in t₀..t, α s * g s) :
    ∀ t ∈ Set.Icc t₀ t₁, g t ≤ C * Real.exp (∫ s in t₀..t, α s) := by
  let gClamped : ℝ → ℝ := fun x => g (clampIcc t₀ t₁ x)
  let αClamped : ℝ → ℝ := fun x => α (clampIcc t₀ t₁ x)
  have hgC : Continuous gClamped :=
    hg.comp_continuous (continuous_clampIcc t₀ t₁) (clampIcc_mem ht₀₁)
  have hαC : Continuous αClamped :=
    hα.comp_continuous (continuous_clampIcc t₀ t₁) (clampIcc_mem ht₀₁)
  have hαC_nn : ∀ x : ℝ, 0 ≤ αClamped x :=
    fun x => hα_nn _ (clampIcc_mem ht₀₁ x)
  have hint_α_eq : ∀ t ∈ Set.Icc t₀ t₁,
      (∫ s in t₀..t, αClamped s) = ∫ s in t₀..t, α s := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    dsimp [αClamped]
    rw [clampIcc_eq_of_mem ⟨hs.1, hs.2.trans ht.2⟩]
  have hint_prod_eq : ∀ t ∈ Set.Icc t₀ t₁,
      (∫ s in t₀..t, αClamped s * gClamped s) = ∫ s in t₀..t, α s * g s := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_mem : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [αClamped, gClamped]
    rw [clampIcc_eq_of_mem hs_mem]
  let I : ℝ → ℝ := fun x => C + ∫ s in t₀..x, αClamped s * gClamped s
  let J : ℝ → ℝ := fun x => ∫ s in t₀..x, αClamped s
  let ψ : ℝ → ℝ := fun x => I x * Real.exp (-J x)
  have hI_deriv : ∀ x : ℝ, HasDerivAt I (αClamped x * gClamped x) x := by
    intro x
    simpa [I] using ((hαC.mul hgC).integral_hasStrictDerivAt t₀ x).hasDerivAt.const_add C
  have hJ_deriv : ∀ x : ℝ, HasDerivAt J (αClamped x) x :=
    fun x => (hαC.integral_hasStrictDerivAt t₀ x).hasDerivAt
  have hψ_deriv : ∀ x : ℝ,
      HasDerivAt ψ (αClamped x * (gClamped x - I x) * Real.exp (-J x)) x := by
    intro x
    have hexp : HasDerivAt (fun y => Real.exp (-J y)) (Real.exp (-J x) * (-αClamped x)) x :=
      (hJ_deriv x).neg.exp
    have hmul := (hI_deriv x).mul hexp
    convert hmul using 1
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc t₀ t₁) :=
    fun x _ => (hψ_deriv x).differentiableAt.continuousAt.continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Icc t₀ t₁)) :=
    fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt
  have hψ_anti : AntitoneOn ψ (Set.Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hψ_cont hψ_diff ?_
    intro x hx
    have hx_mem : x ∈ Set.Icc t₀ t₁ := interior_subset hx
    rw [(hψ_deriv x).deriv]
    have hg_le_I : gClamped x ≤ I x := by
      dsimp [gClamped, I]
      rw [clampIcc_eq_of_mem hx_mem, hint_prod_eq x hx_mem]
      exact hineq x hx_mem
    have hdiff_nonpos : gClamped x - I x ≤ 0 := by linarith
    have hprod_nonpos : αClamped x * (gClamped x - I x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hαC_nn x) hdiff_nonpos
    exact mul_nonpos_of_nonpos_of_nonneg hprod_nonpos (Real.exp_nonneg _)
  intro t ht
  have hψ_le : ψ t ≤ ψ t₀ := hψ_anti ⟨le_refl t₀, ht₀₁⟩ ht ht.1
  have hψ_t₀ : ψ t₀ = C := by
    dsimp [ψ, I, J]
    simp
  have hI_le : I t ≤ C * Real.exp (J t) := by
    have hmul := mul_le_mul_of_nonneg_right (hψ_t₀ ▸ hψ_le) (Real.exp_nonneg (J t))
    dsimp [ψ] at hmul
    have hexp_cancel : I t * Real.exp (-J t) * Real.exp (J t) = I t := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hg_le_I : g t ≤ I t := by
    dsimp [I]
    rw [hint_prod_eq t ht]
    exact hineq t ht
  rw [← hint_α_eq t ht]
  exact hg_le_I.trans hI_le

/-! ## Sharpened Dissipation-Absorption Nonlinear Gronwall Theorem (`arXiv:2509.25105v1`) -/

/-- Nonlinear amplification polynomial `Φ(R) = B₁ R^β₁ + B₂ R^β₂` appearing in Brunk,
Giesselmann, and Tscherpel (`arXiv:2509.25105v1`, Lemma 14 and Theorem 15, where `β₁ = 2/3`
and `β₂ = 1/3`). -/
noncomputable def bgtPhi (B₁ B₂ β₁ β₂ R : ℝ) : ℝ :=
  B₁ * R ^ β₁ + B₂ * R ^ β₂

/-- Brunk–Giesselmann–Tscherpel Condition (42) left-hand side (`arXiv:2509.25105v1`, Theorem 15). -/
noncomputable def bgtCondition42LHS (T' B₁ B₂ A M : ℝ) : ℝ :=
  8 * (1 + T') * bgtPhi B₁ B₂ (2 / 3) (1 / 3) (8 * A * M)

/-- Our sharpened dissipation-absorption left-hand side replacing Condition (42). -/
noncomputable def sharpenedBGTConditionLHS (T' B₁ B₂ A M : ℝ) : ℝ :=
  2 * (1 + T') * bgtPhi B₁ B₂ (2 / 3) (1 / 3) (2 * A * M)

theorem bgtPhi_nonneg {B₁ B₂ β₁ β₂ R : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hR : 0 ≤ R) :
    0 ≤ bgtPhi B₁ B₂ β₁ β₂ R := by
  dsimp [bgtPhi]
  positivity

theorem bgtPhi_mono {B₁ B₂ β₁ β₂ R₁ R₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hR₁ : 0 ≤ R₁) (h12 : R₁ ≤ R₂) :
    bgtPhi B₁ B₂ β₁ β₂ R₁ ≤ bgtPhi B₁ B₂ β₁ β₂ R₂ := by
  dsimp [bgtPhi]
  have hp1 : R₁ ^ β₁ ≤ R₂ ^ β₁ := Real.rpow_le_rpow hR₁ h12 hβ₁
  have hp2 : R₁ ^ β₂ ≤ R₂ ^ β₂ := Real.rpow_le_rpow hR₁ h12 hβ₂
  nlinarith

/-- Pointwise integral stability inequality (the exact PDE output of Proposition 13 of
`arXiv:2509.25105v1`) implies the prefix-monotone stability hypothesis on `[0, τ] ⊆ [0, T']`. -/
theorem prefix_stability_of_pointwise_proposition13
    {T' A B₁ B₂ β₁ β₂ : ℝ} {g₁ g₂ α : ℝ → ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T'))
    (hg₂ : ContinuousOn g₂ (Set.Icc 0 T'))
    (hg₁_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₁ s)
    (hg₂_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₂ s)
    (hprop13 : ∀ t ∈ Set.Icc 0 T',
      g₁ t + (∫ s in (0 : ℝ)..t, g₂ s) ≤
        A + (∫ s in (0 : ℝ)..t, α s * g₁ s) +
          ∫ s in (0 : ℝ)..t, bgtPhi B₁ B₂ β₁ β₂ (g₁ s) * (g₁ s + g₂ s)) :
    ∀ τ ∈ Set.Icc 0 T', ∀ R : ℝ, 0 ≤ R → (∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R) →
      ∀ t ∈ Set.Icc 0 τ,
        g₁ t + (∫ s in (0 : ℝ)..t, g₂ s) ≤
          A + (∫ s in (0 : ℝ)..t, α s * g₁ s) +
            bgtPhi B₁ B₂ β₁ β₂ R * ∫ s in (0 : ℝ)..t, (g₁ s + g₂ s) := by
  intro τ hτ R _ hbound t ht
  have ht_T' : t ∈ Set.Icc 0 T' := ⟨ht.1, ht.2.trans hτ.2⟩
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T' := fun s hs => ⟨hs.1, hs.2.trans ht_T'.2⟩
  have hcont_sum : ContinuousOn (fun s => g₁ s + g₂ s) (Set.Icc 0 t) :=
    (hg₁.mono hsub_t).add (hg₂.mono hsub_t)
  have hcont_phi : ContinuousOn (fun s => bgtPhi B₁ B₂ β₁ β₂ (g₁ s)) (Set.Icc 0 t) := by
    dsimp [bgtPhi]
    have hr1 : ContinuousOn (fun s => (g₁ s) ^ β₁) (Set.Icc 0 t) :=
      (hg₁.mono hsub_t).rpow_const fun _ _ => Or.inr hβ₁
    have hr2 : ContinuousOn (fun s => (g₁ s) ^ β₂) (Set.Icc 0 t) :=
      (hg₁.mono hsub_t).rpow_const fun _ _ => Or.inr hβ₂
    exact (continuousOn_const.mul hr1).add (continuousOn_const.mul hr2)
  have hint1 : IntervalIntegrable (fun s => bgtPhi B₁ B₂ β₁ β₂ (g₁ s) * (g₁ s + g₂ s))
      MeasureTheory.volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (hcont_phi.mul hcont_sum).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun s => bgtPhi B₁ B₂ β₁ β₂ R * (g₁ s + g₂ s))
      MeasureTheory.volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (continuousOn_const.mul hcont_sum).integrableOn_Icc
  have hdom : (∫ s in (0 : ℝ)..t, bgtPhi B₁ B₂ β₁ β₂ (g₁ s) * (g₁ s + g₂ s)) ≤
      bgtPhi B₁ B₂ β₁ β₂ R * ∫ s in (0 : ℝ)..t, (g₁ s + g₂ s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 ?_
    intro s hs
    have hs_τ : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hs_T' : s ∈ Set.Icc 0 T' := hsub_t hs
    have hphi_le := bgtPhi_mono hB₁ hB₂ hβ₁ hβ₂ (hg₁_nn s hs_T') (hbound s hs_τ)
    have hsum_nn : 0 ≤ g₁ s + g₂ s := add_nonneg (hg₁_nn s hs_T') (hg₂_nn s hs_T')
    exact mul_le_mul_of_nonneg_right hphi_le hsum_nn
  linarith [hprop13 t ht_T']

/-- **General Envelope Dissipation-Absorption Nonlinear Gronwall Theorem**:
For any candidate envelope `R > 0` satisfying `Φ(R) < 1` and
`A · exp(∫_0^{T'} α) · exp(T' · Φ(R)) < R`, absorbing `Φ(R) ∫_0^t g₂` into the viscous
dissipation on the left and `Φ(R) ∫_0^t g₁` into the linear Gronwall exponent yields
`g₁(t) + (1 - Φ(R)) ∫_0^t g₂(s) ds ≤ A · exp(∫_0^{T'} α) · exp(T' · Φ(R)) < R`
for every `t ∈ [0, T']`. -/
theorem sharpened_bgt_envelope_gronwall
    {T' A B₁ B₂ β₁ β₂ R : ℝ} {g₁ g₂ α : ℝ → ℝ}
    (hT' : 0 ≤ T') (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hR : 0 < R)
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T'))
    (hg₂ : MeasureTheory.IntegrableOn g₂ (Set.Icc 0 T') MeasureTheory.volume)
    (hα : ContinuousOn α (Set.Icc 0 T'))
    (hg₁_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₁ s)
    (hg₂_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₂ s)
    (hα_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ α s)
    (hprefix : ∀ τ ∈ Set.Icc 0 T', ∀ R' : ℝ, 0 ≤ R' → (∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R') →
      ∀ t ∈ Set.Icc 0 τ,
        g₁ t + (∫ s in (0 : ℝ)..t, g₂ s) ≤
          A + (∫ s in (0 : ℝ)..t, α s * g₁ s) +
            bgtPhi B₁ B₂ β₁ β₂ R' * ∫ s in (0 : ℝ)..t, (g₁ s + g₂ s))
    (hphi_lt : bgtPhi B₁ B₂ β₁ β₂ R < 1)
    (henv_lt : A * Real.exp (∫ s in (0 : ℝ)..T', α s) *
        Real.exp (T' * bgtPhi B₁ B₂ β₁ β₂ R) < R) :
    ∀ t ∈ Set.Icc 0 T',
      g₁ t + (1 - bgtPhi B₁ B₂ β₁ β₂ R) * (∫ s in (0 : ℝ)..t, g₂ s) ≤
        A * Real.exp (∫ s in (0 : ℝ)..T', α s) * Real.exp (T' * bgtPhi B₁ B₂ β₁ β₂ R) := by
  set ΦR := bgtPhi B₁ B₂ β₁ β₂ R
  have hΦ_nn : 0 ≤ ΦR := bgtPhi_nonneg hB₁ hB₂ (le_of_lt hR)
  set M := Real.exp (∫ s in (0 : ℝ)..T', α s)
  have hint_α_nn : 0 ≤ ∫ s in (0 : ℝ)..T', α s :=
    intervalIntegral.integral_nonneg hT' hα_nn
  have hM_ge1 : 1 ≤ M := Real.one_le_exp hint_α_nn
  have hexpΦ_ge1 : 1 ≤ Real.exp (T' * ΦR) := Real.one_le_exp (by positivity)
  have habsorb : ∀ τ ∈ Set.Icc 0 T', (∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R) →
      ∀ t ∈ Set.Icc 0 τ,
        g₁ t + (1 - ΦR) * (∫ s in (0 : ℝ)..t, g₂ s) ≤ A * M * Real.exp (T' * ΦR) := by
    intro τ hτ hbound
    have hsub_τ : Set.Icc 0 τ ⊆ Set.Icc 0 T' := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
    have hcomb : ∀ t ∈ Set.Icc 0 τ,
        g₁ t + (1 - ΦR) * (∫ s in (0 : ℝ)..t, g₂ s) ≤
          A + ∫ s in (0 : ℝ)..t, (α s + ΦR) * g₁ s := by
      intro t ht
      have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T' := fun s hs => ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩
      have hi_g₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        exact (hg₁.mono hsub_t).integrableOn_Icc
      have hi_g₂ : IntervalIntegrable g₂ MeasureTheory.volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        exact hg₂.mono_set hsub_t
      have hi_αg₁ : IntervalIntegrable (fun s => α s * g₁ s) MeasureTheory.volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        exact ((hα.mono hsub_t).mul (hg₁.mono hsub_t)).integrableOn_Icc
      have hi_Φg₁ : IntervalIntegrable (fun s => ΦR * g₁ s) MeasureTheory.volume 0 t :=
        hi_g₁.const_mul ΦR
      have hsplit1 : (∫ s in (0 : ℝ)..t, (g₁ s + g₂ s)) =
          (∫ s in (0 : ℝ)..t, g₁ s) + ∫ s in (0 : ℝ)..t, g₂ s :=
        intervalIntegral.integral_add hi_g₁ hi_g₂
      have hsplit2 : (∫ s in (0 : ℝ)..t, (α s + ΦR) * g₁ s) =
          (∫ s in (0 : ℝ)..t, α s * g₁ s) + ΦR * ∫ s in (0 : ℝ)..t, g₁ s := by
        have hcongr : (fun s => (α s + ΦR) * g₁ s) = (fun s => α s * g₁ s + ΦR * g₁ s) := by
          funext s; ring
        rw [hcongr, intervalIntegral.integral_add hi_αg₁ hi_Φg₁,
          intervalIntegral.integral_const_mul]
      have hp := hprefix τ hτ R (le_of_lt hR) hbound t ht
      rw [hsplit1] at hp
      linarith [hp, hsplit2]
    have hg₁_lin : ∀ t ∈ Set.Icc 0 τ,
        g₁ t ≤ A + ∫ s in (0 : ℝ)..t, (α s + ΦR) * g₁ s := by
      intro t ht
      have hg₂_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g₂ s :=
        intervalIntegral.integral_nonneg ht.1
          (fun s hs => hg₂_nn s ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩)
      have h1Φ : 0 ≤ (1 - ΦR) * ∫ s in (0 : ℝ)..t, g₂ s :=
        mul_nonneg (by linarith) hg₂_int_nn
      linarith [hcomb t ht]
    have hgron := continuousOn_linear_gronwall hτ.1 hA (hg₁.mono hsub_τ)
      ((hα.mono hsub_τ).add continuousOn_const)
      (fun s hs => add_nonneg (hα_nn s (hsub_τ hs)) hΦ_nn) hg₁_lin
    intro t ht
    have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T' := fun s hs => ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩
    let βClamped : ℝ → ℝ := fun x => α (clampIcc 0 T' x) + ΦR
    have hβC : Continuous βClamped :=
      (hα.comp_continuous (continuous_clampIcc 0 T') (clampIcc_mem hT')).add continuous_const
    let K : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, βClamped u
    have hK_deriv : ∀ x : ℝ, HasDerivAt K (βClamped x) x :=
      fun x => (hβC.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hK_cont : Continuous K :=
      (fun x => (hK_deriv x).differentiableAt) |> Differentiable.continuous
    have hK_eq : ∀ s ∈ Set.Icc 0 τ, K s = ∫ u in (0 : ℝ)..s, (α u + ΦR) := by
      intro s hs
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hs.1] at hu
      dsimp [βClamped]
      rw [clampIcc_eq_of_mem ⟨hu.1, hu.2.trans (hs.2.trans hτ.2)⟩]
    have hF_deriv : ∀ x : ℝ,
        HasDerivAt (fun y => A * Real.exp (K y)) (A * (Real.exp (K x) * βClamped x)) x :=
      fun x => ((hK_deriv x).exp).const_mul A
    have hftc : (∫ s in (0 : ℝ)..t, A * (Real.exp (K s) * βClamped s)) =
        A * Real.exp (K t) - A * Real.exp (K 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
      exact (continuous_const.mul ((Real.continuous_exp.comp hK_cont).mul hβC)).intervalIntegrable 0 t
    have hK0 : K 0 = 0 := by simp [K]
    have hint_dom : (∫ s in (0 : ℝ)..t, (α s + ΦR) * g₁ s) ≤
        ∫ s in (0 : ℝ)..t, A * (Real.exp (K s) * βClamped s) := by
      have hi_lhs : IntervalIntegrable (fun s => (α s + ΦR) * g₁ s) MeasureTheory.volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        exact (((hα.mono hsub_t).add continuousOn_const).mul (hg₁.mono hsub_t)).integrableOn_Icc
      have hi_rhs : IntervalIntegrable (fun s => A * (Real.exp (K s) * βClamped s))
          MeasureTheory.volume 0 t :=
        (continuous_const.mul ((Real.continuous_exp.comp hK_cont).mul hβC)).intervalIntegrable 0 t
      refine intervalIntegral.integral_mono_on ht.1 hi_lhs hi_rhs ?_
      intro s hs
      have hs_τ : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      have hs_T' : s ∈ Set.Icc 0 T' := hsub_t hs
      have hgs : g₁ s ≤ A * Real.exp (∫ u in (0 : ℝ)..s, (α u + ΦR)) := hgron s hs_τ
      rw [← hK_eq s hs_τ] at hgs
      have hβ_eq : βClamped s = α s + ΦR := by
        dsimp [βClamped]; rw [clampIcc_eq_of_mem hs_T']
      rw [hβ_eq]
      have hαΦ_nn : 0 ≤ α s + ΦR := add_nonneg (hα_nn s hs_T') hΦ_nn
      calc
        (α s + ΦR) * g₁ s ≤ (α s + ΦR) * (A * Real.exp (K s)) :=
          mul_le_mul_of_nonneg_left hgs hαΦ_nn
        _ = A * (Real.exp (K s) * (α s + ΦR)) := by ring
    have hKt_le : K t ≤ (∫ s in (0 : ℝ)..T', α s) + T' * ΦR := by
      rw [hK_eq t ht]
      have hi_α_t : IntervalIntegrable α MeasureTheory.volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        exact (hα.mono hsub_t).integrableOn_Icc
      have hsplit_Kt : (∫ u in (0 : ℝ)..t, (α u + ΦR)) = (∫ u in (0 : ℝ)..t, α u) + t * ΦR := by
        rw [intervalIntegral.integral_add hi_α_t intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hα_mono : (∫ u in (0 : ℝ)..t, α u) ≤ ∫ u in (0 : ℝ)..T', α u := by
        have hi_rest : IntervalIntegrable α MeasureTheory.volume t T' := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (ht.2.trans hτ.2)]
          exact (hα.mono (fun u hu => ⟨ht.1.trans hu.1, hu.2⟩)).integrableOn_Icc
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_α_t hi_rest]
        have hrest_nn : 0 ≤ ∫ u in t..T', α u :=
          intervalIntegral.integral_nonneg (ht.2.trans hτ.2)
            (fun u hu => hα_nn u ⟨ht.1.trans hu.1, hu.2⟩)
        linarith
      have htΦ_le : t * ΦR ≤ T' * ΦR :=
        mul_le_mul_of_nonneg_right (ht.2.trans hτ.2) hΦ_nn
      linarith
    have hexp_le : A * Real.exp (K t) ≤ A * M * Real.exp (T' * ΦR) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKt_le) hA
    rw [hK0, Real.exp_zero, mul_one] at hftc
    linarith [hcomb t ht, hint_dom, hftc, hexp_le]
  -- Continuity bootstrap across `[0, T']`:
  let Good : Set ℝ := {τ ∈ Set.Icc 0 T' | ∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R}
  have hA_le_env : A ≤ A * M * Real.exp (T' * ΦR) := by
    have h1 : 1 ≤ M * Real.exp (T' * ΦR) := one_le_mul_of_one_le_of_one_le hM_ge1 hexpΦ_ge1
    calc
      A = A * 1 := (mul_one A).symm
      _ ≤ A * (M * Real.exp (T' * ΦR)) := mul_le_mul_of_nonneg_left h1 hA
      _ = A * M * Real.exp (T' * ΦR) := (mul_assoc _ _ _).symm
  have h0_good : (0 : ℝ) ∈ Good := by
    refine ⟨⟨le_refl 0, hT'⟩, ?_⟩
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T' := ⟨le_refl 0, hT'⟩
    have hg10_le_A : g₁ 0 ≤ A := by
      have hp0 := hprefix 0 h0_mem (g₁ 0) (hg₁_nn 0 h0_mem)
        (fun u hu => by
          have hu0 : u = 0 := le_antisymm hu.2 hu.1
          subst hu0; exact le_refl _)
        0 ⟨le_refl 0, le_refl 0⟩
      simpa using hp0
    linarith
  have hbdd : BddAbove Good := ⟨T', fun τ hτ => hτ.1.2⟩
  have hne : Good.Nonempty := ⟨0, h0_good⟩
  let τStar := sSup Good
  have h0_le_τStar : 0 ≤ τStar := le_csSup hbdd h0_good
  have hτStar_le_T' : τStar ≤ T' := csSup_le hne (fun τ hτ => hτ.1.2)
  have hlt_le_R : ∀ s : ℝ, 0 ≤ s → s < τStar → g₁ s ≤ R := by
    intro s hs0 hslt
    rcases (lt_csSup_iff hbdd hne).mp hslt with ⟨τ, hτ_good, hsτ⟩
    exact hτ_good.2 s ⟨hs0, le_of_lt hsτ⟩
  have hτStar_good : τStar ∈ Good := by
    refine ⟨⟨h0_le_τStar, hτStar_le_T'⟩, ?_⟩
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hslt | rfl
    · exact hlt_le_R s hs.1 hslt
    · rcases eq_or_lt_of_le h0_le_τStar with hτ0 | hτ_pos
      · rw [← hτ0]
        exact h0_good.2 0 ⟨le_refl 0, le_refl 0⟩
      · by_contra hgt
        push Not at hgt
        let ε := (g₁ τStar - R) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        rcases Metric.continuousOn_iff.mp hg₁ τStar ⟨h0_le_τStar, hτStar_le_T'⟩ ε hε with
          ⟨δ, hδ_pos, hδ_ball⟩
        let x := max 0 (τStar - δ / 2)
        have hx0 : 0 ≤ x := le_max_left _ _
        have hx_lt : x < τStar := max_lt hτ_pos (by linarith)
        have hx_mem : x ∈ Set.Icc 0 T' := ⟨hx0, (le_of_lt hx_lt).trans hτStar_le_T'⟩
        have hdist_x : dist x τStar < δ := by
          rw [Real.dist_eq, abs_lt]
          dsimp [x]
          constructor
          · have : τStar - δ / 2 ≤ max 0 (τStar - δ / 2) := le_max_right _ _
            linarith
          · linarith
        have hgx_le_R : g₁ x ≤ R := hlt_le_R x hx0 hx_lt
        have hdist_g := hδ_ball x hx_mem hdist_x
        rw [Real.dist_eq, abs_lt] at hdist_g
        dsimp [ε] at hdist_g
        linarith
  have hτStar_strict : g₁ τStar < R := by
    have hab := habsorb τStar hτStar_good.1 hτStar_good.2 τStar ⟨h0_le_τStar, le_refl τStar⟩
    have hg₂_int_nn : 0 ≤ ∫ s in (0 : ℝ)..τStar, g₂ s :=
      intervalIntegral.integral_nonneg h0_le_τStar
        (fun s hs => hg₂_nn s ⟨hs.1, hs.2.trans hτStar_le_T'⟩)
    have h1Φ : 0 ≤ (1 - ΦR) * ∫ s in (0 : ℝ)..τStar, g₂ s :=
      mul_nonneg (by linarith) hg₂_int_nn
    linarith
  have hτStar_eq : τStar = T' := by
    by_contra hne_T'
    have hlt_T' : τStar < T' := lt_of_le_of_ne hτStar_le_T' hne_T'
    let ε := R - g₁ τStar
    have hε : 0 < ε := by dsimp [ε]; linarith
    rcases Metric.continuousOn_iff.mp hg₁ τStar hτStar_good.1 ε hε with ⟨δ, hδ_pos, hδ_ball⟩
    let τ₁ := min T' (τStar + δ / 2)
    have hτ₁_gt : τStar < τ₁ := lt_min hlt_T' (by linarith)
    have hτ₁_le : τ₁ ≤ T' := min_le_left _ _
    have hτ₁_good : τ₁ ∈ Good := by
      refine ⟨⟨h0_le_τStar.trans (le_of_lt hτ₁_gt), hτ₁_le⟩, ?_⟩
      intro s hs
      by_cases hs_le : s ≤ τStar
      · exact hτStar_good.2 s ⟨hs.1, hs_le⟩
      · have hs_gt : τStar < s := lt_of_not_ge hs_le
        have hs_mem : s ∈ Set.Icc 0 T' := ⟨hs.1, hs.2.trans hτ₁_le⟩
        have hdist_s : dist s τStar < δ := by
          rw [Real.dist_eq, abs_lt]
          have hs_le_add : s ≤ τStar + δ / 2 := hs.2.trans (min_le_right _ _)
          constructor <;> linarith
        have hdist_g := hδ_ball s hs_mem hdist_s
        rw [Real.dist_eq, abs_lt] at hdist_g
        dsimp [ε] at hdist_g
        linarith
    have hle_sup : τ₁ ≤ τStar := le_csSup hbdd hτ₁_good
    linarith
  have hT'_good : T' ∈ Good := hτStar_eq ▸ hτStar_good
  exact habsorb T' ⟨hT', le_refl T'⟩ hT'_good.2

/-- Exact weak-strong uniqueness at zero residual (`A = 0`): for any `β₁ > 0, β₂ > 0` and
arbitrary `B₁, B₂ ≥ 0`, `A = 0` forces `g₁(t) = 0` and `∫_0^t g₂(s) ds = 0` on `[0, T']`. -/
theorem weak_strong_uniqueness_at_zero_residual
    {T' B₁ B₂ β₁ β₂ : ℝ} {g₁ g₂ α : ℝ → ℝ}
    (hT' : 0 ≤ T') (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T'))
    (hg₂ : MeasureTheory.IntegrableOn g₂ (Set.Icc 0 T') MeasureTheory.volume)
    (hα : ContinuousOn α (Set.Icc 0 T'))
    (hg₁_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₁ s)
    (hg₂_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₂ s)
    (hα_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ α s)
    (hprefix : ∀ τ ∈ Set.Icc 0 T', ∀ R' : ℝ, 0 ≤ R' → (∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R') →
      ∀ t ∈ Set.Icc 0 τ,
        g₁ t + (∫ s in (0 : ℝ)..t, g₂ s) ≤
          0 + (∫ s in (0 : ℝ)..t, α s * g₁ s) +
            bgtPhi B₁ B₂ β₁ β₂ R' * ∫ s in (0 : ℝ)..t, (g₁ s + g₂ s)) :
    ∀ t ∈ Set.Icc 0 T', g₁ t = 0 ∧ (∫ s in (0 : ℝ)..t, g₂ s) = 0 := by
  let r₁ := ((1 : ℝ) / (3 * (B₁ + 1))) ^ ((1 : ℝ) / β₁)
  let r₂ := ((1 : ℝ) / (3 * (B₂ + 1))) ^ ((1 : ℝ) / β₂)
  let R := min r₁ r₂
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (by positivity) _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos (by positivity) _
  have hR_pos : 0 < R := lt_min hr₁_pos hr₂_pos
  have hR1 : R ^ β₁ ≤ (1 : ℝ) / (3 * (B₁ + 1)) := by
    calc
      R ^ β₁ ≤ r₁ ^ β₁ := Real.rpow_le_rpow (le_of_lt hR_pos) (min_le_left _ _) (le_of_lt hβ₁)
      _ = (1 : ℝ) / (3 * (B₁ + 1)) := by
        dsimp [r₁]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hβ₁), Real.rpow_one]
  have hR2 : R ^ β₂ ≤ (1 : ℝ) / (3 * (B₂ + 1)) := by
    calc
      R ^ β₂ ≤ r₂ ^ β₂ := Real.rpow_le_rpow (le_of_lt hR_pos) (min_le_right _ _) (le_of_lt hβ₂)
      _ = (1 : ℝ) / (3 * (B₂ + 1)) := by
        dsimp [r₂]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hβ₂), Real.rpow_one]
  have hterm1 : B₁ * R ^ β₁ ≤ 1 / 3 := by
    calc
      B₁ * R ^ β₁ ≤ B₁ * ((1 : ℝ) / (3 * (B₁ + 1))) := mul_le_mul_of_nonneg_left hR1 hB₁
      _ ≤ (B₁ + 1) * ((1 : ℝ) / (3 * (B₁ + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 3 := by field_simp
  have hterm2 : B₂ * R ^ β₂ ≤ 1 / 3 := by
    calc
      B₂ * R ^ β₂ ≤ B₂ * ((1 : ℝ) / (3 * (B₂ + 1))) := mul_le_mul_of_nonneg_left hR2 hB₂
      _ ≤ (B₂ + 1) * ((1 : ℝ) / (3 * (B₂ + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 3 := by field_simp
  have hphi_le : bgtPhi B₁ B₂ β₁ β₂ R ≤ 2 / 3 := by
    dsimp [bgtPhi]; linarith
  have henv := sharpened_bgt_envelope_gronwall hT' (le_refl (0 : ℝ)) hB₁ hB₂ hR_pos
    hg₁ hg₂ hα hg₁_nn hg₂_nn hα_nn hprefix (by linarith) (by simpa using hR_pos)
  intro t ht
  have h0 := henv t ht
  simp only [zero_mul] at h0
  have hg₁_0 : 0 ≤ g₁ t := hg₁_nn t ht
  have hg₂_int_0 : 0 ≤ ∫ s in (0 : ℝ)..t, g₂ s :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => hg₂_nn s ⟨hs.1, hs.2.trans ht.2⟩)
  have hcoeff : (1 : ℝ) / 3 ≤ 1 - bgtPhi B₁ B₂ β₁ β₂ R := by linarith
  have hprod : (1 : ℝ) / 3 * (∫ s in (0 : ℝ)..t, g₂ s) ≤
      (1 - bgtPhi B₁ B₂ β₁ β₂ R) * (∫ s in (0 : ℝ)..t, g₂ s) :=
    mul_le_mul_of_nonneg_right hcoeff hg₂_int_0
  constructor <;> linarith

private theorem exp_half_lt_two : Real.exp ((1 : ℝ) / 2) < 2 := by
  have h1 : (1 : ℝ) / 2 < Real.exp (-(1 : ℝ) / 2) := by
    have := Real.add_one_lt_exp (by norm_num : (-(1 : ℝ) / 2) ≠ 0)
    linarith
  have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos ((1 : ℝ) / 2))
  have hcancel : Real.exp (-(1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [hcancel] at hmul
  linarith

/-- **Sharpened Continuous-`(g₁, α)` / Integrable-`g₂` `2(1 + T')` Stability Estimate**
(continuous-`α` counterpart to Lemma 14 / Condition (42) of `arXiv:2509.25105v1`, where Lemma 14
allows integrable `g₂` and essentially bounded `α ∈ L^∞(0, T')`):
For continuous `g₁, α ≥ 0` and integrable `g₂ ≥ 0` on `[0, T']` satisfying the prefix stability
inequality `hprefix`, the `2`-factor condition
`2 (1 + T') (B₁ (2 A M)^(2/3) + B₂ (2 A M)^(1/3)) ≤ 1`
(as opposed to Condition (42)'s `8`-factor expression) guarantees `g₁(t) ≤ √e A M ≤ 2 A M` and
`∫_0^t g₂(s) ds ≤ 2 √e A M` across `[0, T']`. -/
theorem sharpened_bgt_two_factor_criterion
    {T' A B₁ B₂ : ℝ} {g₁ g₂ α : ℝ → ℝ}
    (hT' : 0 ≤ T') (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T'))
    (hg₂ : MeasureTheory.IntegrableOn g₂ (Set.Icc 0 T') MeasureTheory.volume)
    (hα : ContinuousOn α (Set.Icc 0 T'))
    (hg₁_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₁ s)
    (hg₂_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ g₂ s)
    (hα_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ α s)
    (hprefix : ∀ τ ∈ Set.Icc 0 T', ∀ R' : ℝ, 0 ≤ R' → (∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R') →
      ∀ t ∈ Set.Icc 0 τ,
        g₁ t + (∫ s in (0 : ℝ)..t, g₂ s) ≤
          A + (∫ s in (0 : ℝ)..t, α s * g₁ s) +
            bgtPhi B₁ B₂ (2 / 3) (1 / 3) R' * ∫ s in (0 : ℝ)..t, (g₁ s + g₂ s))
    (hcond : sharpenedBGTConditionLHS T' B₁ B₂ A (Real.exp (∫ s in (0 : ℝ)..T', α s)) ≤ 1) :
    ∀ t ∈ Set.Icc 0 T',
      g₁ t ≤ Real.exp ((1 : ℝ) / 2) * A * Real.exp (∫ s in (0 : ℝ)..T', α s) ∧
      g₁ t ≤ 2 * A * Real.exp (∫ s in (0 : ℝ)..T', α s) ∧
      (∫ s in (0 : ℝ)..t, g₂ s) ≤
        2 * Real.exp ((1 : ℝ) / 2) * A * Real.exp (∫ s in (0 : ℝ)..T', α s) := by
  set M := Real.exp (∫ s in (0 : ℝ)..T', α s)
  have hM_pos : 0 < M := Real.exp_pos _
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hzero := weak_strong_uniqueness_at_zero_residual hT' hB₁ hB₂
      (by norm_num) (by norm_num) hg₁ hg₂ hα hg₁_nn hg₂_nn hα_nn hprefix
    intro t ht
    rcases hzero t ht with ⟨h1, h2⟩
    simp [h1, h2]
  · let R := 2 * A * M
    have hR_pos : 0 < R := by positivity
    dsimp [sharpenedBGTConditionLHS] at hcond
    set ΦR := bgtPhi B₁ B₂ (2 / 3) (1 / 3) R
    have hΦ_nn : 0 ≤ ΦR := bgtPhi_nonneg hB₁ hB₂ (le_of_lt hR_pos)
    have h1T_pos : 0 < 2 * (1 + T') := by linarith
    have hΦ_le : ΦR ≤ 1 / (2 * (1 + T')) := (le_div_iff₀' h1T_pos).mpr hcond
    have hΦ_half : ΦR ≤ 1 / 2 := by
      have : (1 : ℝ) / (2 * (1 + T')) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h1T_pos (by norm_num)]
        linarith
      exact hΦ_le.trans this
    have hTΦ_half : T' * ΦR ≤ 1 / 2 := by
      calc
        T' * ΦR ≤ T' * (1 / (2 * (1 + T'))) := mul_le_mul_of_nonneg_left hΦ_le hT'
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ h1T_pos (by norm_num)]
          linarith
    have hexp_TΦ_le : Real.exp (T' * ΦR) ≤ Real.exp ((1 : ℝ) / 2) :=
      Real.exp_le_exp.mpr hTΦ_half
    have hexp_lt2 : Real.exp ((1 : ℝ) / 2) < 2 := exp_half_lt_two
    have henv_lt : A * M * Real.exp (T' * ΦR) < R := by
      have hAM_pos : 0 < A * M := mul_pos hA_pos hM_pos
      calc
        A * M * Real.exp (T' * ΦR) ≤ A * M * Real.exp ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hexp_TΦ_le (le_of_lt hAM_pos)
        _ < A * M * 2 := mul_lt_mul_of_pos_left hexp_lt2 hAM_pos
        _ = R := by dsimp [R]; ring
    have hmain := sharpened_bgt_envelope_gronwall hT' (le_of_lt hA_pos) hB₁ hB₂ hR_pos
      hg₁ hg₂ hα hg₁_nn hg₂_nn hα_nn hprefix (by linarith) henv_lt
    intro t ht
    have hmt := hmain t ht
    have hg₁_t_nn : 0 ≤ g₁ t := hg₁_nn t ht
    have hg₂_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g₂ s :=
      intervalIntegral.integral_nonneg ht.1 (fun s hs => hg₂_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    have h1Φ_ge_half : (1 : ℝ) / 2 ≤ 1 - ΦR := by linarith
    have h1Φ_mul : (1 : ℝ) / 2 * (∫ s in (0 : ℝ)..t, g₂ s) ≤
        (1 - ΦR) * (∫ s in (0 : ℝ)..t, g₂ s) :=
      mul_le_mul_of_nonneg_right h1Φ_ge_half hg₂_int_nn
    have hrhs_le : A * M * Real.exp (T' * ΦR) ≤ Real.exp ((1 : ℝ) / 2) * A * M := by
      calc
        A * M * Real.exp (T' * ΦR) ≤ A * M * Real.exp ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hexp_TΦ_le (by positivity)
        _ = Real.exp ((1 : ℝ) / 2) * A * M := by ring
    have hrhs_le2 : Real.exp ((1 : ℝ) / 2) * A * M ≤ 2 * A * M := by
      have hAM_nn : 0 ≤ A * M := by positivity
      nlinarith
    refine ⟨by linarith, by linarith, by linarith⟩

/-- **Strict Quantitative Subsumption over BGT Condition (42)**:
For all `T' ≥ 0`, `A > 0`, `M > 0`, and `B₁, B₂ ≥ 0`:
1. `sharpenedBGTConditionLHS ≤ (1 / 6) · bgtCondition42LHS` universally (`2^(-8/3) < 1 / 6`),
2. When `B₂ = 0` (the pure critical-`L³` cubic regime),
   `sharpenedBGTConditionLHS < (1 / 10) · bgtCondition42LHS` (`2^(-10/3) < 1 / 10`). -/
theorem bgt_condition42_strict_subsumption
    {T' B₁ B₂ A M : ℝ}
    (hT' : 0 ≤ T') (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hA : 0 < A) (hM : 0 < M) :
    sharpenedBGTConditionLHS T' B₁ B₂ A M ≤
      ((1 : ℝ) / 6) * bgtCondition42LHS T' B₁ B₂ A M ∧
    (B₂ = 0 → 0 < B₁ →
      sharpenedBGTConditionLHS T' B₁ 0 A M <
        ((1 : ℝ) / 10) * bgtCondition42LHS T' B₁ 0 A M) := by
  have h2AM : 0 < 2 * A * M := by positivity
  have h8eq : 8 * A * M = 4 * (2 * A * M) := by ring
  have hrpow23 : (8 * A * M) ^ ((2 : ℝ) / 3) =
      (4 : ℝ) ^ ((2 : ℝ) / 3) * (2 * A * M) ^ ((2 : ℝ) / 3) := by
    rw [h8eq, Real.mul_rpow (by norm_num) (le_of_lt h2AM)]
  have hrpow13 : (8 * A * M) ^ ((1 : ℝ) / 3) =
      (4 : ℝ) ^ ((1 : ℝ) / 3) * (2 * A * M) ^ ((1 : ℝ) / 3) := by
    rw [h8eq, Real.mul_rpow (by norm_num) (le_of_lt h2AM)]
  -- `(3/2)³ = 27/8 < 4 = (4^(1/3))³`, so `3/2 ≤ 4^(1/3)`, and `(5/2)³ = 125/8 < 16 = (4^(2/3))³`,
  -- so `5/2 < 4^(2/3)`!
  have h4_13 : (3 : ℝ) / 2 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : ((3 : ℝ) / 2) ^ (3 : ℝ) ≤ ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp hcube
  have h4_23 : (5 : ℝ) / 2 < (4 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hcube : ((5 : ℝ) / 2) ^ (3 : ℝ) < ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    exact (Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp hcube
  have hp1_pos : 0 < (2 * A * M) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos h2AM _
  have hp2_pos : 0 < (2 * A * M) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h2AM _
  constructor
  · dsimp [sharpenedBGTConditionLHS, bgtCondition42LHS, bgtPhi]
    rw [hrpow23, hrpow13]
    have ht1 : B₁ * (2 * A * M) ^ ((2 : ℝ) / 3) ≤
        ((2 : ℝ) / 3) * (B₁ * ((4 : ℝ) ^ ((2 : ℝ) / 3) * (2 * A * M) ^ ((2 : ℝ) / 3))) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) / 3 * (4 : ℝ) ^ ((2 : ℝ) / 3) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg hB₁ (le_of_lt hp1_pos))
      linarith
    have ht2 : B₂ * (2 * A * M) ^ ((1 : ℝ) / 3) ≤
        ((2 : ℝ) / 3) * (B₂ * ((4 : ℝ) ^ ((1 : ℝ) / 3) * (2 * A * M) ^ ((1 : ℝ) / 3))) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) / 3 * (4 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg hB₂ (le_of_lt hp2_pos))
      linarith
    have h1T_nn : 0 ≤ 1 + T' := by linarith
    nlinarith
  · intro _ hB₁_pos
    dsimp [sharpenedBGTConditionLHS, bgtCondition42LHS, bgtPhi]
    simp only [zero_mul, add_zero]
    rw [hrpow23]
    have h1T_pos : 0 < 1 + T' := by linarith
    have hprod_pos : 0 < (1 + T') * (B₁ * (2 * A * M) ^ ((2 : ℝ) / 3)) := by positivity
    nlinarith

/-- Explicit certified Navier–Stokes parameter witness `(T' = 1, A = 1, M = 1, B₁ = 1/8, B₂ = 0)`
where our sharpened criterion **passes** (`≤ 1`) while BGT Condition (42) **fails** (`= 8 > 1`). -/
theorem exists_regime_certified_by_sharpened_not_bgt42 :
    ∃ T' B₁ B₂ A M : ℝ,
      0 < T' ∧ 0 < B₁ ∧ 0 ≤ B₂ ∧ 0 < A ∧ 1 ≤ M ∧
      sharpenedBGTConditionLHS T' B₁ B₂ A M < 1 ∧
      8 ≤ bgtCondition42LHS T' B₁ B₂ A M := by
  refine ⟨1, 1 / 8, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · dsimp [sharpenedBGTConditionLHS, bgtPhi]
    have h2_23 : (2 : ℝ) ^ ((2 : ℝ) / 3) < 2 := by
      have hcube : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) < (2 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      exact (Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 3)).mp hcube
    nlinarith
  · dsimp [bgtCondition42LHS, bgtPhi]
    have h8_23 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith

/-! ## Multi-Window Restarting + Leray Dissipation Globalisation Without Smallness -/

/-- An unforced 3D periodic Navier–Stokes Leray–Hopf trajectory equipped with its `L²` kinetic
energy profile, critical `L³` norm-cubed profile, enstrophy (`‖∇u‖_{L²}²`) profile, and the two
classical PDE continuation axioms (Iskauriaza–Serëgin–Šverák / Albritton–Barker critical-`L³`
continuation, Proposition 8 of `arXiv:2509.25105v1`, and small-enstrophy global regularity). -/
structure UnforcedPeriodicNSTrajectory where
  ν : ℝ
  E₀ : ℝ
  ε_crit : ℝ
  l2NormSq : ℝ → ℝ
  l3NormCube : ℝ → ℝ
  gradL2NormSq : ℝ → ℝ
  IsStrongUpTo : ℝ → Prop
  hν : 0 < ν
  hE₀ : 0 ≤ E₀
  hε_crit : 0 < ε_crit
  hl2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ l2NormSq t
  hl3_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ l3NormCube t
  hgrad_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ gradL2NormSq t
  hgrad_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn gradL2NormSq (Set.Icc 0 T)
  hleray_energy : ∀ T : ℝ, 0 ≤ T →
    (1 / 2) * l2NormSq T + ν * (∫ s in (0 : ℝ)..T, gradL2NormSq s) ≤ E₀
  hstrong_zero : IsStrongUpTo 0
  hstrong_mono : ∀ {T₁ T₂ : ℝ}, 0 ≤ T₁ → T₁ ≤ T₂ → IsStrongUpTo T₂ → IsStrongUpTo T₁
  hcritical_l3_continuation : ∀ {T : ℝ}, 0 ≤ T →
    (∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, l3NormCube t ≤ C) → IsStrongUpTo T
  hsmall_enstrophy_global : ∀ {tStar : ℝ}, 0 ≤ tStar →
    IsStrongUpTo tStar → gradL2NormSq tStar ≤ ε_crit →
    ∀ T : ℝ, 0 ≤ T → IsStrongUpTo T

/-- **Quantitative Leray Eventual-Regularity Subthreshold Horizon**:
For arbitrary large initial kinetic energy `E₀ ≥ 0`, every horizon
`T_hor > E₀ / (ν · ε_crit)` contains a time `t_* ∈ [0, T_hor]` where the enstrophy drops at or
below the global strong-regularity threshold `ε_crit`. -/
theorem exists_subthreshold_enstrophy_time_before_horizon
    (traj : UnforcedPeriodicNSTrajectory) {T_hor : ℝ}
    (hT_pos : 0 ≤ T_hor)
    (hhor : traj.E₀ / (traj.ν * traj.ε_crit) < T_hor) :
    ∃ tStar ∈ Set.Icc 0 T_hor, traj.gradL2NormSq tStar ≤ traj.ε_crit := by
  by_contra hno
  push Not at hno
  have hT_strict : 0 < T_hor := by
    have : 0 ≤ traj.E₀ / (traj.ν * traj.ε_crit) :=
      div_nonneg traj.hE₀ (mul_nonneg (le_of_lt traj.hν) (le_of_lt traj.hε_crit))
    linarith
  have hi_grad : IntervalIntegrable traj.gradL2NormSq MeasureTheory.volume 0 T_hor := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos]
    exact (traj.hgrad_cont T_hor hT_pos).integrableOn_Icc
  have hint_ge : traj.ε_crit * T_hor ≤ ∫ s in (0 : ℝ)..T_hor, traj.gradL2NormSq s := by
    calc
      traj.ε_crit * T_hor = ∫ _s in (0 : ℝ)..T_hor, traj.ε_crit := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ s in (0 : ℝ)..T_hor, traj.gradL2NormSq s :=
        intervalIntegral.integral_mono_on hT_pos intervalIntegrable_const hi_grad
          (fun s hs => le_of_lt (hno s hs))
  have hleray := traj.hleray_energy T_hor hT_pos
  have hl2_0 : 0 ≤ (1 / 2) * traj.l2NormSq T_hor := by
    have := traj.hl2_nn T_hor hT_pos
    linarith
  have hν_mul : traj.ν * (traj.ε_crit * T_hor) ≤ traj.E₀ := by
    have := mul_le_mul_of_nonneg_left hint_ge (le_of_lt traj.hν)
    linarith
  have hhor_mul : traj.E₀ < T_hor * (traj.ν * traj.ε_crit) :=
    (div_lt_iff₀ (mul_pos traj.hν traj.hε_crit)).mp hhor
  linarith

/-- Restarted a posteriori verification window `[t₀, t₁]` certifying a uniform critical-`L³`
bound on `traj` via our sharpened `2(1 + Δt)` dissipation-absorption criterion. -/
structure SharpenedAPosterioriWindow (traj : UnforcedPeriodicNSTrajectory) where
  t₀ : ℝ
  t₁ : ℝ
  A : ℝ
  B₁ : ℝ
  B₂ : ℝ
  U3_hat : ℝ
  g₁ : ℝ → ℝ
  g₂ : ℝ → ℝ
  α : ℝ → ℝ
  ht₀ : 0 ≤ t₀
  ht₀₁ : t₀ ≤ t₁
  hA : 0 ≤ A
  hB₁ : 0 ≤ B₁
  hB₂ : 0 ≤ B₂
  hU3 : 0 ≤ U3_hat
  hg₁_cont : ContinuousOn g₁ (Set.Icc 0 (t₁ - t₀))
  hg₂_int : MeasureTheory.IntegrableOn g₂ (Set.Icc 0 (t₁ - t₀)) MeasureTheory.volume
  hα_cont : ContinuousOn α (Set.Icc 0 (t₁ - t₀))
  hg₁_nn : ∀ s ∈ Set.Icc 0 (t₁ - t₀), 0 ≤ g₁ s
  hg₂_nn : ∀ s ∈ Set.Icc 0 (t₁ - t₀), 0 ≤ g₂ s
  hα_nn : ∀ s ∈ Set.Icc 0 (t₁ - t₀), 0 ≤ α s
  hprefix : ∀ τ ∈ Set.Icc 0 (t₁ - t₀), ∀ R' : ℝ, 0 ≤ R' →
    (∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R') →
    ∀ t ∈ Set.Icc 0 τ,
      g₁ t + (∫ s in (0 : ℝ)..t, g₂ s) ≤
        A + (∫ s in (0 : ℝ)..t, α s * g₁ s) +
          bgtPhi B₁ B₂ (2 / 3) (1 / 3) R' * ∫ s in (0 : ℝ)..t, (g₁ s + g₂ s)
  hl3_triangle : ∀ t ∈ Set.Icc t₀ t₁,
    traj.l3NormCube t ≤ 12 * g₁ (t - t₀) + 4 * U3_hat
  hcertified :
    sharpenedBGTConditionLHS (t₁ - t₀) B₁ B₂ A
      (Real.exp (∫ s in (0 : ℝ)..(t₁ - t₀), α s)) ≤ 1

theorem window_l3NormCube_bounded {traj : UnforcedPeriodicNSTrajectory}
    (W : SharpenedAPosterioriWindow traj) :
    ∀ t ∈ Set.Icc W.t₀ W.t₁,
      traj.l3NormCube t ≤
        24 * W.A * Real.exp (∫ s in (0 : ℝ)..(W.t₁ - W.t₀), W.α s) + 4 * W.U3_hat := by
  have hΔ : 0 ≤ W.t₁ - W.t₀ := sub_nonneg.mpr W.ht₀₁
  have hsharp := sharpened_bgt_two_factor_criterion hΔ W.hA W.hB₁ W.hB₂
    W.hg₁_cont W.hg₂_int W.hα_cont W.hg₁_nn W.hg₂_nn W.hα_nn W.hprefix W.hcertified
  intro t ht
  have hs_mem : t - W.t₀ ∈ Set.Icc 0 (W.t₁ - W.t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg1_le := (hsharp (t - W.t₀) hs_mem).2.1
  have htri := W.hl3_triangle t ht
  linarith

/-- **Conditional Multi-Window Restarting + Leray Dissipation Globalisation on Abstract Trajectories**:
Given an `UnforcedPeriodicNSTrajectory` `traj` (in which `IsStrongUpTo`, critical-`L³` continuation
`hcritical_l3_continuation`, and small-enstrophy globalization `hsmall_enstrophy_global` are taken
as abstract trajectory fields), if a finite chain of `K` continuous-`(g₁, α)` / integrable-`g₂`
windows `W 0, ..., W (K - 1)` covers `[0, T_hor]` for some `T_hor > E₀ / (ν · ε_crit)` and each
window satisfies `sharpenedBGTConditionLHS ≤ 1`, then `∀ T ≥ 0, traj.IsStrongUpTo T` holds without
any smallness assumption on `E₀`. -/
theorem multiwindow_aposteriori_global_strong_solution
    (traj : UnforcedPeriodicNSTrajectory)
    {K : ℕ} (hK : 1 ≤ K) (W : Fin K → SharpenedAPosterioriWindow traj)
    (hstart : (W ⟨0, by omega⟩).t₀ = 0)
    (hchain : ∀ (k : ℕ) (hk : k + 1 < K),
      (W ⟨k + 1, hk⟩).t₀ ≤ (W ⟨k, Nat.lt_of_succ_lt hk⟩).t₁)
    (hhor : traj.E₀ / (traj.ν * traj.ε_crit) < (W ⟨K - 1, by omega⟩).t₁) :
    ∀ T : ℝ, 0 ≤ T → traj.IsStrongUpTo T := by
  let T_hor := (W ⟨K - 1, by omega⟩).t₁
  have hT_hor_nn : 0 ≤ T_hor := (W ⟨K - 1, by omega⟩).ht₀.trans (W ⟨K - 1, by omega⟩).ht₀₁
  -- Every `t ∈ [0, T_hor]` lies in `[W j.t₀, W j.t₁]` for some `j : Fin K`.
  have hcover : ∀ m : ℕ, (hm : m < K) →
      ∀ t ∈ Set.Icc 0 (W ⟨m, hm⟩).t₁, ∃ j : Fin K, t ∈ Set.Icc (W j).t₀ (W j).t₁ := by
    intro m
    induction m with
    | zero =>
      intro hm t ht
      refine ⟨⟨0, hm⟩, ?_⟩
      rw [hstart]
      exact ht
    | succ n ih =>
      intro hm t ht
      have hn : n < K := Nat.lt_of_succ_lt hm
      by_cases hle : t ≤ (W ⟨n, hn⟩).t₁
      · exact ih hn t ⟨ht.1, hle⟩
      · refine ⟨⟨n + 1, hm⟩, ?_, ht.2⟩
        have hlink := hchain n hm
        linarith
  let C_sum : ℝ := ∑ j : Fin K,
    (24 * (W j).A * Real.exp (∫ s in (0 : ℝ)..((W j).t₁ - (W j).t₀), (W j).α s) + 4 * (W j).U3_hat)
  have hterm_nn : ∀ j : Fin K,
      0 ≤ 24 * (W j).A * Real.exp (∫ s in (0 : ℝ)..((W j).t₁ - (W j).t₀), (W j).α s) +
        4 * (W j).U3_hat := by
    intro j
    have := (W j).hA
    have := (W j).hU3
    positivity
  have hl3_unif : ∀ t ∈ Set.Icc 0 T_hor, traj.l3NormCube t ≤ C_sum := by
    intro t ht
    rcases hcover (K - 1) (by omega) t ht with ⟨j, hj⟩
    have hj_bound := window_l3NormCube_bounded (W j) t hj
    have hj_le_sum :
        (24 * (W j).A * Real.exp (∫ s in (0 : ℝ)..((W j).t₁ - (W j).t₀), (W j).α s) +
          4 * (W j).U3_hat) ≤ C_sum :=
      Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ j)
    exact hj_bound.trans hj_le_sum
  have hstrong_hor : traj.IsStrongUpTo T_hor :=
    traj.hcritical_l3_continuation hT_hor_nn ⟨C_sum, hl3_unif⟩
  rcases exists_subthreshold_enstrophy_time_before_horizon traj hT_hor_nn hhor with
    ⟨tStar, htStar_mem, htStar_sub⟩
  have hstrong_tStar : traj.IsStrongUpTo tStar :=
    traj.hstrong_mono htStar_mem.1 htStar_mem.2 hstrong_hor
  exact traj.hsmall_enstrophy_global htStar_mem.1 hstrong_tStar htStar_sub

/-- **Exponential Amplification Collapse Under Multi-Window Restarting**:
While a single-shot run across `[0, T_hor]` with total `α`-integral `I_total ≥ 0` suffers
exponential amplification `M_single = exp(I_total)`, partitioning `[0, T_hor]` into `K ≥ 1`
equal-`α`-mass windows reduces each window's amplification factor to `M_k = exp(I_total / K) =
M_single^(1 / K)`, so `M_k ≤ e` as soon as `K ≥ I_total`. -/
theorem multiwindow_exponential_factor_collapse {I_total : ℝ} {K : ℕ}
    (_hI : 0 ≤ I_total) (hK : 1 ≤ K) :
    Real.exp (I_total / (K : ℝ)) ^ K = Real.exp I_total ∧
    (I_total ≤ (K : ℝ) → Real.exp (I_total / (K : ℝ)) ≤ Real.exp 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  constructor
  · rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  · intro hIK
    apply Real.exp_le_exp.mpr
    exact (div_le_one hK_pos).mpr hIK

/-- **Direct A Posteriori Enstrophy Handover Certificate**:
On any single window `[t₀, t₁]` (`t₀ < t₁`) certified by `sharpened_bgt_two_factor_criterion`
where `g₂(s) = (ν / 4) ‖∇(u - û)(t₀ + s)‖_{L²}²` (Theorem 15 of `arXiv:2509.25105v1`), if the
computable reconstruction enstrophy average plus residual budget satisfies
`(2 / (t₁ - t₀)) ∫_{t₀}^{t₁} ‖∇û(t)‖_{L²}² dt + (16 √e / (ν (t₁ - t₀))) A M ≤ ε_crit`,
then there exists `t_* ∈ [t₀, t₁]` with `‖∇u(t_*)‖_{L²}² ≤ ε_crit` (triggering immediate global
strong existence even before `E₀ / (ν · ε_crit)`). -/
theorem aposteriori_enstrophy_handover_certificate
    (traj : UnforcedPeriodicNSTrajectory)
    (W : SharpenedAPosterioriWindow traj)
    (hΔ_pos : W.t₀ < W.t₁)
    (gradHatSq : ℝ → ℝ)
    (hhat_cont : ContinuousOn gradHatSq (Set.Icc W.t₀ W.t₁))
    (hgrad_triangle : ∀ s ∈ Set.Icc 0 (W.t₁ - W.t₀),
      traj.gradL2NormSq (W.t₀ + s) ≤ 2 * gradHatSq (W.t₀ + s) + (8 / traj.ν) * W.g₂ s)
    (hhandover :
      (2 / (W.t₁ - W.t₀)) * (∫ s in (0 : ℝ)..(W.t₁ - W.t₀), gradHatSq (W.t₀ + s)) +
        (16 * Real.exp ((1 : ℝ) / 2) / (traj.ν * (W.t₁ - W.t₀))) *
          W.A * Real.exp (∫ s in (0 : ℝ)..(W.t₁ - W.t₀), W.α s) ≤ traj.ε_crit) :
    ∃ tStar ∈ Set.Icc W.t₀ W.t₁, traj.gradL2NormSq tStar ≤ traj.ε_crit := by
  let Δ := W.t₁ - W.t₀
  have hΔ : 0 < Δ := sub_pos.mpr hΔ_pos
  have hsharp := sharpened_bgt_two_factor_criterion (le_of_lt hΔ) W.hA W.hB₁ W.hB₂
    W.hg₁_cont W.hg₂_int W.hα_cont W.hg₁_nn W.hg₂_nn W.hα_nn W.hprefix W.hcertified
  have hg2_bound := (hsharp Δ ⟨le_of_lt hΔ, le_refl Δ⟩).2.2
  have hshift_mem : ∀ s ∈ Set.Icc 0 Δ, W.t₀ + s ∈ Set.Icc W.t₀ W.t₁ :=
    fun s hs => ⟨by linarith [hs.1], by dsimp [Δ] at hs; linarith [hs.2]⟩
  have hgrad_shift_cont : ContinuousOn (fun s => traj.gradL2NormSq (W.t₀ + s)) (Set.Icc 0 Δ) := by
    have hbase := traj.hgrad_cont W.t₁ (W.ht₀.trans W.ht₀₁)
    refine hbase.comp (continuousOn_const.add continuousOn_id) ?_
    intro s hs
    exact ⟨by linarith [W.ht₀, hs.1], by dsimp [Δ] at hs; linarith [hs.2]⟩
  have hhat_shift_cont : ContinuousOn (fun s => gradHatSq (W.t₀ + s)) (Set.Icc 0 Δ) :=
    hhat_cont.comp (continuousOn_const.add continuousOn_id) hshift_mem
  have hint_grad_le :
      (∫ s in (0 : ℝ)..Δ, traj.gradL2NormSq (W.t₀ + s)) ≤ Δ * traj.ε_crit := by
    have hi_lhs : IntervalIntegrable (fun s => traj.gradL2NormSq (W.t₀ + s))
        MeasureTheory.volume 0 Δ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hΔ)]
      exact hgrad_shift_cont.integrableOn_Icc
    have hi_hat : IntervalIntegrable (fun s => gradHatSq (W.t₀ + s))
        MeasureTheory.volume 0 Δ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hΔ)]
      exact hhat_shift_cont.integrableOn_Icc
    have hi_g2 : IntervalIntegrable W.g₂ MeasureTheory.volume 0 Δ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hΔ)]
      exact W.hg₂_int
    have hi_rhs : IntervalIntegrable
        (fun s => 2 * gradHatSq (W.t₀ + s) + (8 / traj.ν) * W.g₂ s)
        MeasureTheory.volume 0 Δ :=
      (hi_hat.const_mul 2).add (hi_g2.const_mul (8 / traj.ν))
    have hdom := intervalIntegral.integral_mono_on (le_of_lt hΔ) hi_lhs hi_rhs hgrad_triangle
    rw [intervalIntegral.integral_add (hi_hat.const_mul 2) (hi_g2.const_mul (8 / traj.ν)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hdom
    have h8ν_pos : 0 < 8 / traj.ν := by have := traj.hν; positivity
    have hmul_g2 := mul_le_mul_of_nonneg_left hg2_bound (le_of_lt h8ν_pos)
    have hmul_hand := mul_le_mul_of_nonneg_left hhandover (le_of_lt hΔ)
    have hν_ne : traj.ν ≠ 0 := ne_of_gt traj.hν
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    have hsimp : Δ * ((2 / Δ) * (∫ s in (0 : ℝ)..Δ, gradHatSq (W.t₀ + s)) +
        (16 * Real.exp ((1 : ℝ) / 2) / (traj.ν * Δ)) *
          W.A * Real.exp (∫ s in (0 : ℝ)..Δ, W.α s)) =
        2 * (∫ s in (0 : ℝ)..Δ, gradHatSq (W.t₀ + s)) +
        (8 / traj.ν) * (2 * Real.exp ((1 : ℝ) / 2) * W.A *
          Real.exp (∫ s in (0 : ℝ)..Δ, W.α s)) := by
      field_simp
      ring
    dsimp [Δ] at hsimp ⊢
    linarith
  by_contra hno
  push Not at hno
  have hi_lhs : IntervalIntegrable (fun s => traj.gradL2NormSq (W.t₀ + s))
      MeasureTheory.volume 0 Δ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hΔ)]
    exact hgrad_shift_cont.integrableOn_Icc
  -- Since `Set.Icc 0 Δ` is compact and `s ↦ gradL2NormSq (t₀ + s)` is continuous on it and strictly
  -- exceeds `ε_crit` everywhere on `[0, Δ]`, it attains its minimum `m > ε_crit` on `[0, Δ]`!
  have hne_Icc : (Set.Icc (0 : ℝ) Δ).Nonempty := ⟨0, le_refl 0, le_of_lt hΔ⟩
  rcases isCompact_Icc.exists_isMinOn hne_Icc hgrad_shift_cont with ⟨sMin, hsMin_mem, hsMin_min⟩
  let m := traj.gradL2NormSq (W.t₀ + sMin)
  have hm_gt : traj.ε_crit < m := hno (W.t₀ + sMin) (hshift_mem sMin hsMin_mem)
  have hint_ge_m : Δ * m ≤ ∫ s in (0 : ℝ)..Δ, traj.gradL2NormSq (W.t₀ + s) := by
    calc
      Δ * m = ∫ _s in (0 : ℝ)..Δ, m := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ s in (0 : ℝ)..Δ, traj.gradL2NormSq (W.t₀ + s) :=
        intervalIntegral.integral_mono_on (le_of_lt hΔ) intervalIntegrable_const hi_lhs
          (fun s hs => hsMin_min hs)
  have hgt_mul : Δ * traj.ε_crit < Δ * m := mul_lt_mul_of_pos_left hm_gt hΔ
  linarith

/-- Uncoupled abstract trajectory counterexample (`ν = 1`, `E₀ = 0`, `ε_crit = 1`,
`l2NormSq ≡ 0`, `gradL2NormSq ≡ 0`, `IsStrongUpTo ≡ True`, `l3NormCube t = t⁻¹`) showing that
because `UnforcedPeriodicNSTrajectory` does not couple `l3NormCube` to `l2NormSq` and
`gradL2NormSq` through a common velocity field, `l3NormCube` can be unbounded near `t = 0` even
when kinetic energy and enstrophy vanish identically. -/
noncomputable def uncoupledInverseL3Counterexample : UnforcedPeriodicNSTrajectory where
  ν := 1
  E₀ := 0
  ε_crit := 1
  l2NormSq := fun _ => 0
  l3NormCube := fun t => t⁻¹
  gradL2NormSq := fun _ => 0
  IsStrongUpTo := fun _ => True
  hν := zero_lt_one
  hE₀ := le_refl 0
  hε_crit := zero_lt_one
  hl2_nn := fun _ _ => le_refl 0
  hl3_nn := fun _ ht => inv_nonneg.mpr ht
  hgrad_nn := fun _ _ => le_refl 0
  hgrad_cont := fun _ _ => continuousOn_const
  hleray_energy := fun _ _ => by simp
  hstrong_zero := trivial
  hstrong_mono := fun _ _ _ => trivial
  hcritical_l3_continuation := fun _ _ => trivial
  hsmall_enstrophy_global := fun _ _ _ _ _ => trivial

theorem uncoupledInverseL3_window_t1_eq_zero
    (W : SharpenedAPosterioriWindow uncoupledInverseL3Counterexample)
    (h0 : W.t₀ ≤ 0) : W.t₁ = 0 := by
  have ht0_eq : W.t₀ = 0 := le_antisymm h0 W.ht₀
  have ht1_nn : 0 ≤ W.t₁ := ht0_eq ▸ W.ht₀₁
  by_contra hne
  have ht1_pos : 0 < W.t₁ := lt_of_le_of_ne ht1_nn (Ne.symm hne)
  let B : ℝ :=
    24 * W.A * Real.exp (∫ s in (0 : ℝ)..(W.t₁ - W.t₀), W.α s) + 4 * W.U3_hat
  have hB_nn : 0 ≤ B := by
    have := W.hA
    have := W.hU3
    positivity
  have hB1_pos : 0 < B + 1 := by linarith
  let t : ℝ := min W.t₁ (1 / (B + 1))
  have ht_pos : 0 < t := lt_min ht1_pos (div_pos zero_lt_one hB1_pos)
  have ht_mem : t ∈ Set.Icc W.t₀ W.t₁ := ⟨ht0_eq ▸ le_of_lt ht_pos, min_le_left _ _⟩
  have hbound : t⁻¹ ≤ B := window_l3NormCube_bounded W t ht_mem
  have hmul1 : 1 ≤ B * t := by
    have h := mul_le_mul_of_nonneg_right hbound (le_of_lt ht_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt ht_pos)] at h
  have ht_le : t ≤ 1 / (B + 1) := min_le_right _ _
  have hmul2 : B * t ≤ B * (1 / (B + 1)) := mul_le_mul_of_nonneg_left ht_le hB_nn
  have hlt1 : B * (1 / (B + 1)) < 1 := by
    rw [mul_one_div, div_lt_one hB1_pos]
    linarith
  linarith

/-- **Refutation of Universal Multi-Window Certifiability Over Uncoupled Abstract Records**:
Not every `traj : UnforcedPeriodicNSTrajectory` admits a finite chain of
`SharpenedAPosterioriWindow` certificates reaching strictly beyond `E₀ / (ν · ε_crit)`. On
`uncoupledInverseL3Counterexample`, every certified window starting at `0` has `t₁ = 0` because
`window_l3NormCube_bounded` imposes a finite upper bound whereas `t⁻¹` is unbounded on `(0, b]`
for every `b > 0`, so induction forces all chain endpoints to equal `0`. -/
theorem not_abstract_multiwindow_certifiability :
    ¬ ∀ (traj : UnforcedPeriodicNSTrajectory),
      ∃ (K : ℕ) (_ : 1 ≤ K) (W : Fin K → SharpenedAPosterioriWindow traj),
        (W ⟨0, by omega⟩).t₀ = 0 ∧
        (∀ (k : ℕ) (hk : k + 1 < K),
          (W ⟨k + 1, hk⟩).t₀ ≤ (W ⟨k, Nat.lt_of_succ_lt hk⟩).t₁) ∧
        traj.E₀ / (traj.ν * traj.ε_crit) < (W ⟨K - 1, by omega⟩).t₁ := by
  intro hall
  obtain ⟨K, hK, W, hstart, hchain, hhor⟩ := hall uncoupledInverseL3Counterexample
  have hend_zero : ∀ (m : ℕ) (hm : m < K), (W ⟨m, hm⟩).t₁ = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact uncoupledInverseL3_window_t1_eq_zero (W ⟨0, hm⟩) (le_of_eq hstart)
    | succ k ih =>
      intro hm
      have hk : k < K := Nat.lt_of_succ_lt hm
      have hlink : (W ⟨k + 1, hm⟩).t₀ ≤ 0 := by
        calc
          (W ⟨k + 1, hm⟩).t₀ ≤ (W ⟨k, hk⟩).t₁ := hchain k hm
          _ = 0 := ih hk
      exact uncoupledInverseL3_window_t1_eq_zero (W ⟨k + 1, hm⟩) hlink
  have hlast : (W ⟨K - 1, by omega⟩).t₁ = 0 := hend_zero (K - 1) (by omega)
  change (0 : ℝ) / (1 * 1) < (W ⟨K - 1, by omega⟩).t₁ at hhor
  rw [hlast] at hhor
  norm_num at hhor

end TruthMines.NavierStokes3DOrbitAndAPosteriori
