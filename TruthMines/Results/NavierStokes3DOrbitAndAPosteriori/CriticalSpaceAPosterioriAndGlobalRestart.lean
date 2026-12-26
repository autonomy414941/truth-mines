module

public import TruthMines.Results.NavierStokes3DOrbitAndAPosteriori.Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scalar Grönwall improvement for Brunk–Giesselmann–Tscherpel Condition (42)

The prefix stability inequality is an explicit hypothesis. The scalar estimates
do not establish PDE existence or continuation.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.NavierStokes3DOrbitAndAPosteriori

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
theorem sharpened_bgt_two_factor_criterion_aux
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

end TruthMines.Results.NavierStokes3DOrbitAndAPosteriori
