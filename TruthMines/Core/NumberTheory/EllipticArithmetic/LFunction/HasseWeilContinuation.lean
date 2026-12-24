module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.Injectivity
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTwist

/-!
# Entire Number-Field Hasse–Weil `L`-Continuations, Modular `Γ₀(N)` Bridge, Completed Functional Equation, and Analytic-Order Parity at `s = 1`

Establishes:
1. **`HasEntireNumberFieldHasseWeilL`**: entire analytic continuation predicate for Mathlib's
   number-field Hasse–Weil `L`-series `W.LSeries` across `{3 / 2 < s.re}`, together with uniqueness,
   `{3 / 2 < s.re}` non-vanishing, and unconditional finiteness of `analyticOrderAt L_an s₀ ≠ ⊤`
   at every `s₀ ∈ ℂ` (in particular at `s₀ = 1`).
2. **Weight-`2` `Γ₀(N)` Modular `L`-Functions (`modularHasseWeilL`)**: non-identical vanishing
   characterization `modularHasseWeilL N f = 0 ↔ f = 0`, finiteness of
   `analyticOrderAt (modularHasseWeilL N f) s₀ ≠ ⊤` for every nonzero `f ≠ 0`, `{3 / 2 < s.re}`
   bridge from `Γ₀(N)` modularity (taken as an explicit `q`-expansion matching hypothesis) to
   `HasEntireNumberFieldHasseWeilL`, and the Eichler–Shimura–Manin `s = 1` period integral formula.
3. **Untwisted Completed Functional Equation and Analytic-Order Parity at `s = 1`**:
   completed functional equation `Λ(f, s) = -N^(1 - s) Λ(frickeMate f, 2 - s)` derived from
   `WeightTwoPrimitiveTwist`, bridge from `frickeMate f = ε • f` (`ε ∈ {1, -1}`) to
   `IsFrickeEigenAlongImagAxis N f (-ε)`, and the exact analytic-order parity law
   `(-1) ^ analyticOrderNatAt (modularHasseWeilL N f) 1 = w_E` (`Even ↔ w_E = 1`, `Odd ↔ w_E = -1`)
   for every nonzero `f ≠ 0` satisfying `IsFrickeEigenAlongImagAxis N f w_E`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open Complex Filter Topology Set MeasureTheory UpperHalfPlane CongruenceSubgroup
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist.Mellin
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist.FrickeCompanion
open scoped Classical BigOperators MatrixGroups ModularForm

/-! ## Section 1: Entire Number-Field Hasse–Weil `L`-Continuations -/

section EntireNumberFieldHasseWeilL

variable {K : Type*} [Field K] [NumberField K]

/-- `L_an : ℂ → ℂ` is an entire analytic continuation of Mathlib's number-field Hasse–Weil
`L`-series `W.LSeries` if `L_an` is complex-analytic on all of `ℂ` and agrees with `W.LSeries s`
on the Hasse absolute-convergence half-plane `{3 / 2 < s.re}`. -/
def HasEntireNumberFieldHasseWeilL (W : WeierstrassCurve K) (L_an : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L_an Set.univ ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L_an s = W.LSeries s

/-- Any two entire analytic continuations of `W.LSeries` are equal on all of `ℂ`. -/
theorem HasEntireNumberFieldHasseWeilL.unique {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (h₁ : HasEntireNumberFieldHasseWeilL W L₁) (h₂ : HasEntireNumberFieldHasseWeilL W L₂) :
    L₁ = L₂ := by
  have hev : L₁ =ᶠ[𝓝 (2 : ℂ)] L₂ := by
    have hopen : IsOpen {z : ℂ | (3 : ℝ) / 2 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | (3 : ℝ) / 2 < z.re} := by
      change (3 : ℝ) / 2 < (2 : ℂ).re
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact (h₁.2 z hz).trans (h₂.2 z hz).symm
  funext s
  exact h₁.1.eqOn_of_preconnected_of_eventuallyEq h₂.1 isPreconnected_univ trivial hev trivial

/-- Every entire continuation `L_an` of `W.LSeries` is non-vanishing on `{3 / 2 < s.re}`. -/
theorem HasEntireNumberFieldHasseWeilL.ne_zero_of_three_div_two_lt_re
    {W : WeierstrassCurve K} {L_an : ℂ → ℂ}
    (hL : HasEntireNumberFieldHasseWeilL W L_an) {s : ℂ} (hs : (3 : ℝ) / 2 < s.re) :
    L_an s ≠ 0 := by
  rw [hL.2 s hs]
  exact weierstrassLSeries_ne_zero W hs

/-- No entire continuation `L_an` of `W.LSeries` is identically zero. -/
theorem HasEntireNumberFieldHasseWeilL.ne_zero {W : WeierstrassCurve K} {L_an : ℂ → ℂ}
    (hL : HasEntireNumberFieldHasseWeilL W L_an) : L_an ≠ 0 := by
  intro h0
  have h2 : L_an (2 : ℂ) ≠ 0 :=
    hL.ne_zero_of_three_div_two_lt_re (by norm_num)
  exact h2 (by simp [h0])

/-- **Unconditional Finiteness of the Analytic Order of Vanishing**:
Every entire continuation `L_an` of `W.LSeries` over any number field `K` has finite analytic order
`analyticOrderAt L_an s₀ ≠ ⊤` at every `s₀ ∈ ℂ` (in particular at `s₀ = 1`). -/
theorem HasEntireNumberFieldHasseWeilL.analyticOrderAt_ne_top
    {W : WeierstrassCurve K} {L_an : ℂ → ℂ}
    (hL : HasEntireNumberFieldHasseWeilL W L_an) (s₀ : ℂ) :
    analyticOrderAt L_an s₀ ≠ ⊤ := by
  intro htop
  exact hL.ne_zero
    ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s₀ fun z ↦ hL.1 z trivial).mp htop)

end EntireNumberFieldHasseWeilL

/-! ## Section 2: Weight-`2` `Γ₀(N)` Modular Hasse–Weil `L`-Functions and Modularity Bridge -/

section ModularEntireContinuation

/-- Arithmetic subgroup `Γ₀(N) ≤ GL₂(ℝ)` attached to `CongruenceSubgroup.Gamma0 N`. -/
abbrev gamma0GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))

/-- Entire Hasse–Weil `L`-function `L(f, s)` attached to a weight-`2` cusp form
`f : CuspForm (gamma0GL N) 2` (`[NeZero N]`). -/
def modularHasseWeilL (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2) : ℂ → ℂ :=
  ModularForm.L (by decide : (0 : ℤ) < 2) f

/-- `modularHasseWeilL N f` is differentiable on all of `ℂ`. -/
theorem differentiable_modularHasseWeilL (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) :
    Differentiable ℂ (modularHasseWeilL N f) :=
  CuspForm.differentiable_L (by decide : (0 : ℤ) < 2) f

/-- `modularHasseWeilL N f` is complex-analytic on `Set.univ : Set ℂ`. -/
theorem analyticOnNhd_modularHasseWeilL (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) :
    AnalyticOnNhd ℂ (modularHasseWeilL N f) Set.univ :=
  (differentiable_modularHasseWeilL N f).differentiableOn.analyticOnNhd isOpen_univ

private theorem hasSum_qExpansion_div_cpow_modularHasseWeilL (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    HasSum (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s)
      (modularHasseWeilL N f s) := by
  have hk : (0 : ℤ) < 2 := by decide
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; exact hs
  have hsum := CuspForm.hasSum_L (Γ := gamma0GL N) hk f hs'
  have hwidth : Subgroup.strictWidthInfty (gamma0GL N) = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma0 N
  rw [hwidth] at hsum
  unfold modularHasseWeilL
  simpa only [Complex.ofReal_one, Complex.one_cpow, one_mul] using hsum

/-- On `{s ∈ ℂ | 2 < s.re}`, `modularHasseWeilL N f s` equals the Dirichlet series of the
`q`-expansion coefficients `(UpperHalfPlane.qExpansion 1 f).coeff`. -/
theorem modularHasseWeilL_eq_LSeries_qExpansion_of_two_lt_re (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    modularHasseWeilL N f s =
      LSeries (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s := by
  have hsum := hasSum_qExpansion_div_cpow_modularHasseWeilL N f hs
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs; linarith
  have hterm :
      (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s) =
        LSeries.term (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero, Complex.zero_cpow hs_ne]
    · rw [LSeries.term_of_ne_zero hn]
  rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-- **Non-Identical Vanishing of `modularHasseWeilL N f` for Nonzero Cusp Forms**:
`modularHasseWeilL N f = 0` on `ℂ` if and only if `f = 0`. -/
theorem modularHasseWeilL_eq_zero_iff (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) :
    modularHasseWeilL N f = 0 ↔ f = 0 := by
  refine ⟨fun hL ↦ ?_, ?_⟩
  · let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
    have habs : LSeries.abscissaOfAbsConv c ≤ ((2 : ℝ) : EReal) := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
      have hy' : (2 : ℝ) < ((y : ℂ).re) := by simpa using hy
      have hsum := hasSum_qExpansion_div_cpow_modularHasseWeilL N f hy'
      have hy_ne : (y : ℂ) ≠ 0 := by
        intro h0; rw [h0, Complex.zero_re] at hy'; linarith
      have hterm : (fun n : ℕ ↦ c n / (n : ℂ) ^ (y : ℂ)) = LSeries.term c (y : ℂ) := by
        ext n
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term_zero, Complex.zero_cpow hy_ne]
        · rw [LSeries.term_of_ne_zero hn]
      rw [hterm] at hsum
      exact hsum.summable
    have habs_ne_top : LSeries.abscissaOfAbsConv c ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt habs (EReal.coe_lt_top (2 : ℝ)))
    have hev : (fun x : ℝ ↦ LSeries c x) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hx' : (2 : ℝ) < (x : ℂ).re := by simpa using hx
      rw [← modularHasseWeilL_eq_LSeries_qExpansion_of_two_lt_re N f hx', hL]; rfl
    have hcoeff_pos : ∀ n ≠ 0, c n = 0 :=
      (LSeries_eventually_eq_zero_iff'.mp hev).resolve_right habs_ne_top
    have hper : (1 : ℝ) ∈ (gamma0GL N).strictPeriods := by
      rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 N]
      exact (gamma0GL N).strictWidthInfty_mem_strictPeriods
    have hcoeff_zero : c 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero (f := f) zero_lt_one hper
    have hq_zero : UpperHalfPlane.qExpansion 1 f = 0 := by
      ext n
      by_cases hn : n = 0
      · subst hn; simpa [c] using hcoeff_zero
      · simpa [c] using hcoeff_pos n hn
    have hcoe_zero : (f : ℍ → ℂ) = 0 :=
      (UpperHalfPlane.qExpansion_eq_zero_iff zero_lt_one
        (SlashInvariantFormClass.periodic_comp_ofComplex f hper)
        (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).mp hq_zero
    exact DFunLike.coe_injective hcoe_zero
  · rintro rfl
    funext s
    unfold modularHasseWeilL ModularForm.L
    rw [CuspForm.Λ_eq_mellin (by decide : (0 : ℤ) < 2) (0 : CuspForm (gamma0GL N) 2)]
    unfold mellin
    simp

/-- Every nonzero cusp form `f ∈ S₂(Γ₀(N))` (`f ≠ 0`) has finite analytic order
`analyticOrderAt (modularHasseWeilL N f) s₀ ≠ ⊤` at every point `s₀ ∈ ℂ`. -/
theorem analyticOrderAt_modularHasseWeilL_ne_top (N : ℕ) [NeZero N]
    {f : CuspForm (gamma0GL N) 2} (hf : f ≠ 0) (s₀ : ℂ) :
    analyticOrderAt (modularHasseWeilL N f) s₀ ≠ ⊤ := by
  intro htop
  have hzero : modularHasseWeilL N f = 0 :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s₀
      fun z ↦ analyticOnNhd_modularHasseWeilL N f z trivial).mp htop
  exact hf ((modularHasseWeilL_eq_zero_iff N f).mp hzero)

/-- On `{s ∈ ℂ | 2 < s.re}`, `modularHasseWeilL N f s` agrees with `W.LSeries s` whenever the
positive Fourier coefficients of `f` at `∞` agree with `W.LFunction`. -/
theorem modularHasseWeilL_eq_LSeries_of_two_lt_re (W : WeierstrassCurve ℚ)
    (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2)
    (hq : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ))
    {s : ℂ} (hs : (2 : ℝ) < s.re) :
    modularHasseWeilL N f s = W.LSeries s := by
  rw [modularHasseWeilL_eq_LSeries_qExpansion_of_two_lt_re N f hs]
  exact LSeries_congr (fun {n} hn ↦ hq n hn) s

/-- Any cusp form `f ∈ S₂(Γ₀(N))` whose positive `q`-expansion coefficients match `W.LFunction`
is automatically nonzero (`(qExpansion 1 f).coeff 1 = W.LFunction 1 = 1 ≠ 0`). -/
theorem cuspForm_ne_zero_of_qExpansion_eq_LFunction (W : WeierstrassCurve ℚ)
    (N : ℕ) [NeZero N] {f : CuspForm (gamma0GL N) 2}
    (hq : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) :
    f ≠ 0 := by
  intro hf0
  have h1 := hq 1 one_ne_zero
  have hcoe0 : ((0 : CuspForm (gamma0GL N) 2) : ℍ → ℂ) = 0 := rfl
  rw [hf0, hcoe0, UpperHalfPlane.qExpansion_zero, map_zero,
    numberField_LFunction_one, Int.cast_one] at h1
  exact one_ne_zero h1.symm

/-- **Bridge from Weight-`2` `Γ₀(N)` Modularity Hypothesis to `HasEntireNumberFieldHasseWeilL`**:
If `f : CuspForm (gamma0GL N) 2` (`[NeZero N]`) has positive `q`-expansion coefficients matching
`W.LFunction`, then `modularHasseWeilL N f` is an entire analytic continuation of `W.LSeries`
across the full Hasse half-plane `{s ∈ ℂ | 3 / 2 < s.re}`. -/
theorem hasEntireHasseWeilL_of_cuspForm_Gamma0 (W : WeierstrassCurve ℚ)
    (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2)
    (hq : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) :
    HasEntireNumberFieldHasseWeilL W (modularHasseWeilL N f) := by
  refine ⟨analyticOnNhd_modularHasseWeilL N f, fun s hs ↦ ?_⟩
  let U : Set ℂ := {z : ℂ | (3 : ℝ) / 2 < z.re}
  have hU_preconn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      have hlin : U = (Complex.reCLM : ℂ →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi ((3 : ℝ) / 2) := rfl
      rw [hlin]
      exact (convex_Ioi ((3 : ℝ) / 2)).linear_preimage Complex.reCLM.toLinearMap
    exact hconv.isPreconnected
  have han1 : AnalyticOnNhd ℂ (modularHasseWeilL N f) U :=
    (analyticOnNhd_modularHasseWeilL N f).mono (Set.subset_univ U)
  have han2 : AnalyticOnNhd ℂ W.LSeries U := analyticOnNhd_LSeries W
  have h3_mem : (3 : ℂ) ∈ U := by
    change (3 : ℝ) / 2 < (3 : ℂ).re
    norm_num
  have hev : modularHasseWeilL N f =ᶠ[𝓝 (3 : ℂ)] W.LSeries := by
    have hopen : IsOpen {z : ℂ | (2 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (3 : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} := by
      change (2 : ℝ) < (3 : ℂ).re
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact modularHasseWeilL_eq_LSeries_of_two_lt_re W N f hq hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hU_preconn h3_mem hev hs

/-- **Eichler–Shimura–Manin `s = 1` Period Integral Formula**:
For every weight-`2` cusp form `f ∈ S₂(Γ₀(N))` (`[NeZero N]`),
`modularHasseWeilL N f 1 = (2 * Real.pi : ℂ) * ∫ t in Set.Ioi 0, f (ofComplex (I * t))`. -/
theorem modularHasseWeilL_one_eq_period_integral (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) :
    modularHasseWeilL N f 1 =
      (2 * (Real.pi : ℂ)) *
        ∫ t : ℝ in Set.Ioi (0 : ℝ), f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) := by
  have hk : (0 : ℤ) < 2 := by decide
  unfold modularHasseWeilL ModularForm.L
  rw [CuspForm.Λ_eq_mellin hk f, Complex.Gammaℂ_one]
  have hpi : (2 : ℂ) / ((1 : ℂ) / (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by
    have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hne]
  rw [hpi, mul_comm]
  congr 1
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp

end ModularEntireContinuation

/-! ## Section 3: Completed Functional Equation via `frickeMate` and Analytic-Order Parity at `s = 1` -/

section FunctionalEquationAndAnalyticOrderParity

/-- **Untwisted Completed Functional Equation for Weight-`2` `Γ₀(N)` Cusp Forms**:
For every `f : CuspForm (gamma0GL N) 2` (`[NeZero N]`) and every `s ∈ ℂ`,
`ModularForm.Λ hk f s = -(N : ℂ) ^ (1 - s) * ModularForm.Λ hk (frickeMate f) (2 - s)`. -/
theorem modularLambda_functionalEquation_frickeMate (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) (s : ℂ) :
    ModularForm.Λ (by decide : (0 : ℤ) < 2) f s =
      -((N : ℂ) ^ (1 - s)) *
        ModularForm.Λ (by decide : (0 : ℤ) < 2) (frickeMate f) (2 - s) := by
  have hk : (0 : ℤ) < 2 := by decide
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hslash : (f : ℍ → ℂ) ∣[(2 : ℤ)] (fricke N).toGL = (1 : ℂ) • (frickeMate f : ℍ → ℂ) := by
    rw [one_smul, frickeMate_coe]
  have haxis : ∀ t > (0 : ℝ),
      f (ofComplex (Complex.I * (((N : ℝ) * t)⁻¹ : ℝ))) =
        ((-1 : ℂ) * (N : ℂ)) * (t : ℂ) ^ 2 *
          (frickeMate f) (ofComplex (Complex.I * (t : ℂ))) :=
    fun t ht ↦ axis_reflection_from_slash hslash t ht
  rw [CuspForm.Λ_eq_mellin hk f, CuspForm.Λ_eq_mellin hk (frickeMate f)]
  have hm := mellin_reflection_of_axis
    (fun t : ℝ ↦ f (ofComplex (Complex.I * (t : ℂ))))
    (fun t : ℝ ↦ (frickeMate f) (ofComplex (Complex.I * (t : ℂ))))
    hN (-1 : ℂ) (by simpa only [ofReal_natCast] using haxis) s
  simpa only [ofReal_natCast, neg_one_mul] using hm

/-- Predicate asserting that `f ∈ S₂(Γ₀(N))` satisfies the Fricke involution eigenrelation along
the positive imaginary axis with analytic root number `w_E ∈ {+1, -1}`
(corresponding to `frickeMate f = (-w_E) • f`, i.e., `f(i / (N t)) = w_E N t² f(i t)` for `t > 0`). -/
def IsFrickeEigenAlongImagAxis (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) (w_E : ℂ) : Prop :=
  (w_E = 1 ∨ w_E = -1) ∧
    ∀ t : ℝ, 0 < t →
      f (UpperHalfPlane.ofComplex (Complex.I * ((1 / ((N : ℝ) * t) : ℝ) : ℂ))) =
        w_E * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) *
          f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))

/-- **Bridge from `FrickeCompanion.frickeMate` Eigenforms to `IsFrickeEigenAlongImagAxis`**:
If `frickeMate f = ε • f` with Fricke eigenvalue `ε ∈ {1, -1}`, then `f` satisfies
`IsFrickeEigenAlongImagAxis N f (-ε)` with analytic root number `w_E = -ε`. -/
theorem isFrickeEigenAlongImagAxis_of_frickeMate (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hmate : frickeMate f = ε • f) :
    IsFrickeEigenAlongImagAxis N f (-ε) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg (1 : ℂ))
  · have hslash : (f : ℍ → ℂ) ∣[(2 : ℤ)] (fricke N).toGL = ε • (f : ℍ → ℂ) := by
      rw [← frickeMate_coe, hmate]
      rfl
    have hax := axis_reflection_from_slash hslash t ht
    rw [one_div]
    rw [show (((N : ℝ) * t ^ 2 : ℝ) : ℂ) = (N : ℂ) * (t : ℂ) ^ 2 by push_cast; rfl]
    simpa only [mul_assoc] using hax

/-- **Self-Dual Completed Functional Equation under `IsFrickeEigenAlongImagAxis`**:
If `IsFrickeEigenAlongImagAxis N f w_E`, then for every `s ∈ ℂ`,
`ModularForm.Λ hk f s = w_E * (N : ℂ) ^ (1 - s) * ModularForm.Λ hk f (2 - s)`. -/
theorem modularLambda_functionalEquation_of_isFrickeEigenAlongImagAxis (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) {w_E : ℂ} (hFricke : IsFrickeEigenAlongImagAxis N f w_E)
    (s : ℂ) :
    ModularForm.Λ (by decide : (0 : ℤ) < 2) f s =
      w_E * (N : ℂ) ^ (1 - s) * ModularForm.Λ (by decide : (0 : ℤ) < 2) f (2 - s) := by
  have hk : (0 : ℤ) < 2 := by decide
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [CuspForm.Λ_eq_mellin hk f]
  have hm := mellin_reflection_of_axis
    (fun t : ℝ ↦ f (ofComplex (Complex.I * (t : ℂ))))
    (fun t : ℝ ↦ f (ofComplex (Complex.I * (t : ℂ))))
    hN w_E
    (fun t ht ↦ by
      have h := hFricke.2 t ht
      rw [one_div] at h
      push_cast at h ⊢
      simpa only [mul_assoc] using h) s
  simpa only [ofReal_natCast] using hm

private theorem analyticAt_two_div_Gammaℂ_one :
    AnalyticAt ℂ (fun s : ℂ ↦ (2 : ℂ) / Complex.Gammaℂ s) 1 := by
  have hre : (0 : ℝ) < (1 : ℂ).re := by simp
  have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ (2 : ℂ) / Complex.Gammaℂ s)
      {z : ℂ | (0 : ℝ) < z.re} := by
    intro z hz
    have hz_re : (0 : ℝ) < z.re := hz
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hcpow_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (2 : ℂ) * (Real.pi : ℂ) ^ (-s)) z := by
      have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((Real.pi : ℝ) : ℂ) ^ (-s)) z :=
        DifferentiableAt.const_cpow differentiableAt_id.neg
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      exact h1.const_mul 2
    have h2pow_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) z :=
      DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl two_ne_zero)
    have hgamma_diff : DifferentiableAt ℂ Complex.Gamma z :=
      Complex.differentiableAt_Gamma z fun m ↦ by
        intro hzm
        rw [hzm] at hz_re
        simp at hz_re
        linarith
    have hG_eq : Complex.Gammaℂ =
        fun s : ℂ ↦ (2 : ℂ) * ((2 : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s)) := by
      ext s
      unfold Complex.Gammaℂ
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le]
      simp only [Complex.ofReal_ofNat]
      ring
    have hG_diff : DifferentiableAt ℂ Complex.Gammaℂ z := by
      rw [hG_eq]
      have hp : DifferentiableAt ℂ (fun s : ℂ ↦ ((Real.pi : ℝ) : ℂ) ^ (-s)) z :=
        DifferentiableAt.const_cpow differentiableAt_id.neg
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      exact ((h2pow_diff.mul (hp.mul hgamma_diff)).const_mul 2)
    have hG_ne : Complex.Gammaℂ z ≠ 0 := by
      rw [hG_eq]
      refine mul_ne_zero two_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
      · exact (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
      · exact (Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      · exact Complex.Gamma_ne_zero_of_re_pos hz_re
    exact (differentiableAt_const (2 : ℂ)).div hG_diff hG_ne |>.differentiableWithinAt
  exact hdiff.analyticOnNhd hopen 1 hre

/-- Near `s = 1`, `modularHasseWeilL N f` and `ModularForm.Λ hk f` have identical analytic order
of vanishing (`2 / Gammaℂ 1 = 2 π ≠ 0`). -/
theorem analyticOrderAt_modularHasseWeilL_one_eq_Lambda (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) :
    analyticOrderAt (modularHasseWeilL N f) 1 =
      analyticOrderAt (ModularForm.Λ (by decide : (0 : ℤ) < 2) f) 1 := by
  have hk : (0 : ℤ) < 2 := by decide
  have hanΛ : AnalyticAt ℂ (ModularForm.Λ hk f) 1 :=
    (CuspForm.differentiable_Λ hk f).differentiableOn.analyticOnNhd isOpen_univ 1 trivial
  have hanG : AnalyticAt ℂ (fun s : ℂ ↦ (2 : ℂ) / Complex.Gammaℂ s) 1 :=
    analyticAt_two_div_Gammaℂ_one
  have hG1_ne : (2 : ℂ) / Complex.Gammaℂ 1 ≠ 0 := by
    rw [Complex.Gammaℂ_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero two_ne_zero (div_ne_zero one_ne_zero hpi)
  have hordG : analyticOrderAt (fun s : ℂ ↦ (2 : ℂ) / Complex.Gammaℂ s) 1 = 0 :=
    hanG.analyticOrderAt_eq_zero.mpr hG1_ne
  change analyticOrderAt (ModularForm.Λ hk f * fun s : ℂ ↦ (2 : ℂ) / Complex.Gammaℂ s) 1 = _
  rw [analyticOrderAt_mul hanΛ hanG, hordG, add_zero]

/-- **Exact Root-Number Sign of the Analytic Order of Vanishing at `s = 1`**:
For every nonzero cusp form `f : CuspForm (gamma0GL N) 2` (`hf : f ≠ 0`) satisfying
`IsFrickeEigenAlongImagAxis N f w_E`, the finite analytic order of vanishing
`m = analyticOrderNatAt (modularHasseWeilL N f) 1` satisfies `(-1 : ℂ) ^ m = w_E`. -/
theorem neg_one_pow_analyticOrderNatAt_modularHasseWeilL_one (N : ℕ) [NeZero N]
    {f : CuspForm (gamma0GL N) 2} (hf : f ≠ 0) {w_E : ℂ}
    (hFricke : IsFrickeEigenAlongImagAxis N f w_E) :
    (-1 : ℂ) ^ analyticOrderNatAt (modularHasseWeilL N f) 1 = w_E := by
  have hk : (0 : ℤ) < 2 := by decide
  let Λf : ℂ → ℂ := ModularForm.Λ hk f
  have hanΛ : AnalyticAt ℂ Λf 1 :=
    (CuspForm.differentiable_Λ hk f).differentiableOn.analyticOnNhd isOpen_univ 1 trivial
  have hord_eq : analyticOrderAt (modularHasseWeilL N f) 1 = analyticOrderAt Λf 1 :=
    analyticOrderAt_modularHasseWeilL_one_eq_Lambda N f
  have hnat_eq : analyticOrderNatAt (modularHasseWeilL N f) 1 = analyticOrderNatAt Λf 1 := by
    simp only [analyticOrderNatAt, hord_eq]
  rw [hnat_eq]
  have hΛ_ne_top : analyticOrderAt Λf 1 ≠ ⊤ := by
    rw [← hord_eq]
    exact analyticOrderAt_modularHasseWeilL_ne_top N hf 1
  obtain ⟨g, hg_an, hg1_ne, hΛ_fac⟩ := hanΛ.analyticOrderAt_ne_top.mp hΛ_ne_top
  let m : ℕ := analyticOrderNatAt Λf 1
  change (-1 : ℂ) ^ m = w_E
  have hφ_tend : Tendsto (fun s : ℂ ↦ (2 : ℂ) - s) (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
    have h : ContinuousAt (fun s : ℂ ↦ (2 : ℂ) - s) (1 : ℂ) :=
      continuousAt_const.sub continuousAt_id
    simpa [show (2 : ℂ) - 1 = 1 by norm_num] using h.tendsto
  have hΛ_refl : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ),
      Λf (2 - s) = (-1 : ℂ) ^ m * (s - 1) ^ m * g (2 - s) := by
    filter_upwards [hφ_tend.eventually hΛ_fac] with s hs
    have hsub : ((2 : ℂ) - s) - 1 = (-1 : ℂ) * (s - 1) := by ring
    simpa only [smul_eq_mul, hsub, mul_pow, mul_assoc] using hs
  have hquot_ev : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ),
      g s = w_E * (N : ℂ) ^ (1 - s) * (-1 : ℂ) ^ m * g (2 - s) := by
    filter_upwards [nhdsWithin_le_nhds hΛ_fac, nhdsWithin_le_nhds hΛ_refl,
      self_mem_nhdsWithin] with s hs1 hs2 hs_ne
    have hfe := modularLambda_functionalEquation_of_isFrickeEigenAlongImagAxis N f hFricke s
    change Λf s = w_E * (N : ℂ) ^ (1 - s) * Λf (2 - s) at hfe
    rw [hs1, hs2] at hfe
    simp only [smul_eq_mul] at hfe
    have hpow_ne : (s - 1) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hs_ne)
    apply mul_left_cancel₀ hpow_ne
    calc (s - 1) ^ m * g s
        = w_E * (N : ℂ) ^ (1 - s) * ((-1 : ℂ) ^ m * (s - 1) ^ m * g (2 - s)) := hfe
      _ = (s - 1) ^ m * (w_E * (N : ℂ) ^ (1 - s) * (-1 : ℂ) ^ m * g (2 - s)) := by ring
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have htend_lhs : Tendsto g (𝓝[≠] (1 : ℂ)) (𝓝 (g 1)) :=
    hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_cpow : Tendsto (fun s : ℂ ↦ (N : ℂ) ^ (1 - s)) (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ (N : ℂ) ^ (1 - s)) (1 : ℂ) :=
      ContinuousAt.const_cpow (continuousAt_const.sub continuousAt_id) (Or.inl hN_ne)
    simpa using hcont.tendsto
  have htend_rhs :
      Tendsto (fun s : ℂ ↦ w_E * (N : ℂ) ^ (1 - s) * (-1 : ℂ) ^ m * g (2 - s))
        (𝓝[≠] (1 : ℂ)) (𝓝 (w_E * 1 * (-1 : ℂ) ^ m * g 1)) :=
    ((((tendsto_const_nhds.mul (htend_cpow.mono_left nhdsWithin_le_nhds)).mul
      tendsto_const_nhds).mul
      ((hg_an.continuousAt.tendsto.comp hφ_tend).mono_left nhdsWithin_le_nhds)))
  have heq_lim : g 1 = w_E * 1 * (-1 : ℂ) ^ m * g 1 :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' (hquot_ev.mono fun _ h ↦ h.symm))
  have hprod_one : w_E * (-1 : ℂ) ^ m = 1 := by
    apply mul_right_cancel₀ hg1_ne
    calc (w_E * (-1 : ℂ) ^ m) * g 1 = w_E * 1 * (-1 : ℂ) ^ m * g 1 := by ring
      _ = g 1 := heq_lim.symm
      _ = 1 * g 1 := (one_mul _).symm
  rcases hFricke.1 with rfl | rfl
  · simpa using hprod_one
  · linear_combination -hprod_one

/-- **Analytic-Order Parity Criterion (Even Order `↔ w_E = 1`)**:
For every nonzero cusp form `f : CuspForm (gamma0GL N) 2` (`hf : f ≠ 0`) satisfying
`IsFrickeEigenAlongImagAxis N f w_E`, `analyticOrderNatAt (modularHasseWeilL N f) 1` is even
if and only if `w_E = 1`. -/
theorem even_analyticOrderNatAt_modularHasseWeilL_one_iff (N : ℕ) [NeZero N]
    {f : CuspForm (gamma0GL N) 2} (hf : f ≠ 0) {w_E : ℂ}
    (hFricke : IsFrickeEigenAlongImagAxis N f w_E) :
    Even (analyticOrderNatAt (modularHasseWeilL N f) 1) ↔ w_E = 1 := by
  rw [← neg_one_pow_analyticOrderNatAt_modularHasseWeilL_one N hf hFricke]
  rcases Nat.even_or_odd (analyticOrderNatAt (modularHasseWeilL N f) 1) with hev | hodd
  · simp [hev.neg_one_pow, hev]
  · refine ⟨fun h ↦ (Nat.not_even_iff_odd.mpr hodd h).elim, fun h ↦ ?_⟩
    rw [hodd.neg_one_pow] at h
    norm_num at h

/-- **Analytic-Order Parity Criterion (Odd Order `↔ w_E = -1`)**:
For every nonzero cusp form `f : CuspForm (gamma0GL N) 2` (`hf : f ≠ 0`) satisfying
`IsFrickeEigenAlongImagAxis N f w_E`, `analyticOrderNatAt (modularHasseWeilL N f) 1` is odd
if and only if `w_E = -1`. -/
theorem odd_analyticOrderNatAt_modularHasseWeilL_one_iff (N : ℕ) [NeZero N]
    {f : CuspForm (gamma0GL N) 2} (hf : f ≠ 0) {w_E : ℂ}
    (hFricke : IsFrickeEigenAlongImagAxis N f w_E) :
    Odd (analyticOrderNatAt (modularHasseWeilL N f) 1) ↔ w_E = -1 := by
  rw [← Nat.not_even_iff_odd, even_analyticOrderNatAt_modularHasseWeilL_one_iff N hf hFricke]
  rcases hFricke.1 with rfl | rfl <;> norm_num

/-- **Forced Central Vanishing Under Root Number `w_E = -1`**:
Whenever `IsFrickeEigenAlongImagAxis N f (-1)`, `modularHasseWeilL N f 1 = 0`. -/
theorem modularHasseWeilL_one_eq_zero_of_rootNumber_neg_one (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) (hFricke : IsFrickeEigenAlongImagAxis N f (-1)) :
    modularHasseWeilL N f 1 = 0 := by
  have hk : (0 : ℤ) < 2 := by decide
  have hfe := modularLambda_functionalEquation_of_isFrickeEigenAlongImagAxis N f hFricke 1
  simp only [sub_self, Complex.cpow_zero, mul_one, show (2 : ℂ) - 1 = 1 by norm_num,
    neg_one_mul] at hfe
  have hΛ0 : ModularForm.Λ hk f 1 = 0 := by linear_combination hfe / 2
  unfold modularHasseWeilL ModularForm.L
  rw [hΛ0, zero_mul]

/-- **Analytic-Order Parity for Modular Rational Weierstrass Curves**:
Assuming `f : CuspForm (gamma0GL N) 2` has positive `q`-expansion coefficients matching
`W.LFunction` and satisfies `IsFrickeEigenAlongImagAxis N f w_E`, `modularHasseWeilL N f` is the
unique entire analytic continuation of `W.LSeries`, has finite analytic order at `s = 1`, and
satisfies `Even (analyticOrderNatAt (modularHasseWeilL N f) 1) ↔ w_E = 1` and
`Odd (analyticOrderNatAt (modularHasseWeilL N f) 1) ↔ w_E = -1`. -/
theorem analyticOrderNatAt_parity_of_cuspForm_Gamma0 (W : WeierstrassCurve ℚ)
    (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2)
    (hq : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ))
    {w_E : ℂ} (hFricke : IsFrickeEigenAlongImagAxis N f w_E) :
    HasEntireNumberFieldHasseWeilL W (modularHasseWeilL N f) ∧
      analyticOrderAt (modularHasseWeilL N f) 1 ≠ ⊤ ∧
      (Even (analyticOrderNatAt (modularHasseWeilL N f) 1) ↔ w_E = 1) ∧
      (Odd (analyticOrderNatAt (modularHasseWeilL N f) 1) ↔ w_E = -1) := by
  have hf_ne : f ≠ 0 := cuspForm_ne_zero_of_qExpansion_eq_LFunction W N hq
  exact ⟨hasEntireHasseWeilL_of_cuspForm_Gamma0 W N f hq,
    analyticOrderAt_modularHasseWeilL_ne_top N hf_ne 1,
    even_analyticOrderNatAt_modularHasseWeilL_one_iff N hf_ne hFricke,
    odd_analyticOrderNatAt_modularHasseWeilL_one_iff N hf_ne hFricke⟩

end FunctionalEquationAndAnalyticOrderParity

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

end
