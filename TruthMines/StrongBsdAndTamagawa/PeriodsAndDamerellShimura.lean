module

public import TruthMines.StrongBsdAndTamagawa.AnalyticLAndContinuation
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Analysis.Analytic.Order

/-!
# Modular `Γ₀(N)` Entire Hasse–Weil Continuation, Eichler–Shimura–Manin Period Integrals, Fricke Functional Equation, and Taylor Leading Coefficients

Establishes the analytic `L`-function continuation, functional-equation parity, period-integral,
and leading-Taylor-coefficient engine of Pillar A (`TruthMines.StrongBsdAndTamagawa`, `0 sorry`):

* `modularHasseWeilL`, `differentiable_modularHasseWeilL`,
  `modularHasseWeilL_eq_LSeries_of_two_lt_re`, and `hasEntireHasseWeilL_of_cuspForm_Gamma0`:
  proves that for any weight-`2` cusp form `f ∈ S₂(Γ₀(N))` (`[NeZero N]`) whose `q`-expansion at
  `∞` agrees with `W.LFunction` (`∀ n ≠ 0, coeff n (qExpansion 1 f) = W.LFunction n`), Mathlib's
  `ModularForm.L` defines an entire analytic continuation of `W.LSeries` across `ℂ` satisfying
  `HasEntireHasseWeilL W (modularHasseWeilL N f)` on the entire Hasse half-plane `{3 / 2 < s.re}`.
* `modularHasseWeilL_one_eq_period_integral`: Eichler–Shimura–Manin period-integral identity
  `modularHasseWeilL N f 1 = (2 * Real.pi : ℂ) * ∫ t in Set.Ioi 0, f (ofComplex (I * t))`.
* `completedModularL`, `IsFrickeEigenAlongImagAxis`, `completedModularL_two_sub`,
  `modularHasseWeilL_one_eq_zero_of_rootNumber_neg_one`, and
  `rootNumber_eq_neg_one_pow_analyticOrder`: proves the completed level-`N` functional equation
  `Λ_E(2 - s) = w_E · Λ_E(s)` (`s ∈ ℂ`), forced vanishing `L(f, 1) = 0` when `w_E = -1`, and exact
  root-number parity `w_E = (-1)^r` whenever `ord_{s=1} L(f, s) = r`.
* `tendsto_div_pow_sub_one_of_iteratedDeriv_eq_zero`,
  `analyticOrderAt_and_tendsto_iff_iteratedDeriv`, `analyticOrderAt_zero_and_tendsto_iff`, and
  `analyticOrderAt_one_and_tendsto_iff`: exact characterization of `analyticOrderAt L_an 1 = r` and
  `lim_{s → 1} L_an(s) / (s - 1)^r = c` (`c ≠ 0`) via `iteratedDeriv k L_an 1` for all `r ≥ 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex UpperHalfPlane MeasureTheory Asymptotics
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Weight-`2` `Γ₀(N)` Cusp-Form Entire Analytic Continuation of `W.LSeries` -/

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

/-- On `{s ∈ ℂ | 2 < s.re}`, `modularHasseWeilL N f s` agrees with `W.LSeries s` whenever the
positive Fourier coefficients of `f` at `∞` (`strictWidthInfty (Γ₀(N)) = 1`) agree with
`W.LFunction`. -/
theorem modularHasseWeilL_eq_LSeries_of_two_lt_re (W : WeierstrassCurve ℚ)
    (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2)
    (hq : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ))
    {s : ℂ} (hs : (2 : ℝ) < s.re) :
    modularHasseWeilL N f s = W.LSeries s := by
  have hk : (0 : ℤ) < 2 := by decide
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; exact hs
  have hsum := CuspForm.hasSum_L (Γ := gamma0GL N) hk f hs'
  have hwidth : Subgroup.strictWidthInfty (gamma0GL N) = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma0 N
  rw [hwidth] at hsum
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hsum
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  have hterm_eq :
      (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s) =
        LSeries.term ((↑) ∘ W.LFunction) s := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [LSeries.term_zero, Complex.zero_cpow hs_ne]
    · rw [LSeries.term_of_ne_zero hn, hq n hn]
      rfl
  rw [hterm_eq] at hsum
  exact hsum.tsum_eq.symm

/-- **Unconditional Bridge from Weight-`2` `Γ₀(N)` Modularity to `HasEntireHasseWeilL`**:
If `f : CuspForm (gamma0GL N) 2` (`[NeZero N]`) has `q`-expansion coefficients
`(qExpansion 1 f).coeff n = (W.LFunction n : ℂ)` for all `n ≥ 1`, then `modularHasseWeilL N f`
is an entire analytic continuation of `W.LSeries` satisfying `HasEntireHasseWeilL W` across the
full Hasse half-plane `{s ∈ ℂ | 3 / 2 < s.re}`. -/
theorem hasEntireHasseWeilL_of_cuspForm_Gamma0 (W : WeierstrassCurve ℚ)
    (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2)
    (hq : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) :
    HasEntireHasseWeilL W (modularHasseWeilL N f) := by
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

end ModularEntireContinuation

/-! ## Section 2: Eichler–Shimura–Manin Period Integral at `s = 1` & Fricke Functional Equation -/

section PeriodIntegralAndFunctionalEquation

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

/-- Completed level-`N` Hasse–Weil `L`-function
`Λ_E(s) = (√N)^s · Λ(f, s) = N^{s/2} (2π)^{-s} Γ(s) L(f, s)` of `f ∈ S₂(Γ₀(N))`. -/
def completedModularL (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2) (s : ℂ) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ s * ModularForm.Λ (by decide : (0 : ℤ) < 2) f s

/-- Entire inverse archimedean Gamma-factor `(√N)^{-s} · (2 / Γ_ℂ(s))` relating `completedModularL`
to `modularHasseWeilL` across all of `ℂ`. -/
def invArchFactor (N : ℕ) (s : ℂ) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ (-s) * (2 * (Complex.Gammaℂ s)⁻¹)

/-- `invArchFactor N` is differentiable everywhere on `ℂ`. -/
theorem differentiable_invArchFactor (N : ℕ) [NeZero N] :
    Differentiable ℂ (invArchFactor N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsqrt_ne : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne'
  unfold invArchFactor
  refine Differentiable.mul ?_ (differentiable_const _ |>.mul Complex.differentiable_Gammaℂ_inv)
  exact fun s ↦ (differentiableAt_id.neg).const_cpow (Or.inl hsqrt_ne)

/-- At `s = 1`, `invArchFactor N 1 = (2 * π) / √N ≠ 0`. -/
theorem invArchFactor_one_ne_zero (N : ℕ) [NeZero N] :
    invArchFactor N 1 ≠ 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsqrt_ne : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold invArchFactor
  rw [Complex.Gammaℂ_one, Complex.cpow_neg_one]
  have h2pi : (2 : ℂ) * ((1 : ℂ) / (Real.pi : ℂ))⁻¹ = 2 * (Real.pi : ℂ) := by
    field_simp [hpi_ne]
  rw [h2pi]
  exact mul_ne_zero (inv_ne_zero hsqrt_ne) (mul_ne_zero two_ne_zero hpi_ne)

/-- Global factorization `modularHasseWeilL N f s = invArchFactor N s * completedModularL N f s`
for every `s ∈ ℂ`. -/
theorem modularHasseWeilL_eq_invArchFactor_mul_completedModularL (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) (s : ℂ) :
    modularHasseWeilL N f s = invArchFactor N s * completedModularL N f s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsqrt_ne : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne'
  unfold modularHasseWeilL ModularForm.L invArchFactor completedModularL
  have hpow : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ (-s) *
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ hsqrt_ne, neg_add_cancel, Complex.cpow_zero]
  calc ModularForm.Λ (by decide : (0 : ℤ) < 2) f s * (2 / Complex.Gammaℂ s)
      = 1 * ModularForm.Λ (by decide : (0 : ℤ) < 2) f s * (2 * (Complex.Gammaℂ s)⁻¹) := by
          rw [one_mul, div_eq_mul_inv]
    _ = (((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ (-s) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ s) *
          ModularForm.Λ (by decide : (0 : ℤ) < 2) f s * (2 * (Complex.Gammaℂ s)⁻¹) := by
          rw [hpow]
    _ = (((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ (-s) * (2 * (Complex.Gammaℂ s)⁻¹)) *
          (((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ s *
            ModularForm.Λ (by decide : (0 : ℤ) < 2) f s) := by
          ring

/-- Predicate asserting that `f ∈ S₂(Γ₀(N))` satisfies the Fricke involution eigenrelation along
the positive imaginary axis with analytic root number `w_E ∈ {+1, -1}`
(corresponding to `(W_N|_2 f)(z) = -w_E f(z)`, i.e. `f(i / (N t)) = w_E N t² f(i t)` for `t > 0`). -/
def IsFrickeEigenAlongImagAxis (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) (w_E : ℂ) : Prop :=
  (w_E = 1 ∨ w_E = -1) ∧
    ∀ t : ℝ, 0 < t →
      f (UpperHalfPlane.ofComplex (Complex.I * ((1 / ((N : ℝ) * t) : ℝ) : ℂ))) =
        w_E * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) *
          f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))

/-- **Completed Level-`N` Hasse–Weil Functional Equation (`s ↔ 2 - s`)**:
For every weight-`2` cusp form `f ∈ S₂(Γ₀(N))` (`[NeZero N]`) satisfying
`IsFrickeEigenAlongImagAxis N f w_E`, the completed `L`-function satisfies
`completedModularL N f (2 - s) = w_E * completedModularL N f s` for all `s ∈ ℂ`. -/
theorem completedModularL_two_sub (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) {w_E : ℂ}
    (hfricke : IsFrickeEigenAlongImagAxis N f w_E) (s : ℂ) :
    completedModularL N f (2 - s) = w_E * completedModularL N f s := by
  have hk : (0 : ℤ) < 2 := by decide
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let sqN : ℝ := Real.sqrt (N : ℝ)
  have hsqN_pos : 0 < sqN := Real.sqrt_pos.mpr hN_pos
  have hsqN_sq : sqN ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  let a : ℝ := sqN⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hsqN_pos
  let P₀ : WeakFEPair ℂ := ModularForm.weakFEPair hk f
  have hP₀_strong : IsStrongFEPair P₀ := CuspForm.isStrongFEPair hk f
  let f_sc : ℝ → ℂ := fun u ↦ f (UpperHalfPlane.ofComplex (Complex.I * ((a * u : ℝ) : ℂ)))
  have hw_ne : w_E ≠ 0 := by
    rcases hfricke.1 with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have hf_sc_int : LocallyIntegrableOn f_sc (Set.Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    dsimp [f_sc]
    refine (ModularFormClass.continuous f).comp_continuousOn ?_
    exact UpperHalfPlane.continuousOn_ofComplex_I_mul.comp
      (continuous_const.mul continuous_id).continuousOn (fun u hu ↦ mul_pos ha_pos hu)
  have hf_sc_top : ∀ r : ℝ, (fun u : ℝ ↦ f_sc u - 0) =O[atTop] (fun u : ℝ ↦ u ^ r) := by
    intro r
    have h0 : (fun t : ℝ ↦ P₀.f t - 0) =O[atTop] (fun t : ℝ ↦ t ^ r) := by
      simpa [hP₀_strong.hf₀] using P₀.hf_top r
    have hcomp : (fun u : ℝ ↦ P₀.f (a * u) - 0) =O[atTop] (fun u : ℝ ↦ (a * u) ^ r) :=
      h0.comp_tendsto (Filter.tendsto_id.const_mul_atTop ha_pos)
    have hpow : (fun u : ℝ ↦ (a * u) ^ r) =O[atTop] (fun u : ℝ ↦ u ^ r) := by
      have hev : (fun u : ℝ ↦ (a * u) ^ r) =ᶠ[atTop] (fun u : ℝ ↦ a ^ r * u ^ r) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        exact Real.mul_rpow ha_pos.le hu.le
      exact hev.isBigO.trans ((isBigO_refl (fun u : ℝ ↦ u ^ r) atTop).const_mul_left (a ^ r))
    have hfeq : (fun u : ℝ ↦ f_sc u - 0) = (fun u : ℝ ↦ P₀.f (a * u) - 0) := by
      ext u; simp [f_sc, P₀]
    rw [hfeq]
    exact hcomp.trans hpow
  have hf_sc_feq : ∀ u ∈ Set.Ioi (0 : ℝ),
      f_sc (1 / u) = (w_E * ((u ^ (2 : ℝ) : ℝ) : ℂ)) • f_sc u := by
    intro u hu
    change f_sc (1 / u) = (w_E * ((u ^ (2 : ℝ) : ℝ) : ℂ)) * f_sc u
    have hu_pos : 0 < u := hu
    have ht_pos : 0 < a * u := mul_pos ha_pos hu_pos
    have harg : a * (1 / u) = 1 / ((N : ℝ) * (a * u)) := by
      dsimp [a]
      rw [← hsqN_sq]
      field_simp [hsqN_pos.ne', hu_pos.ne']
    have hfactor : (N : ℝ) * (a * u) ^ 2 = u ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      dsimp [a]
      rw [← hsqN_sq]
      field_simp [hsqN_pos.ne']
    dsimp [f_sc]
    rw [harg, hfricke.2 (a * u) ht_pos, hfactor]
  let P_N : WeakFEPair ℂ :=
    { f := f_sc
      g := f_sc
      k := 2
      ε := w_E
      f₀ := 0
      g₀ := 0
      hf_int := hf_sc_int
      hg_int := hf_sc_int
      hk := two_pos
      hε := hw_ne
      h_feq := hf_sc_feq
      hf_top := hf_sc_top
      hg_top := hf_sc_top }
  have hPN_strong : IsStrongFEPair P_N := ⟨rfl, rfl⟩
  have hmellin_eq : ∀ z : ℂ, P_N.Λ z = completedModularL N f z := by
    intro z
    rw [hPN_strong.Λ_eq]
    dsimp [P_N]
    have hcomp_id : (fun t : ℝ ↦ f_sc (sqN * t)) =
        (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) := by
      ext t
      dsimp [f_sc, a]
      have hmul : sqN⁻¹ * (sqN * t) = t := inv_mul_cancel_left₀ hsqN_pos.ne' t
      rw [hmul]
    have hm := mellin_comp_mul_left f_sc z hsqN_pos
    rw [hcomp_id] at hm
    have hsqN_c_ne : ((sqN : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqN_pos.ne'
    have hΛ_f : ModularForm.Λ hk f z =
        mellin (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) z := by
      rw [CuspForm.Λ_eq_mellin hk f]
    unfold completedModularL
    change mellin f_sc z = ((sqN : ℝ) : ℂ) ^ z * ModularForm.Λ hk f z
    rw [hΛ_f, hm, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ hsqN_c_ne,
      add_neg_cancel, Complex.cpow_zero, one_mul]
  have hsymm_Λ : ∀ z : ℂ, P_N.symm.Λ z = P_N.Λ z := by
    intro z
    rw [hPN_strong.symm_Λ_eq, hPN_strong.Λ_eq]
  have hfeq_z := P_N.functional_equation s
  change P_N.Λ (((2 : ℝ) : ℂ) - s) = w_E * P_N.symm.Λ s at hfeq_z
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hsymm_Λ s, hmellin_eq (2 - s), hmellin_eq s]
    at hfeq_z
  exact hfeq_z

/-- **Forced Central Vanishing Under Root Number `w_E = -1`**:
If `f ∈ S₂(Γ₀(N))` satisfies `IsFrickeEigenAlongImagAxis N f (-1)`, then
`modularHasseWeilL N f 1 = 0`. -/
theorem modularHasseWeilL_one_eq_zero_of_rootNumber_neg_one (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2)
    (hfricke : IsFrickeEigenAlongImagAxis N f (-1)) :
    modularHasseWeilL N f 1 = 0 := by
  have hfeq := completedModularL_two_sub N f hfricke 1
  rw [show (2 : ℂ) - 1 = 1 by ring] at hfeq
  have hΛ0 : completedModularL N f 1 = 0 := by
    have h2 : (2 : ℂ) * completedModularL N f 1 = 0 := by linear_combination hfeq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [modularHasseWeilL_eq_invArchFactor_mul_completedModularL N f 1, hΛ0, mul_zero]

/-- **Exact Parity of Analytic Vanishing Order at `s = 1`**:
If `f ∈ S₂(Γ₀(N))` satisfies `IsFrickeEigenAlongImagAxis N f w_E` and
`analyticOrderAt (modularHasseWeilL N f) 1 = (r : ENat)`, then `w_E = (-1 : ℂ) ^ r`. -/
theorem rootNumber_eq_neg_one_pow_analyticOrder (N : ℕ) [NeZero N]
    (f : CuspForm (gamma0GL N) 2) {w_E : ℂ}
    (hfricke : IsFrickeEigenAlongImagAxis N f w_E) {r : ℕ}
    (hord : analyticOrderAt (modularHasseWeilL N f) 1 = (r : ENat)) :
    w_E = (-1 : ℂ) ^ r := by
  have hanL : AnalyticAt ℂ (modularHasseWeilL N f) 1 :=
    analyticOnNhd_modularHasseWeilL N f 1 (Set.mem_univ 1)
  obtain ⟨g, hg_an, hg1_ne, hg_eq⟩ := (hanL.analyticOrderAt_eq_natCast).mp hord
  let A : ℂ → ℂ := invArchFactor N
  have hA_an : AnalyticAt ℂ A 1 :=
    (differentiable_invArchFactor N).differentiableOn.analyticOnNhd isOpen_univ 1 (Set.mem_univ 1)
  have hA1_ne : A 1 ≠ 0 := invArchFactor_one_ne_zero N
  -- Near `s = 1`, `completedModularL N f s = (s - 1)^r * (g s / A s)`.
  have hA_ev_ne : ∀ᶠ s in 𝓝 (1 : ℂ), A s ≠ 0 := hA_an.continuousAt.eventually_ne hA1_ne
  let H : ℂ → ℂ := fun s ↦ g s / A s
  have hH_cont : ContinuousAt H 1 := hg_an.continuousAt.div hA_an.continuousAt hA1_ne
  have hH1_ne : H 1 ≠ 0 := div_ne_zero hg1_ne hA1_ne
  have hΛ_ev : ∀ᶠ s in 𝓝 (1 : ℂ), completedModularL N f s = (s - 1) ^ r * H s := by
    filter_upwards [hg_eq, hA_ev_ne] with s hs hAs
    have hfac := modularHasseWeilL_eq_invArchFactor_mul_completedModularL N f s
    change modularHasseWeilL N f s = A s * completedModularL N f s at hfac
    rw [hs, smul_eq_mul] at hfac
    dsimp [H]
    apply mul_left_cancel₀ hAs
    calc A s * completedModularL N f s = (s - 1) ^ r * g s := hfac.symm
      _ = A s * ((s - 1) ^ r * (g s / A s)) := by field_simp [hAs]
  -- Reflect across `s ↦ 2 - s` using `Tendsto (fun s ↦ 2 - s) (𝓝 1) (𝓝 1)`.
  have hrefl_tend : Tendsto (fun s : ℂ ↦ (2 : ℂ) - s) (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hc : Continuous (fun s : ℂ ↦ (2 : ℂ) - s) := continuous_const.sub continuous_id
    simpa [show (2 : ℂ) - 1 = 1 by ring] using hc.tendsto (1 : ℂ)
  have hΛ_ev_refl : ∀ᶠ s in 𝓝 (1 : ℂ),
      completedModularL N f (2 - s) = (-1 : ℂ) ^ r * (s - 1) ^ r * H (2 - s) := by
    filter_upwards [hrefl_tend.eventually hΛ_ev] with s hs
    rw [hs, show (2 : ℂ) - s - 1 = (-1 : ℂ) * (s - 1) by ring, mul_pow, mul_assoc]
  have heq_nhdsWithin : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ r * H (2 - s) = w_E * H s := by
    filter_upwards [nhdsWithin_le_nhds hΛ_ev, nhdsWithin_le_nhds hΛ_ev_refl,
      self_mem_nhdsWithin] with s hs1 hs2 hs_ne
    have hpow_ne : (s - 1) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hs_ne)
    have hfeq := completedModularL_two_sub N f hfricke s
    rw [hs2, hs1] at hfeq
    apply mul_left_cancel₀ hpow_ne
    linear_combination hfeq
  have htend_lhs : Tendsto (fun s : ℂ ↦ (-1 : ℂ) ^ r * H (2 - s))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((-1 : ℂ) ^ r * H 1)) := by
    have hcomp : Tendsto (fun s : ℂ ↦ H (2 - s)) (𝓝 (1 : ℂ)) (𝓝 (H 1)) :=
      hH_cont.tendsto.comp hrefl_tend
    exact (tendsto_const_nhds.mul hcomp).mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun s : ℂ ↦ w_E * H s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (w_E * H 1)) :=
    (tendsto_const_nhds.mul hH_cont.tendsto).mono_left nhdsWithin_le_nhds
  have hlim_eq : (-1 : ℂ) ^ r * H 1 = w_E * H 1 :=
    tendsto_nhds_unique (htend_lhs.congr' (EventuallyEq.symm (by
      filter_upwards [heq_nhdsWithin] with s hs; exact hs.symm))) htend_rhs
  exact mul_right_cancel₀ hH1_ne hlim_eq.symm

end PeriodIntegralAndFunctionalEquation

/-! ## Section 3: Exact Taylor / Iterated-Derivative Leading-Coefficient Characterization at `s = 1` -/

section TaylorLeadingCoefficientAtOne

/-- If `L_an : ℂ → ℂ` is analytic at `1` and `iteratedDeriv k L_an 1 = 0` for all `k < r`, then
`lim_{s → 1, s ≠ 1} L_an(s) / (s - 1)^r = iteratedDeriv r L_an 1 / r!`. -/
theorem tendsto_div_pow_sub_one_of_iteratedDeriv_eq_zero {L_an : ℂ → ℂ}
    (hf : AnalyticAt ℂ L_an 1) {r : ℕ}
    (hzero : ∀ k < r, iteratedDeriv k L_an 1 = 0) :
    Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ))
      (𝓝 (iteratedDeriv r L_an 1 / (Nat.factorial r : ℂ))) := by
  let f₀ : ℂ → ℂ := fun z ↦ L_an (z + 1)
  have hf₀ : AnalyticAt ℂ f₀ 0 :=
    AnalyticAt.comp_of_eq hf (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) 0) (by simp)
  have hderiv_shift : ∀ k : ℕ, iteratedDeriv k f₀ 0 = iteratedDeriv k L_an 1 := by
    intro k
    have h := congrFun (iteratedDeriv_comp_add_const (n := k) (f := L_an) (s := (1 : ℂ))) (0 : ℂ)
    simpa [f₀] using h
  obtain ⟨F, hF_an, hF_eq⟩ := hf₀.exists_eq_sum_add_pow_mul (r + 1)
  have hsum_single : ∀ z : ℂ,
      (∑ i ∈ Finset.range (r + 1), (z ^ i / (Nat.factorial i : ℂ)) • iteratedDeriv i f₀ 0) =
        (z ^ r / (Nat.factorial r : ℂ)) * iteratedDeriv r L_an 1 := by
    intro z
    rw [Finset.sum_range_succ]
    have hprev0 :
        (∑ i ∈ Finset.range r, (z ^ i / (Nat.factorial i : ℂ)) • iteratedDeriv i f₀ 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hderiv_shift i, hzero i (Finset.mem_range.mp hi), smul_zero]
    rw [hprev0, zero_add, hderiv_shift r, smul_eq_mul]
  have hquot : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      L_an s / (s - 1) ^ r =
        iteratedDeriv r L_an 1 / (Nat.factorial r : ℂ) + (s - 1) * F (s - 1) := by
    filter_upwards [self_mem_nhdsWithin] with s hs_ne
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
    have hpow_ne : (s - 1) ^ r ≠ 0 := pow_ne_zero r hsub_ne
    have hLs : L_an s = f₀ (s - 1) := by dsimp [f₀]; ring_nf
    rw [hLs, hF_eq (s - 1), hsum_single (s - 1), smul_eq_mul, pow_succ]
    field_simp [hpow_ne, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) : (Nat.factorial r : ℂ) ≠ 0)]
  have htend_rhs :
      Tendsto (fun s : ℂ ↦ iteratedDeriv r L_an 1 / (Nat.factorial r : ℂ) + (s - 1) * F (s - 1))
        (𝓝 (1 : ℂ)) (𝓝 (iteratedDeriv r L_an 1 / (Nat.factorial r : ℂ))) := by
    have hsub_tend : Tendsto (fun s : ℂ ↦ s - 1) (𝓝 (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      have hc : Continuous (fun s : ℂ ↦ s - (1 : ℂ)) := continuous_id.sub continuous_const
      simpa using hc.tendsto (1 : ℂ)
    have hF_tend : Tendsto (fun s : ℂ ↦ F (s - 1)) (𝓝 (1 : ℂ)) (𝓝 (F 0)) :=
      hF_an.continuousAt.tendsto.comp hsub_tend
    simpa using tendsto_const_nhds.add (hsub_tend.mul hF_tend)
  exact (htend_rhs.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm hquot)

/-- **Exact Leading-Taylor-Coefficient Equivalence at `s = 1`**:
For any `L_an : ℂ → ℂ` analytic at `1`, any `r : ℕ`, and any nonzero `c : ℂ` (`c ≠ 0`),
`analyticOrderAt L_an 1 = (r : ENat)` and `lim_{s → 1} L_an(s) / (s - 1)^r = c` hold if and only if
`iteratedDeriv k L_an 1 = 0` for all `k < r` and `iteratedDeriv r L_an 1 = r! * c`. -/
theorem analyticOrderAt_and_tendsto_iff_iteratedDeriv {L_an : ℂ → ℂ}
    (hf : AnalyticAt ℂ L_an 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0) :
    (analyticOrderAt L_an 1 = (r : ENat) ∧
        Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ)) (𝓝 c)) ↔
      ((∀ k < r, iteratedDeriv k L_an 1 = 0) ∧
        iteratedDeriv r L_an 1 = (Nat.factorial r : ℂ) * c) := by
  have hfac_ne : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  constructor
  · rintro ⟨hord, htend⟩
    obtain ⟨hzero, _⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hord
    have htend' := tendsto_div_pow_sub_one_of_iteratedDeriv_eq_zero hf hzero
    have hlim : iteratedDeriv r L_an 1 / (Nat.factorial r : ℂ) = c :=
      tendsto_nhds_unique htend' htend
    refine ⟨hzero, ?_⟩
    rw [← hlim, mul_div_cancel₀ _ hfac_ne]
  · rintro ⟨hzero, hval⟩
    have hval_ne : iteratedDeriv r L_an 1 ≠ 0 := by
      rw [hval]
      exact mul_ne_zero hfac_ne hc
    have hord : analyticOrderAt L_an 1 = (r : ENat) :=
      (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mpr ⟨hzero, hval_ne⟩
    have htend := tendsto_div_pow_sub_one_of_iteratedDeriv_eq_zero hf hzero
    rw [hval, mul_div_cancel_left₀ c hfac_ne] at htend
    exact ⟨hord, htend⟩

/-- Rank-`0` specialization (`r = 0`, `c ≠ 0`): `ord_{s=1} L_an = 0` and `lim_{s → 1} L_an(s) = c`
hold if and only if `L_an 1 = c`. -/
theorem analyticOrderAt_zero_and_tendsto_iff {L_an : ℂ → ℂ}
    (hf : AnalyticAt ℂ L_an 1) {c : ℂ} (hc : c ≠ 0) :
    (analyticOrderAt L_an 1 = ((0 : ℕ) : ENat) ∧
        Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ 0) (𝓝[≠] (1 : ℂ)) (𝓝 c)) ↔
      L_an 1 = c := by
  rw [analyticOrderAt_and_tendsto_iff_iteratedDeriv hf hc]
  simp

/-- Rank-`1` specialization (`r = 1`, `c ≠ 0`): `ord_{s=1} L_an = 1` and
`lim_{s → 1} L_an(s) / (s - 1) = c` hold if and only if `L_an 1 = 0` and `deriv L_an 1 = c`. -/
theorem analyticOrderAt_one_and_tendsto_iff {L_an : ℂ → ℂ}
    (hf : AnalyticAt ℂ L_an 1) {c : ℂ} (hc : c ≠ 0) :
    (analyticOrderAt L_an 1 = ((1 : ℕ) : ENat) ∧
        Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ 1) (𝓝[≠] (1 : ℂ)) (𝓝 c)) ↔
      (L_an 1 = 0 ∧ deriv L_an 1 = c) := by
  rw [analyticOrderAt_and_tendsto_iff_iteratedDeriv hf hc]
  constructor
  · rintro ⟨hzero, h1⟩
    have h0 : L_an 1 = 0 := by simpa using hzero 0 Nat.zero_lt_one
    have hd : deriv L_an 1 = c := by simpa [iteratedDeriv_one] using h1
    exact ⟨h0, hd⟩
  · rintro ⟨h0, hd⟩
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      simpa using h0
    · simpa [iteratedDeriv_one] using hd

end TaylorLeadingCoefficientAtOne

end TruthMines.StrongBsdAndTamagawa

end
