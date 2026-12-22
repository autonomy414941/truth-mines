module

public import TruthMines.CyclicCubicTwoPartBsd.X024QuaternionHeckeAndEuler
public import TruthMines.CyclicCubicTwoPartBsd.X024HasseBoundsAndLFunction
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit `S₂(Γ₀(24))` Modularity, `Γ₀(N)` / `Γ₁(N)` Entire Hasse–Weil Continuation, `Γ₀(24)` Wronskian Sturm ODE, Cartier–Frobenius Mod-`p` Match, and Exact Period Ratio `8 L(X₀(24), 1) = Ω⁺`

Establishes (`0 sorry`):
1. General weight-`2` `Γ₀(N)` and `Γ₁(N)` cusp-form entire `L`-function continuation
   (`modularHasseWeilL`, `modularHasseWeilLGamma1`), Eichler–Shimura–Manin `s = 1` period integrals,
   Fricke functional equation (`completedModularL_two_sub`), and Taylor leading-coefficient
   equivalences at `s = 1`.
2. Construction of `x024CuspForm : CuspForm (gamma0GL 24) 2`
   (`f₂₄(z) = (1 / 4)(θ(2z)² θ(12z)² - θ(4z)² θ(6z)²) = η(2z) η(4z) η(6z) η(12z)`),
   `(qExpansion 1 x024CuspForm).coeff n = (x024An n : ℂ)`, and Fricke eigenvalue `w = +1`.
3. General-level `Γ₀(24)` Sturm bound, weight-`12` Serre-derivative Wronskian identity, and
   formal power-series Cartier–Frobenius mod-`p` congruence proving `x024Curve.LFunction n = x024An n`
   unconditionally for every `n : ℕ` (and `(x024Twist q).LFunction n = legendreSym q n * x024An n`
   for every prime `q % 24 = 5`).
4. Direct cusp-form Mellin integrability and positivity `0 < realPeriod x024Curve`, together with
   the exact real-period evaluation `(8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1 = realPeriod x024Curve`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex MeasureTheory Asymptotics
open UpperHalfPlane hiding I
open ModularForm SlashInvariantForm CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real BigOperators MatrixGroups ModularForm Manifold

namespace TruthMines.CyclicCubicTwoPartBsd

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

/-- **Unconditional Bridge from Weight-`2` `Γ₀(N)` Modularity to `HasEntireNumberFieldHasseWeilL`**:
If `f : CuspForm (gamma0GL N) 2` (`[NeZero N]`) has `q`-expansion coefficients
`(qExpansion 1 f).coeff n = (W.LFunction n : ℂ)` for all `n ≥ 1`, then `modularHasseWeilL N f`
is an entire analytic continuation of `W.LSeries` satisfying `HasEntireNumberFieldHasseWeilL W` across the
full Hasse half-plane `{s ∈ ℂ | 3 / 2 < s.re}`. -/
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

/-! ## Section 0B: General Weight-`2` `Γ₁(N)` Cusp-Form Entire `L`-Continuation and Period Integral -/

section Gamma1EntireContinuation

/-- Arithmetic subgroup `Γ₁(N) ≤ GL₂(ℝ)` attached to `CongruenceSubgroup.Gamma1 N`. -/
abbrev gamma1GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ))

/-- Entire `L`-function `L(f, s)` attached to a weight-`2` cusp form `f : CuspForm (gamma1GL N) 2`. -/
def modularHasseWeilLGamma1 (N : ℕ) [NeZero N] (f : CuspForm (gamma1GL N) 2) : ℂ → ℂ :=
  ModularForm.L (by decide : (0 : ℤ) < 2) f

/-- `modularHasseWeilLGamma1 N f` is differentiable on all of `ℂ`. -/
theorem differentiable_modularHasseWeilLGamma1 (N : ℕ) [NeZero N]
    (f : CuspForm (gamma1GL N) 2) :
    Differentiable ℂ (modularHasseWeilLGamma1 N f) :=
  CuspForm.differentiable_L (by decide : (0 : ℤ) < 2) f

/-- `modularHasseWeilLGamma1 N f` is complex-analytic on `Set.univ : Set ℂ`. -/
theorem analyticOnNhd_modularHasseWeilLGamma1 (N : ℕ) [NeZero N]
    (f : CuspForm (gamma1GL N) 2) :
    AnalyticOnNhd ℂ (modularHasseWeilLGamma1 N f) Set.univ :=
  (differentiable_modularHasseWeilLGamma1 N f).differentiableOn.analyticOnNhd isOpen_univ

/-- On `{s ∈ ℂ | 2 < s.re}`, `modularHasseWeilLGamma1 N f s` agrees with `LSeries a s` whenever
the positive `q`-expansion coefficients of `f` (`strictWidthInfty (Γ₁(N)) = 1`) agree with `a`. -/
theorem modularHasseWeilLGamma1_eq_LSeries_of_two_lt_re
    (N : ℕ) [NeZero N] (f : CuspForm (gamma1GL N) 2) (a : ℕ → ℂ)
    (hq : ∀ n : ℕ, n ≠ 0 → (UpperHalfPlane.qExpansion 1 f).coeff n = a n)
    {s : ℂ} (hs : (2 : ℝ) < s.re) :
    modularHasseWeilLGamma1 N f s = LSeries a s := by
  have hk : (0 : ℤ) < 2 := by decide
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; exact hs
  have hsum := CuspForm.hasSum_L (Γ := gamma1GL N) hk f hs'
  have hwidth : Subgroup.strictWidthInfty (gamma1GL N) = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma1 N
  rw [hwidth] at hsum
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hsum
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs; linarith
  have hterm_eq :
      (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s) =
        LSeries.term a s := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero, Complex.zero_cpow hs_ne]
    · rw [LSeries.term_of_ne_zero hn, hq n hn]
  rw [hterm_eq] at hsum
  exact hsum.tsum_eq.symm

/-- If `a : ℕ → ℂ` is analytic on `{3 / 2 < s.re}` as `LSeries a` and matches `(qExpansion 1 f).coeff`,
then `modularHasseWeilLGamma1 N f` agrees with `LSeries a` on all of `{3 / 2 < s.re}`. -/
theorem modularHasseWeilLGamma1_eq_LSeries_of_three_div_two_lt_re
    (N : ℕ) [NeZero N] (f : CuspForm (gamma1GL N) 2) (a : ℕ → ℂ)
    (han_a : AnalyticOnNhd ℂ (LSeries a) {z : ℂ | (3 : ℝ) / 2 < z.re})
    (hq : ∀ n : ℕ, n ≠ 0 → (UpperHalfPlane.qExpansion 1 f).coeff n = a n)
    {s : ℂ} (hs : (3 : ℝ) / 2 < s.re) :
    modularHasseWeilLGamma1 N f s = LSeries a s := by
  let U : Set ℂ := {z : ℂ | (3 : ℝ) / 2 < z.re}
  have hU_preconn : IsPreconnected U := by
    have hconv : Convex ℝ U :=
      (convex_Ioi ((3 : ℝ) / 2)).linear_preimage Complex.reCLM.toLinearMap
    exact hconv.isPreconnected
  have han1 : AnalyticOnNhd ℂ (modularHasseWeilLGamma1 N f) U :=
    (analyticOnNhd_modularHasseWeilLGamma1 N f).mono (Set.subset_univ U)
  have h3_mem : (3 : ℂ) ∈ U := by change (3 : ℝ) / 2 < (3 : ℂ).re; norm_num
  have hev : modularHasseWeilLGamma1 N f =ᶠ[𝓝 (3 : ℂ)] LSeries a := by
    have hopen : IsOpen {z : ℂ | (2 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (3 : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} := by change (2 : ℝ) < (3 : ℂ).re; norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact modularHasseWeilLGamma1_eq_LSeries_of_two_lt_re N f a hq hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han_a hU_preconn h3_mem hev hs

/-- Eichler–Shimura–Manin `s = 1` period-integral formula for `f ∈ S₂(Γ₁(N))`:
`modularHasseWeilLGamma1 N f 1 = (2 * π) * ∫ t in Ioi 0, f (ofComplex (I * t))`. -/
theorem modularHasseWeilLGamma1_one_eq_period_integral (N : ℕ) [NeZero N]
    (f : CuspForm (gamma1GL N) 2) :
    modularHasseWeilLGamma1 N f 1 =
      (2 * (Real.pi : ℂ)) *
        ∫ t : ℝ in Set.Ioi (0 : ℝ), f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) := by
  have hk : (0 : ℤ) < 2 := by decide
  unfold modularHasseWeilLGamma1 ModularForm.L
  rw [CuspForm.Λ_eq_mellin hk f, Complex.Gammaℂ_one]
  have hpi : (2 : ℂ) / ((1 : ℂ) / (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by
    have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hne]
  rw [hpi, mul_comm]
  congr 1
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp

/-- Every weight-`2` cusp form `f : CuspForm Γ 2` (`[Γ.IsArithmetic]`) is Bochner-integrable along
the positive imaginary axis `t ↦ f (ofComplex (I * t))` on `(0, ∞)`. -/
theorem integrableOn_cuspForm_imagAxis {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) :
    IntegrableOn (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))
      (Set.Ioi (0 : ℝ)) := by
  have hm : MellinConvergent
      (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) 1 :=
    ((CuspForm.isStrongFEPair (by decide : (0 : ℤ) < 2) f).hasMellin 1).1
  simpa [MellinConvergent] using hm

end Gamma1EntireContinuation

/-! ## Section 1: Exact `SL(2, ℤ)` Transformation Law of `jacobiTheta²`, Cusp Vanishing, and `x024CuspForm : CuspForm (gamma0GL 24) 2` -/

section JacobiThetaSL2ZAndCuspForm24

/-- Integer-valued Dirichlet character `χ_{-4} : ℤ → ℤ` of conductor `4`. -/
def chi4Int (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Complex-valued Dirichlet character `χ_{-4} : ℤ → ℂ` of conductor `4`. -/
def chi4 (n : ℤ) : ℂ := (chi4Int n : ℂ)

theorem chi4Int_mod_four (n : ℤ) : chi4Int (n % 4) = chi4Int n := by
  unfold chi4Int
  rw [Int.emod_emod]

theorem chi4Int_congr {a b : ℤ} (h : a % 4 = b % 4) : chi4Int a = chi4Int b := by
  unfold chi4Int; rw [h]

theorem chi4_congr {a b : ℤ} (h : a % 4 = b % 4) : chi4 a = chi4 b := by
  unfold chi4; rw [chi4Int_congr h]

theorem chi4Int_mul (a b : ℤ) : chi4Int (a * b) = chi4Int a * chi4Int b := by
  have hmod : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Int.mul_emod a b 4
  rw [chi4Int_congr hmod, ← chi4Int_mod_four a, ← chi4Int_mod_four b]
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    (rw [ha, hb]; decide)

theorem chi4_mul (a b : ℤ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4; rw [chi4Int_mul]; push_cast; rfl

theorem chi4Int_neg (a : ℤ) : chi4Int (-a) = -chi4Int a := by
  have h : -a = (-1) * a := by ring
  rw [h, chi4Int_mul]
  have h1 : chi4Int (-1) = -1 := by decide
  rw [h1]; ring

theorem chi4_neg (a : ℤ) : chi4 (-a) = -chi4 a := by
  unfold chi4; rw [chi4Int_neg]; push_cast; rfl

theorem chi4Int_sq_of_odd {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) : chi4Int a * chi4Int a = 1 := by
  rw [← chi4Int_mod_four a]
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h with h | h <;> (rw [h]; decide)

theorem chi4_sq_of_odd {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) : chi4 a * chi4 a = 1 := by
  unfold chi4; exact_mod_cast chi4Int_sq_of_odd ha

private theorem sq_cpow_half {u : ℂ} (hu : u ≠ 0) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log u * (1 / 2 : ℂ)) = Complex.log u by push_cast; ring,
    Complex.exp_log hu]

private theorem two_mul_cpow_half_div_four {u : ℂ} (hu : 0 < u.re) :
    (2 : ℂ) * ((u / 4) ^ (1 / 2 : ℂ)) = u ^ (1 / 2 : ℂ) := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, zero_re] at hu; linarith
  have hu4_re : 0 < (u / 4).re := by
    have : (u / 4).re = u.re / 4 := by
      rw [show u / 4 = u * (4⁻¹ : ℂ) by ring]; simp [Complex.mul_re]; ring
    linarith
  have hu4_ne : u / 4 ≠ 0 := by intro h; rw [h, zero_re] at hu4_re; linarith
  set A : ℂ := (2 : ℂ) * ((u / 4) ^ (1 / 2 : ℂ))
  set B : ℂ := u ^ (1 / 2 : ℂ)
  have hsq : (A - B) * (A + B) = 0 := by
    have hA2 : A ^ 2 = u := by
      dsimp [A]
      calc ((2 : ℂ) * ((u / 4) ^ (1 / 2 : ℂ))) ^ 2
          = 4 * ((u / 4) ^ (1 / 2 : ℂ)) ^ 2 := by ring
        _ = 4 * (u / 4) := by rw [sq_cpow_half hu4_ne]
        _ = u := by ring
    have hB2 : B ^ 2 = u := sq_cpow_half hu_ne
    linear_combination hA2 - hB2
  have hre_pos : ∀ {w : ℂ}, 0 < w.re → 0 < (w ^ (1 / 2 : ℂ)).re := by
    intro w hw
    have hw_ne : w ≠ 0 := by intro h; rw [h, zero_re] at hw; linarith
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
    have harg : |w.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im]; ring
    rw [him]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · rw [abs_lt] at harg; linarith [Real.pi_pos]
    · rw [abs_lt] at harg; linarith [Real.pi_pos]
  have hA_re : 0 < A.re := by
    have h1 := hre_pos hu4_re
    have h2 : A.re = 2 * ((u / 4) ^ (1 / 2 : ℂ)).re := by
      dsimp [A]; simp [Complex.mul_re]
    linarith
  have hB_re : 0 < B.re := hre_pos hu
  have hsum_ne : A + B ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [add_re, zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hsum_ne)

/-- Even-odd index decomposition `θ(w) + θ(w + 1) = 2 θ(4 w)` for `0 < w.im`. -/
theorem jacobiTheta_add_jacobiTheta_add_one {w : ℂ} (hw : 0 < w.im) :
    jacobiTheta w + jacobiTheta (w + 1) = 2 * jacobiTheta (4 * w) := by
  have hw1 : 0 < (w + 1).im := by simp [hw]
  have hw4 : 0 < (4 * w).im := by
    have : (4 * w).im = 4 * w.im := by simp [Complex.mul_im]
    linarith
  have hs0 := hasSum_nat_jacobiTheta hw
  have hs1 := hasSum_nat_jacobiTheta hw1
  have hs4 := hasSum_nat_jacobiTheta hw4
  have hadd := hs0.add hs1
  -- Termwise: `exp(π i (n+1)² w) + exp(π i (n+1)² (w + 1))` vanishes for even `n` (`n+1` odd)
  -- and equals `2 * exp(π i (2k+2)² w)` for `n = 2k + 1`!
  have hterm :
      ∀ n : ℕ,
        cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) +
            cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * (w + 1)) =
          if n % 2 = 1 then 2 * cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) else 0 := by
    intro n
    have hexp1 :
        cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * (w + 1)) =
          cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) *
            cexp ((((n + 1) ^ 2 : ℕ) : ℂ) * (↑Real.pi * I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp1, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      obtain ⟨k, hk⟩ : 2 ∣ (n + 1) := ⟨(n + 1) / 2, by omega⟩
      have hev : Even ((n + 1) ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
      rw [hev.neg_one_pow]; ring
    · simp only [hodd, ↓reduceIte]
      have hmod : n % 2 = 0 := by omega
      have hodd_sq : Odd ((n + 1) ^ 2) := by
        refine Odd.pow ⟨n / 2, ?_⟩
        omega
      rw [hodd_sq.neg_one_pow]; ring
  simp_rw [hterm] at hadd
  -- Reindex along the odd indices `k ↦ 2 * k + 1`!
  let g : ℕ → ℂ := fun n ↦
    if n % 2 = 1 then 2 * cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) else 0
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by
    intro a b h; dsimp at h; omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1) → g n = 0 := by
    intro n hn
    have hnot : n % 2 ≠ 1 := by
      intro h1
      exact hn ⟨n / 2, by dsimp; omega⟩
    dsimp [g]
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  have hcomp : (g ∘ fun k : ℕ ↦ 2 * k + 1) =
      fun k : ℕ ↦ 2 * cexp (↑Real.pi * I * ((k : ℂ) + 1) ^ 2 * (4 * w)) := by
    ext k
    dsimp [g]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte]
    congr 2
    push_cast
    ring
  have hreidx : HasSum (g ∘ fun k : ℕ ↦ 2 * k + 1)
      ((jacobiTheta w - 1) / 2 + (jacobiTheta (w + 1) - 1) / 2) :=
    (Function.Injective.hasSum_iff hinj hsupp).mpr hadd
  rw [hcomp] at hreidx
  have h2_hs4 : HasSum (fun k : ℕ ↦ 2 * cexp (↑Real.pi * I * ((k : ℂ) + 1) ^ 2 * (4 * w)))
      (2 * ((jacobiTheta (4 * w) - 1) / 2)) := hs4.mul_left 2
  have heq := hreidx.unique h2_hs4
  linear_combination 2 * heq

/-- The `3` spanning functions `F₀, F₁, F₂ : ℍ → ℂ` of the `SL(2, ℤ)` weight-`1` orbit of
`jacobiTheta²`. -/
def thetaF₀ (z : ℍ) : ℂ := jacobiTheta (z : ℂ) ^ 2
def thetaF₁ (z : ℍ) : ℂ := jacobiTheta ((z : ℂ) + 1) ^ 2
def thetaF₂ (z : ℍ) : ℂ := (-I) * (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) ^ 2

private theorem tendsto_jacobiTheta_of_im_tendsto {g : ℍ → ℂ}
    (hg : Tendsto (fun z : ℍ ↦ (g z).im) atImInfty atTop) :
    Tendsto (fun z : ℍ ↦ jacobiTheta (g z)) atImInfty (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_ev : ∀ᶠ z : ℍ in atImInfty, 1 ≤ (g z).im :=
    hg.eventually (Filter.eventually_ge_atTop 1)
  have h_zero :
      Tendsto (fun z : ℍ ↦ 2 / (1 - Real.exp (-Real.pi)) * Real.exp (-Real.pi * (g z).im))
        atImInfty (nhds 0) := by
    have hexp : Tendsto (fun z : ℍ ↦ Real.exp (-Real.pi * (g z).im)) atImInfty (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hg
    simpa using hexp.const_mul (2 / (1 - Real.exp (-Real.pi)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero
  filter_upwards [h_ev] with z hz
  have him_pos : 0 < (g z).im := zero_lt_one.trans_le hz
  refine (norm_jacobiTheta_sub_one_le him_pos).trans ?_
  have hexp_le : Real.exp (-Real.pi * (g z).im) ≤ Real.exp (-Real.pi) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hden_pos : 0 < 1 - Real.exp (-Real.pi) := by
    have : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
    linarith
  have hden2_pos : 0 < 1 - Real.exp (-Real.pi * (g z).im) := by linarith
  gcongr

private theorem tendsto_im_atImInfty : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop :=
  Filter.tendsto_comap

theorem tendsto_thetaF₀_atImInfty : Tendsto thetaF₀ atImInfty (nhds 1) := by
  have h1 : Tendsto (fun z : ℍ ↦ jacobiTheta (z : ℂ)) atImInfty (nhds 1) :=
    tendsto_jacobiTheta_of_im_tendsto tendsto_im_atImInfty
  unfold thetaF₀
  simpa using h1.pow 2

theorem tendsto_thetaF₁_atImInfty : Tendsto thetaF₁ atImInfty (nhds 1) := by
  have him : Tendsto (fun z : ℍ ↦ ((z : ℂ) + 1).im) atImInfty atTop := by
    simpa using tendsto_im_atImInfty
  have h1 : Tendsto (fun z : ℍ ↦ jacobiTheta ((z : ℂ) + 1)) atImInfty (nhds 1) :=
    tendsto_jacobiTheta_of_im_tendsto him
  unfold thetaF₁
  simpa using h1.pow 2

theorem tendsto_thetaF₂_atImInfty : Tendsto thetaF₂ atImInfty (nhds 0) := by
  have him4 : Tendsto (fun z : ℍ ↦ ((z : ℂ) / 4).im) atImInfty atTop := by
    have hdiv : (fun z : ℍ ↦ ((z : ℂ) / 4).im) = fun z : ℍ ↦ (1 / 4 : ℝ) * z.im := by
      ext z
      rw [show (z : ℂ) / 4 = (4⁻¹ : ℂ) * (z : ℂ) by ring]
      simp [Complex.mul_im, UpperHalfPlane.coe_im]
    rw [hdiv]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      tendsto_im_atImInfty
  have h1 := tendsto_jacobiTheta_of_im_tendsto him4
  have h2 := tendsto_jacobiTheta_of_im_tendsto tendsto_im_atImInfty
  have hsub : Tendsto (fun z : ℍ ↦ (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) ^ 2)
      atImInfty (nhds ((1 - 1 : ℂ) ^ 2)) := (h1.sub h2).pow 2
  unfold thetaF₂
  simpa using hsub.const_mul (-I)

/-- Action of `ModularGroup.S` and `ModularGroup.T` at weight `1` on `{thetaF₀, thetaF₁, thetaF₂}`. -/
private theorem thetaF_slash_S_and_T :
    (thetaF₀ ∣[(1 : ℤ)] ModularGroup.S = (-I) • thetaF₀) ∧
    (thetaF₁ ∣[(1 : ℤ)] ModularGroup.S = thetaF₂) ∧
    (thetaF₂ ∣[(1 : ℤ)] ModularGroup.S = (-1 : ℂ) • thetaF₁) ∧
    (thetaF₀ ∣[(1 : ℤ)] ModularGroup.T = thetaF₁) ∧
    (thetaF₁ ∣[(1 : ℤ)] ModularGroup.T = thetaF₀) ∧
    (thetaF₂ ∣[(1 : ℤ)] ModularGroup.T = I • thetaF₂) ∧
    (thetaF₀ ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaF₀) ∧
    (thetaF₁ ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaF₁) ∧
    (thetaF₂ ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaF₂) := by
  have hneg : ∀ F : ℍ → ℂ, F ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • F := by
    intro F; ext z
    rw [SL_slash_apply]
    have hsmul : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) • z = z := by
      rw [← ModularGroup.sl_moeb, ModularGroup.SL_neg_smul, one_smul]
    have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) z = -1 := by
      rw [ModularGroup.denom_apply]; simp
    rw [ModularGroup.sl_moeb, hsmul, hden]
    simp
  have hT_smul_coe : ∀ z : ℍ, ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    intro z
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    push_cast; ring
  have hT_denom : ∀ z : ℍ, UpperHalfPlane.denom ModularGroup.T z = 1 := by
    intro z; rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
  have hF₀_S : thetaF₀ ∣[(1 : ℤ)] ModularGroup.S = (-I) • thetaF₀ := by
    ext z
    rw [SL_slash_apply, ModularGroup.denom_S]
    dsimp [thetaF₀]
    rw [← ModularGroup.sl_moeb, jacobiTheta_S_smul z, mul_pow]
    have hu_re : 0 < (-I * (z : ℂ)).re := by
      have : (-I * (z : ℂ)).re = z.im := by simp [Complex.mul_re]
      rw [this]; exact z.2
    have hu_ne : -I * (z : ℂ) ≠ 0 := by intro h; rw [h, zero_re] at hu_re; linarith
    have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
    rw [sq_cpow_half hu_ne, zpow_neg_one]
    field_simp [hz_ne]
  have hF₁_S : thetaF₁ ∣[(1 : ℤ)] ModularGroup.S = thetaF₂ := by
    ext z
    rw [SL_slash_apply, ModularGroup.denom_S]
    dsimp [thetaF₁, thetaF₂]
    rw [← ModularGroup.sl_moeb]
    have hsplit := jacobiTheta_add_jacobiTheta_add_one (ModularGroup.S • z).2
    have hSz_coe : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]; simp
    let z₄ : ℍ := ⟨(z : ℂ) / 4, by
      have h1 : ((z : ℂ) / 4).im = (1 / 4 : ℝ) * z.im := by
        rw [show (z : ℂ) / 4 = (4⁻¹ : ℂ) * (z : ℂ) by ring]; simp [Complex.mul_im]
      have h2 : 0 < z.im := z.2
      linarith⟩
    have hz₄_coe : (z₄ : ℂ) = (z : ℂ) / 4 := rfl
    have h4w : 4 * ((ModularGroup.S • z : ℍ) : ℂ) = ((ModularGroup.S • z₄ : ℍ) : ℂ) := by
      have hSz₄_coe : ((ModularGroup.S • z₄ : ℍ) : ℂ) = -((z : ℂ) / 4)⁻¹ := by
        rw [UpperHalfPlane.modular_S_smul]; simp [hz₄_coe]
      rw [hSz_coe, hSz₄_coe]
      have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
      field_simp [hz_ne]
    have hS4 := jacobiTheta_S_smul z₄
    have hSz := jacobiTheta_S_smul z
    have hu_re : 0 < (-I * (z : ℂ)).re := by
      have : (-I * (z : ℂ)).re = z.im := by simp [Complex.mul_re]
      rw [this]; exact z.2
    have hu_ne : -I * (z : ℂ) ≠ 0 := by intro h; rw [h, zero_re] at hu_re; linarith
    have h2_half :
        2 * (-I * ((z : ℂ) / 4)) ^ (1 / 2 : ℂ) = (-I * (z : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [show -I * ((z : ℂ) / 4) = (-I * (z : ℂ)) / 4 by ring]
      exact two_mul_cpow_half_div_four hu_re
    have hw1 :
        jacobiTheta (((ModularGroup.S • z : ℍ) : ℂ) + 1) =
          (-I * (z : ℂ)) ^ (1 / 2 : ℂ) *
            (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) := by
      have h1 : jacobiTheta (((ModularGroup.S • z : ℍ) : ℂ) + 1) =
          2 * jacobiTheta (4 * ((ModularGroup.S • z : ℍ) : ℂ)) -
            jacobiTheta ((ModularGroup.S • z : ℍ) : ℂ) := by
        linear_combination hsplit
      rw [h1, h4w, hS4, hSz, hz₄_coe, ← mul_assoc, h2_half]
      ring
    rw [hw1, mul_pow, sq_cpow_half hu_ne, zpow_neg_one]
    have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
    field_simp [hz_ne]
  have hS_sq : ModularGroup.S * ModularGroup.S = (-1 : SL(2, ℤ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hF₂_S : thetaF₂ ∣[(1 : ℤ)] ModularGroup.S = (-1 : ℂ) • thetaF₁ := by
    rw [← hF₁_S, ← SlashAction.slash_mul, hS_sq, hneg]
  have hF₀_T : thetaF₀ ∣[(1 : ℤ)] ModularGroup.T = thetaF₁ := by
    ext z
    rw [SL_slash_apply, hT_denom]
    dsimp [thetaF₀, thetaF₁]
    rw [← ModularGroup.sl_moeb, hT_smul_coe]
    simp
  have hF₁_T : thetaF₁ ∣[(1 : ℤ)] ModularGroup.T = thetaF₀ := by
    ext z
    rw [SL_slash_apply, hT_denom]
    dsimp [thetaF₀, thetaF₁]
    rw [← ModularGroup.sl_moeb, hT_smul_coe, show ((z : ℂ) + 1) + 1 = 2 + (z : ℂ) by ring,
      jacobiTheta_two_add]
    simp
  have hF₀_Tinv : thetaF₀ ∣[(1 : ℤ)] ModularGroup.T⁻¹ = thetaF₁ := by
    calc thetaF₀ ∣[(1 : ℤ)] ModularGroup.T⁻¹
        = (thetaF₁ ∣[(1 : ℤ)] ModularGroup.T) ∣[(1 : ℤ)] ModularGroup.T⁻¹ := by rw [hF₁_T]
      _ = thetaF₁ ∣[(1 : ℤ)] (ModularGroup.T * ModularGroup.T⁻¹) := by
            rw [SlashAction.slash_mul]
      _ = thetaF₁ := by simp
  have hTST :
      (ModularGroup.T * ModularGroup.S) * ModularGroup.T =
        (-1 : SL(2, ℤ)) * ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hF₂_T : thetaF₂ ∣[(1 : ℤ)] ModularGroup.T = I • thetaF₂ := by
    calc thetaF₂ ∣[(1 : ℤ)] ModularGroup.T
        = ((thetaF₀ ∣[(1 : ℤ)] ModularGroup.T) ∣[(1 : ℤ)] ModularGroup.S) ∣[(1 : ℤ)]
            ModularGroup.T := by rw [hF₀_T, hF₁_S]
      _ = thetaF₀ ∣[(1 : ℤ)] ((ModularGroup.T * ModularGroup.S) * ModularGroup.T) := by
            simp only [SlashAction.slash_mul]
      _ = thetaF₀ ∣[(1 : ℤ)]
            ((-1 : SL(2, ℤ)) * ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S) := by
            rw [hTST]
      _ = (((thetaF₀ ∣[(1 : ℤ)] (-1 : SL(2, ℤ))) ∣[(1 : ℤ)] ModularGroup.S) ∣[(1 : ℤ)]
            ModularGroup.T⁻¹) ∣[(1 : ℤ)] ModularGroup.S := by
            simp only [SlashAction.slash_mul]
      _ = I • thetaF₂ := by
            rw [hneg, SL_smul_slash, hF₀_S, smul_smul, SL_smul_slash, hF₀_Tinv,
              SL_smul_slash, hF₁_S]
            congr 1; ring
  exact ⟨hF₀_S, hF₁_S, hF₂_S, hF₀_T, hF₁_T, hF₂_T, hneg _, hneg _, hneg _⟩

/-- Euclidean right-generator induction on `SL(2, ℤ)` via `T`, `T⁻¹`, and `S`. -/
private theorem sl2z_right_induction {P : SL(2, ℤ) → Prop}
    (h1 : P 1)
    (hT : ∀ γ, P γ → P (γ * ModularGroup.T))
    (hTinv : ∀ γ, P γ → P (γ * ModularGroup.T⁻¹))
    (hS : ∀ γ, P γ → P (γ * ModularGroup.S)) :
    ∀ γ : SL(2, ℤ), P γ := by
  have hTzpow : ∀ γ : SL(2, ℤ), P γ → ∀ k : ℤ, P (γ * ModularGroup.T ^ k) := by
    intro γ hγ k
    induction k using Int.induction_on with
    | zero => simpa using hγ
    | succ n ih =>
      rw [zpow_add_one, ← mul_assoc]
      exact hT _ ih
    | pred n ih =>
      rw [zpow_sub_one, ← mul_assoc]
      exact hTinv _ ih
  have hS_inv : ModularGroup.S⁻¹ = ModularGroup.S * ModularGroup.S * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hSinv : ∀ γ, P γ → P (γ * ModularGroup.S⁻¹) := by
    intro γ hγ
    rw [hS_inv, ← mul_assoc, ← mul_assoc]
    exact hS _ (hS _ (hS _ hγ))
  have hneg1_eq : (-1 : SL(2, ℤ)) = 1 * ModularGroup.S * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hneg1 : P (-1 : SL(2, ℤ)) := by
    rw [hneg1_eq]; exact hS _ (hS _ h1)
  have h_by_norm : ∀ n : ℕ, ∀ γ : SL(2, ℤ), (γ 1 0).natAbs = n → P γ := by
    intro n
    refine Nat.strong_induction_on n fun n ih γ hn ↦ ?_
    by_cases hc0 : γ 1 0 = 0
    · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.prop
        rwa [Matrix.det_fin_two] at this
      rw [hc0, mul_zero, sub_zero] at hdet
      have ha_cases : (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) := by
        have hdvd : γ 0 0 ∣ 1 := ⟨γ 1 1, hdet.symm⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with ha1 | ha1
        · left; exact ⟨ha1, by rw [ha1, one_mul] at hdet; exact hdet⟩
        · right; exact ⟨ha1, by rw [ha1] at hdet; linarith⟩
      rcases ha_cases with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · have hγ_eq : γ = 1 * ModularGroup.T ^ (γ 0 1) := by
          rw [one_mul]
          ext i j
          fin_cases i <;> fin_cases j
          · simpa [ModularGroup.coe_T_zpow] using ha
          · simp [ModularGroup.coe_T_zpow]
          · simpa [ModularGroup.coe_T_zpow] using hc0
          · simpa [ModularGroup.coe_T_zpow] using hd
        rw [hγ_eq]
        exact hTzpow 1 h1 (γ 0 1)
      · have hγ_eq : γ = (-1 : SL(2, ℤ)) * ModularGroup.T ^ (-γ 0 1) := by
          ext i j
          fin_cases i <;> fin_cases j
          · simpa [ModularGroup.coe_T_zpow] using ha
          · simp [ModularGroup.coe_T_zpow]
          · simpa [ModularGroup.coe_T_zpow] using hc0
          · simpa [ModularGroup.coe_T_zpow] using hd
        rw [hγ_eq]
        exact hTzpow (-1 : SL(2, ℤ)) hneg1 (-γ 0 1)
    · set c : ℤ := γ 1 0
      set d : ℤ := γ 1 1
      let q : ℤ := -(d / c)
      let γ₁ : SL(2, ℤ) := γ * ModularGroup.T ^ q * ModularGroup.S⁻¹
      have hr_eq : d + c * q = d % c := by
        dsimp [q]
        have := Int.mul_ediv_add_emod d c
        linarith
      have hγ₁_10 : γ₁ 1 0 = -(d % c) := by
        let S_inv_sl : SL(2, ℤ) := ⟨!![(0 : ℤ), 1; -1, 0], by decide⟩
        have hS_inv_eq : ModularGroup.S⁻¹ = S_inv_sl := by
          apply inv_eq_of_mul_eq_one_right
          ext i j; fin_cases i <;> fin_cases j <;> decide
        let δ : SL(2, ℤ) := γ * ModularGroup.T ^ q
        have hTq_11 : δ 1 1 = d + c * q := by
          simp [δ, c, d, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
          ring
        have hmul10 : (δ * S_inv_sl) 1 0 = -(δ 1 1) := by
          have hS00 : S_inv_sl 0 0 = 0 := rfl
          have hS10 : S_inv_sl 1 0 = -1 := rfl
          change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (S_inv_sl : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
          simp [Matrix.mul_apply, Fin.sum_univ_two, hS00, hS10]
        have hγ₁_eq : γ₁ = δ * S_inv_sl := by
          show γ * ModularGroup.T ^ q * ModularGroup.S⁻¹ = _
          rw [hS_inv_eq]
        rw [hγ₁_eq, hmul10, hTq_11, hr_eq]
      have hlt : (γ₁ 1 0).natAbs < n := by
        rw [← hn, hγ₁_10, Int.natAbs_neg]
        have hr_nn : 0 ≤ d % c := Int.emod_nonneg d hc0
        have hr_lt : d % c < (c.natAbs : ℤ) := Int.emod_lt d hc0
        omega
      have hP₁ : P γ₁ := ih (γ₁ 1 0).natAbs hlt γ₁ rfl
      have hγ_back : γ = γ₁ * ModularGroup.S * ModularGroup.T ^ (-q) := by
        dsimp [γ₁]
        simp [mul_assoc]
      rw [hγ_back]
      exact hTzpow _ (hS _ hP₁) (-q)
  exact fun γ ↦ h_by_norm (γ 1 0).natAbs γ rfl

/-- Finite state `(e, j) : Fin 4 × Fin 3` encoding `(I ^ e.val) • thetaF_j` as a function of
`(a, b, c, d) : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4`. -/
private def thetaStateMod4 (a b c d : ZMod 4) : Fin 4 × Fin 3 :=
  let expOfSign (s : ZMod 4) : Fin 4 := if s = 1 then 0 else 2
  if c.val % 2 = 0 then
    (expOfSign a, if b.val % 2 = 0 then 0 else 1)
  else if a.val % 2 = 0 then
    (if c = 1 then 3 else 1, if d.val % 2 = 0 then 0 else 1)
  else if d.val % 2 = 0 then
    (expOfSign (-b), 2)
  else
    (if a - b = 1 then 1 else 3, 2)

private def stepStateT (st : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  match st.2 with
  | 0 => (st.1, 1)
  | 1 => (st.1, 0)
  | 2 => (st.1 + 1, 2)

private def stepStateS (st : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  match st.2 with
  | 0 => (st.1 + 3, 0)
  | 1 => (st.1, 2)
  | 2 => (st.1 + 2, 1)

private theorem thetaStateMod4_step_T :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      stepStateT (thetaStateMod4 a b c d) = thetaStateMod4 a (b + a) c (d + c) := by
  decide

private theorem thetaStateMod4_step_S :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      stepStateS (thetaStateMod4 a b c d) = thetaStateMod4 b (-a) d (-c) := by
  decide

private def evalThetaState (st : Fin 4 × Fin 3) : ℍ → ℂ :=
  (I ^ st.1.val) •
    match st.2 with
    | 0 => thetaF₀
    | 1 => thetaF₁
    | 2 => thetaF₂

private theorem evalThetaState_T (st : Fin 4 × Fin 3) :
    (evalThetaState st) ∣[(1 : ℤ)] ModularGroup.T = evalThetaState (stepStateT st) := by
  obtain ⟨_, _, _, hF₀_T, hF₁_T, hF₂_T, _, _, _⟩ := thetaF_slash_S_and_T
  rcases st with ⟨e, j⟩
  fin_cases j
  · dsimp [evalThetaState, stepStateT]
    rw [SL_smul_slash, hF₀_T]
  · dsimp [evalThetaState, stepStateT]
    rw [SL_smul_slash, hF₁_T]
  · dsimp [evalThetaState, stepStateT]
    rw [SL_smul_slash, hF₂_T, smul_smul]
    congr 1
    fin_cases e <;> (dsimp; norm_num [pow_succ, I_sq])

private theorem evalThetaState_S (st : Fin 4 × Fin 3) :
    (evalThetaState st) ∣[(1 : ℤ)] ModularGroup.S = evalThetaState (stepStateS st) := by
  obtain ⟨hF₀_S, hF₁_S, hF₂_S, _, _, _, _, _, _⟩ := thetaF_slash_S_and_T
  rcases st with ⟨e, j⟩
  fin_cases j
  · dsimp [evalThetaState, stepStateS]
    rw [SL_smul_slash, hF₀_S, smul_smul]
    congr 1
    fin_cases e <;> (dsimp; norm_num [pow_succ, I_sq])
  · dsimp [evalThetaState, stepStateS]
    rw [SL_smul_slash, hF₁_S]
  · dsimp [evalThetaState, stepStateS]
    rw [SL_smul_slash, hF₂_S, smul_smul]
    congr 1
    fin_cases e <;> (dsimp; norm_num [pow_succ, I_sq])

/-- **Exact Closed-Form `SL(2, ℤ)` Transformation Law of `thetaF₀ = jacobiTheta²`**:
For every `γ ∈ SL(2, ℤ)`, `thetaF₀ ∣[(1 : ℤ)] γ` equals `evalThetaState` of `γ mod 4`. -/
private theorem thetaF₀_slash_eq_evalThetaState (γ : SL(2, ℤ)) :
    thetaF₀ ∣[(1 : ℤ)] γ =
      evalThetaState (thetaStateMod4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) := by
  have hdet4 : ∀ δ : SL(2, ℤ),
      (δ 0 0 : ZMod 4) * (δ 1 1 : ZMod 4) - (δ 0 1 : ZMod 4) * (δ 1 0 : ZMod 4) = 1 := by
    intro δ
    have hd : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 := by
      have := δ.prop; rwa [Matrix.det_fin_two] at this
    simpa using congrArg (Int.cast : ℤ → ZMod 4) hd
  have hstep_T_all : ∀ δ : SL(2, ℤ),
      (evalThetaState (thetaStateMod4 (δ 0 0) (δ 0 1) (δ 1 0) (δ 1 1))) ∣[(1 : ℤ)] ModularGroup.T =
        evalThetaState (thetaStateMod4 ((δ * ModularGroup.T) 0 0) ((δ * ModularGroup.T) 0 1)
          ((δ * ModularGroup.T) 1 0) ((δ * ModularGroup.T) 1 1)) := by
    intro δ
    rw [evalThetaState_T, thetaStateMod4_step_T _ _ _ _ (hdet4 δ)]
    have h00 : (δ * ModularGroup.T) 0 0 = δ 0 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (δ * ModularGroup.T) 0 1 = δ 0 1 + δ 0 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have h10 : (δ * ModularGroup.T) 1 0 = δ 1 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (δ * ModularGroup.T) 1 1 = δ 1 1 + δ 1 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    rw [h00, h01, h10, h11]
    push_cast
    rfl
  refine sl2z_right_induction
    (P := fun γ ↦
      thetaF₀ ∣[(1 : ℤ)] γ = evalThetaState (thetaStateMod4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)))
    ?_ ?_ ?_ ?_ γ
  · rw [SlashAction.slash_one]
    have hst : thetaStateMod4 1 0 0 1 = (0, 0) := by decide
    have h00 : (1 : SL(2, ℤ)) 0 0 = 1 := rfl
    have h01 : (1 : SL(2, ℤ)) 0 1 = 0 := rfl
    have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
    have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
    rw [h00, h01, h10, h11]
    simp [hst, evalThetaState]
  · intro δ ih
    rw [SlashAction.slash_mul, ih, hstep_T_all δ]
  · intro δ ih
    rw [SlashAction.slash_mul, ih]
    have hinv := hstep_T_all (δ * ModularGroup.T⁻¹)
    simp only [inv_mul_cancel_right] at hinv
    rw [← hinv, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  · intro δ ih
    rw [SlashAction.slash_mul, ih, evalThetaState_S, thetaStateMod4_step_S _ _ _ _ (hdet4 δ)]
    have h00 : (δ * ModularGroup.S) 0 0 = δ 0 1 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (δ * ModularGroup.S) 0 1 = -δ 0 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (δ * ModularGroup.S) 1 0 = δ 1 1 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (δ * ModularGroup.S) 1 1 = -δ 1 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h01, h10, h11]
    push_cast
    rfl

/-- Closed-form cusp limit of `thetaF₀ ∣[1] γ` at `Im z → +∞`, depending only on `(γ 0 0, γ 1 0)`. -/
def thetaBaseLimit (A C : ℤ) : ℂ :=
  if C % 2 = 0 then chi4 A
  else if A % 2 = 0 then -I * chi4 C
  else 0

private def stateLimitVal (st : Fin 4 × Fin 3) : ℂ :=
  match st.2 with
  | 0 => I ^ st.1.val
  | 1 => I ^ st.1.val
  | 2 => 0

private theorem tendsto_evalThetaState_atImInfty (st : Fin 4 × Fin 3) :
    Tendsto (evalThetaState st) atImInfty (nhds (stateLimitVal st)) := by
  rcases st with ⟨e, j⟩
  fin_cases j
  · change Tendsto (fun z : ℍ ↦ I ^ e.val * thetaF₀ z) atImInfty (nhds (I ^ e.val))
    simpa using tendsto_thetaF₀_atImInfty.const_mul (I ^ e.val)
  · change Tendsto (fun z : ℍ ↦ I ^ e.val * thetaF₁ z) atImInfty (nhds (I ^ e.val))
    simpa using tendsto_thetaF₁_atImInfty.const_mul (I ^ e.val)
  · change Tendsto (fun z : ℍ ↦ I ^ e.val * thetaF₂ z) atImInfty (nhds 0)
    simpa using tendsto_thetaF₂_atImInfty.const_mul (I ^ e.val)

private def powIInt (e : Fin 4) : ℤ × ℤ :=
  match e with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

private def stateLimitInt (st : Fin 4 × Fin 3) : ℤ × ℤ :=
  match st.2 with
  | 0 => powIInt st.1
  | 1 => powIInt st.1
  | 2 => (0, 0)

private def baseLimIntMod4 (a c : ZMod 4) : ℤ × ℤ :=
  if c.val % 2 = 0 then (if a = 1 then 1 else if a = 3 then -1 else 0, 0)
  else if a.val % 2 = 0 then (0, -(if c = 1 then 1 else if c = 3 then -1 else 0))
  else (0, 0)

private theorem stateLimitInt_eq_baseLimIntMod4 :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      stateLimitInt (thetaStateMod4 a b c d) = baseLimIntMod4 a c := by
  decide

private theorem stateLimitVal_eq_thetaBaseLimit (γ : SL(2, ℤ)) :
    stateLimitVal (thetaStateMod4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) =
      thetaBaseLimit (γ 0 0) (γ 1 0) := by
  have hdet4 :
      (γ 0 0 : ZMod 4) * (γ 1 1 : ZMod 4) - (γ 0 1 : ZMod 4) * (γ 1 0 : ZMod 4) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.prop; rwa [Matrix.det_fin_two] at this
    simpa using congrArg (Int.cast : ℤ → ZMod 4) hd
  have hmod_val : ∀ x : ℤ, ((x : ZMod 4).val : ℤ) = x % 4 := by
    intro x
    change (((x : ZMod 4).val : ℕ) : ℤ) = x % (4 : ℕ)
    exact ZMod.val_intCast x
  have h1v : (1 : ZMod 4).val = 1 := rfl
  have h3v : (3 : ZMod 4).val = 3 := rfl
  have hst_cpx : ∀ st : Fin 4 × Fin 3,
      stateLimitVal st = ((stateLimitInt st).1 : ℂ) + ((stateLimitInt st).2 : ℂ) * I := by
    rintro ⟨e, j⟩
    fin_cases j <;> fin_cases e <;> dsimp [stateLimitVal, stateLimitInt, powIInt] <;>
      norm_num [pow_succ, I_sq]
  have hbase_cpx :
      thetaBaseLimit (γ 0 0) (γ 1 0) =
        ((baseLimIntMod4 (γ 0 0) (γ 1 0)).1 : ℂ) +
          ((baseLimIntMod4 (γ 0 0) (γ 1 0)).2 : ℂ) * I := by
    dsimp [baseLimIntMod4, thetaBaseLimit]
    have hc_par : ((γ 1 0 : ZMod 4).val % 2 = 0) ↔ (γ 1 0 % 2 = 0) := by
      have hv := hmod_val (γ 1 0); omega
    have ha_par : ((γ 0 0 : ZMod 4).val % 2 = 0) ↔ (γ 0 0 % 2 = 0) := by
      have hv := hmod_val (γ 0 0); omega
    have hchi_eq : ∀ x : ℤ,
        ((if (x : ZMod 4) = 1 then (1 : ℤ) else if (x : ZMod 4) = 3 then -1 else 0) : ℂ) =
          chi4 x := by
      intro x
      unfold chi4 chi4Int
      have hx1 : ((x : ZMod 4) = 1) ↔ (x % 4 = 1) := by
        constructor
        · intro h; have := congrArg ZMod.val h; have hv := hmod_val x; omega
        · intro h; apply ZMod.val_injective; have hv := hmod_val x; omega
      have hx3 : ((x : ZMod 4) = 3) ↔ (x % 4 = 3) := by
        constructor
        · intro h; have := congrArg ZMod.val h; have hv := hmod_val x; omega
        · intro h; apply ZMod.val_injective; have hv := hmod_val x; omega
      simp only [hx1, hx3]
      split_ifs <;> norm_num
    by_cases hc : γ 1 0 % 2 = 0
    · have hc' : (γ 1 0 : ZMod 4).val % 2 = 0 := hc_par.mpr hc
      simp only [hc, hc', ↓reduceIte, ← hchi_eq]
      split_ifs <;> norm_num
    · have hc' : ¬ ((γ 1 0 : ZMod 4).val % 2 = 0) := fun h ↦ hc (hc_par.mp h)
      by_cases ha : γ 0 0 % 2 = 0
      · have ha' : (γ 0 0 : ZMod 4).val % 2 = 0 := ha_par.mpr ha
        simp only [hc, hc', ha, ha', ↓reduceIte, Int.cast_neg, ← hchi_eq]
        split_ifs <;> norm_num
      · have ha' : ¬ ((γ 0 0 : ZMod 4).val % 2 = 0) := fun h ↦ ha (ha_par.mp h)
        simp [hc, hc', ha, ha']
  rw [hst_cpx, hbase_cpx, stateLimitInt_eq_baseLimIntMod4 _ _ _ _ hdet4]

/-- On any `γ ∈ SL(2, ℤ)` with `2 ∣ γ 1 0` and `2 ∣ γ 0 1` (i.e. `γ ∈ Γ(2)` up to `±1`),
`thetaF₀ ∣[1] γ = chi4 (γ 0 0) • thetaF₀`. -/
private theorem thetaF₀_slash_of_even_bc {γ : SL(2, ℤ)}
    (hb : γ 0 1 % 2 = 0) (hc : γ 1 0 % 2 = 0) :
    thetaF₀ ∣[(1 : ℤ)] γ = chi4 (γ 0 0) • thetaF₀ := by
  rw [thetaF₀_slash_eq_evalThetaState γ]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  have hmod_val : ∀ x : ℤ, ((x : ZMod 4).val : ℤ) = x % 4 := by
    intro x
    change (((x : ZMod 4).val : ℕ) : ℤ) = x % (4 : ℕ)
    exact ZMod.val_intCast x
  have h1v : (1 : ZMod 4).val = 1 := rfl
  have h3v : (3 : ZMod 4).val = 3 := rfl
  have hc2 : (γ 1 0 : ZMod 4).val % 2 = 0 := by have := hmod_val (γ 1 0); omega
  have hb2 : (γ 0 1 : ZMod 4).val % 2 = 0 := by have := hmod_val (γ 0 1); omega
  have ha_not_even : γ 0 0 % 2 ≠ 0 := by
    intro ha0
    obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero ha0
    obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hc
    have : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 2 * (k1 * γ 1 1 - γ 0 1 * k2) := by
      rw [hk1, hk2]; ring
    omega
  have ha_odd : γ 0 0 % 4 = 1 ∨ γ 0 0 % 4 = 3 := by omega
  dsimp [thetaStateMod4]
  simp only [hc2, hb2, ↓reduceIte]
  rcases ha_odd with ha1 | ha3
  · have ha_z : (γ 0 0 : ZMod 4) = 1 := by
      apply ZMod.val_injective; have := hmod_val (γ 0 0); omega
    have hchi : chi4 (γ 0 0) = 1 := by unfold chi4 chi4Int; simp [ha1]
    simp [ha_z, hchi, evalThetaState]
  · have ha_z : (γ 0 0 : ZMod 4) = 3 := by
      apply ZMod.val_injective; have := hmod_val (γ 0 0); omega
    have hchi : chi4 (γ 0 0) = -1 := by unfold chi4 chi4Int; simp [ha3]
    have h3ne1 : (3 : ZMod 4) ≠ 1 := by decide
    simp [ha_z, h3ne1, hchi, evalThetaState, I_sq]

/-- Scaled squared theta function `z ↦ jacobiTheta (m * z) ^ 2` on `ℍ` (`m : ℕ`). -/
def thetaSqScale (m : ℕ) (z : ℍ) : ℂ :=
  jacobiTheta ((m : ℂ) * (z : ℂ)) ^ 2

/-- Closed-form cusp limit of `thetaSqScale m ∣[1] γ` as `Im z → +∞`. -/
def thetaScaleLimit (m : ℕ) (a c : ℤ) : ℂ :=
  let g : ℕ := Nat.gcd m c.natAbs
  let m' : ℕ := m / g
  let c' : ℤ := c / (g : ℤ)
  ((m' : ℂ)⁻¹) * thetaBaseLimit ((m' : ℤ) * a) c'

/-- Upper-triangular matrix `!![g, β; 0, m'] ∈ GL(2, ℝ)` with `g, m' > 0`. -/
private def upperTriGL (g m' : ℕ) (hg : 0 < g) (hm' : 0 < m') (β : ℤ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(g : ℝ), (β : ℝ); 0, (m' : ℝ)]
    (by
      rw [Matrix.det_fin_two]
      simp [hg.ne', hm'.ne'])

private theorem upperTriGL_det_pos (g m' : ℕ) (hg : 0 < g) (hm' : 0 < m') (β : ℤ) :
    0 < ((upperTriGL g m' hg hm' β : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  dsimp [upperTriGL]
  rw [Matrix.det_fin_two]
  simp
  positivity

private theorem thetaF₀_slash_scale_eq (m : ℕ) (hm : 0 < m) :
    thetaF₀ ∣[(1 : ℤ)] upperTriGL m 1 hm Nat.one_pos 0 = thetaSqScale m := by
  let M := upperTriGL m 1 hm Nat.one_pos 0
  have hdet_mat : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ).det := upperTriGL_det_pos m 1 hm Nat.one_pos 0
  have hdet_pos : 0 < M.det.val := by
    rwa [Matrix.GeneralLinearGroup.val_det_apply]
  ext z
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ M (thetaF₀ (M • z)) = thetaF₀ (M • z) := by
    simp [UpperHalfPlane.σ, hdet_mat]
  have hcoe : ((M • z : ℍ) : ℂ) = (m : ℂ) * (z : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
    dsimp [M, upperTriGL, UpperHalfPlane.num, UpperHalfPlane.denom]
    simp
  have hden : UpperHalfPlane.denom M z = 1 := by
    dsimp [M, upperTriGL, UpperHalfPlane.denom]; simp
  rw [hσ, hden]
  dsimp [thetaF₀, thetaSqScale]
  rw [hcoe]
  simp

/-- **Exact Cusp Limit Formula for `thetaSqScale m ∣[1] γ` (`m ≥ 1`, `γ ∈ SL(2, ℤ)`)**:
For every `m ≥ 1` and every `γ ∈ SL(2, ℤ)`,
`Tendsto (thetaSqScale m ∣[(1 : ℤ)] γ) atImInfty (nhds (thetaScaleLimit m (γ 0 0) (γ 1 0)))`. -/
theorem tendsto_thetaSqScale_slash_atImInfty (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    Tendsto (thetaSqScale m ∣[(1 : ℤ)] γ) atImInfty
      (nhds (thetaScaleLimit m (γ 0 0) (γ 1 0))) := by
  set a : ℤ := γ 0 0
  set b : ℤ := γ 0 1
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hdet : a * d - b * c = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  let g : ℕ := Nat.gcd m c.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m c.natAbs
  have hg_dvd_c : (g : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m c.natAbs)
  let m' : ℕ := m / g
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by
    have : g * m' = 0 := by rw [h0, mul_zero]
    omega
  let c' : ℤ := c / (g : ℤ)
  have hc_eq : (g : ℤ) * c' = c := Int.mul_ediv_cancel' hg_dvd_c
  -- Prove `IsCoprime ((m' : ℤ) * a) c'`!
  have hcop_mc : Nat.Coprime m' c'.natAbs := by
    have hc'_abs : g * c'.natAbs = c.natAbs := by
      have h1 := congrArg Int.natAbs hc_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hgcd : Nat.gcd (g * m') (g * c'.natAbs) = g * Nat.gcd m' c'.natAbs :=
      Nat.gcd_mul_left g m' c'.natAbs
    rw [hm_eq, hc'_abs] at hgcd
    have h1 : g * 1 = g * Nat.gcd m' c'.natAbs := by rw [mul_one]; exact hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1 |>.symm
  have hcop_z1 : IsCoprime (m' : ℤ) c' := by
    have h_abs : IsCoprime (m' : ℤ) (c'.natAbs : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_mc
    rcases Int.natAbs_eq c' with hc' | hc'
    · convert h_abs using 1
    · convert h_abs.neg_right using 1
  have hcop_z2 : IsCoprime a c' := by
    refine ⟨d, -b * (g : ℤ), ?_⟩
    calc d * a + (-b * (g : ℤ)) * c' = a * d - b * ((g : ℤ) * c') := by ring
      _ = 1 := by rw [hc_eq, hdet]
  have hcop_ma_c' : IsCoprime ((m' : ℤ) * a) c' := hcop_z1.mul_left hcop_z2
  obtain ⟨v, u_neg, hbez⟩ := hcop_ma_c'
  let u : ℤ := -u_neg
  have hdet_tilde : ((m' : ℤ) * a) * v - u * c' = 1 := by
    dsimp [u]; linear_combination hbez
  let γ_tilde : SL(2, ℤ) :=
    ⟨!![(m' : ℤ) * a, u; c', v], by rw [Matrix.det_fin_two]; exact hdet_tilde⟩
  let β : ℤ := v * (m : ℤ) * b - u * d
  let M_scale : GL (Fin 2) ℝ := upperTriGL m 1 hm Nat.one_pos 0
  let M_tri : GL (Fin 2) ℝ := upperTriGL g m' hg_pos hm'_pos β
  have hmat_fac : M_scale * (γ : GL (Fin 2) ℝ) = (γ_tilde : GL (Fin 2) ℝ) * M_tri := by
    have hmat_int :
        (!![(m : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ_tilde : Matrix (Fin 2) (Fin 2) ℤ) * !![(g : ℤ), β; 0, (m' : ℤ)] := by
      have hm_z : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq.symm
      have hdet' : a * d - b * ((g : ℤ) * c') = 1 := by rw [hc_eq]; exact hdet
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [γ_tilde, β])
      · change (m : ℤ) * a + 0 * c = (m' : ℤ) * a * (g : ℤ) + u * 0
        rw [hm_z]; ring
      · change (m : ℤ) * b + 0 * d = (m' : ℤ) * a * (v * (m : ℤ) * b - u * d) + u * (m' : ℤ)
        rw [hm_z]
        linear_combination -((g : ℤ) * (m' : ℤ) * b) * hdet_tilde + ((m' : ℤ) * u) * hdet'
      · change 0 * a + 1 * c = c' * (g : ℤ) + v * 0
        linarith [hc_eq]
      · change 0 * b + 1 * d = c' * (v * (m : ℤ) * b - u * d) + v * (m' : ℤ)
        rw [hm_z]
        linear_combination ((m' : ℤ) * v) * hdet' - d * hdet_tilde
    have hmap := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hmat_int
    rw [map_mul, map_mul] at hmap
    have hMs : (M_scale : Matrix (Fin 2) (Fin 2) ℝ) =
        RingHom.mapMatrix (Int.castRingHom ℝ) !![(m : ℤ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_scale, upperTriGL]
    have hMt : (M_tri : Matrix (Fin 2) (Fin 2) ℝ) =
        RingHom.mapMatrix (Int.castRingHom ℝ) !![(g : ℤ), β; 0, (m' : ℤ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_tri, upperTriGL]
    apply Units.ext
    change (M_scale : Matrix (Fin 2) (Fin 2) ℝ) * ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((γ_tilde : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (M_tri : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hMs, hMt]
    exact hmap
  have hslash_eq :
      thetaSqScale m ∣[(1 : ℤ)] γ = (thetaF₀ ∣[(1 : ℤ)] γ_tilde) ∣[(1 : ℤ)] M_tri := by
    rw [← thetaF₀_slash_scale_eq m hm, SL_slash, ← SlashAction.slash_mul, hmat_fac,
      SlashAction.slash_mul, ← SL_slash]
  rw [hslash_eq]
  have hM_tri_det : 0 < (M_tri : Matrix (Fin 2) (Fin 2) ℝ).det :=
    upperTriGL_det_pos g m' hg_pos hm'_pos β
  have htri_apply :
      ((thetaF₀ ∣[(1 : ℤ)] γ_tilde) ∣[(1 : ℤ)] M_tri) =
        fun z : ℍ ↦ ((m' : ℂ)⁻¹) * (thetaF₀ ∣[(1 : ℤ)] γ_tilde) (M_tri • z) := by
    ext z
    rw [ModularForm.slash_apply]
    have hσ :
        UpperHalfPlane.σ M_tri ((thetaF₀ ∣[(1 : ℤ)] γ_tilde) (M_tri • z)) =
          (thetaF₀ ∣[(1 : ℤ)] γ_tilde) (M_tri • z) := by
      simp [UpperHalfPlane.σ, hM_tri_det]
    have hden : UpperHalfPlane.denom M_tri z = (m' : ℂ) := by
      dsimp [M_tri, upperTriGL, UpperHalfPlane.denom]; simp
    rw [hσ, hden]
    simp [mul_comm]
  rw [htri_apply]
  have him_tri : Tendsto (fun z : ℍ ↦ M_tri • z) atImInfty atImInfty :=
    UpperHalfPlane.tendsto_smul_atImInfty (by dsimp [M_tri, upperTriGL]; simp)
  have htend_base :
      Tendsto (thetaF₀ ∣[(1 : ℤ)] γ_tilde) atImInfty
        (nhds (thetaBaseLimit ((m' : ℤ) * a) c')) := by
    rw [thetaF₀_slash_eq_evalThetaState γ_tilde]
    have hlim := stateLimitVal_eq_thetaBaseLimit γ_tilde
    have h00 : γ_tilde 0 0 = (m' : ℤ) * a := rfl
    have h10 : γ_tilde 1 0 = c' := rfl
    rw [h00, h10] at hlim
    rw [← hlim]
    exact tendsto_evalThetaState_atImInfty _
  dsimp [thetaScaleLimit, g, m', c', a, c]
  exact (htend_base.comp him_tri).const_mul ((m' : ℂ)⁻¹)

/-- Transformation law of `thetaSqScale (2 * k)` under `γ ∈ Gamma0 (4 * k)` (`k ≥ 1`):
`thetaSqScale (2 * k) ∣[(1 : ℤ)] γ = chi4 (γ 1 1) • thetaSqScale (2 * k)`. -/
theorem thetaSqScale_two_mul_slash_gamma0 (k : ℕ) (hk : 0 < k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * k)) :
    thetaSqScale (2 * k) ∣[(1 : ℤ)] γ = chi4 (γ 1 1) • thetaSqScale (2 * k) := by
  have h2k_pos : 0 < 2 * k := by omega
  have h4k_dvd : ((4 * k : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (4 * k)).mp hγ
  obtain ⟨c₀, hc₀⟩ := h4k_dvd
  have hc_sub : γ 1 0 = 4 * (k : ℤ) * c₀ := by push_cast at hc₀; linarith
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  let γ' : SL(2, ℤ) :=
    ⟨!![γ 0 0, 2 * (k : ℤ) * γ 0 1; 2 * c₀, γ 1 1], by
      rw [Matrix.det_fin_two]
      dsimp
      linear_combination hdet + γ 0 1 * hc_sub⟩
  let M : GL (Fin 2) ℝ := upperTriGL (2 * k) 1 h2k_pos Nat.one_pos 0
  have hcomm : M * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * M := by
    have hcomm_int :
        (!![(2 * k : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ' : Matrix (Fin 2) (Fin 2) ℤ) * !![(2 * k : ℤ), 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ', Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · rw [hc_sub]; ring
    have hmap := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hcomm_int
    rw [map_mul, map_mul] at hmap
    have hM_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) =
        RingHom.mapMatrix (Int.castRingHom ℝ) !![(2 * k : ℤ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, upperTriGL]
    apply Units.ext
    change (M : Matrix (Fin 2) (Fin 2) ℝ) * ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hM_eq]
    exact hmap
  rw [← thetaF₀_slash_scale_eq (2 * k) h2k_pos, SL_slash, ← SlashAction.slash_mul,
    hcomm, SlashAction.slash_mul, ← SL_slash]
  have hb_even : γ' 0 1 % 2 = 0 := by
    change (2 * (k : ℤ) * γ 0 1) % 2 = 0
    rw [mul_assoc, Int.mul_emod_right]
  have hc_even : γ' 1 0 % 2 = 0 := by
    change (2 * c₀) % 2 = 0
    rw [Int.mul_emod_right]
  rw [thetaF₀_slash_of_even_bc hb_even hc_even]
  have hchi_eq : chi4 (γ' 0 0) = chi4 (γ 1 1) := by
    change chi4 (γ 0 0) = chi4 (γ 1 1)
    have had_eq : γ 0 0 * γ 1 1 = 1 + 4 * ((k : ℤ) * γ 0 1 * c₀) := by
      linear_combination hdet + γ 0 1 * hc_sub
    have had_mod4 : (γ 0 0 * γ 1 1) % 4 = 1 := by omega
    rw [Int.mul_emod] at had_mod4
    have ha_cases : γ 0 0 % 4 = 0 ∨ γ 0 0 % 4 = 1 ∨ γ 0 0 % 4 = 2 ∨ γ 0 0 % 4 = 3 := by omega
    have hd_cases : γ 1 1 % 4 = 0 ∨ γ 1 1 % 4 = 1 ∨ γ 1 1 % 4 = 2 ∨ γ 1 1 % 4 = 3 := by omega
    have ha_mod : γ 0 0 % 4 = γ 1 1 % 4 := by
      rcases ha_cases with ha | ha | ha | ha <;>
        rcases hd_cases with hd | hd | hd | hd <;>
        (rw [ha, hd] at had_mod4 ⊢; try omega)
    exact chi4_congr ha_mod
  rw [hchi_eq]
  have hM_det : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ).det :=
    upperTriGL_det_pos (2 * k) 1 h2k_pos Nat.one_pos 0
  ext z
  rw [ModularForm.smul_slash]
  have hσ_c : UpperHalfPlane.σ M (chi4 (γ 1 1)) = chi4 (γ 1 1) := by
    simp [UpperHalfPlane.σ, hM_det]
  rw [hσ_c]

/-- Pure integer-arithmetic avatar of `12 * thetaScaleLimit m a c` in `ℤ × ℤ` (`re, im`),
depending only on `(a % 4, c % 48)` for `m ∈ {2, 4, 6, 12}`. -/
private def scaleLim12Int (m : ℕ) (a4 c48 : ℕ) : ℤ × ℤ :=
  let g : ℕ := Nat.gcd m c48
  let m' : ℕ := m / g
  let c' : ℕ := c48 / g
  let w : ℤ := (12 / m' : ℕ)
  let A : ℤ := (m' * a4 : ℕ)
  let C : ℤ := (c' : ℕ)
  if C % 2 = 0 then (w * chi4Int A, 0)
  else if A % 2 = 0 then (0, -w * chi4Int C)
  else (0, 0)

private def cpxMulInt (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private theorem scaleLim12Int_f24_cancel :
    ∀ a4 ∈ Finset.range 4, ∀ c48 ∈ Finset.range 48,
      ¬ (a4 % 2 = 0 ∧ c48 % 2 = 0) →
        cpxMulInt (scaleLim12Int 2 a4 c48) (scaleLim12Int 12 a4 c48) =
          cpxMulInt (scaleLim12Int 4 a4 c48) (scaleLim12Int 6 a4 c48) := by
  decide

private theorem twelve_mul_thetaScaleLimit_eq {m : ℕ}
    (hm : m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 12) (a c : ℤ) :
    (12 : ℂ) * thetaScaleLimit m a c =
      ((scaleLim12Int m (a % 4).toNat (c % 48).toNat).1 : ℂ) +
        ((scaleLim12Int m (a % 4).toNat (c % 48).toNat).2 : ℂ) * I := by
  have ha_nn : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
  have hc_nn : 0 ≤ c % 48 := Int.emod_nonneg c (by decide)
  set a4 : ℕ := (a % 4).toNat
  set c48 : ℕ := (c % 48).toNat
  have ha4_z : (a4 : ℤ) = a % 4 := Int.toNat_of_nonneg ha_nn
  have hc48_z : (c48 : ℤ) = c % 48 := Int.toNat_of_nonneg hc_nn
  have hm_dvd_48 : (m : ℤ) ∣ 48 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hm_dvd_12 : m ∣ 12 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  -- Show `Nat.gcd m c.natAbs = Nat.gcd m c48`!
  have hgcd_eq : Nat.gcd m c.natAbs = Nat.gcd m c48 := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hd1 : (Nat.gcd m c.natAbs : ℤ) ∣ 48 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) hm_dvd_48
      have hd2 : (Nat.gcd m c.natAbs : ℤ) ∣ c :=
        Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hd_rem : (Nat.gcd m c.natAbs : ℤ) ∣ (c % 48) := by
        have hdiv := Int.mul_ediv_add_emod c 48
        obtain ⟨k1, hk1⟩ := hd1
        obtain ⟨k2, hk2⟩ := hd2
        refine ⟨k2 - k1 * (c / 48), ?_⟩
        linear_combination hdiv - (c / 48) * hk1 + hk2
      rw [← hc48_z] at hd_rem
      exact Int.natCast_dvd_natCast.mp hd_rem
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      rw [← Int.natCast_dvd]
      have hd1 : (Nat.gcd m c48 : ℤ) ∣ 48 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) hm_dvd_48
      have hd2 : (Nat.gcd m c48 : ℤ) ∣ (c % 48) := by
        rw [← hc48_z]
        exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hdiv := (Int.mul_ediv_add_emod c 48).symm
      rw [hdiv]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) hd2
  set g : ℕ := Nat.gcd m c48
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by rcases hm with rfl | rfl | rfl | rfl <;> decide)
  set m' : ℕ := m / g
  have hm'_dvd_12 : m' ∣ 12 := dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m c48)) hm_dvd_12
  have hm'_pos : 0 < m' := Nat.pos_of_dvd_of_pos hm'_dvd_12 (by decide)
  have hw_mul : ((12 / m' : ℕ) : ℂ) = (12 : ℂ) * (m' : ℂ)⁻¹ := by
    have hm'_ne : (m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
    have hmul : (m' : ℕ) * (12 / m') = 12 := Nat.mul_div_cancel' hm'_dvd_12
    apply mul_left_cancel₀ hm'_ne
    calc (m' : ℂ) * ((12 / m' : ℕ) : ℂ) = ((m' * (12 / m') : ℕ) : ℂ) := by push_cast; rfl
      _ = 12 := by rw [hmul]; norm_num
      _ = (m' : ℂ) * ((12 : ℂ) * (m' : ℂ)⁻¹) := by field_simp [hm'_ne]
  -- Compare `(c / g) % 4` with `((c48 / g) : ℤ) % 4`!
  have h4g_dvd_48 : (4 * (g : ℤ)) ∣ 48 := by
    have hg_dvd_12 : g ∣ 12 := dvd_trans (Nat.gcd_dvd_left m c48) hm_dvd_12
    obtain ⟨k, hk⟩ := hg_dvd_12
    refine ⟨k, ?_⟩
    have hk_z : (12 : ℤ) = (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith
  have hc'_mod4 : (c / (g : ℤ)) % 4 = ((c48 / g : ℕ) : ℤ) % 4 := by
    have hg_dvd_c48 : g ∣ c48 := Nat.gcd_dvd_right m c48
    have hg_dvd_c : (g : ℤ) ∣ c := by
      have hd1 : (g : ℤ) ∣ 48 := dvd_trans ⟨4, by ring⟩ h4g_dvd_48
      have hd2 : (g : ℤ) ∣ (c % 48) := by
        rw [← hc48_z]; exact Int.natCast_dvd_natCast.mpr hg_dvd_c48
      rw [← Int.mul_ediv_add_emod c 48]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) hd2
    obtain ⟨q48, hq48⟩ := h4g_dvd_48
    have hsplit : c = 4 * (g : ℤ) * (q48 * (c / 48)) + (c48 : ℤ) := by
      have hdiv := (Int.mul_ediv_add_emod c 48).symm
      rw [← hc48_z] at hdiv
      linear_combination hdiv + hq48 * (c / 48)
    have hquot : c / (g : ℤ) = 4 * (q48 * (c / 48)) + ((c48 / g : ℕ) : ℤ) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne' : (g : ℤ) ≠ 0)
      rw [Int.mul_ediv_cancel' hg_dvd_c, mul_add]
      have hc48_mul : (g : ℤ) * ((c48 / g : ℕ) : ℤ) = (c48 : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hg_dvd_c48
      rw [hc48_mul]
      linarith
    rw [hquot]
    omega
  have ha'_mod4 : ((m' : ℤ) * a) % 4 = ((m' * a4 : ℕ) : ℤ) % 4 := by
    have h1 : ((m' * a4 : ℕ) : ℤ) = (m' : ℤ) * (a % 4) := by
      push_cast; rw [ha4_z]
    rw [h1, Int.mul_emod (m' : ℤ) (a % 4) 4, Int.emod_emod_of_dvd a (by decide : (4 : ℤ) ∣ 4),
      ← Int.mul_emod]
  have hc_par : ((c / (g : ℤ)) % 2 = 0) ↔ (((c48 / g : ℕ) : ℤ) % 2 = 0) := by
    have h24 : (c / (g : ℤ)) % 2 = ((c48 / g : ℕ) : ℤ) % 2 := by
      rw [← Int.emod_emod_of_dvd (c / (g : ℤ)) (by decide : (2 : ℤ) ∣ 4), hc'_mod4,
        Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 4)]
    rw [h24]
  have ha_par : (((m' : ℤ) * a) % 2 = 0) ↔ (((m' * a4 : ℕ) : ℤ) % 2 = 0) := by
    have h24 : ((m' : ℤ) * a) % 2 = ((m' * a4 : ℕ) : ℤ) % 2 := by
      rw [← Int.emod_emod_of_dvd ((m' : ℤ) * a) (by decide : (2 : ℤ) ∣ 4), ha'_mod4,
        Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 4)]
    rw [h24]
  have hlhs :
      (12 : ℂ) * thetaScaleLimit m a c =
        ((12 / m' : ℕ) : ℂ) * thetaBaseLimit ((m' : ℤ) * a) (c / (g : ℤ)) := by
    unfold thetaScaleLimit
    simp only [hgcd_eq]
    change (12 : ℂ) * (((m' : ℂ)⁻¹) * thetaBaseLimit ((m' : ℤ) * a) (c / (g : ℤ))) = _
    rw [← mul_assoc, ← hw_mul]
  let w_nat : ℕ := 12 / m'
  let A_int : ℤ := ((m' * a4 : ℕ) : ℤ)
  let C_int : ℤ := ((c48 / g : ℕ) : ℤ)
  have hrhs :
      scaleLim12Int m a4 c48 =
        if C_int % 2 = 0 then ((w_nat : ℤ) * chi4Int A_int, 0)
        else if A_int % 2 = 0 then (0, -(w_nat : ℤ) * chi4Int C_int)
        else (0, 0) := rfl
  change (12 : ℂ) * thetaScaleLimit m a c =
    ((scaleLim12Int m a4 c48).1 : ℂ) + ((scaleLim12Int m a4 c48).2 : ℂ) * I
  rw [hlhs, hrhs]
  change (w_nat : ℂ) * thetaBaseLimit ((m' : ℤ) * a) (c / (g : ℤ)) = _
  unfold thetaBaseLimit
  rw [chi4_congr ha'_mod4, chi4_congr hc'_mod4]
  change (w_nat : ℂ) * (if (c / (g : ℤ)) % 2 = 0 then chi4 A_int
    else if ((m' : ℤ) * a) % 2 = 0 then -I * chi4 C_int else 0) = _
  unfold chi4
  by_cases hc0 : C_int % 2 = 0
  · have hc0' : (c / (g : ℤ)) % 2 = 0 := hc_par.mpr hc0
    simp only [hc0, hc0', ↓reduceIte]; push_cast; ring
  · have hc0' : ¬ ((c / (g : ℤ)) % 2 = 0) := fun h ↦ hc0 (hc_par.mp h)
    by_cases ha0 : A_int % 2 = 0
    · have ha0' : ((m' : ℤ) * a) % 2 = 0 := ha_par.mpr ha0
      simp only [hc0, hc0', ha0, ha0', ↓reduceIte]; push_cast; ring
    · have ha0' : ¬ (((m' : ℤ) * a) % 2 = 0) := fun h ↦ ha0 (ha_par.mp h)
      simp only [hc0, hc0', ha0, ha0', ↓reduceIte]; norm_num

/-- **All-Cusp Vanishing Identity for `f₂₄` Across `SL(2, ℤ)`**:
For every `γ ∈ SL(2, ℤ)`,
`thetaScaleLimit 2 (γ 0 0) (γ 1 0) * thetaScaleLimit 12 (γ 0 0) (γ 1 0) =
  thetaScaleLimit 4 (γ 0 0) (γ 1 0) * thetaScaleLimit 6 (γ 0 0) (γ 1 0)`. -/
theorem thetaScaleLimit_f24_cancel (γ : SL(2, ℤ)) :
    thetaScaleLimit 2 (γ 0 0) (γ 1 0) * thetaScaleLimit 12 (γ 0 0) (γ 1 0) =
      thetaScaleLimit 4 (γ 0 0) (γ 1 0) * thetaScaleLimit 6 (γ 0 0) (γ 1 0) := by
  set a := γ 0 0
  set c := γ 1 0
  have hdet : a * γ 1 1 - γ 0 1 * c = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  have ha4_mem : (a % 4).toNat ∈ Finset.range 4 := by
    rw [Finset.mem_range]
    have hnn : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
    have hlt : a % 4 < 4 := Int.emod_lt_of_pos a (by decide)
    omega
  have hc48_mem : (c % 48).toNat ∈ Finset.range 48 := by
    rw [Finset.mem_range]
    have hnn : 0 ≤ c % 48 := Int.emod_nonneg c (by decide)
    have hlt : c % 48 < 48 := Int.emod_lt_of_pos c (by decide)
    omega
  have hnot_both_even : ¬ ((a % 4).toNat % 2 = 0 ∧ (c % 48).toNat % 2 = 0) := by
    rintro ⟨ha2, hc2⟩
    have ha_nn : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
    have hc_nn : 0 ≤ c % 48 := Int.emod_nonneg c (by decide)
    have ha_z : ((a % 4).toNat : ℤ) = a % 4 := Int.toNat_of_nonneg ha_nn
    have hc_z : ((c % 48).toNat : ℤ) = c % 48 := Int.toNat_of_nonneg hc_nn
    have ha_ev : a % 2 = 0 := by omega
    have hc_ev : c % 2 = 0 := by omega
    obtain ⟨ka, hka⟩ := Int.dvd_of_emod_eq_zero ha_ev
    obtain ⟨kc, hkc⟩ := Int.dvd_of_emod_eq_zero hc_ev
    have : a * γ 1 1 - γ 0 1 * c = 2 * (ka * γ 1 1 - γ 0 1 * kc) := by
      rw [hka, hkc]; ring
    omega
  have hint := scaleLim12Int_f24_cancel _ ha4_mem _ hc48_mem hnot_both_even
  have h2 := twelve_mul_thetaScaleLimit_eq (Or.inl rfl) a c
  have h4 := twelve_mul_thetaScaleLimit_eq (Or.inr (Or.inl rfl)) a c
  have h6 := twelve_mul_thetaScaleLimit_eq (Or.inr (Or.inr (Or.inl rfl))) a c
  have h12 := twelve_mul_thetaScaleLimit_eq (Or.inr (Or.inr (Or.inr rfl))) a c
  apply mul_left_cancel₀ (by norm_num : (144 : ℂ) ≠ 0)
  have hmul_cpx : ∀ z w : ℤ × ℤ,
      ((z.1 : ℂ) + (z.2 : ℂ) * I) * ((w.1 : ℂ) + (w.2 : ℂ) * I) =
        (((cpxMulInt z w).1 : ℂ) + ((cpxMulInt z w).2 : ℂ) * I) := by
    intro z w
    dsimp [cpxMulInt]
    push_cast
    ring_nf
    simp [I_sq]
    ring
  calc (144 : ℂ) * (thetaScaleLimit 2 a c * thetaScaleLimit 12 a c)
      = ((12 : ℂ) * thetaScaleLimit 2 a c) * ((12 : ℂ) * thetaScaleLimit 12 a c) := by ring
    _ = ((scaleLim12Int 2 (a % 4).toNat (c % 48).toNat).1 +
          (scaleLim12Int 2 (a % 4).toNat (c % 48).toNat).2 * I) *
        ((scaleLim12Int 12 (a % 4).toNat (c % 48).toNat).1 +
          (scaleLim12Int 12 (a % 4).toNat (c % 48).toNat).2 * I) := by rw [h2, h12]
    _ = ((cpxMulInt (scaleLim12Int 2 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 12 (a % 4).toNat (c % 48).toNat)).1 : ℂ) +
          ((cpxMulInt (scaleLim12Int 2 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 12 (a % 4).toNat (c % 48).toNat)).2 : ℂ) * I := hmul_cpx _ _
    _ = ((cpxMulInt (scaleLim12Int 4 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 6 (a % 4).toNat (c % 48).toNat)).1 : ℂ) +
          ((cpxMulInt (scaleLim12Int 4 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 6 (a % 4).toNat (c % 48).toNat)).2 : ℂ) * I := by rw [hint]
    _ = ((12 : ℂ) * thetaScaleLimit 4 a c) * ((12 : ℂ) * thetaScaleLimit 6 a c) := by
          rw [← hmul_cpx, ← h4, ← h6]
    _ = (144 : ℂ) * (thetaScaleLimit 4 a c * thetaScaleLimit 6 a c) := by ring

/-- Holomorphicity (`MDiff`) of `z ↦ jacobiTheta ((m : ℂ) * z)` on `ℍ` for `m > 0`. -/
theorem mdifferentiable_jacobiTheta_scale (m : ℕ) (hm : 0 < m) :
    MDiff (fun z : ℍ ↦ jacobiTheta ((m : ℂ) * (z : ℂ))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ jacobiTheta ((m : ℂ) * w)) upperHalfPlaneSet := by
    intro w hw
    have him : 0 < ((m : ℂ) * w).im := by
      have : ((m : ℂ) * w).im = (m : ℝ) * w.im := by simp [Complex.mul_im]
      rw [this]; exact mul_pos hm_r hw
    exact ((differentiableAt_jacobiTheta him).comp w
      (differentiableAt_id.const_mul (m : ℂ))).differentiableWithinAt
  refine hdiff.congr fun w hw ↦ ?_
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem mdifferentiable_thetaSqScale (m : ℕ) (hm : 0 < m) : MDiff (thetaSqScale m) := by
  have h := mdifferentiable_jacobiTheta_scale m hm
  have heq : thetaSqScale m =
      (fun z : ℍ ↦ jacobiTheta ((m : ℂ) * (z : ℂ))) *
        (fun z : ℍ ↦ jacobiTheta ((m : ℂ) * (z : ℂ))) := by
    ext z; simp [thetaSqScale, sq]
  rw [heq]
  exact h.mul h

/-- The underlying holomorphic function `f₂₄ : ℍ → ℂ` of `x024CuspForm`. -/
def x024CuspFormFn (z : ℍ) : ℂ :=
  (1 / 4 : ℂ) * (thetaSqScale 2 z * thetaSqScale 12 z - thetaSqScale 4 z * thetaSqScale 6 z)

private theorem sub_slash_SL2 (k : ℤ) (F G : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (F - G) ∣[k] γ = F ∣[k] γ - G ∣[k] γ := by
  ext z
  simp [SL_slash_apply, sub_mul]

private theorem mul_slash_SL2_weight_one (F G : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (fun z : ℍ ↦ F z * G z) ∣[(2 : ℤ)] γ =
      fun z : ℍ ↦ (F ∣[(1 : ℤ)] γ) z * (G ∣[(1 : ℤ)] γ) z := by
  ext z
  simp only [SL_slash_apply]
  have hz : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
  rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by decide, zpow_add₀ hz]
  ring

/-- **Weight-`2` Level-`24` Theta-Eta Cusp Form `x024CuspForm ∈ S₂(Γ₀(24))`**:
`f₂₄(z) = (1 / 4)(θ(2z)² θ(12z)² - θ(4z)² θ(6z)²)`. -/
def x024CuspForm : CuspForm (gamma0GL 24) 2 where
  toFun := x024CuspFormFn
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ_mem, rfl⟩ := Subgroup.mem_map.mp hg
    change x024CuspFormFn ∣[(2 : ℤ)] γ = x024CuspFormFn
    have h2 : γ ∈ Gamma0 (4 * 1) := by
      rw [Gamma0_mem] at hγ_mem ⊢
      have hd : (24 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp hγ_mem
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (dvd_trans ⟨6, by ring⟩ hd)
    have h4 : γ ∈ Gamma0 (4 * 2) := by
      rw [Gamma0_mem] at hγ_mem ⊢
      have hd : (24 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp hγ_mem
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (dvd_trans ⟨3, by ring⟩ hd)
    have h6 : γ ∈ Gamma0 (4 * 3) := by
      rw [Gamma0_mem] at hγ_mem ⊢
      have hd : (24 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp hγ_mem
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mpr (dvd_trans ⟨2, by ring⟩ hd)
    have h12 : γ ∈ Gamma0 (4 * 6) := hγ_mem
    have hs2 := thetaSqScale_two_mul_slash_gamma0 1 Nat.one_pos h2
    have hs4 := thetaSqScale_two_mul_slash_gamma0 2 (by decide) h4
    have hs6 := thetaSqScale_two_mul_slash_gamma0 3 (by decide) h6
    have hs12 := thetaSqScale_two_mul_slash_gamma0 6 (by decide) h12
    have hd_odd : ¬ (2 : ℤ) ∣ γ 1 1 := by
      intro hd2
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.prop; rwa [Matrix.det_fin_two] at this
      have hc24 : (24 : ℤ) ∣ γ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp (Gamma0_mem.mp hγ_mem)
      obtain ⟨k1, hk1⟩ := hd2
      obtain ⟨k2, hk2⟩ := hc24
      have : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 2 * (γ 0 0 * k1 - 12 * (γ 0 1 * k2)) := by
        rw [hk1, hk2]; ring
      omega
    have hchi_sq : chi4 (γ 1 1) * chi4 (γ 1 1) = 1 := chi4_sq_of_odd hd_odd
    have hexpr :
        x024CuspFormFn =
          (1 / 4 : ℂ) • ((fun z ↦ thetaSqScale 2 z * thetaSqScale 12 z) -
            (fun z ↦ thetaSqScale 4 z * thetaSqScale 6 z)) := by
      ext z; simp [x024CuspFormFn]
    rw [hexpr, SL_smul_slash, sub_slash_SL2,
      mul_slash_SL2_weight_one, mul_slash_SL2_weight_one,
      show thetaSqScale 2 = thetaSqScale (2 * 1) from rfl,
      show thetaSqScale 12 = thetaSqScale (2 * 6) from rfl,
      show thetaSqScale 4 = thetaSqScale (2 * 2) from rfl,
      show thetaSqScale 6 = thetaSqScale (2 * 3) from rfl,
      hs2, hs12, hs4, hs6]
    ext z
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc (1 / 4 : ℂ) * ((chi4 (γ 1 1) * thetaSqScale (2 * 1) z) *
              (chi4 (γ 1 1) * thetaSqScale (2 * 6) z) -
            (chi4 (γ 1 1) * thetaSqScale (2 * 2) z) *
              (chi4 (γ 1 1) * thetaSqScale (2 * 3) z))
        = (1 / 4 : ℂ) * ((chi4 (γ 1 1) * chi4 (γ 1 1)) *
            (thetaSqScale 2 z * thetaSqScale 12 z - thetaSqScale 4 z * thetaSqScale 6 z)) := by ring
      _ = _ := by rw [hchi_sq, one_mul]
  holo' := by
    have h2 := mdifferentiable_thetaSqScale 2 (by decide)
    have h4 := mdifferentiable_thetaSqScale 4 (by decide)
    have h6 := mdifferentiable_thetaSqScale 6 (by decide)
    have h12 := mdifferentiable_thetaSqScale 12 (by decide)
    exact mdifferentiable_const.mul ((h2.mul h12).sub (h4.mul h6))
  zero_at_cusps' {c} hc := by
    have hc_sl : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma0GL 24)).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc_sl]
    intro γ _
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
    have hexpr :
        x024CuspFormFn ∣[(2 : ℤ)] γ =
          fun z : ℍ ↦ (1 / 4 : ℂ) *
            ((thetaSqScale 2 ∣[(1 : ℤ)] γ) z * (thetaSqScale 12 ∣[(1 : ℤ)] γ) z -
              (thetaSqScale 4 ∣[(1 : ℤ)] γ) z * (thetaSqScale 6 ∣[(1 : ℤ)] γ) z) := by
      have hfn :
          x024CuspFormFn =
            (1 / 4 : ℂ) • ((fun z ↦ thetaSqScale 2 z * thetaSqScale 12 z) -
              (fun z ↦ thetaSqScale 4 z * thetaSqScale 6 z)) := by
        ext z; simp [x024CuspFormFn]
      rw [hfn, SL_smul_slash, sub_slash_SL2,
        mul_slash_SL2_weight_one, mul_slash_SL2_weight_one]
      ext z; simp
    rw [hexpr]
    have ht2 := tendsto_thetaSqScale_slash_atImInfty 2 (by decide) γ
    have ht4 := tendsto_thetaSqScale_slash_atImInfty 4 (by decide) γ
    have ht6 := tendsto_thetaSqScale_slash_atImInfty 6 (by decide) γ
    have ht12 := tendsto_thetaSqScale_slash_atImInfty 12 (by decide) γ
    have hlim := ((ht2.mul ht12).sub (ht4.mul ht6)).const_mul (1 / 4 : ℂ)
    rw [thetaScaleLimit_f24_cancel γ, sub_self, mul_zero] at hlim
    exact hlim

@[simp]
theorem x024CuspForm_apply (z : ℍ) : (x024CuspForm : ℍ → ℂ) z = x024CuspFormFn z := rfl

/-- **Fricke Involution Eigenrelation `f₂₄(i / (24 t)) = +24 t² f₂₄(i t)` (`w(X₀(24)) = +1`)**:
Proved directly from `jacobiTheta_S_smul`. -/
theorem isFrickeEigen_x024CuspForm : IsFrickeEigenAlongImagAxis 24 x024CuspForm 1 := by
  refine ⟨Or.inl rfl, fun t ht ↦ ?_⟩
  have htheta_im :
      ∀ (m : ℕ), 0 < m → m ∣ 24 →
        thetaSqScale m (UpperHalfPlane.ofComplex (I * ((1 / ((24 : ℝ) * t) : ℝ) : ℂ))) =
          (((24 : ℝ) * t / (m : ℝ) : ℝ) : ℂ) *
            thetaSqScale (24 / m) (UpperHalfPlane.ofComplex (I * (t : ℂ))) := by
    intro m hm hdvd
    dsimp [thetaSqScale]
    have ht_inv_pos : 0 < 1 / ((24 : ℝ) * t) := by positivity
    have him1 : 0 < (I * ((1 / ((24 : ℝ) * t) : ℝ) : ℂ)).im := by
      simp [Complex.mul_im]; positivity
    have him2 : 0 < (I * (t : ℂ)).im := by simp [Complex.mul_im, ht]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him1,
      UpperHalfPlane.ofComplex_apply_of_im_pos him2]
    let u : ℝ := (24 : ℝ) * t / (m : ℝ)
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hu_pos : 0 < u := div_pos (by positivity) hm_r
    let z_u : ℍ := ⟨I * (u : ℂ), by simp [Complex.mul_im, hu_pos]⟩
    have harg1 :
        (m : ℂ) * (I * ((1 / ((24 : ℝ) * t) : ℝ) : ℂ)) =
          ((ModularGroup.S • z_u : ℍ) : ℂ) := by
      have hSz_u : ((ModularGroup.S • z_u : ℍ) : ℂ) = -(I * (u : ℂ))⁻¹ := by
        rw [UpperHalfPlane.modular_S_smul]; simp [z_u]
      rw [hSz_u]
      dsimp [u]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      push_cast
      field_simp [ht_c, hm_c, I_ne_zero]
      rw [I_sq]
    rw [harg1, jacobiTheta_S_smul z_u, mul_pow]
    have hre : 0 < (-I * (z_u : ℂ)).re := by
      dsimp [z_u]; rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]; simp [hu_pos]
    have hne : -I * (z_u : ℂ) ≠ 0 := by intro h0; rw [h0, zero_re] at hre; linarith
    rw [sq_cpow_half hne]
    have hfactor : -I * (z_u : ℂ) = (((24 : ℝ) * t / (m : ℝ) : ℝ) : ℂ) := by
      dsimp [z_u, u]
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    rw [hfactor]
    congr 3
    have hdiv_c : ((24 / m : ℕ) : ℂ) = (24 : ℂ) / (m : ℂ) := by
      have hmul : m * (24 / m) = 24 := Nat.mul_div_cancel' hdvd
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      apply mul_left_cancel₀ hm_ne
      calc (m : ℂ) * ((24 / m : ℕ) : ℂ) = ((m * (24 / m) : ℕ) : ℂ) := by push_cast; rfl
        _ = 24 := by rw [hmul]; norm_num
        _ = (m : ℂ) * ((24 : ℂ) / (m : ℂ)) := by field_simp [hm_ne]
    have hcoe_t : (({ coe := I * (t : ℂ), coe_im_pos := him2 } : ℍ) : ℂ) = I * (t : ℂ) := rfl
    have hcoe_zu : (z_u : ℂ) = I * (((24 : ℝ) * t / (m : ℝ) : ℝ) : ℂ) := rfl
    rw [hcoe_t, hcoe_zu, hdiv_c]
    push_cast
    ring
  simp only [x024CuspForm_apply, x024CuspFormFn, Nat.cast_ofNat]
  rw [htheta_im 2 (by decide) (by decide),
    htheta_im 12 (by decide) (by decide),
    htheta_im 4 (by decide) (by decide),
    htheta_im 6 (by decide) (by decide)]
  norm_num
  ring

/-- `1`-dimensional representation count `#{x ∈ [-m, m] | k * x² = m}` (`k ≥ 1`). -/
def c1D (k m : ℕ) : ℤ :=
  (((Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun x : ℤ ↦ (k : ℤ) * x ^ 2 = (m : ℤ))).card : ℤ)

private theorem jacobiTheta_two_mul_nat_add (k : ℕ) (w : ℂ) :
    jacobiTheta ((2 * k : ℕ) + w) = jacobiTheta w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((2 * (k + 1) : ℕ) : ℂ) + w = 2 + (((2 * k : ℕ) : ℂ) + w) by push_cast; ring,
      jacobiTheta_two_add, ih]

/-- Scaled `1`-variable theta function `z ↦ jacobiTheta (2 k z)` on `ℍ` (`k ≥ 1`). -/
def theta1D (k : ℕ) (z : ℍ) : ℂ :=
  jacobiTheta (((2 * k : ℕ) : ℂ) * (z : ℂ))

private theorem periodic_theta1D (k : ℕ) :
    Function.Periodic (theta1D k ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  dsimp [theta1D]
  rw [show ((2 * k : ℕ) : ℂ) * (1 + (τ : ℂ)) =
    ((2 * k : ℕ) : ℂ) + ((2 * k : ℕ) : ℂ) * (τ : ℂ) by push_cast; ring]
  exact jacobiTheta_two_mul_nat_add k _

private theorem isBoundedAtImInfty_of_tendsto {F : ℍ → ℂ} {L : ℂ}
    (hF : Tendsto F atImInfty (nhds L)) : IsBoundedAtImInfty F := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hev : ∀ᶠ z : ℍ in atImInfty, ‖F z - L‖ < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hF).eventually (gt_mem_nhds zero_lt_one)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨A, hA⟩ := hev
  refine ⟨‖L‖ + 1, A, fun z hz ↦ ?_⟩
  have h1 : ‖F z - L‖ < 1 := hA z.im hz z rfl
  have htri : ‖F z‖ ≤ ‖F z - L‖ + ‖L‖ := by
    simpa using norm_add_le (F z - L) L
  linarith

private theorem analyticAt_cuspFunction_theta1D {k : ℕ} (hk : 0 < k) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (theta1D k)) 0 := by
  have hhol : MDiff (theta1D k) := mdifferentiable_jacobiTheta_scale (2 * k) (by omega)
  have hbdd : IsBoundedAtImInfty (theta1D k) := by
    refine isBoundedAtImInfty_of_tendsto (L := 1) ?_
    refine tendsto_jacobiTheta_of_im_tendsto ?_
    have him :
        (fun z : ℍ ↦ (((2 * k : ℕ) : ℂ) * (z : ℂ)).im) =
          fun z : ℍ ↦ ((2 * k : ℕ) : ℝ) * z.im := by
      ext z
      simp [Complex.mul_im, UpperHalfPlane.coe_im]
    rw [him]
    exact Filter.Tendsto.const_mul_atTop (by exact_mod_cast (show 0 < 2 * k by omega))
      tendsto_im_atImInfty
  exact UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one (periodic_theta1D k) hhol hbdd

private theorem analyticAt_cuspFunction_thetaSqScale {k : ℕ} (hk : 0 < k) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale (2 * k))) 0 := by
  have heq : thetaSqScale (2 * k) = theta1D k * theta1D k := by
    ext z; simp [thetaSqScale, theta1D, sq]
  rw [heq]
  have h1 := analyticAt_cuspFunction_theta1D hk
  have hmul :
      UpperHalfPlane.cuspFunction 1 (theta1D k * theta1D k) =
        UpperHalfPlane.cuspFunction 1 (theta1D k) *
          UpperHalfPlane.cuspFunction 1 (theta1D k) :=
    UpperHalfPlane.cuspFunction_mul h1.continuousAt h1.continuousAt
  rw [hmul]
  exact h1.mul h1

private theorem c1D_zero (k : ℕ) : c1D k 0 = 1 := by
  unfold c1D
  push_cast
  have hset :
      (Finset.Icc (-(0 : ℤ)) (0 : ℤ)).filter (fun x : ℤ ↦ (k : ℤ) * x ^ 2 = 0) = {0} := by
    ext x
    simp only [neg_zero, Finset.Icc_self, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; ring⟩⟩
  rw [hset]; simp

private theorem c1D_pos {k : ℕ} (hk : 0 < k) {m : ℕ} (hm : 1 ≤ m) :
    c1D k m = if ∃ n : ℕ, k * (n + 1) ^ 2 = m then 2 else 0 := by
  unfold c1D
  by_cases hex : ∃ n : ℕ, k * (n + 1) ^ 2 = m
  · simp only [hex, ↓reduceIte]
    obtain ⟨n, hn⟩ := hex
    let r : ℤ := (n : ℤ) + 1
    have hr_pos : 1 ≤ r := by dsimp [r]; omega
    have hr_le : r ≤ (m : ℤ) := by
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
      have h2 : (n + 1) ^ 2 ≤ k * (n + 1) ^ 2 := Nat.le_mul_of_pos_left _ hk
      dsimp [r]; omega
    have hset :
        (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun x : ℤ ↦ (k : ℤ) * x ^ 2 = (m : ℤ)) =
          {r, -r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hkx⟩
        have hr_eq : (k : ℤ) * r ^ 2 = (m : ℤ) := by
          dsimp [r]; exact_mod_cast hn
        have hsq : x ^ 2 = r ^ 2 :=
          mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k : ℤ) ≠ 0) (hkx.trans hr_eq.symm)
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      · rintro (rfl | rfl)
        · exact ⟨⟨by linarith, hr_le⟩, by dsimp [r]; exact_mod_cast hn⟩
        · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [neg_sq]; dsimp [r]; exact_mod_cast hn
    rw [hset, Finset.card_pair (by omega)]
    rfl
  · simp only [hex, ↓reduceIte]
    have hset :
        (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun x : ℤ ↦ (k : ℤ) * x ^ 2 = (m : ℤ)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hkx⟩
      have hx_ne : x ≠ 0 := by
        rintro rfl; simp at hkx; omega
      have habs_pos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx_ne
      refine hex ⟨x.natAbs - 1, ?_⟩
      have h1 : x.natAbs - 1 + 1 = x.natAbs := by omega
      rw [h1]
      have habs2 : ((x.natAbs : ℤ) ^ 2) = x ^ 2 := Int.natAbs_sq x
      have hz : ((k * x.natAbs ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_pow, habs2]; exact hkx
      exact Int.ofNat.inj hz
    rw [hset]; simp

private theorem hasSum_theta1D {k : ℕ} (hk : 0 < k) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (c1D k m : ℂ) • (Function.Periodic.qParam (1 : ℝ) τ) ^ m)
      (theta1D k τ) := by
  set q : ℂ := Function.Periodic.qParam (1 : ℝ) τ
  have him : 0 < (((2 * k : ℕ) : ℂ) * (τ : ℂ)).im := by
    have : (((2 * k : ℕ) : ℂ) * (τ : ℂ)).im = ((2 * k : ℕ) : ℝ) * τ.im := by
      simp [Complex.mul_im, UpperHalfPlane.coe_im]
    rw [this]
    exact mul_pos (by exact_mod_cast (show 0 < 2 * k by omega)) τ.2
  have hs := (hasSum_nat_jacobiTheta him).mul_left 2
  have hrhs : (2 : ℂ) * ((jacobiTheta (((2 * k : ℕ) : ℂ) * (τ : ℂ)) - 1) / 2) =
      theta1D k τ - 1 := by
    dsimp [theta1D]; ring
  rw [hrhs] at hs
  have hterm_q :
      ∀ n : ℕ,
        (2 : ℂ) * cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * (((2 * k : ℕ) : ℂ) * (τ : ℂ))) =
          (2 : ℂ) * q ^ (k * (n + 1) ^ 2) := by
    intro n
    congr 1
    dsimp [q, Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm_q] at hs
  let idx : ℕ → ℕ := fun n ↦ k * (n + 1) ^ 2 - 1
  have hidx_pos : ∀ n : ℕ, 1 ≤ k * (n + 1) ^ 2 := fun n ↦ Nat.mul_pos hk (by positivity)
  have hinj : Function.Injective idx := by
    intro a b hab
    have h1 : k * (a + 1) ^ 2 = k * (b + 1) ^ 2 := by
      have ha := hidx_pos a; have hb := hidx_pos b; dsimp [idx] at hab; omega
    have h2 : (a + 1) ^ 2 = (b + 1) ^ 2 := Nat.eq_of_mul_eq_mul_left hk h1
    nlinarith
  have hsupp :
      ∀ m : ℕ, m ∉ Set.range idx → ((c1D k (m + 1) : ℂ) • q ^ (m + 1)) = 0 := by
    intro m hm
    have hnot : ¬ ∃ n : ℕ, k * (n + 1) ^ 2 = m + 1 := by
      rintro ⟨n, hn⟩
      refine hm ⟨n, ?_⟩
      dsimp [idx]; omega
    rw [c1D_pos hk (by omega)]
    simp [hnot]
  have hcomp :
      ((fun m : ℕ ↦ (c1D k (m + 1) : ℂ) • q ^ (m + 1)) ∘ idx) =
        fun n : ℕ ↦ (2 : ℂ) * q ^ (k * (n + 1) ^ 2) := by
    ext n
    change (c1D k (idx n + 1) : ℂ) • q ^ (idx n + 1) = (2 : ℂ) * q ^ (k * (n + 1) ^ 2)
    have h1 : idx n + 1 = k * (n + 1) ^ 2 := by
      have := hidx_pos n; dsimp [idx]; omega
    have hex : ∃ n' : ℕ, k * (n' + 1) ^ 2 = k * (n + 1) ^ 2 := ⟨n, rfl⟩
    have hc_val : c1D k (k * (n + 1) ^ 2) = 2 := by
      rw [c1D_pos hk (hidx_pos n)]
      exact ite_eq_left_iff.mpr fun h ↦ (h hex).elim
    rw [h1, hc_val]
    simp
  have hs_pos :
      HasSum (fun m : ℕ ↦ (c1D k (m + 1) : ℂ) • q ^ (m + 1))
        (theta1D k τ - ∑ i ∈ Finset.range 1, ((c1D k i : ℂ) • q ^ i)) := by
    rw [Finset.sum_range_one, c1D_zero]
    simp only [Int.cast_one, pow_zero, one_smul]
    rw [← Function.Injective.hasSum_iff hinj hsupp, hcomp]
    exact hs
  exact (hasSum_nat_add_iff' (f := fun m : ℕ ↦ (c1D k m : ℂ) • q ^ m) 1).mp hs_pos

private theorem qExpansion_theta1D_coeff {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (theta1D k)).coeff m = (c1D k m : ℂ) := by
  have han := analyticAt_cuspFunction_theta1D hk
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction zero_lt_one han
    (hasSum_theta1D hk)).hasFPowerSeriesAt
  have h2 :
      HasFPowerSeriesAt (UpperHalfPlane.cuspFunction 1 (theta1D k))
        (.ofScalars ℂ fun n ↦ (UpperHalfPlane.qExpansion 1 (theta1D k)).coeff n) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  simpa using congr(FormalMultilinearSeries.coeff $(h2.eq_formalMultilinearSeries h1) m)

/-- `2`-dimensional representation count `#{(x, y) ∈ [-m, m]² | k * (x² + y²) = m}` (`k ≥ 1`). -/
def c2D (k m : ℕ) : ℤ :=
  (((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    (fun xy : ℤ × ℤ ↦ (k : ℤ) * (xy.1 ^ 2 + xy.2 ^ 2) = (m : ℤ))).card : ℤ)

private theorem qExpansion_thetaSqScale_coeff {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (thetaSqScale (2 * k))).coeff m = (c2D k m : ℂ) := by
  have heq : thetaSqScale (2 * k) = theta1D k * theta1D k := by
    ext z; simp [thetaSqScale, theta1D, sq]
  rw [heq, UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_theta1D hk)
    (analyticAt_cuspFunction_theta1D hk), PowerSeries.coeff_mul]
  simp_rw [qExpansion_theta1D_coeff hk]
  -- Match the `Finset.HasAntidiagonal.antidiagonal m` Cauchy sum with `c2D k m`!
  norm_cast
  unfold c1D c2D
  norm_cast
  let B : Finset (ℤ × ℤ) := Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)
  let S : Finset (ℤ × ℤ) := B.filter (fun xy : ℤ × ℤ ↦ (k : ℤ) * (xy.1 ^ 2 + xy.2 ^ 2) = (m : ℤ))
  change (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
      ((Finset.Icc (-(ab.1 : ℤ)) (ab.1 : ℤ)).filter (fun x ↦ (k : ℤ) * x ^ 2 = (ab.1 : ℤ))).card *
        ((Finset.Icc (-(ab.2 : ℤ)) (ab.2 : ℤ)).filter (fun y ↦ (k : ℤ) * y ^ 2 = (ab.2 : ℤ))).card) =
    S.card
  symm
  -- Partition `S` by `xy ↦ (((k : ℤ) * xy.1 ^ 2).toNat, ((k : ℤ) * xy.2 ^ 2).toNat)`!
  let proj : ℤ × ℤ → ℕ × ℕ :=
    fun xy ↦ (((k : ℤ) * xy.1 ^ 2).toNat, ((k : ℤ) * xy.2 ^ 2).toNat)
  have hmaps : ∀ xy ∈ S, proj xy ∈ Finset.HasAntidiagonal.antidiagonal m := by
    intro xy hxy
    simp only [S, B, Finset.mem_filter] at hxy
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp [proj]
    have h1 : 0 ≤ (k : ℤ) * xy.1 ^ 2 := by positivity
    have h2 : 0 ≤ (k : ℤ) * xy.2 ^ 2 := by positivity
    have hsum : (k : ℤ) * xy.1 ^ 2 + (k : ℤ) * xy.2 ^ 2 = (m : ℤ) := by linarith [hxy.2]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [← Finset.card_product]
  refine Finset.card_bij (fun xy _ ↦ xy) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro xy hxy
    simp only [S, B, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy ⊢
    have h1_nn : 0 ≤ (k : ℤ) * xy.1 ^ 2 := by positivity
    have h2_nn : 0 ≤ (k : ℤ) * xy.2 ^ 2 := by positivity
    have heq1 : (k : ℤ) * xy.1 ^ 2 = (ab.1 : ℤ) := by
      have := (Prod.mk.injEq _ _ _ _ |>.mp hxy.2).1; omega
    have heq2 : (k : ℤ) * xy.2 ^ 2 = (ab.2 : ℤ) := by
      have := (Prod.mk.injEq _ _ _ _ |>.mp hxy.2).2; omega
    have hbx1 : |xy.1| ≤ (ab.1 : ℤ) := by
      have hsq : xy.1 ^ 2 ≤ (k : ℤ) * xy.1 ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hk)
      have habs_sq : |xy.1| ≤ xy.1 ^ 2 := by
        rcases eq_or_ne xy.1 0 with h0 | hne
        · rw [h0]; simp
        · have : 1 ≤ |xy.1| := Int.one_le_abs hne
          nlinarith [sq_abs xy.1]
      linarith
    have hbx2 : |xy.2| ≤ (ab.2 : ℤ) := by
      have hsq : xy.2 ^ 2 ≤ (k : ℤ) * xy.2 ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hk)
      have habs_sq : |xy.2| ≤ xy.2 ^ 2 := by
        rcases eq_or_ne xy.2 0 with h0 | hne
        · rw [h0]; simp
        · have : 1 ≤ |xy.2| := Int.one_le_abs hne
          nlinarith [sq_abs xy.2]
      linarith
    rw [abs_le] at hbx1 hbx2
    exact ⟨⟨hbx1, heq1⟩, ⟨hbx2, heq2⟩⟩
  · intro xy hxy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hxy
    refine ⟨xy, ?_, rfl⟩
    simp only [S, B, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hab1_le : (ab.1 : ℤ) ≤ (m : ℤ) := by omega
    have hab2_le : (ab.2 : ℤ) ≤ (m : ℤ) := by omega
    refine ⟨⟨⟨⟨by linarith [hxy.1.1.1], by linarith [hxy.1.1.2]⟩,
      ⟨by linarith [hxy.2.1.1], by linarith [hxy.2.1.2]⟩⟩, ?_⟩, ?_⟩
    · rw [mul_add, hxy.1.2, hxy.2.2]; exact_mod_cast hab
    · rw [hxy.1.2, hxy.2.2]; exact Prod.ext (by omega) (by omega)

private theorem sum_c2D_antidiagonal_eq_weighted_sol {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (n : ℕ) :
    (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, c2D k₁ ab.1 * c2D k₂ ab.2) =
      (((quatBox n).filter (fun v : ℤ × ℤ × ℤ × ℤ ↦
        (k₁ : ℤ) * v.1 ^ 2 + (k₁ : ℤ) * v.2.1 ^ 2 +
          (k₂ : ℤ) * v.2.2.1 ^ 2 + (k₂ : ℤ) * v.2.2.2 ^ 2 = (n : ℤ))).card : ℤ) := by
  unfold c2D
  norm_cast
  let T : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (quatBox n).filter (fun v : ℤ × ℤ × ℤ × ℤ ↦
      (k₁ : ℤ) * v.1 ^ 2 + (k₁ : ℤ) * v.2.1 ^ 2 +
        (k₂ : ℤ) * v.2.2.1 ^ 2 + (k₂ : ℤ) * v.2.2.2 ^ 2 = (n : ℤ))
  symm
  let proj : ℤ × ℤ × ℤ × ℤ → ℕ × ℕ :=
    fun v ↦ ((((k₁ : ℤ) * (v.1 ^ 2 + v.2.1 ^ 2)).toNat),
             (((k₂ : ℤ) * (v.2.2.1 ^ 2 + v.2.2.2 ^ 2)).toNat))
  have hmaps : ∀ v ∈ T, proj v ∈ Finset.HasAntidiagonal.antidiagonal n := by
    intro v hv
    simp only [T, Finset.mem_filter] at hv
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp [proj]
    have h1 : 0 ≤ (k₁ : ℤ) * (v.1 ^ 2 + v.2.1 ^ 2) := by positivity
    have h2 : 0 ≤ (k₂ : ℤ) * (v.2.2.1 ^ 2 + v.2.2.2 ^ 2) := by positivity
    have hsum :
        (k₁ : ℤ) * (v.1 ^ 2 + v.2.1 ^ 2) + (k₂ : ℤ) * (v.2.2.1 ^ 2 + v.2.2.2 ^ 2) = (n : ℤ) := by
      linarith [hv.2]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun v _ ↦ ((v.1, v.2.1), (v.2.2.1, v.2.2.2))) ?_ ?_ ?_
  · intro v hv
    simp only [T, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv ⊢
    have h1_nn : 0 ≤ (k₁ : ℤ) * (v.1 ^ 2 + v.2.1 ^ 2) := by positivity
    have h2_nn : 0 ≤ (k₂ : ℤ) * (v.2.2.1 ^ 2 + v.2.2.2 ^ 2) := by positivity
    have heq1 : (k₁ : ℤ) * (v.1 ^ 2 + v.2.1 ^ 2) = (ab.1 : ℤ) := by
      have := (Prod.mk.injEq _ _ _ _ |>.mp hv.2).1; omega
    have heq2 : (k₂ : ℤ) * (v.2.2.1 ^ 2 + v.2.2.2 ^ 2) = (ab.2 : ℤ) := by
      have := (Prod.mk.injEq _ _ _ _ |>.mp hv.2).2; omega
    have habs_le_sq : ∀ x : ℤ, |x| ≤ x ^ 2 := by
      intro x
      rcases eq_or_ne x 0 with h0 | hne
      · rw [h0]; simp
      · have : 1 ≤ |x| := Int.one_le_abs hne; nlinarith [sq_abs x]
    have hle1 : v.1 ^ 2 + v.2.1 ^ 2 ≤ (ab.1 : ℤ) := by
      have : 1 * (v.1 ^ 2 + v.2.1 ^ 2) ≤ (k₁ : ℤ) * (v.1 ^ 2 + v.2.1 ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk₁) (by positivity)
      linarith
    have hle2 : v.2.2.1 ^ 2 + v.2.2.2 ^ 2 ≤ (ab.2 : ℤ) := by
      have : 1 * (v.2.2.1 ^ 2 + v.2.2.2 ^ 2) ≤ (k₂ : ℤ) * (v.2.2.1 ^ 2 + v.2.2.2 ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk₂) (by positivity)
      linarith
    have hb1 : |v.1| ≤ (ab.1 : ℤ) := by nlinarith [habs_le_sq v.1, sq_nonneg v.2.1]
    have hb2 : |v.2.1| ≤ (ab.1 : ℤ) := by nlinarith [habs_le_sq v.2.1, sq_nonneg v.1]
    have hb3 : |v.2.2.1| ≤ (ab.2 : ℤ) := by nlinarith [habs_le_sq v.2.2.1, sq_nonneg v.2.2.2]
    have hb4 : |v.2.2.2| ≤ (ab.2 : ℤ) := by nlinarith [habs_le_sq v.2.2.2, sq_nonneg v.2.2.1]
    rw [abs_le] at hb1 hb2 hb3 hb4
    exact ⟨⟨⟨hb1, hb2⟩, heq1⟩, ⟨⟨hb3, hb4⟩, heq2⟩⟩
  · rintro ⟨a1, a2, a3, a4⟩ _ ⟨b1, b2, b3, b4⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ hxy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hxy
    refine ⟨(x1, x2, y1, y2), ?_, rfl⟩
    simp only [T, proj, Finset.mem_filter]
    have hsum :
        (k₁ : ℤ) * x1 ^ 2 + (k₁ : ℤ) * x2 ^ 2 +
          (k₂ : ℤ) * y1 ^ 2 + (k₂ : ℤ) * y2 ^ 2 = (n : ℤ) := by
      have h1 := hxy.1.2; have h2 := hxy.2.2
      have hab_z : (ab.1 : ℤ) + (ab.2 : ℤ) = (n : ℤ) := by exact_mod_cast hab
      linarith
    have hbox : (x1, x2, y1, y2) ∈ quatBox n :=
      mem_quatBox_of_weighted_sq_eq (by exact_mod_cast hk₁) (by exact_mod_cast hk₁)
        (by exact_mod_cast hk₂) (by exact_mod_cast hk₂) hsum
    refine ⟨⟨hbox, hsum⟩, ?_⟩
    rw [hxy.1.2, hxy.2.2]
    exact Prod.ext (by omega) (by omega)

/-- **Exact `q`-Expansion Identity `(qExpansion 1 x024CuspForm).coeff n = (x024An n : ℂ)`**
for all `n : ℕ` (including `n = 0`). -/
theorem qExpansion_x024CuspForm_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (x024CuspForm : ℍ → ℂ)).coeff n = (x024An n : ℂ) := by
  have han1 := analyticAt_cuspFunction_thetaSqScale (k := 1) (by decide)
  have han2 := analyticAt_cuspFunction_thetaSqScale (k := 2) (by decide)
  have han3 := analyticAt_cuspFunction_thetaSqScale (k := 3) (by decide)
  have han6 := analyticAt_cuspFunction_thetaSqScale (k := 6) (by decide)
  have han16 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale 2 * thetaSqScale 12)) 0 := by
    have hm := UpperHalfPlane.cuspFunction_mul han1.continuousAt han6.continuousAt
    change AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale (2 * 1) * thetaSqScale (2 * 6))) 0
    rw [hm]; exact han1.mul han6
  have han23 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale 4 * thetaSqScale 6)) 0 := by
    have hm := UpperHalfPlane.cuspFunction_mul han2.continuousAt han3.continuousAt
    change AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale (2 * 2) * thetaSqScale (2 * 3))) 0
    rw [hm]; exact han2.mul han3
  have hfn :
      (x024CuspForm : ℍ → ℂ) =
        (1 / 4 : ℂ) • (thetaSqScale 2 * thetaSqScale 12 - thetaSqScale 4 * thetaSqScale 6) := by
    ext z; simp [x024CuspFormFn]
  rw [hfn, UpperHalfPlane.qExpansion_smul (by
    have hs := UpperHalfPlane.cuspFunction_sub han16.continuousAt han23.continuousAt
    rw [hs]; exact han16.sub han23),
    UpperHalfPlane.qExpansion_sub han16 han23]
  have hq16 :
      UpperHalfPlane.qExpansion 1 (thetaSqScale 2 * thetaSqScale 12) =
        UpperHalfPlane.qExpansion 1 (thetaSqScale (2 * 1)) *
          UpperHalfPlane.qExpansion 1 (thetaSqScale (2 * 6)) :=
    UpperHalfPlane.qExpansion_mul han1 han6
  have hq23 :
      UpperHalfPlane.qExpansion 1 (thetaSqScale 4 * thetaSqScale 6) =
        UpperHalfPlane.qExpansion 1 (thetaSqScale (2 * 2)) *
          UpperHalfPlane.qExpansion 1 (thetaSqScale (2 * 3)) :=
    UpperHalfPlane.qExpansion_mul han2 han3
  simp only [PowerSeries.coeff_smul, map_sub, hq16, hq23, PowerSeries.coeff_mul, smul_eq_mul]
  simp_rw [qExpansion_thetaSqScale_coeff (k := 1) (by decide),
    qExpansion_thetaSqScale_coeff (k := 6) (by decide),
    qExpansion_thetaSqScale_coeff (k := 2) (by decide),
    qExpansion_thetaSqScale_coeff (k := 3) (by decide)]
  have hs16 :
      (∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, (c2D 1 a.1 : ℂ) * (c2D 6 a.2 : ℂ)) =
        (r1166 n : ℂ) := by
    norm_cast
    rw [sum_c2D_antidiagonal_eq_weighted_sol (by decide) (by decide) n]
    unfold r1166 sol1166
    congr 2; ext v; simp
  have hs23 :
      (∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, (c2D 2 a.1 : ℂ) * (c2D 3 a.2 : ℂ)) =
        (r2233 n : ℂ) := by
    norm_cast
    rw [sum_c2D_antidiagonal_eq_weighted_sol (by decide) (by decide) n]
    rfl
  rw [hs16, hs23]
  by_cases hn0 : n = 0
  · subst hn0
    rw [x024An_zero]
    have hr1 : r1166 0 = 1 := by decide
    have hr2 : r2233 0 = 1 := by decide
    rw [hr1, hr2]; norm_num
  · have h4 : (4 : ℂ) * (x024An n : ℂ) = (r1166 n : ℂ) - (r2233 n : ℂ) := by
      exact_mod_cast four_mul_x024An hn0
    linear_combination (1 / 4 : ℂ) * h4.symm

end JacobiThetaSL2ZAndCuspForm24

/-! ## Section 2: Level-`Γ₀(24)` Sturm Bound & Weight-`12` Serre-Derivative Wronskian Identity -/

section Gamma024SturmAndWronskianODE

theorem gamma0GL_le_SL (N : ℕ) : gamma0GL N ≤ 𝒮ℒ := by
  rintro _ ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

/-- Weight-`2` theta-pair modular form `z ↦ θ(2 k₁ z)² θ(2 k₂ z)²` on `Γ₀(24)` whenever
`4 * k₁ ∣ 24` and `4 * k₂ ∣ 24`. -/
def thetaSqPairModularForm24 (k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hd₁ : (4 * (k₁ : ℤ)) ∣ 24) (hd₂ : (4 * (k₂ : ℤ)) ∣ 24) :
    ModularForm (gamma0GL 24) 2 where
  toFun z := thetaSqScale (2 * k₁) z * thetaSqScale (2 * k₂) z
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ_mem, rfl⟩ := Subgroup.mem_map.mp hg
    change ((fun z ↦ thetaSqScale (2 * k₁) z * thetaSqScale (2 * k₂) z) ∣[(2 : ℤ)] γ) = _
    have hc24 : (24 : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp (Gamma0_mem.mp hγ_mem)
    have h1 : γ ∈ Gamma0 (4 * k₁) := by
      rw [Gamma0_mem]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * k₁)).mpr (dvd_trans hd₁ hc24)
    have h2 : γ ∈ Gamma0 (4 * k₂) := by
      rw [Gamma0_mem]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * k₂)).mpr (dvd_trans hd₂ hc24)
    have hs1 := thetaSqScale_two_mul_slash_gamma0 k₁ hk₁ h1
    have hs2 := thetaSqScale_two_mul_slash_gamma0 k₂ hk₂ h2
    have hd_odd : ¬ (2 : ℤ) ∣ γ 1 1 := by
      intro hd2
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.prop; rwa [Matrix.det_fin_two] at this
      obtain ⟨m1, hm1⟩ := hd2
      obtain ⟨m2, hm2⟩ := hc24
      have : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 2 * (γ 0 0 * m1 - 12 * (γ 0 1 * m2)) := by
        rw [hm1, hm2]; ring
      omega
    have hchi_sq : chi4 (γ 1 1) * chi4 (γ 1 1) = 1 := chi4_sq_of_odd hd_odd
    rw [mul_slash_SL2_weight_one, hs1, hs2]
    ext z
    calc (chi4 (γ 1 1) * thetaSqScale (2 * k₁) z) * (chi4 (γ 1 1) * thetaSqScale (2 * k₂) z)
        = (chi4 (γ 1 1) * chi4 (γ 1 1)) *
            (thetaSqScale (2 * k₁) z * thetaSqScale (2 * k₂) z) := by ring
      _ = thetaSqScale (2 * k₁) z * thetaSqScale (2 * k₂) z := by rw [hchi_sq, one_mul]
  holo' :=
    (mdifferentiable_thetaSqScale (2 * k₁) (by omega)).mul
      (mdifferentiable_thetaSqScale (2 * k₂) (by omega))
  bdd_at_cusps' {c} hc := by
    have hc_sl : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma0GL 24)).mp hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc_sl]
    intro γ _
    rw [mul_slash_SL2_weight_one]
    exact isBoundedAtImInfty_of_tendsto
      ((tendsto_thetaSqScale_slash_atImInfty (2 * k₁) (by omega) γ).mul
        (tendsto_thetaSqScale_slash_atImInfty (2 * k₂) (by omega) γ))

/-- `U₂₄(z) = θ(4z)⁴ ∈ M₂(Γ₀(24))`. -/
def U_mod24 : ModularForm (gamma0GL 24) 2 :=
  thetaSqPairModularForm24 2 2 (by decide) (by decide) (by decide) (by decide)

/-- `M₂₄(z) = θ(4z)² θ(12z)² ∈ M₂(Γ₀(24))`. -/
def M_mod24 : ModularForm (gamma0GL 24) 2 :=
  thetaSqPairModularForm24 2 6 (by decide) (by decide) (by decide) (by decide)

/-- `V₂₄(z) = θ(12z)⁴ ∈ M₂(Γ₀(24))`. -/
def V_mod24 : ModularForm (gamma0GL 24) 2 :=
  thetaSqPairModularForm24 6 6 (by decide) (by decide) (by decide) (by decide)

/-- `F₄(z) = f₂₄(z)² ∈ M₄(Γ₀(24))`. -/
def F4_mod24 : ModularForm (gamma0GL 24) 4 :=
  (CuspForm.toModularFormₗ x024CuspForm).mul (CuspForm.toModularFormₗ x024CuspForm)

/-- Weight-`6` Serre-derivative Wronskian `W₆ = V₂₄ · ∂₂ U₂₄ - U₂₄ · ∂₂ V₂₄ ∈ M₆(Γ₀(24))`. -/
def W6_mod24 : ModularForm (gamma0GL 24) 6 :=
  V_mod24.mul (Derivative.serreDerivativeMF 2 U_mod24 (gamma0GL_le_SL 24)) -
    U_mod24.mul (Derivative.serreDerivativeMF 2 V_mod24 (gamma0GL_le_SL 24))

theorem W6_mod24_apply (z : ℍ) :
    (W6_mod24 : ℍ → ℂ) z =
      (V_mod24 : ℍ → ℂ) z * Derivative.normalizedDerivOfComplex (U_mod24 : ℍ → ℂ) z -
        (U_mod24 : ℍ → ℂ) z * Derivative.normalizedDerivOfComplex (V_mod24 : ℍ → ℂ) z := by
  change (V_mod24 : ℍ → ℂ) z * Derivative.serreDerivative 2 (U_mod24 : ℍ → ℂ) z -
      (U_mod24 : ℍ → ℂ) z * Derivative.serreDerivative 2 (V_mod24 : ℍ → ℂ) z = _
  simp only [Derivative.serreDerivative_apply]
  ring
private theorem periodic_normalizedDerivOfComplex {F : ℍ → ℂ}
    (hper : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) (1 : ℝ)) :
    Function.Periodic (Derivative.normalizedDerivOfComplex F ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  dsimp [Derivative.normalizedDerivOfComplex]
  congr 1
  have hcoe : (1 : ℂ) + (τ : ℂ) = (τ : ℂ) + (1 : ℂ) := add_comm _ _
  change deriv (F ∘ UpperHalfPlane.ofComplex) (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
    deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)
  rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one, hcoe,
    ← deriv_comp_add_const (F ∘ UpperHalfPlane.ofComplex) (1 : ℂ) (τ : ℂ)]
  have hfn : (fun w : ℂ ↦ (F ∘ UpperHalfPlane.ofComplex) (w + (1 : ℂ))) =
      F ∘ UpperHalfPlane.ofComplex := by
    ext w
    simpa using hper w
  rw [hfn]

/-- On any `1`-periodic holomorphic function `F : ℍ → ℂ` bounded at `i∞`, the normalized derivative
`D = (2πi)⁻¹ d/dz` acts on `qExpansion 1` as `q (d/dq)`, multiplying the `n`-th coefficient by `n`. -/
theorem qExpansion_normalizedDerivOfComplex_coeff {F : ℍ → ℂ}
    (hper : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) (1 : ℝ))
    (hhol : MDiff F) (hbdd : IsBoundedAtImInfty F) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (Derivative.normalizedDerivOfComplex F)).coeff n =
      (n : ℂ) * (UpperHalfPlane.qExpansion 1 F).coeff n := by
  have hperD := periodic_normalizedDerivOfComplex hper
  have hholD := Derivative.normalizedDerivOfComplex_mdifferentiable hhol
  have hbddD := Derivative.isBoundedAtImInfty_normalizedDerivOfComplex hhol hbdd
  have hzeroD := Derivative.isZeroAtImInfty_normalizedDerivOfComplex hhol hbdd
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one hper hhol hbdd
  have hev :
      UpperHalfPlane.cuspFunction 1 (Derivative.normalizedDerivOfComplex F) =ᶠ[𝓝 (0 : ℂ)]
        fun q : ℂ ↦ q * deriv (UpperHalfPlane.cuspFunction 1 F) q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    rw [mem_ball_zero_iff] at hq
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [hzeroD.cuspFunction_apply_zero zero_lt_one, zero_mul]
    · let τ : ℍ :=
        ⟨Function.Periodic.invQParam (1 : ℝ) q,
          Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq hq0⟩
      have hqτ : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q :=
        Function.Periodic.qParam_right_inv one_ne_zero hq0
      have hval :
          UpperHalfPlane.cuspFunction 1 (Derivative.normalizedDerivOfComplex F) q =
            Derivative.normalizedDerivOfComplex F τ := by
        rw [← hqτ]
        exact UpperHalfPlane.eq_cuspFunction τ one_ne_zero hperD
      rw [hval]
      dsimp [Derivative.normalizedDerivOfComplex]
      have hloc :
          (F ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
            fun w : ℂ ↦ UpperHalfPlane.cuspFunction 1 F (Function.Periodic.qParam (1 : ℝ) w) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.2] with w hw
        let τw : ℍ := ⟨w, hw⟩
        have h1 : (F ∘ UpperHalfPlane.ofComplex) w = F τw := by
          simp [τw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
        rw [h1]
        exact (UpperHalfPlane.eq_cuspFunction τw one_ne_zero hper).symm
      have hdiff_g : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 F) q :=
        UpperHalfPlane.differentiableAt_cuspFunction zero_lt_one hper hhol hbdd hq
      have hderiv_q :
          HasDerivAt (Function.Periodic.qParam (1 : ℝ)) ((2 * ↑Real.pi * I) * q) (τ : ℂ) := by
        have hqeq :
            Function.Periodic.qParam (1 : ℝ) = fun w : ℂ ↦ cexp ((2 * ↑Real.pi * I) * w) := by
          ext w
          dsimp [Function.Periodic.qParam]
          congr 1
          ring
        have hcexp : cexp ((2 * ↑Real.pi * I) * (τ : ℂ)) = q := by
          rw [← hqτ]
          dsimp [Function.Periodic.qParam]
          congr 1
          ring
        rw [hqeq]
        have hlin : HasDerivAt (fun w : ℂ ↦ (2 * ↑Real.pi * I) * w)
            ((2 * ↑Real.pi * I) * 1) (τ : ℂ) :=
          (hasDerivAt_id' (τ : ℂ)).const_mul (2 * ↑Real.pi * I)
        have hexp := hlin.cexp
        rwa [hcexp, mul_one, mul_comm q] at hexp
      have hcomp :
          HasDerivAt (F ∘ UpperHalfPlane.ofComplex)
            (deriv (UpperHalfPlane.cuspFunction 1 F) q * ((2 * ↑Real.pi * I) * q)) (τ : ℂ) := by
        have hdg :
            HasDerivAt (UpperHalfPlane.cuspFunction 1 F)
              (deriv (UpperHalfPlane.cuspFunction 1 F) q)
              (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) := by
          rw [hqτ]; exact hdiff_g.hasDerivAt
        exact (hdg.comp (τ : ℂ) hderiv_q).congr_of_eventuallyEq hloc
      rw [hcomp.deriv]
      have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      field_simp [h2pi_ne]
  cases n with
  | zero =>
    rw [UpperHalfPlane.qExpansion_coeff, Nat.cast_zero, zero_mul, hev.iteratedDeriv_eq 0]
    simp
  | succ m =>
    rw [UpperHalfPlane.qExpansion_coeff, UpperHalfPlane.qExpansion_coeff,
      hev.iteratedDeriv_eq (m + 1)]
    have hmul :=
      iteratedDeriv_mul (𝕜 := ℂ) (n := m + 1) (x := (0 : ℂ))
        (f := fun z : ℂ ↦ z) (g := deriv (UpperHalfPlane.cuspFunction 1 F))
        contDiffAt_id han.deriv.contDiffAt
    change (((m + 1).factorial : ℂ))⁻¹ *
        iteratedDeriv (m + 1) ((fun z : ℂ ↦ z) * deriv (UpperHalfPlane.cuspFunction 1 F)) 0 = _
    rw [hmul, Finset.sum_eq_single 1]
    · rw [Nat.choose_one_right, Nat.add_sub_cancel, ← iteratedDeriv_succ']
      have hid1 : iteratedDeriv 1 (fun z : ℂ ↦ z) 0 = 1 := by
        rw [iteratedDeriv_one]; simp
      rw [hid1, mul_one]
      push_cast
      ring
    · intro i hi hne1
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 2 := ⟨i - 2, by omega⟩
        have hid_j : iteratedDeriv (j + 2) (fun z : ℂ ↦ z) 0 = 0 := by
          rw [show j + 2 = (j + 1) + 1 by omega, iteratedDeriv_succ',
            show deriv (fun z : ℂ ↦ z) = fun _ : ℂ ↦ (1 : ℂ) by
              ext z; exact (hasDerivAt_id z).deriv,
            iteratedDeriv_succ',
            show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ : ℂ ↦ (0 : ℂ) by
              ext z; exact deriv_const z (1 : ℂ)]
          rcases j with _ | j
          · simp
          · simp
        rw [hid_j]; ring
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- Lexicographic minimum on `ℕ × ℕ`. -/
private def lexMinNatPair (p q : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < q.1 then p else if q.1 < p.1 then q else if p.2 ≤ q.2 then p else q

/-- Canonical representative of the `(ℤ/24ℤ)ˣ`-orbit of `(a, c) ∈ (ℤ/24ℤ)²` in `ℕ × ℕ`. -/
private def canonP1Mod24 (ac : ZMod 24 × ZMod 24) : ℕ × ℕ :=
  let units : List (ZMod 24) := [5, 7, 11, 13, 17, 19, 23]
  let pairOf (u : ZMod 24) : ℕ × ℕ := ((u * ac.1).val, (u * ac.2).val)
  (units.map pairOf).foldl lexMinNatPair (pairOf 1)

private def allZMod24 : List (ZMod 24) :=
  (List.range 24).map (fun n : ℕ ↦ (n : ZMod 24))

private theorem mem_allZMod24 (x : ZMod 24) : x ∈ allZMod24 := by
  dsimp [allZMod24]
  rw [List.mem_map]
  exact ⟨x.val, List.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private def p1CanonList24 : List (ℕ × ℕ) :=
  (((allZMod24.flatMap fun a ↦ allZMod24.map fun c ↦ (a, c)).filter
    fun ac : ZMod 24 × ZMod 24 ↦ Nat.gcd (Nat.gcd ac.1.val ac.2.val) 24 == 1).map canonP1Mod24).foldl
      (fun acc p ↦ if acc.contains p then acc else p :: acc) []

private theorem length_p1CanonList24 : p1CanonList24.length = 48 := by decide +kernel

private theorem mem_p1CanonList24_of_coprime :
    ∀ (ac : ZMod 24 × ZMod 24),
      Nat.gcd (Nat.gcd ac.1.val ac.2.val) 24 = 1 →
        canonP1Mod24 ac ∈ p1CanonList24.toFinset := by
  intro ac hcop
  rw [List.mem_toFinset]
  have hall :
      ((allZMod24.flatMap fun a : ZMod 24 ↦
        allZMod24.map fun c : ZMod 24 ↦ (a, c))).all
          (fun p ↦ !(Nat.gcd (Nat.gcd p.1.val p.2.val) 24 == 1) ||
            p1CanonList24.contains (canonP1Mod24 p)) = true := by
    decide +kernel
  have hmem : ac ∈ (allZMod24.flatMap fun a : ZMod 24 ↦
      allZMod24.map fun c : ZMod 24 ↦ (a, c)) := by
    rw [List.mem_flatMap]
    exact ⟨ac.1, mem_allZMod24 ac.1, List.mem_map.mpr ⟨ac.2, mem_allZMod24 ac.2, Prod.eta ac⟩⟩
  have h1 := List.all_eq_true.mp hall ac hmem
  have h2 : (Nat.gcd (Nat.gcd ac.1.val ac.2.val) 24 == 1) = true := beq_iff_eq.mpr hcop
  rw [h2] at h1
  simpa using h1

private theorem canonP1Mod24_unit_mul :
    ∀ (u : ZMod 24), u * u = 1 → ∀ (ac : ZMod 24 × ZMod 24),
      canonP1Mod24 (u * ac.1, u * ac.2) = canonP1Mod24 ac := by
  have hall :
      (allZMod24.all fun u : ZMod 24 ↦
        !(u * u == 1) ||
          (allZMod24.all fun a : ZMod 24 ↦
            allZMod24.all fun c : ZMod 24 ↦
              canonP1Mod24 (u * a, u * c) == canonP1Mod24 (a, c))) = true := by
    decide +kernel
  intro u hu ac
  have h1 := List.all_eq_true.mp hall u (mem_allZMod24 u)
  have hu_b : (u * u == 1) = true := beq_iff_eq.mpr hu
  rw [hu_b] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 ac.1 (mem_allZMod24 ac.1)
  have h3 := List.all_eq_true.mp h2 ac.2 (mem_allZMod24 ac.2)
  exact beq_iff_eq.mp h3

private theorem canonP1Mod24_eq_imp_det_zero :
    ∀ (ac₁ ac₂ : ZMod 24 × ZMod 24),
      canonP1Mod24 ac₁ = canonP1Mod24 ac₂ →
        -ac₁.2 * ac₂.1 + ac₁.1 * ac₂.2 = 0 := by
  have hall :
      (allZMod24.all fun a1 : ZMod 24 ↦
        allZMod24.all fun c1 : ZMod 24 ↦
          allZMod24.all fun a2 : ZMod 24 ↦
            allZMod24.all fun c2 : ZMod 24 ↦
              !(canonP1Mod24 (a1, c1) == canonP1Mod24 (a2, c2)) ||
                (-c1 * a2 + a1 * c2 == 0)) = true := by
    decide +kernel
  intro ac₁ ac₂ heq
  have h1 := List.all_eq_true.mp hall ac₁.1 (mem_allZMod24 _)
  have h2 := List.all_eq_true.mp h1 ac₁.2 (mem_allZMod24 _)
  have h3 := List.all_eq_true.mp h2 ac₂.1 (mem_allZMod24 _)
  have h4 := List.all_eq_true.mp h3 ac₂.2 (mem_allZMod24 _)
  have hb : (canonP1Mod24 (ac₁.1, ac₁.2) == canonP1Mod24 (ac₂.1, ac₂.2)) = true :=
    beq_iff_eq.mpr heq
  rw [hb] at h4
  simpa using h4

private theorem zmod24_unit_sq_eq_one :
    ∀ (a d : ZMod 24), a * d = 1 → a * a = 1 := by decide +kernel

private theorem sl2z_mapGL_inj {γ₁ γ₂ : SL(2, ℤ)}
    (h : (γ₁ : GL (Fin 2) ℝ) = (γ₂ : GL (Fin 2) ℝ)) : γ₁ = γ₂ := by
  ext i j
  have hij : ((γ₁ i j : ℤ) : ℝ) = ((γ₂ i j : ℤ) : ℝ) := by
    simpa using congrArg (fun M : GL (Fin 2) ℝ ↦ M.1 i j) h
  exact Int.cast_injective hij

/-- The index `[SL(2, ℤ) : Γ₀(24)]` is at most `48` (in fact equal to `48`). -/
theorem index_gamma0GL_24_le_48 :
    Nat.card (𝒮ℒ ⧸ (gamma0GL 24).subgroupOf 𝒮ℒ) ≤ 48 := by
  let slOf : 𝒮ℒ → SL(2, ℤ) := fun g ↦ Classical.choose g.2
  have hslOf : ∀ g : 𝒮ℒ, mapGL ℝ (slOf g) = g.1 :=
    fun g ↦ Classical.choose_spec g.2
  have hslOf_mul : ∀ g₁ g₂ : 𝒮ℒ, slOf (g₁ * g₂) = slOf g₁ * slOf g₂ := by
    intro g₁ g₂
    apply sl2z_mapGL_inj
    change mapGL ℝ (slOf (g₁ * g₂)) = mapGL ℝ (slOf g₁ * slOf g₂)
    rw [hslOf, MonoidHom.map_mul, hslOf, hslOf]
    rfl
  have hslOf_inv : ∀ g : 𝒮ℒ, slOf g⁻¹ = (slOf g)⁻¹ := by
    intro g
    apply sl2z_mapGL_inj
    change mapGL ℝ (slOf g⁻¹) = mapGL ℝ (slOf g)⁻¹
    rw [hslOf, MonoidHom.map_inv, hslOf]
    rfl
  let rawCanon : 𝒮ℒ → ℕ × ℕ :=
    fun g ↦ canonP1Mod24 (((slOf g).1 0 0 : ZMod 24), ((slOf g).1 1 0 : ZMod 24))
  let S : Finset (ℕ × ℕ) := p1CanonList24.toFinset
  have hmem_orbits : ∀ g : 𝒮ℒ, rawCanon g ∈ S := by
    intro g
    let γ := slOf g
    let ac : ZMod 24 × ZMod 24 := ((γ.1 0 0 : ZMod 24), (γ.1 1 0 : ZMod 24))
    refine mem_p1CanonList24_of_coprime ac ?_
    set d := Nat.gcd (Nat.gcd ac.1.val ac.2.val) 24
    have hd24 : (d : ℤ) ∣ 24 := by exact_mod_cast Nat.gcd_dvd_right (Nat.gcd ac.1.val ac.2.val) 24
    have hd_a_val : (d : ℤ) ∣ (ac.1.val : ℤ) := by
      exact_mod_cast dvd_trans (Nat.gcd_dvd_left _ 24) (Nat.gcd_dvd_left ac.1.val ac.2.val)
    have hd_c_val : (d : ℤ) ∣ (ac.2.val : ℤ) := by
      exact_mod_cast dvd_trans (Nat.gcd_dvd_left _ 24) (Nat.gcd_dvd_right ac.1.val ac.2.val)
    have ha_diff : ((24 : ℕ) : ℤ) ∣ (γ.1 0 0 - (ac.1.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; dsimp [ac]; rw [ZMod.natCast_zmod_val, sub_self]
    have hc_diff : ((24 : ℕ) : ℤ) ∣ (γ.1 1 0 - (ac.2.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; dsimp [ac]; rw [ZMod.natCast_zmod_val, sub_self]
    have hd_a : (d : ℤ) ∣ γ.1 0 0 := by
      have := dvd_add (dvd_trans hd24 ha_diff) hd_a_val; simpa using this
    have hd_c : (d : ℤ) ∣ γ.1 1 0 := by
      have := dvd_add (dvd_trans hd24 hc_diff) hd_c_val; simpa using this
    have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have := γ.prop; rwa [Matrix.det_fin_two] at this
    have hd1 : (d : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left hd_a _) (dvd_mul_of_dvd_right hd_c _)
    exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Nat.cast_nonneg d) hd1)
  have hwd : ∀ g₁ g₂ : 𝒮ℒ,
      @Setoid.r _ (QuotientGroup.leftRel ((gamma0GL 24).subgroupOf 𝒮ℒ)) g₁ g₂ →
        rawCanon g₁ = rawCanon g₂ := by
    intro g₁ g₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    obtain ⟨δ, hδ_mem, hδ_eq⟩ := Subgroup.mem_map.mp hrel
    have hδ_sl : δ = (slOf g₁)⁻¹ * slOf g₂ := by
      apply sl2z_mapGL_inj
      change mapGL ℝ δ = mapGL ℝ ((slOf g₁)⁻¹ * slOf g₂)
      rw [hδ_eq]
      change (g₁⁻¹ * g₂).1 = mapGL ℝ ((slOf g₁)⁻¹ * slOf g₂)
      rw [← hslOf (g₁⁻¹ * g₂), hslOf_mul, hslOf_inv]
    have hγ₂ : slOf g₂ = slOf g₁ * δ := by rw [hδ_sl]; group
    have hc0 : (δ.1 1 0 : ZMod 24) = 0 := Gamma0_mem.mp hδ_mem
    have hdetδ : (δ.1 0 0 : ZMod 24) * (δ.1 1 1 : ZMod 24) = 1 := by
      have hd : δ.1 0 0 * δ.1 1 1 - δ.1 0 1 * δ.1 1 0 = 1 := by
        have := δ.prop; rwa [Matrix.det_fin_two] at this
      have hmod := congrArg (Int.cast : ℤ → ZMod 24) hd
      push_cast at hmod; rw [hc0, mul_zero, sub_zero] at hmod; exact hmod
    have hu_sq : (δ.1 0 0 : ZMod 24) * (δ.1 0 0 : ZMod 24) = 1 :=
      zmod24_unit_sq_eq_one _ _ hdetδ
    have ha₂ : ((slOf g₂).1 0 0 : ZMod 24) = (δ.1 0 0 : ZMod 24) * ((slOf g₁).1 0 0 : ZMod 24) := by
      rw [hγ₂]; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue]; push_cast; rw [hc0]; ring
    have hc₂ : ((slOf g₂).1 1 0 : ZMod 24) = (δ.1 0 0 : ZMod 24) * ((slOf g₁).1 1 0 : ZMod 24) := by
      rw [hγ₂]; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue]; push_cast; rw [hc0]; ring
    have hmul := canonP1Mod24_unit_mul (δ.1 0 0 : ZMod 24) hu_sq
      (((slOf g₁).1 0 0 : ZMod 24), ((slOf g₁).1 1 0 : ZMod 24))
    dsimp [rawCanon]
    rw [ha₂, hc₂]
    exact hmul.symm
  let φ : (𝒮ℒ ⧸ (gamma0GL 24).subgroupOf 𝒮ℒ) → S :=
    Quotient.lift (fun g ↦ ⟨rawCanon g, hmem_orbits g⟩) fun g₁ g₂ h ↦ Subtype.ext (hwd g₁ g₂ h)
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h g₁ =>
      induction q₂ using Quotient.inductionOn with
      | h g₂ =>
        apply Quotient.sound
        change @Setoid.r _ (QuotientGroup.leftRel ((gamma0GL 24).subgroupOf 𝒮ℒ)) g₁ g₂
        rw [QuotientGroup.leftRel_apply]
        change (g₁⁻¹ * g₂).1 ∈ gamma0GL 24
        rw [← hslOf (g₁⁻¹ * g₂), hslOf_mul, hslOf_inv]
        refine Subgroup.mem_map.mpr ⟨(slOf g₁)⁻¹ * slOf g₂, ?_, rfl⟩
        rw [Gamma0_mem]
        have hcan : rawCanon g₁ = rawCanon g₂ := congrArg Subtype.val hq
        have hdet0 := canonP1Mod24_eq_imp_det_zero _ _ hcan
        have hinv_10 :
            (((slOf g₁)⁻¹ * slOf g₂ : SL(2, ℤ)).1 1 0 : ℤ) =
              -((slOf g₁).1 1 0) * ((slOf g₂).1 0 0) + ((slOf g₁).1 0 0) * ((slOf g₂).1 1 0) := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
            Matrix.adjugate_fin_two, Matrix.mul_apply]
        change (((slOf g₁)⁻¹ * slOf g₂ : SL(2, ℤ)).1 1 0 : ZMod 24) = 0
        rw [hinv_10]
        push_cast
        exact hdet0
  calc Nat.card (𝒮ℒ ⧸ (gamma0GL 24).subgroupOf 𝒮ℒ)
      ≤ Nat.card S := Nat.card_le_card_of_injective φ hφ_inj
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ p1CanonList24.length := List.toFinset_card_le p1CanonList24
    _ = 48 := length_p1CanonList24
private theorem qExpansion_24_of_period_one {F : ℍ → ℂ}
    (hper : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) (1 : ℝ))
    (hhol : MDiff F) (hbdd : IsBoundedAtImInfty F) (m : ℕ) :
    (UpperHalfPlane.qExpansion 24 F).coeff m =
      if 24 ∣ m then (UpperHalfPlane.qExpansion 1 F).coeff (m / 24) else 0 := by
  have hper24 : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) (24 : ℝ) := by
    simpa using hper.nat_mul 24
  have han24 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 24 F) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num) hper24 hhol hbdd
  let c24 : ℕ → ℂ :=
    fun j ↦ if 24 ∣ j then (UpperHalfPlane.qExpansion 1 F).coeff (j / 24) else 0
  have hsum24 : ∀ τ : ℍ, HasSum (fun j : ℕ ↦ c24 j • (Function.Periodic.qParam (24 : ℝ) τ) ^ j) (F τ) := by
    intro τ
    have hs1 := UpperHalfPlane.hasSum_qExpansion zero_lt_one hper hhol hbdd τ
    have hq_pow :
        Function.Periodic.qParam (1 : ℝ) τ = (Function.Periodic.qParam (24 : ℝ) τ) ^ 24 := by
      dsimp [Function.Periodic.qParam]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    let idx : ℕ → ℕ := fun n ↦ 24 * n
    have hinj : Function.Injective idx := fun a b h ↦ by dsimp [idx] at h; omega
    have hsupp : ∀ j : ℕ, j ∉ Set.range idx → c24 j • (Function.Periodic.qParam (24 : ℝ) τ) ^ j = 0 := by
      intro j hj
      have hnd : ¬ (24 ∣ j) := by
        rintro ⟨n, rfl⟩
        exact hj ⟨n, rfl⟩
      simp [c24, hnd]
    rw [← Function.Injective.hasSum_iff hinj hsupp]
    have hcomp :
        ((fun j : ℕ ↦ c24 j • (Function.Periodic.qParam (24 : ℝ) τ) ^ j) ∘ idx) =
          fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 F).coeff n • (Function.Periodic.qParam (1 : ℝ) τ) ^ n := by
      ext n
      change c24 (24 * n) • (Function.Periodic.qParam (24 : ℝ) τ) ^ (24 * n) = _
      have hd : 24 ∣ 24 * n := ⟨n, rfl⟩
      have hdiv : (24 * n) / 24 = n := Nat.mul_div_right n (by decide)
      rw [hq_pow, ← pow_mul]
      simp [c24, hd, hdiv]
    rwa [hcomp]
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction (by norm_num) han24 hsum24).hasFPowerSeriesAt
  have h2 :
      HasFPowerSeriesAt (UpperHalfPlane.cuspFunction 24 F)
        (.ofScalars ℂ fun j ↦ (UpperHalfPlane.qExpansion 24 F).coeff j) 0 := by
    convert han24.hasFPowerSeriesAt with j
    rw [UpperHalfPlane.qExpansion_coeff]
    ring
  have hcoeff_eq := congrArg (fun p ↦ FormalMultilinearSeries.coeff p m)
    (h2.eq_formalMultilinearSeries h1)
  simpa [c24] using hcoeff_eq

private theorem analyticAt_cuspFunction_24_quotientFunc (H : ModularForm (gamma0GL 24) 12)
    (q : 𝒮ℒ ⧸ (gamma0GL 24).subgroupOf 𝒮ℒ) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 24 (SlashInvariantForm.quotientFunc H q)) 0 := by
  induction q using Quotient.inductionOn with
  | h g =>
    obtain ⟨γ, hγ⟩ := g.2
    let H_tr := ModularForm.translate H g.1⁻¹
    have hcoe : SlashInvariantForm.quotientFunc H ⟦g⟧ = (H_tr : ℍ → ℂ) := rfl
    rw [hcoe]
    refine ModularFormClass.analyticAt_cuspFunction_zero H_tr (by norm_num) ?_
    rw [Subgroup.mem_strictPeriods_iff]
    let T24 : SL(2, ℤ) := ⟨!![1, 24; 0, 1], by decide⟩
    let δ : SL(2, ℤ) := γ⁻¹
    have hconj_mem : δ * T24 * δ⁻¹ ∈ Gamma0 24 := by
      rw [Gamma0_mem]
      have h10 : ((δ.1 * T24.1 * (δ⁻¹).1) 1 0 : ℤ) = -24 * (δ.1 1 0) ^ 2 := by
        dsimp [T24]
        simp only [Matrix.adjugate_fin_two,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      change (((δ.1 * T24.1 * (δ⁻¹).1) 1 0 : ℤ) : ZMod 24) = 0
      rw [h10]
      push_cast
      have h24_z : (24 : ZMod 24) = 0 := rfl
      rw [h24_z]; ring
    rw [inv_inv, ← hγ, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv, ← map_inv, ConjAct.toConjAct_smul]
    refine Subgroup.mem_map.mpr ⟨δ * T24 * δ⁻¹, hconj_mem, ?_⟩
    rw [map_mul, map_mul]
    have hT24 : mapGL ℝ T24 = Matrix.GeneralLinearGroup.upperRightHom (24 : ℝ) := by
      ext i j
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
      fin_cases i <;> fin_cases j <;>
        simp [T24, Matrix.GeneralLinearGroup.upperRightHom]
    have hinv_δ : (mapGL ℝ δ)⁻¹ = mapGL ℝ δ⁻¹ := (map_inv (mapGL ℝ) δ).symm
    rw [hT24, hinv_δ]

private theorem analyticAt_cuspFunction_24_finset_prod
    {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (UpperHalfPlane.cuspFunction 24 (f i)) 0) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 24 (∏ i ∈ s, f i)) 0 ∧
      UpperHalfPlane.qExpansion 24 (∏ i ∈ s, f i) =
        ∏ i ∈ s, UpperHalfPlane.qExpansion 24 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · have h1 : UpperHalfPlane.cuspFunction 24 (1 : ℍ → ℂ) = 1 := by
        ext q
        rcases eq_or_ne q 0 with rfl | hq
        · change Function.Periodic.cuspFunction (24 : ℝ) ((1 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 0 = 1
          rw [Function.Periodic.cuspFunction, Function.update_self]
          exact ((tendsto_const_nhds (x := (1 : ℂ))).mono_left nhdsWithin_le_nhds).limUnder_eq
        · simp [UpperHalfPlane.cuspFunction,
            Function.Periodic.cuspFunction_eq_of_nonzero (24 : ℝ) _ hq]
      simp only [Finset.prod_empty, h1]
      exact analyticAt_const
    · simp [UpperHalfPlane.qExpansion_one]
  | @insert a s ha ih =>
    obtain ⟨han_s, hq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have han_a := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [UpperHalfPlane.cuspFunction_mul han_a.continuousAt han_s.continuousAt]
      exact han_a.mul han_s
    · rw [UpperHalfPlane.qExpansion_mul han_a han_s, hq_s]

/-- **Sturm Vanishing Bound for `M₁₂(Γ₀(24))`**:
If `H : ModularForm (gamma0GL 24) 12` satisfies `(qExpansion 1 H).coeff n = 0` for all `n ≤ 48`,
then `H = 0`. -/
theorem sturm_gamma0_24_weight_12 (H : ModularForm (gamma0GL 24) 12)
    (hcoeff : ∀ n : ℕ, n ≤ 48 → (UpperHalfPlane.qExpansion 1 H).coeff n = 0) :
    H = 0 := by
  let Q := 𝒮ℒ ⧸ (gamma0GL 24).subgroupOf 𝒮ℒ
  let _ : Fintype Q := Fintype.ofFinite Q
  let d : ℕ := Nat.card Q
  have hd_le : d ≤ 48 := index_gamma0GL_24_le_48
  let G : ModularForm 𝒮ℒ ((12 * d : ℕ) : ℤ) :=
    ModularForm.mcast (by push_cast; rfl) (ModularForm.norm 𝒮ℒ H)
  have h1_mem_24 : (1 : ℝ) ∈ (gamma0GL 24).strictPeriods := by
    have hw : (gamma0GL 24).strictWidthInfty = 1 :=
      CongruenceSubgroup.strictWidthInfty_Gamma0 24
    rw [← hw]
    exact Subgroup.strictWidthInfty_mem_strictPeriods (gamma0GL 24)
  have hcusp24 : Fact (IsCusp OnePoint.infty (gamma0GL 24)) :=
    ⟨(gamma0GL 24).isCusp_of_mem_strictPeriods zero_lt_one h1_mem_24⟩
  have h1_mem_SL : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := one_mem_strictPeriods_SL
  have hperH : Function.Periodic ((H : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex H h1_mem_24
  have hperG : Function.Periodic ((G : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex G h1_mem_SL
  have hcuspSL : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods zero_lt_one h1_mem_SL⟩
  have hH24_vanish : ∀ m : ℕ, m < 24 * 49 → (UpperHalfPlane.qExpansion 24 (H : ℍ → ℂ)).coeff m = 0 := by
    intro m hm
    rw [qExpansion_24_of_period_one hperH H.holo' (ModularFormClass.bdd_at_infty H) m]
    split_ifs with hdvd
    · exact hcoeff (m / 24) (by omega)
    · rfl
  have hG_prod : (G : ℍ → ℂ) = ∏ q : Q, SlashInvariantForm.quotientFunc H q := by
    ext τ
    change (ModularForm.norm 𝒮ℒ H) τ = (∏ q : Q, SlashInvariantForm.quotientFunc H q) τ
    rw [ModularForm.coe_norm, Finset.prod_apply]
  let q₀ : Q := ⟦1⟧
  have hq₀ : SlashInvariantForm.quotientFunc H q₀ = (H : ℍ → ℂ) := by
    change SlashInvariantForm.quotientFunc H ⟦(1 : 𝒮ℒ)⟧ = (H : ℍ → ℂ)
    rw [SlashInvariantForm.quotientFunc_mk]
    simp
  have hG24_eq :
      UpperHalfPlane.qExpansion 24 (G : ℍ → ℂ) =
        UpperHalfPlane.qExpansion 24 (H : ℍ → ℂ) *
          ∏ q ∈ (Finset.univ : Finset Q).erase q₀,
            UpperHalfPlane.qExpansion 24 (SlashInvariantForm.quotientFunc H q) := by
    rw [hG_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
    obtain ⟨han_rest, hq_rest⟩ :=
      analyticAt_cuspFunction_24_finset_prod ((Finset.univ : Finset Q).erase q₀)
        (fun q ↦ SlashInvariantForm.quotientFunc H q)
        (fun q _ ↦ analyticAt_cuspFunction_24_quotientFunc H q)
    have han0 := analyticAt_cuspFunction_24_quotientFunc H q₀
    rw [UpperHalfPlane.qExpansion_mul han0 han_rest, hq₀, hq_rest]
  have hG24_vanish : ∀ m : ℕ, m < 24 * 49 → (UpperHalfPlane.qExpansion 24 (G : ℍ → ℂ)).coeff m = 0 := by
    intro m hm
    rw [hG24_eq, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [hH24_vanish ab.1 (by omega), zero_mul]
  have hG1_vanish : ∀ n : ℕ, n ≤ 48 → (UpperHalfPlane.qExpansion 1 G).coeff n = 0 := by
    intro n hn
    have hrel := qExpansion_24_of_period_one hperG G.holo' (ModularFormClass.bdd_at_infty G) (24 * n)
    have hdvd : 24 ∣ 24 * n := ⟨n, rfl⟩
    have hdiv : (24 * n) / 24 = n := Nat.mul_div_right n (by decide)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim, hdiv] at hrel
    rw [← hrel]
    exact hG24_vanish (24 * n) (by omega)
  have hord : (↑((12 * d) / 12) : ℕ∞) < (UpperHalfPlane.qExpansion 1 G).order := by
    have hdiv12 : (12 * d) / 12 = d := Nat.mul_div_right d (by decide)
    rw [hdiv12]
    have hle49 : ((49 : ℕ) : ℕ∞) ≤ (UpperHalfPlane.qExpansion 1 G).order :=
      PowerSeries.le_order (UpperHalfPlane.qExpansion 1 G) ((49 : ℕ) : ℕ∞) fun i hi ↦
        hG1_vanish i (by exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hi))
    exact lt_of_lt_of_le (by exact_mod_cast (show d < 49 by omega)) hle49
  have hG0 : G = 0 := ModularForm.sturm_bound_levelOne_nat hord
  have hnorm0 : ModularForm.norm 𝒮ℒ H = 0 := by
    ext τ
    exact congr($hG0 τ)
  have hcoe0 : (H : ℍ → ℂ) = 0 := (ModularForm.norm_eq_zero_iff 𝒮ℒ (f := H)).mp hnorm0
  exact DFunLike.coe_injective hcoe0

/-- Fast computable formula for `c1D k m` (`k ≥ 1`). -/
def c1DFast (k m : ℕ) : ℤ :=
  if m == 0 then 1
  else if (List.range m).any (fun n ↦ k * (n + 1) ^ 2 == m) then 2 else 0

private theorem c1D_eq_c1DFast {k : ℕ} (hk : 0 < k) (m : ℕ) :
    c1D k m = c1DFast k m := by
  unfold c1DFast
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [c1D_zero]
  · have hm_beq : (m == 0) = false := beq_false_of_ne hm0
    rw [hm_beq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [c1D_pos hk (Nat.pos_of_ne_zero hm0)]
    have hiff : (∃ n : ℕ, k * (n + 1) ^ 2 = m) ↔
        (List.range m).any (fun n ↦ k * (n + 1) ^ 2 == m) = true := by
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_, hn⟩, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
      have h2 : (n + 1) ^ 2 ≤ k * (n + 1) ^ 2 := Nat.le_mul_of_pos_left _ hk
      omega
    by_cases hex : ∃ n : ℕ, k * (n + 1) ^ 2 = m
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hex)).elim]
    · have hnot_true : ¬ ((List.range m).any (fun n ↦ k * (n + 1) ^ 2 == m) = true) :=
        fun h ↦ hex (hiff.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnot_true h).elim]

/-- Fast computable formula for `c2D k m` (`k ≥ 1`). -/
def c2DFast (k m : ℕ) : ℤ :=
  ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m, c1DFast k ab.1 * c1DFast k ab.2

private theorem c2D_eq_c2DFast {k : ℕ} (hk : 0 < k) (m : ℕ) :
    c2D k m = c2DFast k m := by
  have h1 := qExpansion_thetaSqScale_coeff hk m
  have heq : thetaSqScale (2 * k) = theta1D k * theta1D k := by
    ext z; simp [thetaSqScale, theta1D, sq]
  rw [heq, UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_theta1D hk)
    (analyticAt_cuspFunction_theta1D hk), PowerSeries.coeff_mul] at h1
  simp_rw [qExpansion_theta1D_coeff hk, c1D_eq_c1DFast hk] at h1
  have hcast : ((c2DFast k m : ℤ) : ℂ) = (c2D k m : ℂ) := by
    unfold c2DFast
    push_cast
    exact h1
  exact Int.cast_injective hcast.symm

/-- Formal `q`-series `∑_{m ≥ 0} c2DFast k m · X^m ∈ ℤ⟦X⟧` of `θ(2 k z)²`. -/
def psThSq (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (c2DFast k)

/-- Formal logarithmic `q`-derivative `q (d/dq) P = ∑_{n ≥ 0} n · P_n X^n ∈ ℤ⟦X⟧`. -/
def psQDeriv (P : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (n : ℤ) * P.coeff n

@[simp]
theorem coeff_psQDeriv (P : PowerSeries ℤ) (n : ℕ) :
    (psQDeriv P).coeff n = (n : ℤ) * P.coeff n :=
  PowerSeries.coeff_mk n _

theorem psQDeriv_eq_X_mul_derivative (P : PowerSeries ℤ) :
    psQDeriv P = PowerSeries.X * PowerSeries.derivative P := by
  ext n
  cases n with
  | zero => simp [coeff_psQDeriv]
  | succ m =>
    rw [coeff_psQDeriv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

def psU : PowerSeries ℤ := psThSq 2 * psThSq 2
def psM : PowerSeries ℤ := psThSq 2 * psThSq 6
def psV : PowerSeries ℤ := psThSq 6 * psThSq 6
def psF24_mul4 : PowerSeries ℤ := psThSq 1 * psThSq 6 - psThSq 2 * psThSq 3
def psW6 : PowerSeries ℤ := psV * psQDeriv psU - psU * psQDeriv psV

private abbrev Vec49 := { arr : Array ℤ // arr.size = 49 }

private def vec49Get (v : Vec49) (i : Fin 49) : ℤ :=
  v.1[i.1]'(by rw [v.2]; exact i.2)

private def vec49OfFn (f : Fin 49 → ℤ) : Vec49 :=
  ⟨Array.ofFn f, by simp⟩

@[simp]
private theorem vec49Get_ofFn (f : Fin 49 → ℤ) (i : Fin 49) :
    vec49Get (vec49OfFn f) i = f i := by
  simp [vec49Get, vec49OfFn]

private def vec49Add (a b : Vec49) : Vec49 :=
  vec49OfFn fun i ↦ vec49Get a i + vec49Get b i

private def vec49Sub (a b : Vec49) : Vec49 :=
  vec49OfFn fun i ↦ vec49Get a i - vec49Get b i

private def vec49Smul (c : ℤ) (a : Vec49) : Vec49 :=
  vec49OfFn fun i ↦ c * vec49Get a i

private def vec49QDeriv (a : Vec49) : Vec49 :=
  vec49OfFn fun i ↦ (i.1 : ℤ) * vec49Get a i

private def vec49Mul (a b : Vec49) : Vec49 :=
  vec49OfFn fun i ↦
    (List.range (i.1 + 1)).foldl
      (fun acc j ↦ acc + a.1.getD j 0 * b.1.getD (i.1 - j) 0) 0

private def matches49 (v : Vec49) (P : PowerSeries ℤ) : Prop :=
  ∀ i : Fin 49, vec49Get v i = P.coeff i.1

private theorem matches49_add {va vb : Vec49} {A B : PowerSeries ℤ}
    (ha : matches49 va A) (hb : matches49 vb B) :
    matches49 (vec49Add va vb) (A + B) := fun i ↦ by
  simp [vec49Add, ha i, hb i]

private theorem matches49_sub {va vb : Vec49} {A B : PowerSeries ℤ}
    (ha : matches49 va A) (hb : matches49 vb B) :
    matches49 (vec49Sub va vb) (A - B) := fun i ↦ by
  simp [vec49Sub, ha i, hb i]

private theorem matches49_smul (c : ℤ) {va : Vec49} {A : PowerSeries ℤ}
    (ha : matches49 va A) :
    matches49 (vec49Smul c va) (c • A) := fun i ↦ by
  simp [vec49Smul, ha i]

private theorem matches49_qDeriv {va : Vec49} {A : PowerSeries ℤ}
    (ha : matches49 va A) :
    matches49 (vec49QDeriv va) (psQDeriv A) := fun i ↦ by
  simp [vec49QDeriv, ha i]

private theorem list_foldl_add_eq_finset_sum (m : ℕ) (f : ℕ → ℤ) :
    (List.range m).foldl (fun acc j ↦ acc + f j) 0 = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

private theorem matches49_mul {va vb : Vec49} {A B : PowerSeries ℤ}
    (ha : matches49 va A) (hb : matches49 vb B) :
    matches49 (vec49Mul va vb) (A * B) := fun i ↦ by
  simp only [vec49Mul, vec49Get_ofFn, list_foldl_add_eq_finset_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hj49 : j < 49 := by omega
  have hk49 : i.1 - j < 49 := by omega
  have hga : va.1.getD j 0 = vec49Get va ⟨j, hj49⟩ := by
    simp [Array.getD, va.2, hj49, vec49Get]
  have hgb : vb.1.getD (i.1 - j) 0 = vec49Get vb ⟨i.1 - j, hk49⟩ := by
    simp [Array.getD, vb.2, hk49, vec49Get]
  rw [hga, hgb, ha ⟨j, hj49⟩, hb ⟨i.1 - j, hk49⟩]

private def vecTh1 (k : ℕ) : Vec49 := vec49OfFn fun i ↦ c1DFast k i.1
private def vecThSq (k : ℕ) : Vec49 := vec49Mul (vecTh1 k) (vecTh1 k)

private theorem matches49_vecThSq (k : ℕ) : matches49 (vecThSq k) (psThSq k) := by
  have h1 : matches49 (vecTh1 k) (PowerSeries.mk (c1DFast k)) := fun i ↦ by
    simp [vecTh1]
  have h2 := matches49_mul h1 h1
  intro i
  change vec49Get (vec49Mul (vecTh1 k) (vecTh1 k)) i = (psThSq k).coeff i.1
  rw [h2 i, PowerSeries.coeff_mul]
  simp [psThSq, c2DFast]

private def vecWronskianDiff : Vec49 :=
  let t1 := vecThSq 1
  let t2 := vecThSq 2
  let t3 := vecThSq 3
  let t6 := vecThSq 6
  let u := vec49Mul t2 t2
  let m := vec49Mul t2 t6
  let v := vec49Mul t6 t6
  let f4 := vec49Sub (vec49Mul t1 t6) (vec49Mul t2 t3)
  let w6 := vec49Sub (vec49Mul v (vec49QDeriv u)) (vec49Mul u (vec49QDeriv v))
  let lhs := vec49Mul w6 w6
  let m3 := vec49Mul m (vec49Mul m m)
  let lin := vec49Sub (vec49Add u (vec49Smul 2 m)) (vec49Smul 3 v)
  let rhs := vec49Mul (vec49Mul f4 f4) (vec49Mul m3 lin)
  vec49Sub lhs rhs

private theorem vecWronskianDiff_zero :
    (List.finRange 49).all (fun i ↦ vec49Get vecWronskianDiff i == 0) = true := by
  decide +kernel

private theorem psWronskianDiff_coeff_le_48 (n : ℕ) (hn : n ≤ 48) :
    (psW6 ^ 2 - (psF24_mul4 ^ 2) * (psM ^ 3) * (psU + 2 • psM - 3 • psV)).coeff n = 0 := by
  have ht1 := matches49_vecThSq 1
  have ht2 := matches49_vecThSq 2
  have ht3 := matches49_vecThSq 3
  have ht6 := matches49_vecThSq 6
  have hu : matches49 (vec49Mul (vecThSq 2) (vecThSq 2)) psU := matches49_mul ht2 ht2
  have hm : matches49 (vec49Mul (vecThSq 2) (vecThSq 6)) psM := matches49_mul ht2 ht6
  have hv : matches49 (vec49Mul (vecThSq 6) (vecThSq 6)) psV := matches49_mul ht6 ht6
  have hf4 : matches49 (vec49Sub (vec49Mul (vecThSq 1) (vecThSq 6))
      (vec49Mul (vecThSq 2) (vecThSq 3))) psF24_mul4 :=
    matches49_sub (matches49_mul ht1 ht6) (matches49_mul ht2 ht3)
  have hw6 : matches49 _ psW6 := matches49_sub (matches49_mul hv (matches49_qDeriv hu))
    (matches49_mul hu (matches49_qDeriv hv))
  have hlhs := matches49_mul hw6 hw6
  rw [← sq] at hlhs
  have hm3 := matches49_mul hm (matches49_mul hm hm)
  rw [show psM * (psM * psM) = psM ^ 3 by ring] at hm3
  have hlin := matches49_sub (matches49_add hu (matches49_smul 2 hm)) (matches49_smul 3 hv)
  have hf4_sq := matches49_mul hf4 hf4
  rw [← sq] at hf4_sq
  have hrhs := matches49_mul hf4_sq (matches49_mul hm3 hlin)
  rw [← mul_assoc] at hrhs
  have hdiff := matches49_sub hlhs hrhs
  let idx : Fin 49 := ⟨n, by omega⟩
  have hall := List.all_eq_true.mp vecWronskianDiff_zero idx (List.mem_finRange idx)
  have h0 : vec49Get vecWronskianDiff idx = 0 := beq_iff_eq.mp hall
  have hm_eq := hdiff idx
  exact hm_eq.symm.trans h0

private theorem one_mem_strictPeriods_24 : (1 : ℝ) ∈ (gamma0GL 24).strictPeriods := by
  have hw : (gamma0GL 24).strictWidthInfty = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma0 24
  rw [← hw]
  exact Subgroup.strictWidthInfty_mem_strictPeriods (gamma0GL 24)

private theorem analyticAt_cuspFunction_mod24 {k : ℤ} (G : ModularForm (gamma0GL 24) k) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (G : ℍ → ℂ)) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero G zero_lt_one one_mem_strictPeriods_24

private theorem qExpansion_psThSq_map {k : ℕ} (hk : 0 < k) :
    UpperHalfPlane.qExpansion 1 (thetaSqScale (2 * k)) =
      PowerSeries.map (Int.castRingHom ℂ) (psThSq k) := by
  ext n
  rw [qExpansion_thetaSqScale_coeff hk n, PowerSeries.coeff_map, c2D_eq_c2DFast hk n,
    psThSq, PowerSeries.coeff_mk]
  simp

private theorem qExpansion_thetaSqPair24 {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hd₁ : (4 * (k₁ : ℤ)) ∣ 24) (hd₂ : (4 * (k₂ : ℤ)) ∣ 24) :
    UpperHalfPlane.qExpansion 1
        ((thetaSqPairModularForm24 k₁ k₂ hk₁ hk₂ hd₁ hd₂ : ModularForm (gamma0GL 24) 2) : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (psThSq k₁ * psThSq k₂) := by
  have han1 := analyticAt_cuspFunction_thetaSqScale hk₁
  have han2 := analyticAt_cuspFunction_thetaSqScale hk₂
  have hcoe :
      ((thetaSqPairModularForm24 k₁ k₂ hk₁ hk₂ hd₁ hd₂ : ModularForm (gamma0GL 24) 2) : ℍ → ℂ) =
        thetaSqScale (2 * k₁) * thetaSqScale (2 * k₂) := rfl
  rw [hcoe, UpperHalfPlane.qExpansion_mul han1 han2, qExpansion_psThSq_map hk₁,
    qExpansion_psThSq_map hk₂, map_mul]

private theorem qExpansion_W6_mod24 :
    UpperHalfPlane.qExpansion 1 (W6_mod24 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) psW6 := by
  have hcusp24 : Fact (IsCusp OnePoint.infty (gamma0GL 24)) :=
    ⟨(gamma0GL 24).isCusp_of_mem_strictPeriods zero_lt_one one_mem_strictPeriods_24⟩
  have hperU : Function.Periodic ((U_mod24 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex U_mod24 one_mem_strictPeriods_24
  have hperV : Function.Periodic ((V_mod24 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex V_mod24 one_mem_strictPeriods_24
  have hanU := analyticAt_cuspFunction_mod24 U_mod24
  have hanV := analyticAt_cuspFunction_mod24 V_mod24
  have hanDU :
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
        (Derivative.normalizedDerivOfComplex (U_mod24 : ℍ → ℂ))) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one
      (periodic_normalizedDerivOfComplex hperU)
      (Derivative.normalizedDerivOfComplex_mdifferentiable U_mod24.holo')
      (Derivative.isBoundedAtImInfty_normalizedDerivOfComplex U_mod24.holo'
        (ModularFormClass.bdd_at_infty U_mod24))
  have hanDV :
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
        (Derivative.normalizedDerivOfComplex (V_mod24 : ℍ → ℂ))) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one
      (periodic_normalizedDerivOfComplex hperV)
      (Derivative.normalizedDerivOfComplex_mdifferentiable V_mod24.holo')
      (Derivative.isBoundedAtImInfty_normalizedDerivOfComplex V_mod24.holo'
        (ModularFormClass.bdd_at_infty V_mod24))
  have hqU : UpperHalfPlane.qExpansion 1 (U_mod24 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) psU :=
    qExpansion_thetaSqPair24 (by decide) (by decide) (by decide) (by decide)
  have hqV : UpperHalfPlane.qExpansion 1 (V_mod24 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) psV :=
    qExpansion_thetaSqPair24 (by decide) (by decide) (by decide) (by decide)
  have hqDU :
      UpperHalfPlane.qExpansion 1 (Derivative.normalizedDerivOfComplex (U_mod24 : ℍ → ℂ)) =
        PowerSeries.map (Int.castRingHom ℂ) (psQDeriv psU) := by
    ext n
    rw [qExpansion_normalizedDerivOfComplex_coeff hperU U_mod24.holo'
      (ModularFormClass.bdd_at_infty U_mod24) n, hqU, PowerSeries.coeff_map,
      PowerSeries.coeff_map, coeff_psQDeriv]
    simp
  have hqDV :
      UpperHalfPlane.qExpansion 1 (Derivative.normalizedDerivOfComplex (V_mod24 : ℍ → ℂ)) =
        PowerSeries.map (Int.castRingHom ℂ) (psQDeriv psV) := by
    ext n
    rw [qExpansion_normalizedDerivOfComplex_coeff hperV V_mod24.holo'
      (ModularFormClass.bdd_at_infty V_mod24) n, hqV, PowerSeries.coeff_map,
      PowerSeries.coeff_map, coeff_psQDeriv]
    simp
  have hfn :
      (W6_mod24 : ℍ → ℂ) =
        (V_mod24 : ℍ → ℂ) * Derivative.normalizedDerivOfComplex (U_mod24 : ℍ → ℂ) -
          (U_mod24 : ℍ → ℂ) * Derivative.normalizedDerivOfComplex (V_mod24 : ℍ → ℂ) := by
    ext z; exact W6_mod24_apply z
  have han1 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((V_mod24 : ℍ → ℂ) * Derivative.normalizedDerivOfComplex (U_mod24 : ℍ → ℂ))) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hanV.continuousAt hanDU.continuousAt]
    exact hanV.mul hanDU
  have han2 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((U_mod24 : ℍ → ℂ) * Derivative.normalizedDerivOfComplex (V_mod24 : ℍ → ℂ))) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hanU.continuousAt hanDV.continuousAt]
    exact hanU.mul hanDV
  rw [hfn, UpperHalfPlane.qExpansion_sub han1 han2,
    UpperHalfPlane.qExpansion_mul hanV hanDU,
    UpperHalfPlane.qExpansion_mul hanU hanDV,
    hqV, hqDU, hqU, hqDV]
  simp only [psW6, map_sub, map_mul]

private theorem psF24_mul4_coeff (n : ℕ) :
    psF24_mul4.coeff n = 4 * x024An n := by
  have han1 := analyticAt_cuspFunction_thetaSqScale (k := 1) (by decide)
  have han2 := analyticAt_cuspFunction_thetaSqScale (k := 2) (by decide)
  have han3 := analyticAt_cuspFunction_thetaSqScale (k := 3) (by decide)
  have han6 := analyticAt_cuspFunction_thetaSqScale (k := 6) (by decide)
  have han16 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale 2 * thetaSqScale 12)) 0 := by
    change AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale (2 * 1) * thetaSqScale (2 * 6))) 0
    rw [UpperHalfPlane.cuspFunction_mul han1.continuousAt han6.continuousAt]
    exact han1.mul han6
  have han23 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale 4 * thetaSqScale 6)) 0 := by
    change AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (thetaSqScale (2 * 2) * thetaSqScale (2 * 3))) 0
    rw [UpperHalfPlane.cuspFunction_mul han2.continuousAt han3.continuousAt]
    exact han2.mul han3
  have hfn :
      (4 : ℂ) • (x024CuspForm : ℍ → ℂ) =
        thetaSqScale (2 * 1) * thetaSqScale (2 * 6) -
          thetaSqScale (2 * 2) * thetaSqScale (2 * 3) := by
    ext z
    change (4 : ℂ) * x024CuspFormFn z = _
    dsimp [x024CuspFormFn]
    ring
  have hq :
      UpperHalfPlane.qExpansion 1 ((4 : ℂ) • (x024CuspForm : ℍ → ℂ)) =
        PowerSeries.map (Int.castRingHom ℂ) psF24_mul4 := by
    rw [hfn, UpperHalfPlane.qExpansion_sub han16 han23,
      UpperHalfPlane.qExpansion_mul han1 han6,
      UpperHalfPlane.qExpansion_mul han2 han3,
      qExpansion_psThSq_map (by decide), qExpansion_psThSq_map (by decide),
      qExpansion_psThSq_map (by decide), qExpansion_psThSq_map (by decide)]
    simp only [psF24_mul4, map_sub, map_mul]
  have hanF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (x024CuspForm : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_mod24 (CuspForm.toModularFormₗ x024CuspForm)
  have hcoeff := congrArg (PowerSeries.coeff n) hq
  rw [UpperHalfPlane.qExpansion_smul hanF, PowerSeries.coeff_smul,
    qExpansion_x024CuspForm_coeff n, PowerSeries.coeff_map, smul_eq_mul] at hcoeff
  exact Int.cast_injective (α := ℂ) (by push_cast; exact hcoeff.symm)

private def H12_mod24 : ModularForm (gamma0GL 24) 12 :=
  let W6_sq : ModularForm (gamma0GL 24) 12 :=
    ModularForm.mcast (by decide) (W6_mod24.mul W6_mod24)
  let M_cube : ModularForm (gamma0GL 24) 6 :=
    ModularForm.mcast (by decide) (M_mod24.mul (M_mod24.mul M_mod24))
  let Lin2 : ModularForm (gamma0GL 24) 2 :=
    U_mod24 + (2 : ℂ) • M_mod24 - (3 : ℂ) • V_mod24
  let Rhs12 : ModularForm (gamma0GL 24) 12 :=
    ModularForm.mcast (by decide) (((16 : ℂ) • F4_mod24).mul (M_cube.mul Lin2))
  W6_sq - Rhs12

private theorem qExpansion_H12_mod24 :
    UpperHalfPlane.qExpansion 1 (H12_mod24 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (psW6 ^ 2 - (psF24_mul4 ^ 2) * (psM ^ 3) * (psU + 2 • psM - 3 • psV)) := by
  let W6_sq : ModularForm (gamma0GL 24) 12 :=
    ModularForm.mcast (by decide) (W6_mod24.mul W6_mod24)
  let M_cube : ModularForm (gamma0GL 24) 6 :=
    ModularForm.mcast (by decide) (M_mod24.mul (M_mod24.mul M_mod24))
  let Lin2 : ModularForm (gamma0GL 24) 2 :=
    U_mod24 + (2 : ℂ) • M_mod24 - (3 : ℂ) • V_mod24
  let Rhs12 : ModularForm (gamma0GL 24) 12 :=
    ModularForm.mcast (by decide) (((16 : ℂ) • F4_mod24).mul (M_cube.mul Lin2))
  have hanW6 := analyticAt_cuspFunction_mod24 W6_mod24
  have hanW6_sq : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (W6_sq : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_mod24 W6_sq
  have hanRhs : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (Rhs12 : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_mod24 Rhs12
  have han16F4 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      (((16 : ℂ) • F4_mod24 : ModularForm (gamma0GL 24) 4) : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_mod24 ((16 : ℂ) • F4_mod24)
  have hanF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (x024CuspForm : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_mod24 (CuspForm.toModularFormₗ x024CuspForm)
  have hanFF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((x024CuspForm : ℍ → ℂ) * (x024CuspForm : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_mod24 F4_mod24
  have hanM := analyticAt_cuspFunction_mod24 M_mod24
  have hanMM : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((M_mod24 : ℍ → ℂ) * (M_mod24 : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_mod24 (M_mod24.mul M_mod24)
  have hanMcube : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (M_cube : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_mod24 M_cube
  have hanLin : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (Lin2 : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_mod24 Lin2
  have hanMLin : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((M_cube : ℍ → ℂ) * (Lin2 : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_mod24 (M_cube.mul Lin2)
  have hanU := analyticAt_cuspFunction_mod24 U_mod24
  have han2M : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((2 : ℂ) • (M_mod24 : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_mod24 ((2 : ℂ) • M_mod24)
  have hanU2M : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((U_mod24 : ℍ → ℂ) + (2 : ℂ) • (M_mod24 : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_mod24 (U_mod24 + (2 : ℂ) • M_mod24)
  have han3V : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((3 : ℂ) • (V_mod24 : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_mod24 ((3 : ℂ) • V_mod24)
  have hanV := analyticAt_cuspFunction_mod24 V_mod24
  have hqM : UpperHalfPlane.qExpansion 1 (M_mod24 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) psM :=
    qExpansion_thetaSqPair24 (by decide) (by decide) (by decide) (by decide)
  have hqU : UpperHalfPlane.qExpansion 1 (U_mod24 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) psU :=
    qExpansion_thetaSqPair24 (by decide) (by decide) (by decide) (by decide)
  have hqV : UpperHalfPlane.qExpansion 1 (V_mod24 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) psV :=
    qExpansion_thetaSqPair24 (by decide) (by decide) (by decide) (by decide)
  have hqW6_sq :
      UpperHalfPlane.qExpansion 1 (W6_sq : ℍ → ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (psW6 ^ 2) := by
    change UpperHalfPlane.qExpansion 1 ((W6_mod24 : ℍ → ℂ) * (W6_mod24 : ℍ → ℂ)) = _
    rw [UpperHalfPlane.qExpansion_mul hanW6 hanW6, qExpansion_W6_mod24, sq, map_mul]
  have hq16F4 :
      UpperHalfPlane.qExpansion 1 (((16 : ℂ) • F4_mod24 : ModularForm (gamma0GL 24) 4) : ℍ → ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (psF24_mul4 ^ 2) := by
    have hcoe16 :
        (((16 : ℂ) • F4_mod24 : ModularForm (gamma0GL 24) 4) : ℍ → ℂ) =
          (16 : ℂ) • ((x024CuspForm : ℍ → ℂ) * (x024CuspForm : ℍ → ℂ)) := rfl
    rw [hcoe16, UpperHalfPlane.qExpansion_smul hanFF, UpperHalfPlane.qExpansion_mul hanF hanF,
      sq, map_mul]
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [qExpansion_x024CuspForm_coeff ab.1, qExpansion_x024CuspForm_coeff ab.2,
      PowerSeries.coeff_map, PowerSeries.coeff_map,
      psF24_mul4_coeff ab.1, psF24_mul4_coeff ab.2]
    simp only [Int.coe_castRingHom]
    push_cast; ring
  have hqMcube :
      UpperHalfPlane.qExpansion 1 (M_cube : ℍ → ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (psM ^ 3) := by
    change UpperHalfPlane.qExpansion 1
      ((M_mod24 : ℍ → ℂ) * ((M_mod24 : ℍ → ℂ) * (M_mod24 : ℍ → ℂ))) = _
    rw [UpperHalfPlane.qExpansion_mul hanM hanMM,
      UpperHalfPlane.qExpansion_mul hanM hanM, hqM,
      show psM ^ 3 = psM * (psM * psM) by ring, map_mul, map_mul]
  have hqLin :
      UpperHalfPlane.qExpansion 1 (Lin2 : ℍ → ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (psU + 2 • psM - 3 • psV) := by
    change UpperHalfPlane.qExpansion 1
      (((U_mod24 : ℍ → ℂ) + (2 : ℂ) • (M_mod24 : ℍ → ℂ)) - (3 : ℂ) • (V_mod24 : ℍ → ℂ)) = _
    rw [UpperHalfPlane.qExpansion_sub hanU2M han3V,
      UpperHalfPlane.qExpansion_add hanU han2M,
      UpperHalfPlane.qExpansion_smul hanM,
      UpperHalfPlane.qExpansion_smul hanV, hqU, hqM, hqV]
    ext n
    rw [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
      PowerSeries.coeff_map, map_sub, map_add, map_nsmul, map_nsmul]
    simp only [Int.coe_castRingHom, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hqRhs :
      UpperHalfPlane.qExpansion 1 (Rhs12 : ℍ → ℂ) =
        PowerSeries.map (Int.castRingHom ℂ)
          ((psF24_mul4 ^ 2) * (psM ^ 3) * (psU + 2 • psM - 3 • psV)) := by
    change UpperHalfPlane.qExpansion 1
      ((((16 : ℂ) • F4_mod24 : ModularForm (gamma0GL 24) 4) : ℍ → ℂ) *
        ((M_cube : ℍ → ℂ) * (Lin2 : ℍ → ℂ))) = _
    rw [UpperHalfPlane.qExpansion_mul han16F4 hanMLin,
      UpperHalfPlane.qExpansion_mul hanMcube hanLin,
      hq16F4, hqMcube, hqLin, ← mul_assoc, map_mul, map_mul]
  change UpperHalfPlane.qExpansion 1 ((W6_sq : ℍ → ℂ) - (Rhs12 : ℍ → ℂ)) = _
  rw [UpperHalfPlane.qExpansion_sub hanW6_sq hanRhs, hqW6_sq, hqRhs, map_sub]

private theorem H12_mod24_eq_zero : H12_mod24 = 0 := by
  refine sturm_gamma0_24_weight_12 H12_mod24 fun n hn ↦ ?_
  rw [qExpansion_H12_mod24, PowerSeries.coeff_map, psWronskianDiff_coeff_le_48 n hn]
  simp

/-- **Exact Weight-`12` Wronskian Differential Equation on `ℍ`**:
For every `z ∈ ℍ`,
`(W6_mod24 z)² = 16 · (x024CuspForm z)² · (M_mod24 z)³ · (U_mod24 z + 2 · M_mod24 z - 3 · V_mod24 z)`. -/
theorem W6_mod24_sq_eq (z : ℍ) :
    (W6_mod24 z) ^ 2 =
      16 * (x024CuspForm z) ^ 2 * (M_mod24 z) ^ 3 *
        (U_mod24 z + 2 * M_mod24 z - 3 * V_mod24 z) := by
  have hz : (H12_mod24 : ℍ → ℂ) z = 0 := by rw [H12_mod24_eq_zero]; rfl
  change (W6_mod24 z * W6_mod24 z) -
    (16 * (x024CuspForm z * x024CuspForm z)) *
      ((M_mod24 z * (M_mod24 z * M_mod24 z)) *
        (U_mod24 z + 2 * M_mod24 z - 3 * V_mod24 z)) = 0 at hz
  linear_combination hz

/-- **Exact All-Degrees Formal `q`-Series Wronskian Identity in `PowerSeries ℤ`**:
`psW6 ^ 2 = (psF24_mul4 ^ 2) * (psM ^ 3) * (psU + 2 • psM - 3 • psV)` across ALL degrees `n ≥ 0`. -/
theorem psW6_sq_eq :
    psW6 ^ 2 = (psF24_mul4 ^ 2) * (psM ^ 3) * (psU + 2 • psM - 3 • psV) := by
  have hq0 : UpperHalfPlane.qExpansion 1 (H12_mod24 : ℍ → ℂ) = 0 := by
    rw [H12_mod24_eq_zero]
    change UpperHalfPlane.qExpansion 1 (0 : ℍ → ℂ) = 0
    exact UpperHalfPlane.qExpansion_zero (1 : ℝ)
  rw [qExpansion_H12_mod24] at hq0
  ext n
  have hn := congrArg (PowerSeries.coeff n) hq0
  rw [PowerSeries.coeff_map, map_zero] at hn
  have hdiff :
      (psW6 ^ 2 - (psF24_mul4 ^ 2) * (psM ^ 3) * (psU + 2 • psM - 3 • psV)).coeff n = 0 :=
    Int.cast_injective (by simpa using hn)
  rw [map_sub, sub_eq_zero] at hdiff
  exact hdiff

end Gamma024SturmAndWronskianODE

/-! ## Section 3: Formal Power-Series Cartier–Frobenius Mod-`p` Congruence & Euler-Product Match -/

section CartierFrobeniusModP

/-- Shifted integer `q`-series `(psThSq 2 - psThSq 6) / X² = 4 + O(X²)` in `PowerSeries ℤ`. -/
def psDenomInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ c2DFast 2 (n + 2) - c2DFast 6 (n + 2)

theorem psThSq_two_sub_six_eq :
    psThSq 2 - psThSq 6 = (PowerSeries.X : PowerSeries ℤ) ^ 2 * psDenomInt := by
  ext n
  cases n with
  | zero =>
    have h1 : (psThSq 2).coeff 0 = 1 := by rw [psThSq, PowerSeries.coeff_mk]; decide
    have h2 : (psThSq 6).coeff 0 = 1 := by rw [psThSq, PowerSeries.coeff_mk]; decide
    have hr : ((PowerSeries.X : PowerSeries ℤ) ^ 2 * psDenomInt).coeff 0 = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]
    rw [map_sub, h1, h2, sub_self, hr]
  | succ m =>
    cases m with
    | zero =>
      have h1 : (psThSq 2).coeff 1 = 0 := by rw [psThSq, PowerSeries.coeff_mk]; decide
      have h2 : (psThSq 6).coeff 1 = 0 := by rw [psThSq, PowerSeries.coeff_mk]; decide
      have hr : ((PowerSeries.X : PowerSeries ℤ) ^ 2 * psDenomInt).coeff 1 = 0 := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      rw [map_sub, h1, h2, sub_self, hr]
    | succ k =>
      have hr :
          ((PowerSeries.X : PowerSeries ℤ) ^ 2 * psDenomInt).coeff (k + 2) =
            psDenomInt.coeff k := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      rw [hr, map_sub, psThSq, psThSq, psDenomInt, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]

theorem constantCoeff_psDenomInt : PowerSeries.constantCoeff psDenomInt = 4 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, psDenomInt, PowerSeries.coeff_mk]
  decide

/-- Shifted integer `q`-series `R_int = ∑_{n ≥ 0} x024An(n + 1) X^n = 1 + O(X²)` in `PowerSeries ℤ`. -/
def psF24ShiftInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ x024An (n + 1)

theorem psF24_mul4_eq_four_X_mul_shift :
    psF24_mul4 = 4 * ((PowerSeries.X : PowerSeries ℤ) * psF24ShiftInt) := by
  have h4 : (4 : PowerSeries ℤ) = PowerSeries.C (4 : ℤ) := (map_ofNat PowerSeries.C 4).symm
  rw [h4]
  ext n
  cases n with
  | zero =>
    rw [psF24_mul4_coeff 0, x024An_zero, mul_zero, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ m =>
    rw [psF24_mul4_coeff (m + 1), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      psF24ShiftInt, PowerSeries.coeff_mk]

/-- In characteristic `p` (`[Fact p.Prime]`), the `p`-th power of any formal power series
`Y ∈ (ZMod p)⟦X⟧` has vanishing coefficients in degrees `1 ≤ j ≤ p - 1`. -/
private theorem coeff_pow_prime_eq_zero_of_lt {p : ℕ} [hp : Fact p.Prime]
    (Y : PowerSeries (ZMod p)) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) :
    (Y ^ p).coeff j = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  have hderiv0 : PowerSeries.derivative (Y ^ p) = 0 := by
    rw [PowerSeries.derivative_pow]
    have hp0 : (p : PowerSeries (ZMod p)) = 0 := by
      rw [← map_natCast PowerSeries.C p, CharP.cast_eq_zero (ZMod p) p, map_zero]
    rw [hp0, zero_mul, zero_mul]
  have hc := congrArg (PowerSeries.coeff i) hderiv0
  rw [PowerSeries.coeff_derivative, map_zero] at hc
  have hi_ne : ((i : ZMod p) + 1) ≠ 0 := by
    have hcast : ((i : ZMod p) + 1) = ((i + 1 : ℕ) : ZMod p) := by push_cast; rfl
    rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  exact (mul_eq_zero.mp hc).resolve_right hi_ne

private theorem reflect_one_X_add_C {R : Type*} [CommRing R] (c : R) :
    (Polynomial.X + Polynomial.C c).natDegree ≤ 1 ∧
      Polynomial.reflect 1 (Polynomial.X + Polynomial.C c) = 1 + Polynomial.C c * Polynomial.X := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans
    (max_le Polynomial.natDegree_X_le (by simp)), ?_⟩
  ext k
  rw [Polynomial.coeff_reflect]
  match k with
  | 0 => simp [Polynomial.revAt_le (by decide : 0 ≤ 1)]
  | 1 => simp [Polynomial.revAt_le (by decide : 1 ≤ 1), Polynomial.coeff_one]
  | k + 2 =>
    rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < k + 2)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Polynomial reversal identity for `P₀ = (T + 2)(T - 1)(T - 2)` and `P_rev = (1 + 2T)(1 - T)(1 - 2T)`:
for every `m : ℕ`, `((P_rev ^ m).coeff m) = ((P₀ ^ m).coeff (2 * m))`. -/
private theorem hasseCubic_reverse_pow_coeff {R : Type*} [CommRing R] (m : ℕ) :
    let P₀ : Polynomial R :=
      (Polynomial.X + Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 2)
    let P_rev : Polynomial R :=
      (1 + Polynomial.C 2 * Polynomial.X) * (1 - Polynomial.X) *
        (1 - Polynomial.C 2 * Polynomial.X)
    (P_rev ^ m).coeff m = (P₀ ^ m).coeff (2 * m) := by
  intro P₀ P_rev
  obtain ⟨hd1, hr1⟩ := reflect_one_X_add_C (2 : R)
  obtain ⟨hd2, hr2⟩ := reflect_one_X_add_C (-1 : R)
  obtain ⟨hd3, hr3⟩ := reflect_one_X_add_C (-2 : R)
  have hf2 : Polynomial.X - Polynomial.C (1 : R) = Polynomial.X + Polynomial.C (-1 : R) := by
    rw [map_neg, sub_eq_add_neg]
  have hf3 : Polynomial.X - Polynomial.C (2 : R) = Polynomial.X + Polynomial.C (-2 : R) := by
    rw [map_neg, sub_eq_add_neg]
  have hd12 : ((Polynomial.X + Polynomial.C (2 : R)) * (Polynomial.X - Polynomial.C 1)).natDegree ≤ 2 := by
    rw [hf2]; exact Polynomial.natDegree_mul_le.trans (add_le_add hd1 hd2)
  have hdeg₀ : P₀.natDegree ≤ 3 := by
    dsimp [P₀]; rw [hf3]; exact Polynomial.natDegree_mul_le.trans (add_le_add hd12 hd3)
  have hrefl1 : Polynomial.reflect 3 P₀ = P_rev := by
    dsimp [P₀]
    rw [show (3 : ℕ) = 2 + 1 from rfl,
      Polynomial.reflect_mul _ _ hd12 (by rw [hf3]; exact hd3),
      show (2 : ℕ) = 1 + 1 from rfl,
      Polynomial.reflect_mul _ _ hd1 (by rw [hf2]; exact hd2),
      hf2, hf3, hr1, hr2, hr3]
    dsimp [P_rev]
    simp only [map_neg, map_one, one_mul, neg_mul, sub_eq_add_neg]
  have hrefl_pow : ∀ n : ℕ, (P₀ ^ n).natDegree ≤ 3 * n ∧
      Polynomial.reflect (3 * n) (P₀ ^ n) = P_rev ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨hdn, hrn⟩ := ih
      refine ⟨?_, ?_⟩
      · calc (P₀ ^ (n + 1)).natDegree = (P₀ ^ n * P₀).natDegree := by rw [pow_succ]
          _ ≤ (P₀ ^ n).natDegree + P₀.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 3 * n + 3 := add_le_add hdn hdeg₀
          _ = 3 * (n + 1) := by ring
      · rw [pow_succ, pow_succ, show 3 * (n + 1) = 3 * n + 3 by ring,
          Polynomial.reflect_mul (P₀ ^ n) P₀ hdn hdeg₀, hrn, hrefl1]
  rw [← (hrefl_pow m).2, Polynomial.coeff_reflect,
    Polynomial.revAt_le (by omega : m ≤ 3 * m)]
  congr 1
  omega

/-- **Cartier–Frobenius Formal Power-Series Congruence `(x024An p : ZMod p) = H_p`**
for every prime `p ≥ 5`:
In `(ZMod p)[X]`, the `p`-th Fourier coefficient `x024An p` of `f₂₄ ∈ S₂(Γ₀(24))` agrees modulo `p`
with the Hasse coefficient `(((X + 2)(X - 1)(X - 2))^((p - 1) / 2)).coeff (p - 1)`. -/
theorem x024An_mod_p_eq_hasseCoeff {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (x024An p : ZMod p) =
      (((Polynomial.X + Polynomial.C (2 : ZMod p)) *
        (Polynomial.X - Polynomial.C (1 : ZMod p)) *
        (Polynomial.X - Polynomial.C (2 : ZMod p))) ^ ((p - 1) / 2)).coeff (p - 1) := by
  have hp_odd : p % 2 = 1 := hp.1.eq_two_or_odd.resolve_left (by omega)
  let m : ℕ := (p - 1) / 2
  have hm_eq : 2 * m = p - 1 := by omega
  have hp_eq : 2 * m + 1 = p := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2_ne h2_ne
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod p) := PowerSeries.map (Int.castRingHom (ZMod p))
  let A : PowerSeries (ZMod p) := φ (psThSq 2)
  let B : PowerSeries (ZMod p) := φ (psThSq 6)
  let Dp : PowerSeries (ZMod p) := φ psDenomInt
  let R : PowerSeries (ZMod p) := φ psF24ShiftInt
  let Xv : PowerSeries (ZMod p) := PowerSeries.X
  let inv2 : PowerSeries (ZMod p) := PowerSeries.C (2 : ZMod p)⁻¹
  let inv4 : PowerSeries (ZMod p) := PowerSeries.C (4 : ZMod p)⁻¹
  have h2_inv : (2 : PowerSeries (ZMod p)) * inv2 = 1 := by
    dsimp [inv2]
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, mul_inv_cancel₀ h2_ne, map_one]
  have h4_inv : (4 : PowerSeries (ZMod p)) * inv4 = 1 := by
    dsimp [inv4]
    rw [← map_ofNat PowerSeries.C 4, ← map_mul, mul_inv_cancel₀ h4_ne, map_one]
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [A, φ]
    rw [psThSq, PowerSeries.coeff_mk]
    have : c2DFast 2 0 = 1 := by decide
    rw [this]; simp
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [B, φ]
    rw [psThSq, PowerSeries.coeff_mk]
    have : c2DFast 6 0 = 1 := by decide
    rw [this]; simp
  have hDp0_val : PowerSeries.constantCoeff Dp = 4 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [Dp, φ]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_psDenomInt]
    simp
  have hDp0 : PowerSeries.constantCoeff Dp ≠ 0 := by rw [hDp0_val]; exact h4_ne
  have hR0 : PowerSeries.constantCoeff R = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [R, φ]
    rw [psF24ShiftInt, PowerSeries.coeff_mk, x024An_one]
    simp
  have hR0_ne : PowerSeries.constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hDp_inv : Dp * Dp⁻¹ = 1 := PowerSeries.mul_inv_cancel Dp hDp0
  have hR_inv : R * R⁻¹ = 1 := PowerSeries.mul_inv_cancel R hR0_ne
  have hAB_sub : A - B = Xv ^ 2 * Dp := by
    dsimp [A, B, Dp, Xv]
    rw [← map_sub, psThSq_two_sub_six_eq, map_mul, map_pow, PowerSeries.map_X]
  let X₁ : PowerSeries (ZMod p) := 2 * (A + B) * Dp⁻¹
  have hX₁_0 : PowerSeries.constantCoeff X₁ = 1 := by
    simp only [X₁, map_mul, map_add, map_ofNat, PowerSeries.constantCoeff_inv,
      hA0, hB0, hDp0_val]
    have h11 : (2 : ZMod p) * (1 + 1) = 4 := by norm_num
    rw [h11, mul_inv_cancel₀ h4_ne]
  have hX₁_ne : PowerSeries.constantCoeff X₁ ≠ 0 := by rw [hX₁_0]; exact one_ne_zero
  have hDp_X₁ : Dp * X₁ = 2 * (A + B) := by
    dsimp [X₁]
    calc Dp * (2 * (A + B) * Dp⁻¹) = 2 * (A + B) * (Dp * Dp⁻¹) := by ring
      _ = 2 * (A + B) := by rw [hDp_inv, mul_one]
  have h4A : 4 * A = Dp * (X₁ + 2 * Xv ^ 2) := by
    calc 4 * A = 2 * (A + B) + 2 * (A - B) := by ring
      _ = Dp * (X₁ + 2 * Xv ^ 2) := by rw [← hDp_X₁, hAB_sub]; ring
  have h4B : 4 * B = Dp * (X₁ - 2 * Xv ^ 2) := by
    calc 4 * B = 2 * (A + B) - 2 * (A - B) := by ring
      _ = Dp * (X₁ - 2 * Xv ^ 2) := by rw [← hDp_X₁, hAB_sub]; ring
  let qD : PowerSeries (ZMod p) → PowerSeries (ZMod p) :=
    fun P ↦ Xv * PowerSeries.derivative P
  have hqD_add : ∀ P Q, qD (P + Q) = qD P + qD Q := fun P Q ↦ by
    dsimp [qD]; rw [map_add, mul_add]
  have hqD_sub : ∀ P Q, qD (P - Q) = qD P - qD Q := fun P Q ↦ by
    dsimp [qD]; rw [map_sub, mul_sub]
  have hqD_mul : ∀ P Q, qD (P * Q) = P * qD Q + Q * qD P := fun P Q ↦ by
    dsimp [qD]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hqD_two : qD 2 = 0 := by
    dsimp [qD]
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.derivative_C, mul_zero]
  have hqD_Xv2 : qD (Xv ^ 2) = 2 * Xv ^ 2 := by
    dsimp [qD]
    rw [sq, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, mul_one]
    ring
  have hφ_qDeriv : ∀ P : PowerSeries ℤ, φ (psQDeriv P) = qD (φ P) := fun P ↦ by
    rw [psQDeriv_eq_X_mul_derivative, map_mul, PowerSeries.map_X]
    dsimp [qD, Xv]
    congr 1
    ext n
    dsimp [φ]
    change ((PowerSeries.derivative P).coeff n : ZMod p) =
      (PowerSeries.derivative (PowerSeries.map (Int.castRingHom (ZMod p)) P)).coeff n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_map]
    simp
  have hW6_φ : φ psW6 = 2 * A * B * (B * qD A - A * qD B) := by
    dsimp [psW6, psU, psV, A, B]
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, hφ_qDeriv, hφ_qDeriv,
      map_mul, map_mul, hqD_mul, hqD_mul]
    ring
  have hwronsk_AB : 4 * (B * qD A - A * qD B) = Xv ^ 2 * Dp ^ 2 * (2 * X₁ - qD X₁) := by
    calc 4 * (B * qD A - A * qD B)
        = (2 * (A + B)) * qD (A - B) - (A - B) * qD (2 * (A + B)) := by
            rw [hqD_mul, hqD_two, hqD_add, hqD_sub]; ring
      _ = (Dp * X₁) * qD (Xv ^ 2 * Dp) - (Xv ^ 2 * Dp) * qD (Dp * X₁) := by
            rw [← hDp_X₁, hAB_sub]
      _ = Xv ^ 2 * Dp ^ 2 * (2 * X₁ - qD X₁) := by
            rw [hqD_mul, hqD_mul, hqD_Xv2]; ring
  let W₁ : PowerSeries (ZMod p) := X₁ - inv2 * qD X₁
  have hW₁_0 : PowerSeries.constantCoeff W₁ = 1 := by
    have hqD0 : PowerSeries.constantCoeff (qD X₁) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.coeff_zero_X_mul _
    simp [W₁, hX₁_0, hqD0]
  have h2W₁ : 2 * W₁ = 2 * X₁ - qD X₁ := by
    dsimp [W₁]
    linear_combination (-qD X₁) * h2_inv
  let Q₁ : PowerSeries (ZMod p) :=
    (X₁ + 2 * Xv ^ 2) * (X₁ - Xv ^ 2) * (X₁ - 2 * Xv ^ 2)
  have hW₁_sq : W₁ ^ 2 = R ^ 2 * Q₁ := by
    have hsturm := congrArg φ psW6_sq_eq
    simp only [map_pow, map_mul, map_sub, map_add, nsmul_eq_mul,
      map_natCast, psU, psM, psV] at hsturm
    have hF4 : φ psF24_mul4 = 4 * Xv * R := by
      rw [psF24_mul4_eq_four_X_mul_shift, map_mul, map_ofNat, map_mul, PowerSeries.map_X]
      dsimp [Xv, R]; ring
    change (φ psW6) ^ 2 =
      (φ psF24_mul4) ^ 2 * (A * B) ^ 3 * (A * A + 2 * (A * B) - 3 * (B * B)) at hsturm
    rw [hF4] at hsturm
    have h2W6 : 2 * φ psW6 = A * B * Xv ^ 2 * Dp ^ 2 * (2 * W₁) := by
      calc 2 * φ psW6 = A * B * (4 * (B * qD A - A * qD B)) := by rw [hW6_φ]; ring
        _ = A * B * Xv ^ 2 * Dp ^ 2 * (2 * W₁) := by rw [hwronsk_AB, ← h2W₁]; ring
    have h16_cub : 16 * (A * B) * (A * A + 2 * (A * B) - 3 * (B * B)) = Xv ^ 2 * Dp ^ 4 * Q₁ := by
      have hlin4 : (4 * A + 3 * (4 * B)) * inv4 = Dp * (X₁ - Xv ^ 2) := by
        rw [h4A, h4B]
        linear_combination (Dp * (X₁ - Xv ^ 2)) * h4_inv
      calc 16 * (A * B) * (A * A + 2 * (A * B) - 3 * (B * B))
          = (4 * A) * (4 * B) * (A - B) * ((4 * A + 3 * (4 * B)) * inv4) * 1 +
              (4 * A) * (4 * B) * (A - B) * (A + 3 * B) * (1 - 4 * inv4) := by ring
        _ = (Dp * (X₁ + 2 * Xv ^ 2)) * (Dp * (X₁ - 2 * Xv ^ 2)) * (Xv ^ 2 * Dp) *
              (Dp * (X₁ - Xv ^ 2)) * 1 +
              (4 * A) * (4 * B) * (A - B) * (A + 3 * B) * 0 := by
              rw [h4_inv, sub_self, hlin4, h4A, h4B, hAB_sub]
        _ = Xv ^ 2 * Dp ^ 4 * Q₁ := by dsimp [Q₁]; ring
    have heq_full :
        (A * B) ^ 2 * Dp ^ 4 * 4 * (Xv ^ 4 * W₁ ^ 2) =
          (A * B) ^ 2 * Dp ^ 4 * 4 * (Xv ^ 4 * (R ^ 2 * Q₁)) := by
      have hlhs : (A * B) ^ 2 * Dp ^ 4 * 4 * (Xv ^ 4 * W₁ ^ 2) = (2 * φ psW6) ^ 2 := by
        rw [h2W6]; ring
      rw [hlhs, mul_pow, hsturm]
      calc (2 : PowerSeries (ZMod p)) ^ 2 *
              ((4 * Xv * R) ^ 2 * (A * B) ^ 3 * (A * A + 2 * (A * B) - 3 * (B * B)))
          = (A * B) ^ 2 * 4 * Xv ^ 2 * R ^ 2 *
              (16 * (A * B) * (A * A + 2 * (A * B) - 3 * (B * B))) := by ring
        _ = (A * B) ^ 2 * Dp ^ 4 * 4 * (Xv ^ 4 * (R ^ 2 * Q₁)) := by rw [h16_cub]; ring
    have hU : PowerSeries.constantCoeff ((A * B) ^ 2 * Dp ^ 4 * 4) ≠ 0 := by
      simp only [map_mul, map_pow, map_ofNat, hA0, hB0, one_mul, one_pow]
      exact mul_ne_zero (pow_ne_zero 4 hDp0) h4_ne
    let U := (A * B) ^ 2 * Dp ^ 4 * 4
    have hX4_eq : Xv ^ 4 * W₁ ^ 2 = Xv ^ 4 * (R ^ 2 * Q₁) := by
      calc Xv ^ 4 * W₁ ^ 2 = (U⁻¹ * U) * (Xv ^ 4 * W₁ ^ 2) := by
            rw [PowerSeries.inv_mul_cancel U hU, one_mul]
        _ = U⁻¹ * (U * (Xv ^ 4 * W₁ ^ 2)) := by ring
        _ = U⁻¹ * (U * (Xv ^ 4 * (R ^ 2 * Q₁))) := by rw [heq_full]
        _ = (U⁻¹ * U) * (Xv ^ 4 * (R ^ 2 * Q₁)) := by ring
        _ = Xv ^ 4 * (R ^ 2 * Q₁) := by rw [PowerSeries.inv_mul_cancel U hU, one_mul]
    ext n
    have hn := congrArg (PowerSeries.coeff (n + 4)) hX4_eq
    have hsh : ∀ P : PowerSeries (ZMod p), (Xv ^ 4 * P).coeff (n + 4) = P.coeff n := fun P ↦ by
      rw [show Xv ^ 4 * P = Xv * (Xv * (Xv * (Xv * P))) by ring]
      dsimp [Xv]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    rwa [hsh, hsh] at hn
  let Y₁ : PowerSeries (ZMod p) := W₁ * R⁻¹
  have hY₁_0 : PowerSeries.constantCoeff Y₁ = 1 := by
    simp [Y₁, hW₁_0, hR0]
  have hY₁_sq : Y₁ ^ 2 = Q₁ := by
    dsimp [Y₁]
    calc (W₁ * R⁻¹) ^ 2 = W₁ ^ 2 * (R⁻¹) ^ 2 := by ring
      _ = Q₁ * (R * R⁻¹) ^ 2 := by rw [hW₁_sq]; ring
      _ = Q₁ := by rw [hR_inv, one_pow, mul_one]
  have hW₁_eq : W₁ = R * Y₁ := by
    dsimp [Y₁]
    calc W₁ = W₁ * (R⁻¹ * R) := by rw [PowerSeries.inv_mul_cancel R hR0_ne, mul_one]
      _ = R * (W₁ * R⁻¹) := by ring
  have hQm_W₁ : Q₁ ^ m * W₁ = R * Y₁ ^ p := by
    have hpow_p : Y₁ ^ (2 * m + 1) = Y₁ ^ p := congrArg (Y₁ ^ ·) hp_eq
    rw [← hY₁_sq, ← pow_mul, hW₁_eq, ← hpow_p, pow_succ]
    ring
  -- Left evaluation of `(Q₁ ^ m * W₁).coeff (2 * m)` via Frobenius on `Y₁ ^ p`.
  have hlhs_coeff : (Q₁ ^ m * W₁).coeff (2 * m) = (x024An p : ZMod p) := by
    rw [hQm_W₁, PowerSeries.coeff_mul, Finset.sum_eq_single (2 * m, 0)]
    · have hYp0 : (Y₁ ^ p).coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hY₁_0, one_pow]
      have hRm : R.coeff (2 * m) = (x024An p : ZMod p) := by
        dsimp [R, φ]
        change ((psF24ShiftInt.coeff (2 * m) : ℤ) : ZMod p) = (x024An p : ZMod p)
        rw [psF24ShiftInt, PowerSeries.coeff_mk, hp_eq]
      rw [hYp0, mul_one, hRm]
    · intro ab hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have hb_pos : 1 ≤ ab.2 := by
        by_contra hb0
        have hb_z : ab.2 = 0 := by omega
        exact hne (Prod.ext (by omega) hb_z)
      have hb_lt : ab.2 < p := by omega
      rw [coeff_pow_prime_eq_zero_of_lt Y₁ hb_pos hb_lt, mul_zero]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _))).elim
  -- Right evaluation of `(Q₁ ^ m * W₁).coeff (2 * m)` via polynomial homogenization & derivatives.
  let P_rev : Polynomial (ZMod p) :=
    (1 + Polynomial.C 2 * Polynomial.X) * (1 - Polynomial.X) *
      (1 - Polynomial.C 2 * Polynomial.X)
  let t : PowerSeries (ZMod p) := Xv ^ 2 * X₁⁻¹
  have hX₁_inv : X₁ * X₁⁻¹ = 1 := PowerSeries.mul_inv_cancel X₁ hX₁_ne
  have hQ₁_t : Q₁ = X₁ ^ 3 * Polynomial.aeval t P_rev := by
    dsimp [Q₁, P_rev, t]
    simp only [map_mul, map_add, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one]
    have hsmul2 : (2 : ZMod p) • (1 : PowerSeries (ZMod p)) = 2 := by
      rw [Algebra.smul_def, mul_one]; exact map_ofNat PowerSeries.C 2
    rw [hsmul2]
    calc (X₁ + 2 * Xv ^ 2) * (X₁ - Xv ^ 2) * (X₁ - 2 * Xv ^ 2)
        = (X₁ * (1 + 2 * Xv ^ 2 * X₁⁻¹) - 2 * Xv ^ 2 * (X₁ * X₁⁻¹ - 1)) *
            (X₁ * (1 - Xv ^ 2 * X₁⁻¹) + Xv ^ 2 * (X₁ * X₁⁻¹ - 1)) *
            (X₁ * (1 - 2 * Xv ^ 2 * X₁⁻¹) + 2 * Xv ^ 2 * (X₁ * X₁⁻¹ - 1)) := by ring
      _ = X₁ ^ 3 * ((1 + 2 * (Xv ^ 2 * X₁⁻¹)) *
            (1 - Xv ^ 2 * X₁⁻¹) * (1 - 2 * (Xv ^ 2 * X₁⁻¹))) := by
            rw [hX₁_inv, sub_self]; ring
  have hdeg_Prev_m : (P_rev ^ m).natDegree ≤ 3 * m := by
    have hd1 : P_rev.natDegree ≤ 3 := by
      have h1 : (1 + Polynomial.C (2 : ZMod p) * Polynomial.X).natDegree ≤ 1 := by
        have h2x : (Polynomial.C (2 : ZMod p) * Polynomial.X).natDegree ≤ 1 := by
          simpa using Polynomial.natDegree_C_mul_X_pow_le (2 : ZMod p) 1
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) h2x)
      have h2 : (1 - (Polynomial.X : Polynomial (ZMod p))).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      have h3 : (1 - Polynomial.C (2 : ZMod p) * Polynomial.X).natDegree ≤ 1 := by
        have h2x : (Polynomial.C (2 : ZMod p) * Polynomial.X).natDegree ≤ 1 := by
          simpa using Polynomial.natDegree_C_mul_X_pow_le (2 : ZMod p) 1
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h2x)
      dsimp [P_rev]
      exact Polynomial.natDegree_mul_le.trans
        (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)) h3)
    calc (P_rev ^ m).natDegree ≤ m * P_rev.natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 3 := Nat.mul_le_mul_left m hd1
      _ = 3 * m := by ring
  have hQm_sum :
      Q₁ ^ m = ∑ r ∈ Finset.range (3 * m + 1),
        PowerSeries.C ((P_rev ^ m).coeff r) * Xv ^ (2 * r) * X₁ ^ (3 * m - r) := by
    rw [hQ₁_t, mul_pow, ← pow_mul, ← map_pow,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_Prev_m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hr_le : r ≤ 3 * m := by omega
    have hsmul_C : ((P_rev ^ m).coeff r) • (t ^ r) =
        PowerSeries.C ((P_rev ^ m).coeff r) * t ^ r := by
      simp [Algebra.smul_def]
    change X₁ ^ (3 * m) * (((P_rev ^ m).coeff r) • t ^ r) = _
    rw [hsmul_C]
    change X₁ ^ (3 * m) * (PowerSeries.C ((P_rev ^ m).coeff r) * (Xv ^ 2 * X₁⁻¹) ^ r) = _
    rw [mul_pow (Xv ^ 2) X₁⁻¹ r, ← pow_mul]
    have hsplit : X₁ ^ (3 * m) = X₁ ^ (3 * m - r) * X₁ ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hr_le]
    have hcanc : X₁ ^ r * (X₁⁻¹) ^ r = 1 := by
      rw [← mul_pow, hX₁_inv, one_pow]
    calc X₁ ^ (3 * m) * (PowerSeries.C ((P_rev ^ m).coeff r) * (Xv ^ (2 * r) * X₁⁻¹ ^ r))
        = PowerSeries.C ((P_rev ^ m).coeff r) * Xv ^ (2 * r) * X₁ ^ (3 * m - r) *
            (X₁ ^ r * X₁⁻¹ ^ r) := by rw [hsplit]; ring
      _ = PowerSeries.C ((P_rev ^ m).coeff r) * Xv ^ (2 * r) * X₁ ^ (3 * m - r) := by
            rw [hcanc, mul_one]
  have hrhs_coeff :
      (Q₁ ^ m * W₁).coeff (2 * m) = (P_rev ^ m).coeff m := by
    rw [hQm_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single m]
    · have hpow_shift : ∀ (P : PowerSeries (ZMod p)) (a : ℕ),
          (Xv ^ a * P).coeff a = PowerSeries.constantCoeff P := by
        intro P a
        induction a with
        | zero => simp
        | succ a ih =>
          rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
          exact ih
      have hterm :
          PowerSeries.C ((P_rev ^ m).coeff m) * Xv ^ (2 * m) * X₁ ^ (3 * m - m) * W₁ =
            PowerSeries.C ((P_rev ^ m).coeff m) * (Xv ^ (2 * m) * (X₁ ^ (2 * m) * W₁)) := by
        rw [show 3 * m - m = 2 * m by omega]; ring
      rw [hterm, PowerSeries.coeff_C_mul, hpow_shift, map_mul, map_pow, hX₁_0, hW₁_0,
        one_pow, mul_one, mul_one]
    · intro r hr hne
      rw [Finset.mem_range] at hr
      have hterm_eq :
          (PowerSeries.C ((P_rev ^ m).coeff r) * Xv ^ (2 * r) * X₁ ^ (3 * m - r) * W₁).coeff (2 * m) =
            ((P_rev ^ m).coeff r) * (Xv ^ (2 * r) * X₁ ^ (3 * m - r) * W₁).coeff (2 * m) := by
        rw [show PowerSeries.C ((P_rev ^ m).coeff r) * Xv ^ (2 * r) * X₁ ^ (3 * m - r) * W₁ =
          PowerSeries.C ((P_rev ^ m).coeff r) * (Xv ^ (2 * r) * X₁ ^ (3 * m - r) * W₁) by ring,
          PowerSeries.coeff_C_mul]
      rw [hterm_eq]
      rcases lt_trichotomy r m with hlt | rfl | hgt
      · -- Case `r < m`: exact derivative identity in characteristic `p`!
        let k : ℕ := 3 * m - r
        have hk_ge : 2 * m + 1 ≤ k := by omega
        have hk_le : k ≤ 3 * m := by omega
        let a : ℕ := 2 * r + 1
        let G : PowerSeries (ZMod p) := Xv ^ a * X₁ ^ (k + 1)
        have hderivG :
            PowerSeries.derivative G =
              -PowerSeries.C (2 * ((k + 1 : ℕ) : ZMod p)) *
                (Xv ^ (2 * r) * X₁ ^ k * W₁) := by
          have ha_sub : a - 1 = 2 * r := by dsimp [a]
          have hk_sub : k + 1 - 1 = k := by omega
          have ha_ps : (a : PowerSeries (ZMod p)) = -2 * ((k + 1 : ℕ) : PowerSeries (ZMod p)) := by
            have hsum_nat : a + 2 * (k + 1) = 3 * p := by dsimp [a, k]; omega
            have hsum_ps : ((a + 2 * (k + 1) : ℕ) : PowerSeries (ZMod p)) =
                ((3 * p : ℕ) : PowerSeries (ZMod p)) := congrArg Nat.cast hsum_nat
            have hp_ps : (p : PowerSeries (ZMod p)) = 0 := by
              rw [← map_natCast PowerSeries.C p, CharP.cast_eq_zero (ZMod p) p, map_zero]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, hp_ps, mul_zero] at hsum_ps
            linear_combination hsum_ps
          have hd_Xa :
              PowerSeries.derivative (Xv ^ a) = (a : PowerSeries (ZMod p)) * Xv ^ (2 * r) := by
            rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, ha_sub, mul_one]
          have hd_X₁k :
              PowerSeries.derivative (X₁ ^ (k + 1)) =
                ((k + 1 : ℕ) : PowerSeries (ZMod p)) * X₁ ^ k * PowerSeries.derivative X₁ := by
            rw [PowerSeries.derivative_pow, hk_sub]
          have hleib :
              PowerSeries.derivative G =
                Xv ^ a * PowerSeries.derivative (X₁ ^ (k + 1)) +
                  X₁ ^ (k + 1) * PowerSeries.derivative (Xv ^ a) := by
            dsimp [G]
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          have hC_coeff :
              PowerSeries.C (2 * ((k + 1 : ℕ) : ZMod p)) =
                2 * ((k + 1 : ℕ) : PowerSeries (ZMod p)) := by
            rw [map_mul, map_ofNat, map_natCast]
          rw [hleib, hd_Xa, hd_X₁k, ha_ps, hC_coeff]
          set dX₁ : PowerSeries (ZMod p) := PowerSeries.derivative X₁
          change Xv ^ (2 * r + 1) * (((k + 1 : ℕ) : PowerSeries (ZMod p)) * X₁ ^ k * dX₁) +
              X₁ ^ (k + 1) * (-2 * ((k + 1 : ℕ) : PowerSeries (ZMod p)) * Xv ^ (2 * r)) =
            -(2 * ((k + 1 : ℕ) : PowerSeries (ZMod p))) *
              (Xv ^ (2 * r) * X₁ ^ k * (X₁ - inv2 * (Xv * dX₁)))
          rw [pow_succ]
          linear_combination
            -(((k + 1 : ℕ) : PowerSeries (ZMod p)) * Xv ^ (2 * r) * Xv * X₁ ^ k * dX₁) * h2_inv
        have hderiv_coeff0 : (PowerSeries.derivative G).coeff (2 * m) = 0 := by
          rw [PowerSeries.coeff_derivative]
          have hp0 : (((2 * m : ℕ) : ZMod p) + 1) = 0 := by
            have hcast : (((2 * m : ℕ) : ZMod p) + 1) = ((2 * m + 1 : ℕ) : ZMod p) := by
              push_cast; rfl
            rw [hcast, hp_eq, CharP.cast_eq_zero (ZMod p) p]
          rw [hp0, mul_zero]
        rw [hderivG, neg_mul, map_neg, PowerSeries.coeff_C_mul, neg_eq_zero] at hderiv_coeff0
        have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          rintro ⟨q_div, hq_div⟩
          have hgt_p : p < k + 1 := by omega
          have hlt_2p : k + 1 < 2 * p := by omega
          rcases eq_or_ne q_div 0 with rfl | hq0
          · omega
          · have hq1 : q_div = 1 := by nlinarith
            subst hq1
            omega
        have hc_ne : (2 * ((k + 1 : ℕ) : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hk1_ne
        have hS0 : (Xv ^ (2 * r) * X₁ ^ k * W₁).coeff (2 * m) = 0 :=
          (mul_eq_zero.mp hderiv_coeff0).resolve_left hc_ne
        dsimp [k] at hS0
        rw [hS0, mul_zero]
      · exact (hne rfl).elim
      · -- Case `r > m`: divisible by `X^(2 * r)` with `2 * r ≥ 2 * m + 2 > 2 * m`!
        have hlow : ∀ (P : PowerSeries (ZMod p)) (j d : ℕ), j < d → (Xv ^ d * P).coeff j = 0 := by
          intro P j d
          induction d generalizing j with
          | zero => intro h; omega
          | succ d ih =>
            intro hlt
            rw [pow_succ', mul_assoc]
            cases j with
            | zero => exact PowerSeries.coeff_zero_X_mul _
            | succ j =>
              rw [PowerSeries.coeff_succ_X_mul]
              exact ih j (by omega)
        have h0 : (Xv ^ (2 * r) * (X₁ ^ (3 * m - r) * W₁)).coeff (2 * m) = 0 :=
          hlow _ (2 * m) (2 * r) (by omega)
        rw [mul_assoc, h0, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [← hlhs_coeff, hrhs_coeff, hasseCubic_reverse_pow_coeff m, hm_eq]

/-- **Complete Euler-Product Equality Criterion `g n = x024An n`**:
Combines `x024An_mod_p_eq_hasseCoeff`, `eight_dvd_sub_and_abs_x024An_prime_le`, and
`x024An_eq_of_euler_recurrence`: any arithmetic function `g : ℕ → ℤ` satisfying the `X₀(24)`
local Euler factors at `2, 3`, coprime multiplicativity, good-prime recurrence, `8 ∣ (p + 1 - g p)`,
`|g p| ≤ p + 1`, and the mod-`p` Hasse congruence agrees with `x024An n` for every `n ≥ 1`. -/
theorem eq_x024An_of_hasseCoeff_and_eight_dvd (g : ℕ → ℤ)
    (hg1 : g 1 = 1)
    (hg_cop : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n)
    (hg2 : ∀ k : ℕ, g (2 ^ (k + 1)) = 0)
    (hg3 : ∀ k : ℕ, g (3 ^ k) = (-1 : ℤ) ^ k)
    (hg_rec : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → ∀ k : ℕ,
      g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - (p : ℤ) * g (p ^ k))
    (hg_prime_char : ∀ {p : ℕ}, p.Prime → 5 ≤ p →
      (8 : ℤ) ∣ ((p : ℤ) + 1 - g p) ∧
      |g p| ≤ (p : ℤ) + 1 ∧
      (g p : ZMod p) =
        (((Polynomial.X + Polynomial.C (2 : ZMod p)) *
          (Polynomial.X - Polynomial.C (1 : ZMod p)) *
          (Polynomial.X - Polynomial.C (2 : ZMod p))) ^ ((p - 1) / 2)).coeff (p - 1)) :
    ∀ {n : ℕ}, n ≠ 0 → g n = x024An n := by
  have hg_prime : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → g p = x024An p := by
    intro p hp hp2 hp3
    let _ : Fact p.Prime := ⟨hp⟩
    have hp5 : 5 ≤ p := by
      by_contra hlt
      have hge2 := hp.two_le
      have hp4 : p = 4 := by omega
      subst hp4
      exact Nat.not_prime_mul (by decide : 2 ≠ 1) (by decide : 2 ≠ 1) hp
    obtain ⟨h8_g, habs_g, hmod_g⟩ := hg_prime_char hp hp5
    obtain ⟨h8_a, habs_a⟩ := eight_dvd_sub_and_abs_x024An_prime_le hp hp2 hp3
    have hmod_a := x024An_mod_p_eq_hasseCoeff (p := p) hp5
    have hmod_eq : ((g p - x024An p : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, hmod_g, hmod_a, sub_self]
    have hp_dvd : (p : ℤ) ∣ (g p - x024An p) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod_eq
    have h8_dvd : (8 : ℤ) ∣ (g p - x024An p) := by
      have hsub := dvd_sub h8_a h8_g
      convert hsub using 1; ring
    have hcop_8p : IsCoprime (8 : ℤ) (p : ℤ) := by
      exact_mod_cast ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hp2
        ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p hd).resolve_left hp.ne_one)).pow_right 3).symm
    have h8p_dvd : (8 * (p : ℤ)) ∣ (g p - x024An p) := hcop_8p.mul_dvd h8_dvd hp_dvd
    obtain ⟨k, hk⟩ := h8p_dvd
    have habs_diff : |g p - x024An p| ≤ 2 * (p : ℤ) + 2 := by
      calc |g p - x024An p| ≤ |g p| + |-x024An p| := abs_add_le (g p) (-x024An p)
        _ = |g p| + |x024An p| := by rw [abs_neg]
        _ ≤ ((p : ℤ) + 1) + ((p : ℤ) + 1) := add_le_add habs_g habs_a
        _ = 2 * (p : ℤ) + 2 := by ring
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have h8p_pos : (0 : ℤ) < 8 * (p : ℤ) := by omega
      have hge : 8 * (p : ℤ) ≤ |g p - x024An p| := by
        rw [hk, abs_mul, abs_of_pos h8p_pos]
        nlinarith
      omega
    rw [hk0, mul_zero] at hk
    linarith
  intro n hn
  exact (x024An_eq_of_euler_recurrence g hg1 hg_cop hg2 hg3 hg_prime hg_rec hn).symm

end CartierFrobeniusModP

/-! ## Section 3B: Unconditional `X₀(24)` and `X₀(24)^{(q)}` Modularity over `ℚ` -/

section UnconditionalX024Modularity

/-- **Unconditional Modularity of `X₀(24)` Over `ℚ`**:
For every `n : ℕ`, `x024Curve.LFunction n = x024An n`. -/
theorem x024Curve_LFunction_eq_x024An (n : ℕ) :
    x024Curve.LFunction n = x024An n := by
  by_cases hn : n = 0
  · subst hn; simp [x024An_zero]
  · obtain ⟨h1, hcop, h2, h3, hgood⟩ := x024AlgCurve_LFunction_characterization
    refine eq_x024An_of_hasseCoeff_and_eight_dvd x024Curve.LFunction h1 hcop h2 h3
      (fun hp hp2 hp3 k ↦ (hgood hp hp2 hp3).2 k) (fun {p} hp hp5 ↦ ?_) hn
    have hp2 : p ≠ 2 := by omega
    have hp3 : p ≠ 3 := by omega
    obtain ⟨_, h8, habs, hcoeff⟩ := x024AlgCurve_eight_dvd_and_hasseCoeff hp hp2 hp3
    exact ⟨h8, habs, hcoeff⟩

/-- **Unconditional `L`-Function Formula for `X₀(24)^{(q)}` (`q` Prime, `q % 24 = 5`)**:
For every prime `q` with `q % 24 = 5` and every `n : ℕ`,
`(x024Twist q).LFunction n = legendreSym q (n : ℤ) * x024An n`. -/
theorem x024Twist_LFunction_eq_legendreSym_mul_x024An (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) (n : ℕ) :
    (x024Twist q).LFunction n = legendreSym q (n : ℤ) * x024An n := by
  rw [show x024Twist q = x024AlgTwist q from rfl,
    x024AlgTwist_LFunction_eq_legendreSym_mul q hq24 n,
    show x024AlgCurve = x024Curve from rfl,
    x024Curve_LFunction_eq_x024An n]

/-- **Unconditional Entire Hasse–Weil `L`-Continuation of `x024Curve` (`X₀(24)`) Over `ℚ`**:
`modularHasseWeilL 24 x024CuspForm` satisfies `HasEntireNumberFieldHasseWeilL x024Curve`. -/
theorem hasEntireNumberFieldHasseWeilL_x024Curve :
    HasEntireNumberFieldHasseWeilL x024Curve (modularHasseWeilL 24 x024CuspForm) := by
  refine hasEntireHasseWeilL_of_cuspForm_Gamma0 x024Curve 24 x024CuspForm fun n _ ↦ ?_
  rw [qExpansion_x024CuspForm_coeff n, x024Curve_LFunction_eq_x024An n]

end UnconditionalX024Modularity

/-! ## Section 4: Exact Real-Period Integral `L(X₀(24), 1) = (1 / 8) * realPeriod x024Curve` & Base-Curve `AnalyticBsdData` -/

section RealPeriodEvaluationAndBaseCurveBsdData

/-- Polynomial growth bound `|x024An n| ≤ n²` for all `n : ℕ`. -/
theorem abs_x024An_le_sq (n : ℕ) : |x024An n| ≤ (n : ℤ) ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [x024An_zero]
  | prime_pow p k hp =>
    by_cases hp2 : p = 2
    · subst hp2
      cases k with
      | zero => simp [x024An_one]
      | succ k => rw [x024An_two_pow_succ]; positivity
    · by_cases hp3 : p = 3
      · subst hp3
        rw [x024An_three_pow, abs_pow, abs_neg, abs_one, one_pow]
        have h1 : (1 : ℤ) ≤ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow k 3 (by decide)
        nlinarith
      · have hp5 : 5 ≤ p := by
          by_contra hlt
          have hge2 := hp.two_le
          have hp4 : p = 4 := by omega
          subst hp4
          exact Nat.not_prime_mul (by decide : 2 ≠ 1) (by decide : 2 ≠ 1) hp
        have habs_p : |x024An p| ≤ (p : ℤ) + 1 :=
          (eight_dvd_sub_and_abs_x024An_prime_le hp hp2 hp3).2
        have hind : ∀ m : ℕ, |x024An (p ^ m)| ≤ ((p ^ m : ℕ) : ℤ) ^ 2 := by
          intro m
          refine Nat.strong_induction_on m fun m ih ↦ ?_
          match m with
          | 0 => simp [x024An_one]
          | 1 =>
            simp only [pow_one]
            have hpz : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
            nlinarith
          | r + 2 =>
            rw [x024An_prime_pow_succ_succ hp hp2 hp3 r]
            have ih1 := ih (r + 1) (by omega)
            have ih0 := ih r (by omega)
            have hpz : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
            have hp_nn : (0 : ℤ) ≤ (p : ℤ) := by linarith
            have htri : |x024An p * x024An (p ^ (r + 1)) - (p : ℤ) * x024An (p ^ r)| ≤
                |x024An p| * |x024An (p ^ (r + 1))| + (p : ℤ) * |x024An (p ^ r)| := by
              calc |x024An p * x024An (p ^ (r + 1)) - (p : ℤ) * x024An (p ^ r)|
                  ≤ |x024An p * x024An (p ^ (r + 1))| + |(p : ℤ) * x024An (p ^ r)| :=
                    abs_sub _ _
                _ = |x024An p| * |x024An (p ^ (r + 1))| + (p : ℤ) * |x024An (p ^ r)| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg hp_nn]
            set pr : ℤ := ((p ^ r : ℕ) : ℤ)
            have hpow1 : ((p ^ (r + 1) : ℕ) : ℤ) ^ 2 = (p : ℤ) ^ 2 * pr ^ 2 := by
              dsimp [pr]; rw [pow_add]; ring
            have hpow2 : ((p ^ (r + 2) : ℕ) : ℤ) ^ 2 = (p : ℤ) ^ 4 * pr ^ 2 := by
              dsimp [pr]; rw [pow_add]; ring
            rw [hpow1] at ih1
            rw [hpow2]
            have hstep1 : |x024An p| * |x024An (p ^ (r + 1))| ≤
                ((p : ℤ) + 1) * ((p : ℤ) ^ 2 * pr ^ 2) :=
              mul_le_mul habs_p ih1 (abs_nonneg _) (by positivity)
            have hstep0 : (p : ℤ) * |x024An (p ^ r)| ≤ (p : ℤ) * pr ^ 2 :=
              mul_le_mul_of_nonneg_left ih0 hp_nn
            have hpoly : ((p : ℤ) + 1) * (p : ℤ) ^ 2 + (p : ℤ) ≤ (p : ℤ) ^ 4 := by
              have hfac : (p : ℤ) ^ 4 - (((p : ℤ) + 1) * (p : ℤ) ^ 2 + (p : ℤ)) =
                  (p : ℤ) * (((p : ℤ) - 2) * (p : ℤ) ^ 2 + ((p : ℤ) ^ 2 - (p : ℤ) - 1)) := by
                ring
              have h1 : 0 ≤ ((p : ℤ) - 2) * (p : ℤ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
              have h2 : 0 ≤ (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
              nlinarith
            have hpr_nn : 0 ≤ pr ^ 2 := sq_nonneg pr
            nlinarith
        exact hind k
  | coprime a b _ _ hcop ha hb =>
    rw [x024An_mul_of_coprime hcop, abs_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul ha hb (abs_nonneg _) (sq_nonneg _)

/-- Exact factored form of `realCubic x024Curve`:
`realCubic x024Curve t = 4 * ((t + 2) * (t - 1) * (t - 2))`. -/
theorem realCubic_x024Curve (t : ℝ) :
    realCubic x024Curve t = 4 * ((t + 2) * (t - 1) * (t - 2)) := by
  simp only [realCubic, x024Curve, cubicTwoTorsionCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  push_cast
  ring

/-- The two real connected components of `X₀(24)(ℝ)` project onto `(-2, 1) ∪ (2, ∞)`. -/
theorem realPosLocus_x024Curve :
    realPosLocus x024Curve = Set.Ioo (-2 : ℝ) 1 ∪ Set.Ioi (2 : ℝ) := by
  ext t
  simp only [realPosLocus, Set.mem_ofPred_eq, realCubic_x024Curve, Set.mem_union, Set.mem_Ioo,
    Set.mem_Ioi]
  constructor
  · intro h
    by_cases ht2 : 2 < t
    · exact Or.inr ht2
    · by_cases ht1 : t < 1
      · refine Or.inl ⟨?_, ht1⟩
        by_contra hle
        have h1 : t + 2 ≤ 0 := by linarith
        have h2 : t - 1 < 0 := by linarith
        have h3 : t - 2 ≤ 0 := by linarith
        have h23 : 0 ≤ (t - 1) * (t - 2) := mul_nonneg_of_nonpos_of_nonpos h2.le h3
        have h123 : (t + 2) * ((t - 1) * (t - 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h23
        nlinarith
      · exfalso
        have h1 : 0 < t + 2 := by linarith
        have h2 : 0 ≤ t - 1 := by linarith
        have h3 : t - 2 ≤ 0 := by linarith
        have h12 : 0 ≤ (t + 2) * (t - 1) := mul_nonneg h1.le h2
        have h123 : (t + 2) * (t - 1) * (t - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h12 h3
        nlinarith
  · rintro (⟨h1, h2⟩ | h3)
    · have ha : 0 < t + 2 := by linarith
      have hb : t - 1 < 0 := by linarith
      have hc : t - 2 < 0 := by linarith
      have hbc : 0 < (t - 1) * (t - 2) := mul_pos_of_neg_of_neg hb hc
      have habc : 0 < (t + 2) * ((t - 1) * (t - 2)) := mul_pos ha hbc
      nlinarith
    · have ha : 0 < t + 2 := by linarith
      have hb : 0 < t - 1 := by linarith
      have hc : 0 < t - 2 := by linarith
      positivity

def tauIm (u : ℝ) : ℍ :=
  UpperHalfPlane.ofComplex (Complex.I * (u : ℂ))

private theorem qParam_tauIm {u : ℝ} (hu : 0 < u) :
    Function.Periodic.qParam (1 : ℝ) ((tauIm u : ℍ) : ℂ) =
      ((Real.exp (-2 * Real.pi * u) : ℝ) : ℂ) := by
  have him : 0 < (Complex.I * (u : ℂ)).im := by simp [Complex.mul_im, hu]
  dsimp [tauIm]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  dsimp [Function.Periodic.qParam]
  rw [Complex.ofReal_exp]
  congr 1
  have hI : (2 * (Real.pi : ℂ) * Complex.I) * (Complex.I * (u : ℂ)) / 1 =
      (2 * (Real.pi : ℂ) * (u : ℂ)) * Complex.I ^ 2 := by ring
  rw [hI, Complex.I_sq]
  push_cast
  ring

private theorem exp_neg_two_pi_lt_inv_three {u : ℝ} (hu : (1 / 5 : ℝ) ≤ u) :
    Real.exp (-2 * Real.pi * u) < 1 / 3 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h65 : (6 / 5 : ℝ) ≤ 2 * Real.pi * u := by nlinarith
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
  have hsum_val : (3 : ℝ) < ∑ i ∈ Finset.range 4, (6 / 5 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp_gt3 : (3 : ℝ) < Real.exp (2 * Real.pi * u) :=
    lt_of_lt_of_le (lt_of_lt_of_le hsum_val hsum) (Real.exp_le_exp.mpr h65)
  rw [show -2 * Real.pi * u = -(2 * Real.pi * u) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by positivity) (by simpa using hexp_gt3)

private theorem sq_add_five_le_geom (m : ℕ) :
    ((m + 5 : ℕ) : ℝ) ^ 2 ≤ 25 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast at ih ⊢
    rw [pow_succ (3 / 2 : ℝ) m]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hstep : ((m : ℝ) + 1 + 5) ^ 2 ≤ (3 / 2 : ℝ) * ((m : ℝ) + 5) ^ 2 := by nlinarith
    linarith

def f24Im (u : ℝ) : ℝ := (x024CuspForm (tauIm u)).re

theorem x024CuspForm_tauIm_eq_ofReal_and_pos {u : ℝ} (hu : 0 < u) :
    x024CuspForm (tauIm u) = (f24Im u : ℂ) ∧ 0 < f24Im u := by
  have hper : Function.Periodic ((x024CuspForm : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex x024CuspForm one_mem_strictPeriods_24
  have hsum_c : ∀ v : ℝ, 0 < v →
      HasSum (fun n : ℕ ↦ (((x024An n : ℝ) * (Real.exp (-2 * Real.pi * v)) ^ n : ℝ) : ℂ))
        (x024CuspForm (tauIm v)) := by
    intro v hv
    have hs := UpperHalfPlane.hasSum_qExpansion zero_lt_one hper x024CuspForm.holo'
      (ModularFormClass.bdd_at_infty x024CuspForm) (tauIm v)
    convert hs using 1
    ext n
    rw [qExpansion_x024CuspForm_coeff n, qParam_tauIm hv, smul_eq_mul]
    push_cast
    rfl
  have hreal : ∀ v : ℝ, 0 < v →
      x024CuspForm (tauIm v) = (f24Im v : ℂ) ∧
        HasSum (fun n : ℕ ↦ (x024An n : ℝ) * (Real.exp (-2 * Real.pi * v)) ^ n) (f24Im v) := by
    intro v hv
    have hsc := hsum_c v hv
    have hre : HasSum (fun n : ℕ ↦ (x024An n : ℝ) * (Real.exp (-2 * Real.pi * v)) ^ n) (f24Im v) := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re, f24Im] using Complex.reCLM.hasSum hsc
    have him0 : (x024CuspForm (tauIm v)).im = 0 := by
      have him_s := Complex.imCLM.hasSum hsc
      have h0 : (fun n : ℕ ↦ Complex.imCLM
          ((((x024An n : ℝ) * (Real.exp (-2 * Real.pi * v)) ^ n : ℝ) : ℂ))) = fun _ ↦ (0 : ℝ) := by
        ext n; simp only [Complex.imCLM_apply, Complex.ofReal_im]
      rw [h0] at him_s
      simpa only [Complex.imCLM_apply] using him_s.unique hasSum_zero
    refine ⟨Complex.ext (by simp [f24Im]) (by rw [Complex.ofReal_im]; exact him0), hre⟩
  have hpos_ge : ∀ v : ℝ, (1 / 5 : ℝ) ≤ v → 0 < f24Im v := by
    intro v hv
    have hv_pos : 0 < v := by linarith
    obtain ⟨_, hre⟩ := hreal v hv_pos
    set q : ℝ := Real.exp (-2 * Real.pi * v)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt : q < 1 / 3 := exp_neg_two_pi_lt_inv_three hv
    have htail := (hasSum_nat_add_iff' 5).mpr hre
    have hinit : (∑ i ∈ Finset.range 5, (x024An i : ℝ) * q ^ i) = q - q ^ 3 := by
      have ha0 : x024An 0 = 0 := rfl
      have ha1 : x024An 1 = 1 := x024An_one
      have ha2 : x024An 2 = 0 := by simpa using x024An_two_mul 1
      have ha3 : x024An 3 = -1 := by simpa [x024An_one] using x024An_three_mul 1
      have ha4 : x024An 4 = 0 := by simpa using x024An_two_mul 2
      simp [Finset.sum_range_succ, ha0, ha1, ha2, ha3, ha4]
      ring
    rw [hinit] at htail
    have hr_lt1 : |(3 / 2 : ℝ) * q| < 1 := by
      rw [abs_of_pos (by positivity)]; linarith
    have hgeom :
        HasSum (fun m : ℕ ↦ -(25 * q ^ 5 * ((3 / 2 : ℝ) * q) ^ m))
          (-(25 * q ^ 5 * (1 - (3 / 2 : ℝ) * q)⁻¹)) :=
      ((hasSum_geometric_of_abs_lt_one hr_lt1).mul_left (25 * q ^ 5)).neg
    have hle_sum :
        -(25 * q ^ 5 * (1 - (3 / 2 : ℝ) * q)⁻¹) ≤ f24Im v - (q - q ^ 3) := by
      refine hasSum_le (fun m ↦ ?_) hgeom htail
      have habs : |(x024An (m + 5) : ℝ)| ≤ ((m + 5 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast abs_x024An_le_sq (m + 5)
      have h1 : -(((m + 5 : ℕ) : ℝ) ^ 2) ≤ (x024An (m + 5) : ℝ) := (abs_le.mp habs).1
      have h2 : -(25 * (3 / 2 : ℝ) ^ m) ≤ (x024An (m + 5) : ℝ) :=
        le_trans (neg_le_neg (sq_add_five_le_geom m)) h1
      have hqp : q ^ (m + 5) = q ^ 5 * q ^ m := by ring
      rw [hqp]
      have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ q ^ 5 * q ^ m)
      calc -(25 * q ^ 5 * ((3 / 2 : ℝ) * q) ^ m)
          = -(25 * (3 / 2 : ℝ) ^ m) * (q ^ 5 * q ^ m) := by rw [mul_pow]; ring
        _ ≤ (x024An (m + 5) : ℝ) * (q ^ 5 * q ^ m) := hmul
    have hinv_le : (1 - (3 / 2 : ℝ) * q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hq4_le : q ^ 4 ≤ (1 / 3 : ℝ) ^ 4 :=
      pow_le_pow_left₀ hq_pos.le hq_lt.le 4
    have hq2_le : q ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hq_pos.le hq_lt.le 2
    have htail_bound : 25 * q ^ 5 * (1 - (3 / 2 : ℝ) * q)⁻¹ ≤ (50 / 81 : ℝ) * q := by
      have h1 : 25 * q ^ 5 * (1 - (3 / 2 : ℝ) * q)⁻¹ ≤ 25 * q ^ 5 * 2 :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      have h2 : 50 * (q ^ 4 * q) ≤ 50 * ((1 / 3 : ℝ) ^ 4 * q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq4_le hq_pos.le) (by norm_num)
      nlinarith
    have hmain_bound : (72 / 81 : ℝ) * q ≤ q - q ^ 3 := by
      have : q * (1 - q ^ 2) ≥ q * (1 - (1 / 3 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
      nlinarith
    linarith
  refine ⟨(hreal u hu).1, ?_⟩
  by_cases hu5 : (1 / 5 : ℝ) ≤ u
  · exact hpos_ge u hu5
  · push Not at hu5
    let t : ℝ := 1 / ((24 : ℝ) * u)
    have ht_ge : (1 / 5 : ℝ) ≤ t := by
      dsimp [t]; rw [le_div_iff₀ (by positivity)]; linarith
    have ht_pos : 0 < t := by linarith
    have hu_eq : 1 / ((24 : ℝ) * t) = u := by
      dsimp [t]; field_simp [hu.ne']
    have hfr := isFrickeEigen_x024CuspForm.2 t ht_pos
    change x024CuspForm (tauIm (1 / ((24 : ℝ) * t))) =
      1 * (((24 : ℝ) * t ^ 2 : ℝ) : ℂ) * x024CuspForm (tauIm t) at hfr
    rw [hu_eq, one_mul, (hreal u hu).1, (hreal t ht_pos).1, ← Complex.ofReal_mul] at hfr
    have hre_fr : f24Im u = (24 : ℝ) * t ^ 2 * f24Im t :=
      Complex.ofReal_injective hfr
    rw [hre_fr]
    exact mul_pos (by positivity) (hpos_ge t ht_ge)

private def th1Im (k : ℕ) (u : ℝ) : ℝ := (theta1D k (tauIm u)).re
private def AIm (u : ℝ) : ℝ := (thetaSqScale 4 (tauIm u)).re
private def BIm (u : ℝ) : ℝ := (thetaSqScale 12 (tauIm u)).re
private def xIm (u : ℝ) : ℝ := 2 * (AIm u + BIm u) / (AIm u - BIm u)
private def xImDeriv (u : ℝ) : ℝ :=
  (4 * Real.pi * (W6_mod24 (tauIm u)).re) / (AIm u * BIm u * (AIm u - BIm u) ^ 2)

private theorem theta1D_tauIm_real_and_hasSum {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    theta1D k (tauIm u) = (th1Im k u : ℂ) ∧
      HasSum (fun n : ℕ ↦ (2 : ℝ) * (Real.exp (-2 * Real.pi * u)) ^ (k * (n + 1) ^ 2))
        (th1Im k u - 1) := by
  have him0 : 0 < (Complex.I * (u : ℂ)).im := by simp [Complex.mul_im, hu]
  let τ : ℍ := ⟨Complex.I * (u : ℂ), him0⟩
  have hτ : tauIm u = τ := UpperHalfPlane.ofComplex_apply_of_im_pos him0
  have him : 0 < (((2 * k : ℕ) : ℂ) * (τ : ℂ)).im := by
    have : (((2 * k : ℕ) : ℂ) * (τ : ℂ)).im = ((2 * k : ℕ) : ℝ) * u := by
      simp [τ, Complex.mul_im]
    rw [this]; exact mul_pos (by exact_mod_cast (show 0 < 2 * k by omega)) hu
  have hs := (hasSum_nat_jacobiTheta him).mul_left 2
  have hrhs : (2 : ℂ) * ((jacobiTheta (((2 * k : ℕ) : ℂ) * (τ : ℂ)) - 1) / 2) =
      theta1D k (tauIm u) - 1 := by
    rw [hτ]; dsimp [theta1D]; ring
  rw [hrhs] at hs
  have hterm :
      (fun n : ℕ ↦ (2 : ℂ) * cexp (↑Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 *
        (((2 * k : ℕ) : ℂ) * (τ : ℂ)))) =
      fun n : ℕ ↦ (((2 : ℝ) * (Real.exp (-2 * Real.pi * u)) ^ (k * (n + 1) ^ 2) : ℝ) : ℂ) := by
    ext n
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    rw [Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1
    dsimp [τ]
    have hI : ↑Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (((2 * k : ℕ) : ℂ) * (Complex.I * (u : ℂ))) =
        (↑Real.pi * ((n : ℂ) + 1) ^ 2 * ((2 * k : ℕ) : ℂ) * (u : ℂ)) * Complex.I ^ 2 := by ring
    rw [hI, Complex.I_sq]
    push_cast; ring
  rw [hterm] at hs
  have hre : HasSum (fun n : ℕ ↦ (2 : ℝ) * (Real.exp (-2 * Real.pi * u)) ^ (k * (n + 1) ^ 2))
      (th1Im k u - 1) := by
    have h1 := Complex.reCLM.hasSum hs
    simpa only [Complex.reCLM_apply, Complex.ofReal_re, Complex.sub_re, Complex.one_re, th1Im] using h1
  have him_z : (theta1D k (tauIm u)).im = 0 := by
    have h1 := Complex.imCLM.hasSum hs
    have h0 : (fun n : ℕ ↦ Complex.imCLM
        (((2 : ℝ) * (Real.exp (-2 * Real.pi * u)) ^ (k * (n + 1) ^ 2) : ℝ) : ℂ)) =
        fun _ ↦ (0 : ℝ) := by
      ext n; simp only [Complex.imCLM_apply, Complex.ofReal_im]
    rw [h0] at h1
    have hsub0 : (theta1D k (tauIm u) - 1).im = 0 := by
      simpa only [Complex.imCLM_apply] using h1.unique hasSum_zero
    simpa using hsub0
  exact ⟨Complex.ext (by simp [th1Im]) (by rw [Complex.ofReal_im]; exact him_z), hre⟩

private theorem AIm_BIm_real_and_bounds {u : ℝ} (hu : 0 < u) :
    thetaSqScale 4 (tauIm u) = (AIm u : ℂ) ∧
    thetaSqScale 12 (tauIm u) = (BIm u : ℂ) ∧
    AIm u = (th1Im 2 u) ^ 2 ∧
    BIm u = (th1Im 6 u) ^ 2 ∧
    1 < BIm u ∧ BIm u < AIm u := by
  obtain ⟨hc2, hs2⟩ := theta1D_tauIm_real_and_hasSum (k := 2) (by decide) hu
  obtain ⟨hc6, hs6⟩ := theta1D_tauIm_real_and_hasSum (k := 6) (by decide) hu
  set q : ℝ := Real.exp (-2 * Real.pi * u)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_gt_three])
  have h1_lt_th6 : 1 < th1Im 6 u := by
    have htail := (hasSum_nat_add_iff' 1).mpr hs6
    rw [Finset.sum_range_one] at htail
    have hnn : 0 ≤ th1Im 6 u - 1 - 2 * q ^ (6 * (0 + 1) ^ 2) :=
      hasSum_le (fun _ ↦ by positivity) hasSum_zero htail
    have hpos0 : 0 < 2 * q ^ (6 * (0 + 1) ^ 2) := by positivity
    linarith
  have hth6_lt_th2 : th1Im 6 u < th1Im 2 u := by
    have ht2 := (hasSum_nat_add_iff' 1).mpr hs2
    have ht6 := (hasSum_nat_add_iff' 1).mpr hs6
    rw [Finset.sum_range_one] at ht2 ht6
    have hle_tail :
        th1Im 6 u - 1 - 2 * q ^ (6 * (0 + 1) ^ 2) ≤
          th1Im 2 u - 1 - 2 * q ^ (2 * (0 + 1) ^ 2) := by
      refine hasSum_le (fun n ↦ ?_) ht6 ht2
      have hexp_le : 2 * (n + 1 + 1) ^ 2 ≤ 6 * (n + 1 + 1) ^ 2 := by omega
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq_pos.le hq_lt1.le hexp_le) (by norm_num)
    have hstrict0 : 2 * q ^ (6 * (0 + 1) ^ 2) < 2 * q ^ (2 * (0 + 1) ^ 2) :=
      mul_lt_mul_of_pos_left
        (pow_lt_pow_right_of_lt_one₀ hq_pos hq_lt1 (by decide)) (by norm_num)
    linarith
  have hsq4 : thetaSqScale 4 (tauIm u) = ((th1Im 2 u ^ 2 : ℝ) : ℂ) := by
    change theta1D 2 (tauIm u) ^ 2 = _
    rw [hc2]; push_cast; rfl
  have hsq12 : thetaSqScale 12 (tauIm u) = ((th1Im 6 u ^ 2 : ℝ) : ℂ) := by
    change theta1D 6 (tauIm u) ^ 2 = _
    rw [hc6]; push_cast; rfl
  have hA_eq : AIm u = (th1Im 2 u) ^ 2 := by
    dsimp [AIm]; rw [hsq4, Complex.ofReal_re]
  have hB_eq : BIm u = (th1Im 6 u) ^ 2 := by
    dsimp [BIm]; rw [hsq12, Complex.ofReal_re]
  refine ⟨by rw [hsq4, hA_eq], by rw [hsq12, hB_eq], hA_eq, hB_eq, ?_, ?_⟩
  · rw [hB_eq]; nlinarith
  · rw [hA_eq, hB_eq]; nlinarith

private theorem hasDerivAt_im_line {F : ℍ → ℂ} (hF : MDiff F) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ F (tauIm t))
      ((-2 * (Real.pi : ℂ)) * Derivative.normalizedDerivOfComplex F (tauIm u)) u := by
  have him : 0 < (Complex.I * (u : ℂ)).im := by simp [Complex.mul_im, hu]
  let τ : ℍ := ⟨Complex.I * (u : ℂ), him⟩
  have hτ : tauIm u = τ := UpperHalfPlane.ofComplex_apply_of_im_pos him
  have hdiff : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hF τ)
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
  have hcomp : HasDerivAt (fun t : ℝ ↦ (F ∘ UpperHalfPlane.ofComplex) (Complex.I * (t : ℂ)))
      (deriv (F ∘ UpperHalfPlane.ofComplex) (Complex.I * (u : ℂ)) * Complex.I) u :=
    hdiff.hasDerivAt.comp u hlin
  refine hcomp.congr_deriv ?_
  rw [hτ]
  dsimp [Derivative.normalizedDerivOfComplex, τ]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [h2pi]
  rw [Complex.I_sq]
  ring

private theorem hasDerivAt_xIm_and_sq_eq {u : ℝ} (hu : 0 < u) :
    HasDerivAt xIm (xImDeriv u) u ∧
      (xImDeriv u / (4 * Real.pi)) ^ 2 =
        (f24Im u) ^ 2 * ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) := by
  obtain ⟨hcA, hcB, _, _, h1B, hBA⟩ := AIm_BIm_real_and_bounds hu
  have hA_pos : 0 < AIm u := by linarith
  have hB_pos : 0 < BIm u := by linarith
  have hAB_pos : 0 < AIm u - BIm u := by linarith
  let U_fn : ℍ → ℂ := (U_mod24 : ℍ → ℂ)
  let V_fn : ℍ → ℂ := (V_mod24 : ℍ → ℂ)
  let U_re : ℝ → ℝ := fun t ↦ (U_fn (tauIm t)).re
  let V_re : ℝ → ℝ := fun t ↦ (V_fn (tauIm t)).re
  have hU_val : ∀ t > 0, U_re t = (AIm t) ^ 2 ∧ U_fn (tauIm t) = (((AIm t) ^ 2 : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨h1, _, _, _, _, _⟩ := AIm_BIm_real_and_bounds ht
    have hmul : U_fn (tauIm t) = (((AIm t) ^ 2 : ℝ) : ℂ) := by
      change thetaSqScale 4 (tauIm t) * thetaSqScale 4 (tauIm t) = _
      rw [h1]; push_cast; ring
    exact ⟨by dsimp [U_re]; rw [hmul, Complex.ofReal_re], hmul⟩
  have hV_val : ∀ t > 0, V_re t = (BIm t) ^ 2 ∧ V_fn (tauIm t) = (((BIm t) ^ 2 : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨_, h2, _, _, _, _⟩ := AIm_BIm_real_and_bounds ht
    have hmul : V_fn (tauIm t) = (((BIm t) ^ 2 : ℝ) : ℂ) := by
      change thetaSqScale 12 (tauIm t) * thetaSqScale 12 (tauIm t) = _
      rw [h2]; push_cast; ring
    exact ⟨by dsimp [V_re]; rw [hmul, Complex.ofReal_re], hmul⟩
  have hdU_c : HasDerivAt (fun t : ℝ ↦ U_fn (tauIm t))
      ((-2 * (Real.pi : ℂ)) * Derivative.normalizedDerivOfComplex U_fn (tauIm u)) u :=
    hasDerivAt_im_line U_mod24.holo' hu
  have hdV_c : HasDerivAt (fun t : ℝ ↦ V_fn (tauIm t))
      ((-2 * (Real.pi : ℂ)) * Derivative.normalizedDerivOfComplex V_fn (tauIm u)) u :=
    hasDerivAt_im_line V_mod24.holo' hu
  set DU_c : ℂ := Derivative.normalizedDerivOfComplex U_fn (tauIm u)
  set DV_c : ℂ := Derivative.normalizedDerivOfComplex V_fn (tauIm u)
  have hdU_re : HasDerivAt U_re ((-2 * Real.pi) * DU_c.re) u := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hdU_c
    refine h1.congr_deriv ?_
    simp [Complex.reCLM_apply, Complex.mul_re]
  have hdV_re : HasDerivAt V_re ((-2 * Real.pi) * DV_c.re) u := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hdV_c
    refine h1.congr_deriv ?_
    simp [Complex.reCLM_apply, Complex.mul_re]
  have hDU_im0 : DU_c.im = 0 := by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hdU_c
    have hev : (fun t : ℝ ↦ (U_fn (tauIm t)).im) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      rw [(hU_val t ht).2, Complex.ofReal_im]
    have h0 : (Complex.imCLM ((-2 * (Real.pi : ℂ)) * DU_c)) = 0 :=
      (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const u (0 : ℝ))
    simpa [Complex.imCLM_apply, Complex.mul_im, Real.pi_ne_zero] using h0
  have hDV_im0 : DV_c.im = 0 := by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hdV_c
    have hev : (fun t : ℝ ↦ (V_fn (tauIm t)).im) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      rw [(hV_val t ht).2, Complex.ofReal_im]
    have h0 : (Complex.imCLM ((-2 * (Real.pi : ℂ)) * DV_c)) = 0 :=
      (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const u (0 : ℝ))
    simpa [Complex.imCLM_apply, Complex.mul_im, Real.pi_ne_zero] using h0
  have hA_ev : AIm =ᶠ[𝓝 u] fun t ↦ Real.sqrt (U_re t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    obtain ⟨_, _, _, _, h1Bt, hBAt⟩ := AIm_BIm_real_and_bounds ht
    rw [(hU_val t ht).1, Real.sqrt_sq (by linarith)]
  have hB_ev : BIm =ᶠ[𝓝 u] fun t ↦ Real.sqrt (V_re t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    obtain ⟨_, _, _, _, h1Bt, _⟩ := AIm_BIm_real_and_bounds ht
    rw [(hV_val t ht).1, Real.sqrt_sq (by linarith)]
  have hdA : HasDerivAt AIm (((-2 * Real.pi) * DU_c.re) / (2 * AIm u)) u := by
    have hs := (hdU_re.sqrt (by rw [(hU_val u hu).1]; exact (sq_pos_of_pos hA_pos).ne')).congr_of_eventuallyEq hA_ev
    rwa [(hU_val u hu).1, Real.sqrt_sq hA_pos.le] at hs
  have hdB : HasDerivAt BIm (((-2 * Real.pi) * DV_c.re) / (2 * BIm u)) u := by
    have hs := (hdV_re.sqrt (by rw [(hV_val u hu).1]; exact (sq_pos_of_pos hB_pos).ne')).congr_of_eventuallyEq hB_ev
    rwa [(hV_val u hu).1, Real.sqrt_sq hB_pos.le] at hs
  have hDU_eq : DU_c = (DU_c.re : ℂ) :=
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hDU_im0)
  have hDV_eq : DV_c = (DV_c.re : ℂ) :=
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hDV_im0)
  have hW6_c : (W6_mod24 : ℍ → ℂ) (tauIm u) =
      (((BIm u) ^ 2 * DU_c.re - (AIm u) ^ 2 * DV_c.re : ℝ) : ℂ) := by
    rw [W6_mod24_apply]
    change V_fn (tauIm u) * DU_c - U_fn (tauIm u) * DV_c = _
    rw [(hU_val u hu).2, (hV_val u hu).2, hDU_eq, hDV_eq]
    push_cast; rfl
  have hW6_re : (W6_mod24 (tauIm u)).re = (BIm u) ^ 2 * DU_c.re - (AIm u) ^ 2 * DV_c.re := by
    rw [show (W6_mod24 (tauIm u)).re = ((W6_mod24 : ℍ → ℂ) (tauIm u)).re from rfl,
      hW6_c, Complex.ofReal_re]
  have hdx : HasDerivAt xIm (xImDeriv u) u := by
    have hnum := (hdA.add hdB).const_mul (2 : ℝ)
    have hden := hdA.sub hdB
    have hquot := hnum.div hden hAB_pos.ne'
    refine hquot.congr_deriv ?_
    dsimp [xImDeriv]
    rw [hW6_re]
    field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
    ring
  refine ⟨hdx, ?_⟩
  have hode := W6_mod24_sq_eq (tauIm u)
  have hM_c : (M_mod24 : ℍ → ℂ) (tauIm u) = ((AIm u * BIm u : ℝ) : ℂ) := by
    change thetaSqScale 4 (tauIm u) * thetaSqScale 12 (tauIm u) = _
    rw [hcA, hcB]; push_cast; rfl
  obtain ⟨hf_c, _⟩ := x024CuspForm_tauIm_eq_ofReal_and_pos hu
  have hW6_self : W6_mod24 (tauIm u) = (((W6_mod24 (tauIm u)).re : ℝ) : ℂ) := by
    rw [show W6_mod24 (tauIm u) = (W6_mod24 : ℍ → ℂ) (tauIm u) from rfl,
      hW6_c, Complex.ofReal_re]
  rw [hW6_self, hf_c,
      show M_mod24 (tauIm u) = ((AIm u * BIm u : ℝ) : ℂ) from hM_c,
      show U_mod24 (tauIm u) = (((AIm u) ^ 2 : ℝ) : ℂ) from (hU_val u hu).2,
      show V_mod24 (tauIm u) = (((BIm u) ^ 2 : ℝ) : ℂ) from (hV_val u hu).2] at hode
  have hode_re :
      ((W6_mod24 (tauIm u)).re) ^ 2 =
        16 * (f24Im u) ^ 2 * (AIm u * BIm u) ^ 3 *
          ((AIm u) ^ 2 + 2 * (AIm u * BIm u) - 3 * (BIm u) ^ 2) := by
    apply Complex.ofReal_injective
    push_cast at hode ⊢
    exact hode
  dsimp [xImDeriv, xIm]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have halg :
      (4 * Real.pi * (W6_mod24 (tauIm u)).re / (AIm u * BIm u * (AIm u - BIm u) ^ 2) /
          (4 * Real.pi)) ^ 2 =
        ((W6_mod24 (tauIm u)).re) ^ 2 / ((AIm u * BIm u) ^ 2 * (AIm u - BIm u) ^ 4) := by
    field_simp [hpi_ne, hA_pos.ne', hB_pos.ne', hAB_pos.ne']
  rw [halg, hode_re]
  field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
  ring

private theorem tendsto_tauIm_atTop : Tendsto tauIm atTop atImInfty := by
  rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
  have hev : (UpperHalfPlane.im ∘ tauIm) =ᶠ[atTop] id := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have him : 0 < (Complex.I * (u : ℂ)).im := by simp [Complex.mul_im, hu]
    dsimp [tauIm]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    simp [Complex.mul_im]
  exact Filter.tendsto_id.congr' hev.symm

private theorem tendsto_thetaSqScale_tauIm_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun u : ℝ ↦ (thetaSqScale m (tauIm u)).re) atTop (𝓝 (1 : ℝ)) := by
  have ht_z : Tendsto (thetaSqScale m) atImInfty (𝓝 (1 : ℂ)) := by
    simpa [thetaScaleLimit, hm.ne', thetaBaseLimit, chi4, chi4Int] using
      tendsto_thetaSqScale_slash_atImInfty m hm 1
  have ht_u : Tendsto (fun u : ℝ ↦ thetaSqScale m (tauIm u)) atTop (𝓝 (1 : ℂ)) :=
    ht_z.comp tendsto_tauIm_atTop
  change Tendsto (Complex.re ∘ fun u : ℝ ↦ thetaSqScale m (tauIm u)) atTop (𝓝 ((1 : ℂ).re))
  exact (Complex.continuous_re.tendsto (1 : ℂ)).comp ht_u

private theorem tendsto_xIm_atTop : Tendsto xIm atTop atTop := by
  have hA : Tendsto AIm atTop (𝓝 (1 : ℝ)) := tendsto_thetaSqScale_tauIm_atTop (by decide)
  have hB : Tendsto BIm atTop (𝓝 (1 : ℝ)) := tendsto_thetaSqScale_tauIm_atTop (by decide)
  have hden0 : Tendsto (fun u : ℝ ↦ AIm u - BIm u) atTop (𝓝 (0 : ℝ)) := by
    simpa using hA.sub hB
  have hden_pos : Tendsto (fun u : ℝ ↦ AIm u - BIm u) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden0, by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      have hb := (AIm_BIm_real_and_bounds hu).2.2.2.2.2
      simp only [Set.mem_Ioi]; linarith⟩
  have hinv_top : Tendsto (fun u : ℝ ↦ (AIm u - BIm u)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_pos
  have h4 := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hinv_top
  refine tendsto_atTop_mono' atTop ?_ h4
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
  obtain ⟨_, _, _, _, h1B, hBA⟩ := AIm_BIm_real_and_bounds hu
  have hden : 0 < AIm u - BIm u := by linarith
  have hnum : 4 ≤ 2 * (AIm u + BIm u) := by linarith
  dsimp [xIm]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden.le)

private theorem tendsto_xIm_nhdsGT_zero : Tendsto xIm (𝓝[>] (0 : ℝ)) (𝓝 (4 : ℝ)) := by
  have htheta_S :
      ∀ (m : ℕ), 0 < m → m ∣ 24 → ∀ {u : ℝ}, 0 < u →
        thetaSqScale m (tauIm u) =
          (((1 / ((m : ℝ) * u) : ℝ) : ℂ)) *
            thetaSqScale (24 / m) (tauIm (1 / ((24 : ℝ) * u))) := by
    intro m hm hdvd u hu
    let t : ℝ := 1 / ((24 : ℝ) * u)
    have ht : 0 < t := by positivity
    dsimp [thetaSqScale, tauIm]
    have him1 : 0 < (Complex.I * (u : ℂ)).im := by simp [Complex.mul_im, hu]
    have him2 : 0 < (Complex.I * (t : ℂ)).im := by simp [Complex.mul_im, ht]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him1,
      UpperHalfPlane.ofComplex_apply_of_im_pos him2]
    let v : ℝ := 1 / ((m : ℝ) * u)
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hv_pos : 0 < v := by positivity
    let z_v : ℍ := ⟨Complex.I * (v : ℂ), by simp [Complex.mul_im, hv_pos]⟩
    have harg1 : (m : ℂ) * (Complex.I * (u : ℂ)) = ((ModularGroup.S • z_v : ℍ) : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]
      dsimp [z_v, v]
      have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      push_cast
      field_simp [hu_c, hm_c, Complex.I_ne_zero]
      rw [Complex.I_sq]
    rw [harg1, jacobiTheta_S_smul z_v, mul_pow]
    have hre_zv : -Complex.I * (z_v : ℂ) = (v : ℂ) := by
      dsimp [z_v]; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    rw [hre_zv, sq_cpow_half hv_ne]
    congr 3
    have hdiv_c : ((24 / m : ℕ) : ℂ) = (24 : ℂ) / (m : ℂ) := by
      have hmul : m * (24 / m) = 24 := Nat.mul_div_cancel' hdvd
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      apply mul_left_cancel₀ hm_ne
      calc (m : ℂ) * ((24 / m : ℕ) : ℂ) = ((m * (24 / m) : ℕ) : ℂ) := by push_cast; rfl
        _ = 24 := by rw [hmul]; norm_num
        _ = (m : ℂ) * ((24 : ℂ) / (m : ℂ)) := by field_simp [hm_ne]
    have hcoe_t : (({ coe := Complex.I * (t : ℂ), coe_im_pos := him2 } : ℍ) : ℂ) =
        Complex.I * (t : ℂ) := rfl
    have hcoe_zv : (z_v : ℂ) = Complex.I * (v : ℂ) := rfl
    rw [hcoe_t, hcoe_zv, hdiv_c]
    dsimp [t, v]
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp [hu_c, hm_c]
  have ht_top : Tendsto (fun u : ℝ ↦ 1 / ((24 : ℝ) * u)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 := Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < (24 : ℝ)⁻¹)
      tendsto_inv_nhdsGT_zero
    refine h1.congr fun u ↦ ?_
    ring
  have h6 : Tendsto (fun u : ℝ ↦ (thetaSqScale 6 (tauIm (1 / ((24 : ℝ) * u)))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    (tendsto_thetaSqScale_tauIm_atTop (m := 6) (by decide)).comp ht_top
  have h2 : Tendsto (fun u : ℝ ↦ (thetaSqScale 2 (tauIm (1 / ((24 : ℝ) * u)))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    (tendsto_thetaSqScale_tauIm_atTop (m := 2) (by decide)).comp ht_top
  have hev :
      xIm =ᶠ[𝓝[>] (0 : ℝ)]
        fun u : ℝ ↦
          (2 * (3 * (thetaSqScale 6 (tauIm (1 / ((24 : ℝ) * u)))).re +
                (thetaSqScale 2 (tauIm (1 / ((24 : ℝ) * u)))).re)) /
          (3 * (thetaSqScale 6 (tauIm (1 / ((24 : ℝ) * u)))).re -
                (thetaSqScale 2 (tauIm (1 / ((24 : ℝ) * u)))).re) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Set.mem_Ioi] at hu
    have hA_S := congrArg Complex.re (htheta_S 4 (by decide) (by decide) hu)
    have hB_S := congrArg Complex.re (htheta_S 12 (by decide) (by decide) hu)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hA_S hB_S
    change (thetaSqScale 4 (tauIm u)).re = (1 / ((4 : ℝ) * u)) *
      (thetaSqScale 6 (tauIm (1 / ((24 : ℝ) * u)))).re at hA_S
    change (thetaSqScale 12 (tauIm u)).re = (1 / ((12 : ℝ) * u)) *
      (thetaSqScale 2 (tauIm (1 / ((24 : ℝ) * u)))).re at hB_S
    set S6 : ℝ := (thetaSqScale 6 (tauIm (1 / ((24 : ℝ) * u)))).re
    set S2 : ℝ := (thetaSqScale 2 (tauIm (1 / ((24 : ℝ) * u)))).re
    dsimp [xIm, AIm, BIm]
    rw [hA_S, hB_S]
    have hnum_fac : 2 * (1 / (4 * u) * S6 + 1 / (12 * u) * S2) =
        (1 / (12 * u)) * (2 * (3 * S6 + S2)) := by field_simp [hu.ne']; ring
    have hden_fac : 1 / (4 * u) * S6 - 1 / (12 * u) * S2 =
        (1 / (12 * u)) * (3 * S6 - S2) := by field_simp [hu.ne']; ring
    rw [hnum_fac, hden_fac, mul_div_mul_left _ _ (by positivity)]
  have hlim :
      Tendsto
        (fun u : ℝ ↦
          (2 * (3 * (thetaSqScale 6 (tauIm (1 / ((24 : ℝ) * u)))).re +
                (thetaSqScale 2 (tauIm (1 / ((24 : ℝ) * u)))).re)) /
          (3 * (thetaSqScale 6 (tauIm (1 / ((24 : ℝ) * u)))).re -
                (thetaSqScale 2 (tauIm (1 / ((24 : ℝ) * u)))).re))
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 * (3 * 1 + 1)) / (3 * 1 - 1))) :=
    (((h6.const_mul 3).add h2).const_mul 2).div ((h6.const_mul 3).sub h2) (by norm_num)
  rw [show ((2 : ℝ) * (3 * 1 + 1)) / (3 * 1 - 1) = 4 by norm_num] at hlim
  exact hlim.congr' hev.symm

private theorem xImDeriv_pos_and_image :
    (∀ u : ℝ, 0 < u → 0 < xImDeriv u) ∧
      StrictMonoOn xIm (Set.Ioi (0 : ℝ)) ∧
      xIm '' Set.Ioi (0 : ℝ) = Set.Ioi (4 : ℝ) := by
  have hcont_tau : ContinuousOn tauIm (Set.Ioi (0 : ℝ)) :=
    UpperHalfPlane.continuousOn_ofComplex_I_mul.comp
      continuous_id.continuousOn (fun _ hu ↦ hu)
  have hcont_U : ContinuousOn (fun u : ℝ ↦ ((U_mod24 : ℍ → ℂ) (tauIm u)).re) (Set.Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      ((ModularFormClass.continuous U_mod24).comp_continuousOn hcont_tau)
  have hcont_V : ContinuousOn (fun u : ℝ ↦ ((V_mod24 : ℍ → ℂ) (tauIm u)).re) (Set.Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      ((ModularFormClass.continuous V_mod24).comp_continuousOn hcont_tau)
  have hcont_W6 : ContinuousOn (fun u : ℝ ↦ ((W6_mod24 : ℍ → ℂ) (tauIm u)).re) (Set.Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      ((ModularFormClass.continuous W6_mod24).comp_continuousOn hcont_tau)
  have hcont_A : ContinuousOn AIm (Set.Ioi 0) := by
    refine (Continuous.comp_continuousOn Real.continuous_sqrt hcont_U).congr fun u hu ↦ ?_
    obtain ⟨h1, _, _, _, h1B, hBA⟩ := AIm_BIm_real_and_bounds hu
    have hmul : (U_mod24 : ℍ → ℂ) (tauIm u) = (((AIm u) ^ 2 : ℝ) : ℂ) := by
      change thetaSqScale 4 (tauIm u) * thetaSqScale 4 (tauIm u) = _
      rw [h1]; push_cast; ring
    symm
    change Real.sqrt (((U_mod24 : ℍ → ℂ) (tauIm u)).re) = AIm u
    rw [hmul, Complex.ofReal_re, Real.sqrt_sq (by linarith)]
  have hcont_B : ContinuousOn BIm (Set.Ioi 0) := by
    refine (Continuous.comp_continuousOn Real.continuous_sqrt hcont_V).congr fun u hu ↦ ?_
    obtain ⟨_, h2, _, _, h1B, _⟩ := AIm_BIm_real_and_bounds hu
    have hmul : (V_mod24 : ℍ → ℂ) (tauIm u) = (((BIm u) ^ 2 : ℝ) : ℂ) := by
      change thetaSqScale 12 (tauIm u) * thetaSqScale 12 (tauIm u) = _
      rw [h2]; push_cast; ring
    symm
    change Real.sqrt (((V_mod24 : ℍ → ℂ) (tauIm u)).re) = BIm u
    rw [hmul, Complex.ofReal_re, Real.sqrt_sq (by linarith)]
  have hcont_xIm : ContinuousOn xIm (Set.Ioi 0) :=
    fun u hu ↦ (hasDerivAt_xIm_and_sq_eq hu).1.continuousAt.continuousWithinAt
  have hcont_dx : ContinuousOn xImDeriv (Set.Ioi 0) := by
    refine (continuousOn_const.mul hcont_W6).div
      ((hcont_A.mul hcont_B).mul ((hcont_A.sub hcont_B).pow 2)) fun u hu ↦ ?_
    obtain ⟨_, _, _, _, h1B, hBA⟩ := AIm_BIm_real_and_bounds hu
    have : 0 < AIm u := by linarith
    have : 0 < BIm u := by linarith
    have : 0 < AIm u - BIm u := by linarith
    positivity
  have hdx_ne : ∀ u : ℝ, 0 < u → xImDeriv u ≠ 0 := by
    intro u hu h0
    obtain ⟨_, hsq⟩ := hasDerivAt_xIm_and_sq_eq hu
    obtain ⟨_, _, _, _, h1B, hBA⟩ := AIm_BIm_real_and_bounds hu
    have hf_pos := (x024CuspForm_tauIm_eq_ofReal_and_pos hu).2
    have hx_gt2 : 2 < xIm u := by
      dsimp [xIm]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hrhs_pos : 0 < (f24Im u) ^ 2 * ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) := by
      have : 0 < xIm u + 2 := by linarith
      have : 0 < xIm u - 1 := by linarith
      have : 0 < xIm u - 2 := by linarith
      positivity
    rw [h0, zero_div, zero_pow (by decide)] at hsq
    linarith
  have hnot_all_neg : ¬ ∀ u : ℝ, 0 < u → xImDeriv u < 0 := by
    intro hall
    have hdiff_int : DifferentiableOn ℝ xIm (interior (Set.Ioi (0 : ℝ))) := by
      intro u hu
      rw [isOpen_Ioi.interior_eq] at hu
      exact (hasDerivAt_xIm_and_sq_eq hu).1.differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn xIm (Set.Ioi (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont_xIm hdiff_int fun u hu ↦ ?_
      rw [isOpen_Ioi.interior_eq] at hu
      rw [(hasDerivAt_xIm_and_sq_eq hu).1.deriv]
      exact (hall u hu).le
    have hev := (tendsto_xIm_atTop.eventually_gt_atTop (xIm 1)).and
      (Filter.eventually_ge_atTop (1 : ℝ))
    obtain ⟨u, hu_gt, hu_ge1⟩ := hev.exists
    have hle : xIm u ≤ xIm 1 := hanti (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
      (by simp only [Set.mem_Ioi]; linarith) hu_ge1
    linarith
  push Not at hnot_all_neg
  obtain ⟨u₁, hu₁_pos, hu₁_nn⟩ := hnot_all_neg
  have hu₁_dx_pos : 0 < xImDeriv u₁ :=
    lt_of_le_of_ne hu₁_nn (hdx_ne u₁ hu₁_pos).symm
  have hdx_pos : ∀ u : ℝ, 0 < u → 0 < xImDeriv u := by
    intro u hu
    by_contra hle
    have hneg : xImDeriv u < 0 := lt_of_le_of_ne (not_lt.mp hle) (hdx_ne u hu)
    let a := min u u₁
    let b := max u u₁
    have ha_pos : 0 < a := lt_min hu hu₁_pos
    have hab : a ≤ b := min_le_max
    have hsub_Ioi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
    rcases le_total u u₁ with hle_u | hle_u1
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (xImDeriv a) (xImDeriv b) := by
        dsimp [a, b]; rw [min_eq_left hle_u, max_eq_right hle_u]
        exact ⟨hneg.le, hu₁_dx_pos.le⟩
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hab (hcont_dx.mono hsub_Ioi) h0_mem
      exact hdx_ne c (hsub_Ioi hc_mem) hc0
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (xImDeriv b) (xImDeriv a) := by
        dsimp [a, b]; rw [min_eq_right hle_u1, max_eq_left hle_u1]
        exact ⟨hneg.le, hu₁_dx_pos.le⟩
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hab (hcont_dx.mono hsub_Ioi) h0_mem
      exact hdx_ne c (hsub_Ioi hc_mem) hc0
  have hstrict : StrictMonoOn xIm (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hcont_xIm fun u hu ↦ ?_
    rw [isOpen_Ioi.interior_eq] at hu
    rw [(hasDerivAt_xIm_and_sq_eq hu).1.deriv]
    exact hdx_pos u hu
  refine ⟨hdx_pos, hstrict, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu2_pos : 0 < u / 2 := by linarith
    have hlt_mid : xIm (u / 2) < xIm u := hstrict hu2_pos hu (by linarith)
    have hge4 : 4 ≤ xIm (u / 2) := by
      refine le_of_tendsto tendsto_xIm_nhdsGT_zero ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hu2_pos)] with v hv_pos hv_lt
      exact (hstrict hv_pos hu2_pos hv_lt).le
    linarith
  · intro hy
    have hev_a : ∀ᶠ v in 𝓝[>] (0 : ℝ), xIm v < y ∧ 0 < v :=
      (tendsto_xIm_nhdsGT_zero.eventually (isOpen_Iio.mem_nhds hy)).and self_mem_nhdsWithin
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨a, ha_lt_y, ha_pos⟩ := hev_a.exists
    have hev_b : ∀ᶠ v in atTop, y < xIm v ∧ a ≤ v :=
      (tendsto_xIm_atTop.eventually_gt_atTop y).and (Filter.eventually_ge_atTop a)
    obtain ⟨b, hb_gt_y, hab⟩ := hev_b.exists
    have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
    obtain ⟨c, hc_mem, hcy⟩ :=
      intermediate_value_Icc hab (hcont_xIm.mono hsub) ⟨ha_lt_y.le, hb_gt_y.le⟩
    exact ⟨c, hsub hc_mem, hcy⟩

/-- `f24Im` is Bochner-integrable on `(0, ∞)`. -/
theorem integrableOn_f24Im_Ioi_zero : IntegrableOn f24Im (Set.Ioi (0 : ℝ)) := by
  have hint := integrableOn_cuspForm_imagAxis x024CuspForm
  exact Complex.reCLM.integrable_comp hint

/-- Strict positivity of the cusp-form period integral `0 < ∫ u in Ioi 0, f24Im u`. -/
theorem integral_f24Im_pos : 0 < ∫ u : ℝ in Set.Ioi (0 : ℝ), f24Im u := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      (x024CuspForm_tauIm_eq_ofReal_and_pos hu).2.le)
    integrableOn_f24Im_Ioi_zero]
  have hsupp : Function.support f24Im ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
    exact ⟨fun h ↦ h.2, fun hu ↦ ⟨(x024CuspForm_tauIm_eq_ofReal_and_pos hu).2.ne', hu⟩⟩
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Direct proof of `IntegrableOn (fun x ↦ 2 / √(realCubic x024Curve x)) (realPosLocus x024Curve)`
via `xIm : (0, ∞) → (4, ∞)` and the `2`-torsion Möbius involutions `ψ` and `ϕ`. -/
theorem integrableOn_realPeriod_x024Curve :
    IntegrableOn (fun x : ℝ ↦ 2 / Real.sqrt (realCubic x024Curve x))
      (realPosLocus x024Curve) := by
  let g : ℝ → ℝ := fun t ↦ 2 / Real.sqrt (realCubic x024Curve t)
  obtain ⟨hdx_pos, hstrict, himg⟩ := xImDeriv_pos_and_image
  have hderiv_xIm : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt xIm (xImDeriv u) (Set.Ioi (0 : ℝ)) u :=
    fun u hu ↦ (hasDerivAt_xIm_and_sq_eq hu).1.hasDerivWithinAt
  have hint_4 : IntegrableOn g (Set.Ioi (4 : ℝ)) := by
    rw [← himg,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hderiv_xIm hstrict.injOn g]
    have h4pi_int : IntegrableOn (fun u : ℝ ↦ (4 * Real.pi) * f24Im u) (Set.Ioi (0 : ℝ)) :=
      integrableOn_f24Im_Ioi_zero.const_mul (4 * Real.pi)
    refine h4pi_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hu
    have hdx_u : 0 < xImDeriv u := hdx_pos u hu
    have hf_u : 0 < f24Im u := (x024CuspForm_tauIm_eq_ofReal_and_pos hu).2
    have hx_gt4 : 4 < xIm u := by
      have hmem : xIm u ∈ xIm '' Set.Ioi (0 : ℝ) := ⟨u, hu, rfl⟩
      rwa [himg] at hmem
    have hcub_pos : 0 < (xIm u + 2) * (xIm u - 1) * (xIm u - 2) := by
      have : 0 < xIm u + 2 := by linarith
      have : 0 < xIm u - 1 := by linarith
      have : 0 < xIm u - 2 := by linarith
      positivity
    obtain ⟨_, hsq⟩ := hasDerivAt_xIm_and_sq_eq hu
    have hsqrt_eq :
        xImDeriv u / (4 * Real.pi) =
          f24Im u * Real.sqrt ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) := by
      have h1 := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (by positivity),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf_u.le] at h1
      exact h1
    dsimp [g]
    rw [abs_of_pos hdx_u, realCubic_x024Curve,
      show (4 : ℝ) * ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) =
        (2 : ℝ) ^ 2 * ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hrt_ne : Real.sqrt ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr hcub_pos).ne'
    have hdx_val : xImDeriv u =
        (4 * Real.pi) * f24Im u * Real.sqrt ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) := by
      have : (4 * Real.pi) ≠ 0 := by positivity
      linarith [(div_eq_iff this).mp hsqrt_eq]
    rw [hdx_val]
    field_simp [hrt_ne]
  let ψ : ℝ → ℝ := fun t ↦ 2 + 4 / (t - 2)
  have hψ_img : ψ '' Set.Ioi (4 : ℝ) = Set.Ioo (2 : ℝ) 4 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht2 : 0 < t - 2 := by linarith
      refine ⟨by dsimp [ψ]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) ht2], ?_⟩
      dsimp [ψ]; rw [← sub_pos]
      have : 4 - (2 + 4 / (t - 2)) = 2 * (t - 4) / (t - 2) := by field_simp [ht2.ne']; ring
      rw [this]; exact div_pos (by linarith) ht2
    · rintro ⟨hy1, hy2⟩
      have hy_pos : 0 < y - 2 := by linarith
      refine ⟨2 + 4 / (y - 2), ?_, ?_⟩
      · rw [← sub_pos]
        have : (2 + 4 / (y - 2)) - 4 = 2 * (4 - y) / (y - 2) := by field_simp [hy_pos.ne']; ring
        rw [this]; exact div_pos (by linarith) hy_pos
      · dsimp [ψ]
        have hden : (2 + 4 / (y - 2)) - 2 = 4 / (y - 2) := by ring
        rw [hden]; field_simp [hy_pos.ne']; ring
  have hψ_inj : Set.InjOn ψ (Set.Ioi (4 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp [ψ] at h
    have h1 : 0 < t₁ - 2 := by simp only [Set.mem_Ioi] at ht₁; linarith
    have h2 : 0 < t₂ - 2 := by simp only [Set.mem_Ioi] at ht₂; linarith
    have hdiv : 4 / (t₁ - 2) = 4 / (t₂ - 2) := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hdiv; linarith
  have hψ_deriv : ∀ t ∈ Set.Ioi (4 : ℝ),
      HasDerivWithinAt ψ (-4 / (t - 2) ^ 2) (Set.Ioi (4 : ℝ)) t := by
    intro t ht
    have ht2 : t - 2 ≠ 0 := by simp only [Set.mem_Ioi] at ht; linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 4 / (x - 2)) (-4 / (t - 2) ^ 2) t := by
      simpa [div_eq_mul_inv, sq] using (hd1.inv ht2).const_mul (4 : ℝ)
    have hd3 : HasDerivAt ψ (0 + (-4 / (t - 2) ^ 2)) t :=
      (hasDerivAt_const t (2 : ℝ)).add hd2
    rw [zero_add] at hd3; exact hd3.hasDerivWithinAt
  have hint_24 : IntegrableOn g (Set.Ioo (2 : ℝ) 4) := by
    rw [← hψ_img,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hψ_deriv hψ_inj g]
    refine hint_4.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at ht
    have ht2 : 0 < t - 2 := by linarith
    have hrc_pos : 0 < realCubic x024Curve t := by
      rw [realCubic_x024Curve]
      have : 0 < t + 2 := by linarith
      have : 0 < t - 1 := by linarith
      positivity
    dsimp [g, ψ]
    rw [neg_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / (t - 2) ^ 2)]
    have hcub_ψ :
        realCubic x024Curve (2 + 4 / (t - 2)) =
          (4 / (t - 2) ^ 2) ^ 2 * realCubic x024Curve t := by
      rw [realCubic_x024Curve, realCubic_x024Curve]; field_simp [ht2.ne']; ring
    rw [hcub_ψ, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / (t - 2) ^ 2)]
    have hsq_ne : Real.sqrt (realCubic x024Curve t) ≠ 0 := (Real.sqrt_pos.mpr hrc_pos).ne'
    field_simp [ht2.ne', hsq_ne]
  have hint_Ioc24 : IntegrableOn g (Set.Ioc (2 : ℝ) 4) :=
    hint_24.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
  have hIoi2_union : Set.Ioi (2 : ℝ) = Set.Ioc 2 4 ∪ Set.Ioi 4 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hx; by_cases h4 : x ≤ 4; exact Or.inl ⟨hx, h4⟩; exact Or.inr (by linarith)
    · rintro (⟨hx, _⟩ | hx) <;> linarith
  have hint_2 : IntegrableOn g (Set.Ioi (2 : ℝ)) := by
    rw [hIoi2_union]; exact hint_Ioc24.union hint_4
  let ϕ : ℝ → ℝ := fun t ↦ -2 + 12 / (t + 2)
  have hϕ_img : ϕ '' Set.Ioi (2 : ℝ) = Set.Ioo (-2 : ℝ) 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht2 : 0 < t + 2 := by linarith
      refine ⟨by dsimp [ϕ]; linarith [div_pos (by norm_num : (0 : ℝ) < 12) ht2], ?_⟩
      dsimp [ϕ]; rw [← sub_pos]
      have : 1 - (-2 + 12 / (t + 2)) = 3 * (t - 2) / (t + 2) := by field_simp [ht2.ne']; ring
      rw [this]; exact div_pos (by linarith) ht2
    · rintro ⟨hy1, hy2⟩
      have hy_pos : 0 < y + 2 := by linarith
      refine ⟨-2 + 12 / (y + 2), ?_, ?_⟩
      · rw [← sub_pos]
        have : (-2 + 12 / (y + 2)) - 2 = 4 * (1 - y) / (y + 2) := by field_simp [hy_pos.ne']; ring
        rw [this]; exact div_pos (by linarith) hy_pos
      · dsimp [ϕ]
        have hden : (-2 + 12 / (y + 2)) + 2 = 12 / (y + 2) := by ring
        rw [hden]; field_simp [hy_pos.ne']; ring
  have hϕ_inj : Set.InjOn ϕ (Set.Ioi (2 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp [ϕ] at h
    have h1 : 0 < t₁ + 2 := by simp only [Set.mem_Ioi] at ht₁; linarith
    have h2 : 0 < t₂ + 2 := by simp only [Set.mem_Ioi] at ht₂; linarith
    have hdiv : 12 / (t₁ + 2) = 12 / (t₂ + 2) := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hdiv; linarith
  have hϕ_deriv : ∀ t ∈ Set.Ioi (2 : ℝ),
      HasDerivWithinAt ϕ (-12 / (t + 2) ^ 2) (Set.Ioi (2 : ℝ)) t := by
    intro t ht
    have ht2 : t + 2 ≠ 0 := by simp only [Set.mem_Ioi] at ht; linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x + 2) 1 t := by
      simpa using (hasDerivAt_id t).add_const (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 12 / (x + 2)) (-12 / (t + 2) ^ 2) t := by
      simpa [div_eq_mul_inv, sq] using (hd1.inv ht2).const_mul (12 : ℝ)
    have hd3 : HasDerivAt ϕ (0 + (-12 / (t + 2) ^ 2)) t :=
      (hasDerivAt_const t (-2 : ℝ)).add hd2
    rw [zero_add] at hd3; exact hd3.hasDerivWithinAt
  have hint_left : IntegrableOn g (Set.Ioo (-2 : ℝ) 1) := by
    rw [← hϕ_img,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hϕ_deriv hϕ_inj g]
    refine hint_2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at ht
    have ht2 : 0 < t + 2 := by linarith
    have hrc_pos : 0 < realCubic x024Curve t := by
      rw [realCubic_x024Curve]
      have : 0 < t - 1 := by linarith
      have : 0 < t - 2 := by linarith
      positivity
    dsimp [g, ϕ]
    rw [neg_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 12 / (t + 2) ^ 2)]
    have hcub_ϕ :
        realCubic x024Curve (-2 + 12 / (t + 2)) =
          (12 / (t + 2) ^ 2) ^ 2 * realCubic x024Curve t := by
      rw [realCubic_x024Curve, realCubic_x024Curve]; field_simp [ht2.ne']; ring
    rw [hcub_ϕ, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 / (t + 2) ^ 2)]
    have hsq_ne : Real.sqrt (realCubic x024Curve t) ≠ 0 := (Real.sqrt_pos.mpr hrc_pos).ne'
    field_simp [ht2.ne', hsq_ne]
  rw [realPosLocus_x024Curve]
  exact hint_left.union hint_2

/-- **Four-Fold `2`-Torsion Möbius Decomposition of `realPeriod x024Curve`**:
Via the two involutions `ϕ(t) = -2 + 12 / (t + 2)` (`(2, ∞) ↔ (-2, 1)`) and
`ψ(t) = 2 + 4 / (t - 2)` (`(4, ∞) ↔ (2, 4)`),
`realPeriod x024Curve = 4 * ∫ t in Set.Ioi 4, 2 / Real.sqrt (realCubic x024Curve t)`. -/
theorem realPeriod_x024Curve_eq_four_mul_Ioi_four :
    realPeriod x024Curve =
      4 * ∫ t : ℝ in Set.Ioi (4 : ℝ), 2 / Real.sqrt (realCubic x024Curve t) := by
  let g : ℝ → ℝ := fun t ↦ 2 / Real.sqrt (realCubic x024Curve t)
  have hint_all : IntegrableOn g (Set.Ioo (-2 : ℝ) 1 ∪ Set.Ioi (2 : ℝ)) := by
    rw [← realPosLocus_x024Curve]; exact integrableOn_realPeriod_x024Curve
  have hint_left : IntegrableOn g (Set.Ioo (-2 : ℝ) 1) :=
    hint_all.mono_set Set.subset_union_left
  have hint_right : IntegrableOn g (Set.Ioi (2 : ℝ)) :=
    hint_all.mono_set Set.subset_union_right
  have hdisj1 : Disjoint (Set.Ioo (-2 : ℝ) 1) (Set.Ioi (2 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_Ioo, Set.mem_Ioi] at hx1 hx2; linarith
  have hsplit1 :
      realPeriod x024Curve =
        (∫ t in Set.Ioo (-2 : ℝ) 1, g t) + (∫ t in Set.Ioi (2 : ℝ), g t) := by
    unfold realPeriod
    rw [realPosLocus_x024Curve,
      MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioi hint_left hint_right]
  let ϕ : ℝ → ℝ := fun t ↦ -2 + 12 / (t + 2)
  have hϕ_img : ϕ '' Set.Ioi (2 : ℝ) = Set.Ioo (-2 : ℝ) 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht2 : 0 < t + 2 := by linarith
      refine ⟨by dsimp [ϕ]; linarith [div_pos (by norm_num : (0 : ℝ) < 12) ht2], ?_⟩
      dsimp [ϕ]
      rw [← sub_pos]
      have : 1 - (-2 + 12 / (t + 2)) = 3 * (t - 2) / (t + 2) := by
        field_simp [ht2.ne']; ring
      rw [this]; exact div_pos (by linarith) ht2
    · rintro ⟨hy1, hy2⟩
      have hy_pos : 0 < y + 2 := by linarith
      refine ⟨-2 + 12 / (y + 2), ?_, ?_⟩
      · rw [← sub_pos]
        have : (-2 + 12 / (y + 2)) - 2 = 4 * (1 - y) / (y + 2) := by
          field_simp [hy_pos.ne']; ring
        rw [this]; exact div_pos (by linarith) hy_pos
      · dsimp [ϕ]
        have hden : (-2 + 12 / (y + 2)) + 2 = 12 / (y + 2) := by ring
        rw [hden]; field_simp [hy_pos.ne']; ring
  have hϕ_inj : Set.InjOn ϕ (Set.Ioi (2 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp [ϕ] at h
    have h1 : 0 < t₁ + 2 := by simp only [Set.mem_Ioi] at ht₁; linarith
    have h2 : 0 < t₂ + 2 := by simp only [Set.mem_Ioi] at ht₂; linarith
    have hdiv : 12 / (t₁ + 2) = 12 / (t₂ + 2) := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hdiv
    linarith
  have hϕ_deriv : ∀ t ∈ Set.Ioi (2 : ℝ),
      HasDerivWithinAt ϕ (-12 / (t + 2) ^ 2) (Set.Ioi (2 : ℝ)) t := by
    intro t ht
    have ht2 : t + 2 ≠ 0 := by simp only [Set.mem_Ioi] at ht; linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x + 2) 1 t := by
      simpa using (hasDerivAt_id t).add_const (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 12 / (x + 2)) (-12 / (t + 2) ^ 2) t := by
      simpa [div_eq_mul_inv, sq] using (hd1.inv ht2).const_mul (12 : ℝ)
    have hd3 : HasDerivAt ϕ (0 + (-12 / (t + 2) ^ 2)) t :=
      (hasDerivAt_const t (-2 : ℝ)).add hd2
    rw [zero_add] at hd3
    exact hd3.hasDerivWithinAt
  have hleft_eq_right : (∫ t in Set.Ioo (-2 : ℝ) 1, g t) = ∫ t in Set.Ioi (2 : ℝ), g t := by
    rw [← hϕ_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hϕ_deriv hϕ_inj g]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [Set.mem_Ioi] at ht
    have ht2 : 0 < t + 2 := by linarith
    have hrc_pos : 0 < realCubic x024Curve t := by
      rw [realCubic_x024Curve]
      have : 0 < t - 1 := by linarith
      have : 0 < t - 2 := by linarith
      positivity
    dsimp [g, ϕ]
    have habs : |-12 / (t + 2) ^ 2| = 12 / (t + 2) ^ 2 := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have hcub_ϕ :
        realCubic x024Curve (-2 + 12 / (t + 2)) =
          (12 / (t + 2) ^ 2) ^ 2 * realCubic x024Curve t := by
      rw [realCubic_x024Curve, realCubic_x024Curve]
      field_simp [ht2.ne']; ring
    rw [habs, hcub_ϕ, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 / (t + 2) ^ 2)]
    have hsq_ne : Real.sqrt (realCubic x024Curve t) ≠ 0 :=
      (Real.sqrt_pos.mpr hrc_pos).ne'
    field_simp [ht2.ne', hsq_ne]
  have hIoi2_union : Set.Ioi (2 : ℝ) = Set.Ioc 2 4 ∪ Set.Ioi 4 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hx; by_cases h4 : x ≤ 4; exact Or.inl ⟨hx, h4⟩; exact Or.inr (by linarith)
    · rintro (⟨hx, _⟩ | hx) <;> linarith
  have hdisj2 : Disjoint (Set.Ioc (2 : ℝ) 4) (Set.Ioi 4) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_Ioc, Set.mem_Ioi] at hx1 hx2; linarith
  have hsplit2 :
      (∫ t in Set.Ioi (2 : ℝ), g t) =
        (∫ t in Set.Ioo (2 : ℝ) 4, g t) + (∫ t in Set.Ioi (4 : ℝ), g t) := by
    conv_lhs => rw [hIoi2_union]
    rw [MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi
      (hint_right.mono_set (by rw [hIoi2_union]; exact Set.subset_union_left))
      (hint_right.mono_set (by rw [hIoi2_union]; exact Set.subset_union_right)),
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
  let ψ : ℝ → ℝ := fun t ↦ 2 + 4 / (t - 2)
  have hψ_img : ψ '' Set.Ioi (4 : ℝ) = Set.Ioo (2 : ℝ) 4 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht2 : 0 < t - 2 := by linarith
      refine ⟨by dsimp [ψ]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) ht2], ?_⟩
      dsimp [ψ]
      rw [← sub_pos]
      have : 4 - (2 + 4 / (t - 2)) = 2 * (t - 4) / (t - 2) := by
        field_simp [ht2.ne']; ring
      rw [this]; exact div_pos (by linarith) ht2
    · rintro ⟨hy1, hy2⟩
      have hy_pos : 0 < y - 2 := by linarith
      refine ⟨2 + 4 / (y - 2), ?_, ?_⟩
      · rw [← sub_pos]
        have : (2 + 4 / (y - 2)) - 4 = 2 * (4 - y) / (y - 2) := by
          field_simp [hy_pos.ne']; ring
        rw [this]; exact div_pos (by linarith) hy_pos
      · dsimp [ψ]
        have hden : (2 + 4 / (y - 2)) - 2 = 4 / (y - 2) := by ring
        rw [hden]; field_simp [hy_pos.ne']; ring
  have hψ_inj : Set.InjOn ψ (Set.Ioi (4 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp [ψ] at h
    have h1 : 0 < t₁ - 2 := by simp only [Set.mem_Ioi] at ht₁; linarith
    have h2 : 0 < t₂ - 2 := by simp only [Set.mem_Ioi] at ht₂; linarith
    have hdiv : 4 / (t₁ - 2) = 4 / (t₂ - 2) := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hdiv
    linarith
  have hψ_deriv : ∀ t ∈ Set.Ioi (4 : ℝ),
      HasDerivWithinAt ψ (-4 / (t - 2) ^ 2) (Set.Ioi (4 : ℝ)) t := by
    intro t ht
    have ht2 : t - 2 ≠ 0 := by simp only [Set.mem_Ioi] at ht; linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 4 / (x - 2)) (-4 / (t - 2) ^ 2) t := by
      simpa [div_eq_mul_inv, sq] using (hd1.inv ht2).const_mul (4 : ℝ)
    have hd3 : HasDerivAt ψ (0 + (-4 / (t - 2) ^ 2)) t :=
      (hasDerivAt_const t (2 : ℝ)).add hd2
    rw [zero_add] at hd3
    exact hd3.hasDerivWithinAt
  have hmid_eq_tail : (∫ t in Set.Ioo (2 : ℝ) 4, g t) = ∫ t in Set.Ioi (4 : ℝ), g t := by
    rw [← hψ_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hψ_deriv hψ_inj g]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [Set.mem_Ioi] at ht
    have ht2 : 0 < t - 2 := by linarith
    have hrc_pos : 0 < realCubic x024Curve t := by
      rw [realCubic_x024Curve]
      have : 0 < t + 2 := by linarith
      have : 0 < t - 1 := by linarith
      positivity
    dsimp [g, ψ]
    have habs : |-4 / (t - 2) ^ 2| = 4 / (t - 2) ^ 2 := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have hcub_ψ :
        realCubic x024Curve (2 + 4 / (t - 2)) =
          (4 / (t - 2) ^ 2) ^ 2 * realCubic x024Curve t := by
      rw [realCubic_x024Curve, realCubic_x024Curve]
      field_simp [ht2.ne']; ring
    rw [habs, hcub_ψ, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / (t - 2) ^ 2)]
    have hsq_ne : Real.sqrt (realCubic x024Curve t) ≠ 0 :=
      (Real.sqrt_pos.mpr hrc_pos).ne'
    field_simp [ht2.ne', hsq_ne]
  rw [hsplit1, hleft_eq_right, hsplit2, hmid_eq_tail]
  ring

/-- **Exact Central `L`-Value & Real-Period Ratio on `X₀(24)` (`L(f₂₄, 1) = (1 / 8) Ω⁺`)**:
Matches Feng–Liu–Pan–Tian (`arXiv:2405.11132v1`, Lemma A.1 & `ℒ(1) = 1`, where `#X₀(24)(ℚ)_tors = 8`
and `c₂ · c₃ = 4 · 2 = 8`, so `∏_p c_p / #tors² = 8 / 64 = 1 / 8`). -/
theorem modularHasseWeilL_x024CuspForm_one :
    modularHasseWeilL 24 x024CuspForm 1 =
      (((1 / 8 : ℝ) * realPeriod x024Curve : ℝ) : ℂ) := by
  obtain ⟨hdx_pos, hstrict, himg⟩ := xImDeriv_pos_and_image
  rw [modularHasseWeilL_one_eq_period_integral 24 x024CuspForm]
  have hreal_int :
      (∫ u : ℝ in Set.Ioi (0 : ℝ), x024CuspForm (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) =
        ((∫ u : ℝ in Set.Ioi (0 : ℝ), f24Im u : ℝ) : ℂ) := by
    have hcongr :
        (∫ u : ℝ in Set.Ioi (0 : ℝ), x024CuspForm (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) =
          ∫ u : ℝ in Set.Ioi (0 : ℝ), ((f24Im u : ℝ) : ℂ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      exact (x024CuspForm_tauIm_eq_ofReal_and_pos hu).1
    rw [hcongr]
    exact integral_ofReal
  rw [hreal_int]
  have hmain_real :
      (2 * Real.pi) * (∫ u : ℝ in Set.Ioi (0 : ℝ), f24Im u) =
        (1 / 8 : ℝ) * realPeriod x024Curve := by
    rw [← MeasureTheory.integral_const_mul, realPeriod_x024Curve_eq_four_mul_Ioi_four]
    let g : ℝ → ℝ := fun t ↦ 2 / Real.sqrt (realCubic x024Curve t)
    have hderiv_within : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt xIm (xImDeriv u) (Set.Ioi (0 : ℝ)) u :=
      fun u hu ↦ (hasDerivAt_xIm_and_sq_eq hu).1.hasDerivWithinAt
    have hinj : Set.InjOn xIm (Set.Ioi (0 : ℝ)) := hstrict.injOn
    have hsub_int :
        (∫ t : ℝ in Set.Ioi (4 : ℝ), g t) =
          ∫ u : ℝ in Set.Ioi (0 : ℝ), (4 * Real.pi) * f24Im u := by
      rw [← himg,
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul
          measurableSet_Ioi hderiv_within hinj g]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      simp only [Set.mem_Ioi] at hu
      have hdx_u : 0 < xImDeriv u := hdx_pos u hu
      have hf_u : 0 < f24Im u := (x024CuspForm_tauIm_eq_ofReal_and_pos hu).2
      have hx_gt4 : 4 < xIm u := by
        have hmem : xIm u ∈ xIm '' Set.Ioi (0 : ℝ) := ⟨u, hu, rfl⟩
        rwa [himg] at hmem
      have hcub_pos : 0 < (xIm u + 2) * (xIm u - 1) * (xIm u - 2) := by
        have : 0 < xIm u + 2 := by linarith
        have : 0 < xIm u - 1 := by linarith
        have : 0 < xIm u - 2 := by linarith
        positivity
      obtain ⟨_, hsq⟩ := hasDerivAt_xIm_and_sq_eq hu
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hsqrt_eq :
          xImDeriv u / (4 * Real.pi) =
            f24Im u * Real.sqrt ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) := by
        have h1 := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (by positivity),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf_u.le] at h1
        exact h1
      dsimp [g]
      rw [abs_of_pos hdx_u, realCubic_x024Curve,
        show (4 : ℝ) * ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) =
          (2 : ℝ) ^ 2 * ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hrt_ne : Real.sqrt ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) ≠ 0 :=
        (Real.sqrt_pos.mpr hcub_pos).ne'
      have hdx_val : xImDeriv u =
          (4 * Real.pi) * f24Im u * Real.sqrt ((xIm u + 2) * (xIm u - 1) * (xIm u - 2)) := by
        have : (4 * Real.pi) ≠ 0 := by positivity
        linarith [(div_eq_iff this).mp hsqrt_eq]
      rw [hdx_val]
      field_simp [hrt_ne]
    change (∫ u : ℝ in Set.Ioi (0 : ℝ), 2 * Real.pi * f24Im u) =
      (1 / 8 : ℝ) * (4 * ∫ t : ℝ in Set.Ioi (4 : ℝ), g t)
    rw [hsub_int]
    have hpull :
        (∫ u : ℝ in Set.Ioi (0 : ℝ), (4 * Real.pi) * f24Im u) =
          2 * ∫ u : ℝ in Set.Ioi (0 : ℝ), (2 * Real.pi) * f24Im u := by
      have hfn : (fun u : ℝ ↦ (4 * Real.pi) * f24Im u) =
          fun u : ℝ ↦ (2 : ℝ) * ((2 * Real.pi) * f24Im u) := by ext u; ring
      rw [hfn, MeasureTheory.integral_const_mul]
    rw [hpull]
    ring
  rw [← hmain_real]
  push_cast
  ring

/-- Strict positivity `0 < realPeriod x024Curve`. -/
theorem realPeriod_x024Curve_pos : 0 < realPeriod x024Curve := by
  have hL := modularHasseWeilL_x024CuspForm_one
  rw [modularHasseWeilL_one_eq_period_integral 24 x024CuspForm] at hL
  have hreal_int :
      (∫ u : ℝ in Set.Ioi (0 : ℝ), x024CuspForm (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) =
        ((∫ u : ℝ in Set.Ioi (0 : ℝ), f24Im u : ℝ) : ℂ) := by
    have hcongr :
        (∫ u : ℝ in Set.Ioi (0 : ℝ), x024CuspForm (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) =
          ∫ u : ℝ in Set.Ioi (0 : ℝ), ((f24Im u : ℝ) : ℂ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
        (x024CuspForm_tauIm_eq_ofReal_and_pos hu).1
    rw [hcongr]
    exact integral_ofReal
  rw [hreal_int] at hL
  have hre : (2 * Real.pi) * (∫ u : ℝ in Set.Ioi (0 : ℝ), f24Im u) =
      (1 / 8 : ℝ) * realPeriod x024Curve := by
    apply Complex.ofReal_injective
    push_cast at hL ⊢
    exact hL
  have hpos_lhs : 0 < (2 * Real.pi) * (∫ u : ℝ in Set.Ioi (0 : ℝ), f24Im u) :=
    mul_pos (mul_pos two_pos Real.pi_pos) integral_f24Im_pos
  linarith

/-- Strict positivity `0 < realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ))`. -/
theorem realWeierstrassPeriod_x024Curve_pos :
    0 < realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ)) := by
  rw [realWeierstrassPeriod_map_rat_eq_realPeriod]
  exact realPeriod_x024Curve_pos

/-- Exact period identity `(8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1 = realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ))`. -/
theorem eight_mul_modularHasseWeilL_x024CuspForm_one :
    (8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1 =
      (realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ)) : ℂ) := by
  rw [modularHasseWeilL_x024CuspForm_one, realWeierstrassPeriod_map_rat_eq_realPeriod]
  push_cast
  ring

end RealPeriodEvaluationAndBaseCurveBsdData

end TruthMines.CyclicCubicTwoPartBsd

end
