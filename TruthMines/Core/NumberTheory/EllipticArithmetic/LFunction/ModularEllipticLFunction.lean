module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEulerCoefficients
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoAnalyticL

/-!
# Analytic continuation and functional equation of modular rational elliptic-curve L-functions

Connects Mathlib's canonical `WeierstrassCurve.LFunction` and `WeierstrassCurve.LSeries` to
`WeightTwoAnalyticL` and `RationalEulerCoefficients` under an explicit modularity witness
`ModularEllipticWitness E`. No proof of the Modularity Theorem itself is asserted: the witness
packages a genuine `f : CuspForm (Gamma0 N) 2` matching all positive Dirichlet coefficients of
`E.LFunction` together with its Fricke eigenvalue `ε ∈ {1, -1}` (global root number `w = -ε`).

From this modularity datum alone (without assuming Hasse bounds, convergence below `Re(s) = 2`,
or any functional equation), we deduce unconditionally:

1. Exact agreement of `M.weightTwoCoeffs` with `E.LFunction` at all `n : ℕ`, and at prime powers
   `p ^ k` with the canonical `ℤ_[p]` minimal-model local Euler series via
   `RationalEuler.ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff`.
2. Entire analytic continuation of `M.completedL`, `M.normalizedCompletedL`, and `M.analyticL`,
   with `LSeriesSummable ((↑) ∘ E.LFunction) s` and `M.analyticL s = E.LSeries s` for all
   `s : ℂ` with `3 / 2 < s.re`, plus uniqueness of entire continuation.
3. The Fricke functional equation
   `M.completedL s = M.rootNumber * (M.level : ℂ) ^ (1 - s) * M.completedL (2 - s)` and
   `M.normalizedCompletedL (2 - s) = M.rootNumber * M.normalizedCompletedL s`.
4. Finiteness and root-number parity of `analyticOrderAt M.analyticL 1`:
   `(-1 : ℂ) ^ (analyticOrderAt M.analyticL 1).toNat = M.rootNumber`, so `M.rootNumber = -1`
   implies `M.analyticL 1 = 0`.
5. Entire continuation, `Re(s) > 3 / 2` `LSeries` agreement, functional equation, and quadratic
   root-number parity for primitive Dirichlet twists `L(E, ψ, s)` of conductor coprime to `M.level`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ModularEllipticLFunction

open Complex Filter Set Topology CongruenceSubgroup
open scoped MatrixGroups ModularForm
open TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist.AnalyticCompletion
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAnalyticL

/-- Explicit modularity witness attaching a rational elliptic curve `E` to a level-`N`
weight-two cusp form `f` whose Fourier coefficients agree with Mathlib's `E.LFunction` and which
is a Fricke eigenform of eigenvalue `ε ∈ {1, -1}` (global root number `w = -ε`).

This structure takes modularity as an explicit datum; it does not assert or prove the Modularity
Theorem. -/
structure ModularEllipticWitness (E : WeierstrassCurve ℚ) [E.IsElliptic] where
  /-- Modularity level (conductor). -/
  level : ℕ
  /-- Positivity of the modularity level. -/
  [level_neZero : NeZero level]
  /-- Associated weight-two cusp form on `Γ₀(level)`. -/
  form : CuspForm (Gamma0 level) 2
  /-- Atkin–Lehner / Fricke eigenvalue `ε ∈ {1, -1}` in `form ∣[2] W_level = ε • form`. -/
  frickeSign : ℂ
  /-- Proof that `form` is a Fricke eigenform of eigenvalue `frickeSign`. -/
  isFricke : IsFrickeEigenform form frickeSign
  /-- Matching of all positive Fourier coefficients with Mathlib's `E.LFunction`. -/
  coeff_eq : ∀ n : ℕ, 0 < n → weightTwoCoeffs form n = (E.LFunction n : ℂ)

attribute [instance] ModularEllipticWitness.level_neZero

namespace ModularEllipticWitness

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] (M : ModularEllipticWitness E)

/-- The global root number `w(E) = -ε ∈ {1, -1}` appearing in `Λ*(E, 2 - s) = w(E) Λ*(E, s)`. -/
def rootNumber : ℂ := frickeRootNumber M.frickeSign

theorem rootNumber_eq_one_or_neg_one : M.rootNumber = 1 ∨ M.rootNumber = -1 := by
  unfold rootNumber frickeRootNumber
  rcases M.isFricke.1 with h | h <;> simp [h]

/-- Exact equality of Fourier and `E.LFunction` coefficients at every `n : ℕ`, including `0`. -/
theorem weightTwoCoeffs_eq_LFunction (n : ℕ) :
    weightTwoCoeffs M.form n = (E.LFunction n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weightTwoCoeffs_zero]
  · exact M.coeff_eq n hn

/-- Prime-power Fourier coefficients match the canonical `ℤ_[p]` minimal-model local Euler series
via `RationalEuler.ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff`. -/
theorem weightTwoCoeffs_prime_pow_eq_padic (p : ℕ) [Fact p.Prime] (k : ℕ) :
    weightTwoCoeffs M.form (p ^ k) =
      (((E.baseChange ℚ_[p]).localPowerSeries ℤ_[p]).coeff k : ℂ) := by
  rw [M.weightTwoCoeffs_eq_LFunction, ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff E p k]

theorem weightTwoCoeffs_one : weightTwoCoeffs M.form 1 = 1 := by
  rw [M.weightTwoCoeffs_eq_LFunction, (ratLFunction_isMultiplicative E).map_one, Int.cast_one]

theorem form_ne_zero : M.form ≠ 0 := by
  intro hz
  have h1 := M.weightTwoCoeffs_one
  rw [hz] at h1
  change (PowerSeries.coeff 1) (UpperHalfPlane.qExpansion 1 (0 : UpperHalfPlane → ℂ)) = 1 at h1
  simp [UpperHalfPlane.qExpansion_zero] at h1

/-- The completed Hasse–Weil `L`-function `Λ(E, s) = (2π)^(-s) Γ(s) L(E, s)`. -/
abbrev completedL : ℂ → ℂ := WeightTwoAnalyticL.completedL M.form

/-- The conductor-normalized completed Hasse–Weil `L`-function `Λ*(E, s) = N^(s/2) Λ(E, s)`. -/
abbrev normalizedCompletedL : ℂ → ℂ := WeightTwoAnalyticL.normalizedCompletedL M.form

/-- The entire uncompleted Hasse–Weil `L`-function `L(E, s)`. -/
abbrev analyticL : ℂ → ℂ := WeightTwoAnalyticL.analyticL M.form

theorem differentiable_completedL : Differentiable ℂ M.completedL :=
  WeightTwoAnalyticL.differentiable_completedL M.form

theorem differentiable_normalizedCompletedL : Differentiable ℂ M.normalizedCompletedL :=
  WeightTwoAnalyticL.differentiable_normalizedCompletedL M.form

theorem differentiable_analyticL : Differentiable ℂ M.analyticL :=
  WeightTwoAnalyticL.differentiable_analyticL M.form

include M in
theorem lseriesSummable_of_three_halves_lt_re {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    LSeriesSummable ((↑) ∘ E.LFunction) s := by
  have heq : ((↑) ∘ E.LFunction : ℕ → ℂ) = weightTwoCoeffs M.form :=
    funext fun n ↦ (M.weightTwoCoeffs_eq_LFunction n).symm
  rw [heq]
  exact lseriesSummable_weightTwoCoeffs M.form hs

include M in
theorem abscissaOfAbsConv_le :
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ ((3 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hs ↦
    M.lseriesSummable_of_three_halves_lt_re (by simpa using hs)

/-- Exact agreement of the entire continuation `M.analyticL` with Mathlib's
`WeierstrassCurve.LSeries` on the entire half-plane `3 / 2 < s.re`. -/
theorem analyticL_eq_LSeries {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    M.analyticL s = E.LSeries s := by
  change WeightTwoAnalyticL.analyticL M.form s = E.LSeries s
  rw [WeightTwoAnalyticL.analyticL_eq_LSeries M.form hs]
  have heq : weightTwoCoeffs M.form = ((↑) ∘ E.LFunction : ℕ → ℂ) :=
    funext M.weightTwoCoeffs_eq_LFunction
  rw [heq]
  rfl

theorem completedL_eq_archimedean_mul_LSeries {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    M.completedL s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * E.LSeries s := by
  change WeightTwoAnalyticL.completedL M.form s = _
  rw [completedL_eq_archimedean_mul_analyticL M.form (by linarith)]
  exact congrArg _ (M.analyticL_eq_LSeries hs)

/-- Uniqueness of entire analytic continuation from agreement with `E.LSeries` on any right
half-plane `σ₀ < s.re`. -/
theorem eq_analyticL_of_entire_eqOn_LSeries {L : ℂ → ℂ} (hL : Differentiable ℂ L) {σ₀ : ℝ}
    (hagree : ∀ s : ℂ, σ₀ < s.re → L s = E.LSeries s) : L = M.analyticL := by
  let s₀ : ℂ := ((max σ₀ (3 / 2) + 1 : ℝ) : ℂ)
  have h1 : AnalyticOnNhd ℂ L Set.univ := hL.differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ M.analyticL Set.univ :=
    M.differentiable_analyticL.differentiableOn.analyticOnNhd isOpen_univ
  have hev : L =ᶠ[𝓝 s₀] M.analyticL := by
    have hgt : max σ₀ (3 / 2) < s₀.re := by simp [s₀]
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hgt] with s hs
    have hσ : σ₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have h32 : (3 / 2 : ℝ) < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    rw [hagree s hσ, M.analyticL_eq_LSeries h32]
  exact funext fun s ↦
    h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ s₀) hev
      (Set.mem_univ s)

/-- Fricke functional equation `Λ(E, s) = w(E) * N^(1 - s) * Λ(E, 2 - s)`. -/
theorem completedL_functionalEquation (s : ℂ) :
    M.completedL s = M.rootNumber * (M.level : ℂ) ^ (1 - s) * M.completedL (2 - s) :=
  completedL_functionalEquation_of_fricke M.isFricke s

/-- Conductor-normalized Fricke functional equation `Λ*(E, 2 - s) = w(E) * Λ*(E, s)`. -/
theorem normalizedCompletedL_functionalEquation (s : ℂ) :
    M.normalizedCompletedL (2 - s) = M.rootNumber * M.normalizedCompletedL s :=
  normalizedCompletedL_functionalEquation_of_fricke M.isFricke s

theorem normalizedCompletedL_functionalEquation_symm (s : ℂ) :
    M.normalizedCompletedL s = M.rootNumber * M.normalizedCompletedL (2 - s) :=
  normalizedCompletedL_functionalEquation_of_fricke_symm M.isFricke s

theorem analyticL_one_eq_zero_of_rootNumber_eq_neg_one (hw : M.rootNumber = -1) :
    M.analyticL 1 = 0 :=
  analyticL_one_eq_zero_of_rootNumber_neg_one M.isFricke hw

theorem analyticOrderAt_analyticL_one_ne_top : analyticOrderAt M.analyticL 1 ≠ ⊤ :=
  (rootNumber_parity_of_fricke M.form_ne_zero M.isFricke).1

/-- Root-number parity theorem for modular rational elliptic curves:
`(-1)^ord_{s=1}(L(E, s)) = w(E)`. -/
theorem rootNumber_parity :
    (-1 : ℂ) ^ (analyticOrderAt M.analyticL 1).toNat = M.rootNumber :=
  (rootNumber_parity_of_fricke M.form_ne_zero M.isFricke).2

theorem even_analyticOrderAt_iff :
    Even (analyticOrderAt M.analyticL 1).toNat ↔ M.rootNumber = 1 :=
  even_analyticOrderAt_iff_of_fricke M.form_ne_zero M.isFricke

theorem odd_analyticOrderAt_iff :
    Odd (analyticOrderAt M.analyticL 1).toNat ↔ M.rootNumber = -1 :=
  odd_analyticOrderAt_iff_of_fricke M.form_ne_zero M.isFricke

section Twists

variable {q : ℕ} [NeZero q]

/-- The completed twisted Hasse–Weil `L`-function `Λ(E, ψ, s)`. -/
abbrev twistedCompletedL (ψ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  WeightTwoAnalyticL.twistedCompletedL M.form ψ

/-- The conductor-normalized twisted completion `Λ*(E, ψ, s) = (N q^2)^(s/2) Λ(E, ψ, s)`. -/
abbrev twistedNormalizedCompletedL (ψ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  WeightTwoAnalyticL.twistedNormalizedCompletedL M.form ψ

/-- The entire uncompleted twisted Hasse–Weil `L`-function `L(E, ψ, s)`. -/
abbrev twistedAnalyticL (ψ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  WeightTwoAnalyticL.twistedAnalyticL M.form ψ

theorem differentiable_twistedCompletedL (ψ : DirichletCharacter ℂ q) :
    Differentiable ℂ (M.twistedCompletedL ψ) :=
  WeightTwoAnalyticL.differentiable_twistedCompletedL M.form ψ

theorem differentiable_twistedNormalizedCompletedL (ψ : DirichletCharacter ℂ q) :
    Differentiable ℂ (M.twistedNormalizedCompletedL ψ) :=
  WeightTwoAnalyticL.differentiable_twistedNormalizedCompletedL M.form ψ

theorem differentiable_twistedAnalyticL (ψ : DirichletCharacter ℂ q) :
    Differentiable ℂ (M.twistedAnalyticL ψ) :=
  WeightTwoAnalyticL.differentiable_twistedAnalyticL M.form ψ

theorem twistedAnalyticL_eq_LSeries (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    M.twistedAnalyticL ψ s = LSeries (twist ψ ((↑) ∘ E.LFunction)) s := by
  change WeightTwoAnalyticL.twistedAnalyticL M.form ψ s = _
  rw [WeightTwoAnalyticL.twistedAnalyticL_eq_LSeries M.form ψ hψ hs]
  have heq : weightTwoCoeffs M.form = ((↑) ∘ E.LFunction : ℕ → ℂ) :=
    funext M.weightTwoCoeffs_eq_LFunction
  rw [heq]

theorem twistedCompletedL_functionalEquation (hcop : q.Coprime M.level)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (s : ℂ) :
    M.twistedCompletedL ψ s =
      twistedFrickeRootNumber M.level M.frickeSign ψ * ((M.level * q ^ 2 : ℕ) : ℂ) ^ (1 - s) *
        M.twistedCompletedL ψ⁻¹ (2 - s) :=
  twistedCompletedL_functionalEquation_of_fricke M.isFricke hcop ψ hψ s

theorem twistedNormalizedCompletedL_functionalEquation (hcop : q.Coprime M.level)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (s : ℂ) :
    M.twistedNormalizedCompletedL ψ s =
      twistedFrickeRootNumber M.level M.frickeSign ψ *
        M.twistedNormalizedCompletedL ψ⁻¹ (2 - s) :=
  twistedNormalizedCompletedL_functionalEquation_of_fricke M.isFricke hcop ψ hψ s

theorem twistedNormalizedCompletedL_functionalEquation_quadratic (hcop : q.Coprime M.level)
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) (hquad : ψ⁻¹ = ψ) (s : ℂ) :
    M.twistedNormalizedCompletedL ψ (2 - s) =
      (M.rootNumber * ψ (-(M.level : ZMod q))) * M.twistedNormalizedCompletedL ψ s :=
  WeightTwoAnalyticL.twistedNormalizedCompletedL_functionalEquation_quadratic M.isFricke hcop hψ hquad s

theorem twistedAnalyticL_one_eq_zero_of_quadratic_rootNumber_eq_neg_one
    (hcop : q.Coprime M.level) {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) (hquad : ψ⁻¹ = ψ)
    (hw : M.rootNumber * ψ (-(M.level : ZMod q)) = -1) :
    M.twistedAnalyticL ψ 1 = 0 :=
  WeightTwoAnalyticL.twistedAnalyticL_one_eq_zero_of_quadratic_rootNumber_neg_one M.isFricke hcop hψ hquad hw

theorem analyticOrderAt_twistedAnalyticL_one_eq_inv (hcop : q.Coprime M.level)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    analyticOrderAt (M.twistedAnalyticL ψ) 1 = analyticOrderAt (M.twistedAnalyticL ψ⁻¹) 1 :=
  WeightTwoAnalyticL.analyticOrderAt_twistedAnalyticL_one_eq_inv M.isFricke hcop ψ hψ

/-- Root-number parity for primitive quadratic twists of `L(E, s)`: no extra nonvanishing
hypothesis is needed since `E.LFunction 1 = 1` automatically gives `a₁ = 1 ≠ 0`. -/
theorem twisted_rootNumber_parity_of_quadratic (hcop : q.Coprime M.level)
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) (hquad : ψ⁻¹ = ψ) :
    analyticOrderAt (M.twistedAnalyticL ψ) 1 ≠ ⊤ ∧
      (-1 : ℂ) ^ (analyticOrderAt (M.twistedAnalyticL ψ) 1).toNat =
        M.rootNumber * ψ (-(M.level : ZMod q)) :=
  WeightTwoAnalyticL.twisted_rootNumber_parity_of_quadratic M.isFricke hcop hψ hquad
    ⟨1, Nat.coprime_one_left q, by rw [M.weightTwoCoeffs_one]; exact one_ne_zero⟩

end Twists

end ModularEllipticWitness

end TruthMines.Core.NumberTheory.EllipticArithmetic.ModularEllipticLFunction
