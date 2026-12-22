module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rectangle

/-! # Hecke's level-one converse theorem

The theorem in `HeckeConverse.Theorem` starts with Dirichlet coefficients and a completed function.
There is no modularity, imaginary-axis inversion, or contour-shift axiom in
its hypotheses. This is the holomorphic cuspidal level-one theorem, not a
general converse theorem for twisted GL(2) or GL(3) L-functions.
-/

@[expose] public section
noncomputable section

open Complex UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm Manifold Real

namespace TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

/-- Coefficient growth sufficient for absolute Dirichlet convergence on a
right half-plane and locally uniform convergence of the Fourier series. -/
def PolynomialGrowth (a : ℕ → ℂ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ d

/-- The usual gamma completion on its half-plane of absolute convergence. -/
def dirichletCompletion (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries a s

/-- Boundedness on each fixed, finite-width closed vertical strip. -/
def BoundedVerticalStrips (L : ℂ → ℂ) : Prop :=
  ∀ u v : ℝ, ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc u v → ‖L z‖ ≤ C

/-- A Fourier summand on the actual upper half-plane. -/
def fourierTerm (a : ℕ → ℂ) (τ : ℍ) (n : ℕ) : ℂ :=
  a n * Function.Periodic.qParam 1 (τ : ℂ) ^ n

/-- Exact statement of Hecke's entire cuspidal converse theorem at full level. -/
def LevelOneConverse : Prop :=
  ∀ (k : ℕ), 0 < k → Even k → ∀ (a : ℕ → ℂ), a 0 = 0 → PolynomialGrowth a →
    ∀ (L : ℂ → ℂ), Differentiable ℂ L → BoundedVerticalStrips L →
    (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → L s = dirichletCompletion a s) →
    (∀ s : ℂ, L s = Complex.I ^ k * L ((k : ℂ) - s)) →
    ∃ f : CuspForm 𝒮ℒ (k : ℤ), ∀ τ : ℍ, HasSum (fourierTerm a τ) (f τ)

/-- The bounded-strip contour kernel. A real center is permitted; the infinite-line
shift uses center zero and removes the Gaussian before any functional-equation reflection. -/
def stripKernel (ε c t : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((ε : ℂ) * (s - c) ^ 2 - t * s)

open ExtendedRiemannHypothesis.Rectangle in
theorem norm_stripKernel (ε c t x y : ℝ) :
    ‖stripKernel ε c t (xy x y)‖ =
      Real.exp (ε * ((x - c) ^ 2 - y ^ 2) - t * x) := by
  rw [stripKernel, Complex.norm_exp]
  congr 1
  simp [xy, pow_two, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.sub_im]

open ExtendedRiemannHypothesis.Rectangle in
/-- Genuine finite rectangle shift before removing the Gaussian. -/
theorem shift_finite (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (ε c t a b H : ℝ) :
    verticalEdge (fun s => L s * stripKernel ε c t s) b (-H) H -
      verticalEdge (fun s => L s * stripKernel ε c t s) a (-H) H =
    horizontalEdge (fun s => L s * stripKernel ε c t s) H a b -
      horizontalEdge (fun s => L s * stripKernel ε c t s) (-H) a b := by
  have hz : boundaryIntegral (fun s => L s * stripKernel ε c t s) a b (-H) H = 0 :=
    boundaryIntegral_zero (hL.mul (by unfold stripKernel; fun_prop)).differentiableOn
  unfold boundaryIntegral at hz
  linear_combination hz

/-- Assembly into Mathlib's `CuspForm`, using only the standard generators
and decay at the one cusp orbit of the full modular group. -/
theorem cuspForm_of_generators (k : ℤ) (f : ℍ → ℂ) (hf : MDiff f)
    (hs : f ∣[k] ModularGroup.S = f) (ht : f ∣[k] ModularGroup.T = f)
    (hz : UpperHalfPlane.IsZeroAtImInfty f) :
    ∃ g : CuspForm 𝒮ℒ k, ∀ τ, g τ = f τ := by
  have hall := SlashInvariantForm.slash_action_generators_SL2Z hs ht
  let g : CuspForm 𝒮ℒ k :=
    { toFun := f
      slash_action_eq' := fun A hA => by obtain ⟨A, rfl⟩ := hA; exact hall A
      holo' := hf
      zero_at_cusps' := fun hc => by
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rwa [hall] }
  exact ⟨g, fun _ => rfl⟩

end TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
