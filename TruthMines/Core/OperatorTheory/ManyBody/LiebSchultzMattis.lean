/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.LocalHamiltonian
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-ring Lieb–Schultz–Mattis global twist

The finite-size global-twist theorem for a charge-conserving periodic chain.
See Lieb, Schultz and Mattis (1961), Appendix B, and Tasaki (2018),
Theorem 0 and Section 4.1, <https://arxiv.org/abs/1708.05186>.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {L r : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A root-of-unity phase at integral charge or charge moment `a`. -/
noncomputable def chargePhase (L : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (L : ℝ) : ℝ) : ℂ))

@[simp] theorem norm_chargePhase (L : ℕ) (a : ℤ) : ‖chargePhase L a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- The first moment of the onsite integral charge on the chosen cyclic cut. -/
def chargeMoment (q : σ → ℤ) (x : Configuration L σ) : ℤ :=
  ∑ i, (i.val : ℤ) * q (x i)

/-- The diagonal global twist; the two orientations have signs `1` and `-1`. -/
noncomputable def globalTwistMatrix (q : σ → ℤ) (sign : ℤ) :
    Matrix (Configuration L σ) (Configuration L σ) ℂ :=
  Matrix.diagonal fun x => chargePhase L (sign * chargeMoment q x)

/-- The explicit finite-size coefficient in the twist energy estimate. -/
noncomputable def lsmConstant (r : ℕ) (B : ℝ)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) : ℝ :=
  2 * Real.pi ^ 2 * (2 * B * (r : ℝ) ^ 2) ^ 2 * Real.sqrt (hsNormSq h)

/-- Draft target, not a theorem: a global twist gives an orthogonal low-energy state
in the same fractional-filling charge sector as any normalized momentum vector. -/
def liebSchultzMattisVariationalStatement [NeZero L] (hr : r ≤ L)
    (q : σ → ℤ) (B : ℝ) (M : ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (ψ : SpinSpace L σ) : Prop :=
  h.IsHermitian → PreservesLocalCharge q h → 0 ≤ B → (∀ s, |(q s : ℝ)| ≤ B) →
    ¬ (L : ℤ) ∣ M → InChargeSector q M ψ → ‖ψ‖ = 1 →
    (∃ κ : ℂ, translate ψ = κ • ψ) →
    ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
      let φ := (globalTwistMatrix q sign).toEuclideanLin ψ
      ‖φ‖ = 1 ∧ InChargeSector q M φ ∧ inner ℂ ψ φ = 0 ∧
        energy (periodicHamiltonian hr h) φ ≤
          energy (periodicHamiltonian hr h) ψ + lsmConstant r B h / (L : ℝ)

/-- Draft target, not a theorem: an orthogonal energy eigenstate in the same sector,
with energy within the explicit finite-size window above the sector ground state. -/
def liebSchultzMattisEigenstateStatement [NeZero L] (hr : r ≤ L)
    (q : σ → ℤ) (B : ℝ) (M : ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (ψ : SpinSpace L σ) (E₀ : ℝ) : Prop :=
  let H := periodicHamiltonian hr h
  h.IsHermitian → PreservesLocalCharge q h → 0 ≤ B → (∀ s, |(q s : ℝ)| ≤ B) →
    ¬ (L : ℤ) ∣ M → InChargeSector q M ψ → ‖ψ‖ = 1 →
    (∃ κ : ℂ, translate ψ = κ • ψ) → H.toEuclideanLin ψ = (E₀ : ℂ) • ψ →
    (∀ η : SpinSpace L σ, InChargeSector q M η → ‖η‖ = 1 → E₀ ≤ energy H η) →
    ∃ (E : ℝ) (φ : SpinSpace L σ),
      ‖φ‖ = 1 ∧ InChargeSector q M φ ∧ inner ℂ ψ φ = 0 ∧
      H.toEuclideanLin φ = (E : ℂ) • φ ∧ E₀ ≤ E ∧
        E ≤ E₀ + lsmConstant r B h / (L : ℝ)

end TruthMines.Core.OperatorTheory.ManyBody
