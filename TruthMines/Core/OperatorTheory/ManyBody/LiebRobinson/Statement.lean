module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SpinSupport

/-!
# A time-dependent Lieb–Robinson bound in finite volume

The physical model and the general weighted statement, proved in
`TimeDependent`. The propagator is part of the conclusion, not a hypothesis.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- A time-continuous interaction on a finite set of sites. Each term acts on
its designated tensor factors and is Hermitian throughout the time interval. -/
structure Interaction (d : ι → ℕ) (a b : ℝ) where
  term : Finset ι → ℝ → SpinOp d
  continuousOn_term : ∀ X, ContinuousOn (term X) (Icc a b)
  isHermitian_term : ∀ X t, t ∈ Icc a b → (term X t).IsHermitian
  supported_term : ∀ X t, t ∈ Icc a b → SupportedOn X (term X t)

/-- The actual Hamiltonian on the full finite tensor product. -/
def Interaction.hamiltonian (Φ : Interaction d a b) (t : ℝ) : SpinOp d :=
  ∑ Z ∈ (Finset.univ : Finset ι).powerset, Φ.term Z t

/-- The sites of X that meet a nonzero term crossing from X to its complement. -/
noncomputable def Interaction.boundary (Φ : Interaction d a b) (X : Finset ι) : Finset ι := by
  classical
  exact X.filter fun x => ∃ Z : Finset ι,
    x ∈ Z ∧ (Z ∩ X).Nonempty ∧ (Z \ X).Nonempty ∧ ∃ r ∈ Icc a b, Φ.term Z r ≠ 0

/-- Total interaction norm of the terms that contain both given sites.
The norm is the Hilbert-space operator norm. -/
noncomputable def Interaction.pairStrength
    (Φ : Interaction d a b) (x y : ι) (t : ℝ) : ℝ :=
  ∑ Z ∈ (Finset.univ : Finset ι).powerset,
    if x ∈ Z ∧ y ∈ Z then ‖Φ.term Z t‖ else 0

/-- Sum the decay weight over ordered pairs of sites in the two sets. -/
noncomputable def pairWeight (K : ι → ι → ℝ) (X Y : Finset ι) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, K x y

/-- A two-time unitary solution of the nonautonomous Schrödinger equation. -/
structure IsMatrixPropagator (H : ℝ → SpinOp d) (a b : ℝ)
    (U : ℝ → ℝ → SpinOp d) : Prop where
  identity : ∀ t ∈ Icc a b, U t t = 1
  unitary : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, U t s ∈ Matrix.unitaryGroup (SpinWord d) ℂ
  hasDerivWithinAt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    HasDerivWithinAt (fun r => U r s) ((-Complex.I) • (H t * U t s)) (Icc a b) t
  comp : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, U t r * U r s = U t s

/-- The propagator of the interaction's actual Hamiltonian. -/
abbrev IsPropagator (Φ : Interaction d a b) (U : ℝ → ℝ → SpinOp d) : Prop :=
  IsMatrixPropagator Φ.hamiltonian a b U

/-- Heisenberg evolution associated with the two-time propagator. -/
def heisenberg (U : ℝ → ℝ → SpinOp d) (t s : ℝ) (A : SpinOp d) : SpinOp d :=
  star (U t s) * A * U t s

/-- Target proposition: finite-dimensional, finite-volume form of Theorem 3.1 of
Nachtergaele, Sims and Young. The kernel K bounds spatial decay, C controls its
convolution, and the continuous nonnegative rate p bounds the interaction norm.
The conclusion constructs the propagator and gives the two-boundary estimate,
uniformly over time and all observables on disjoint supports. -/
noncomputable def TimeDependentCommutatorGoal
    (Φ : Interaction d a b) (K : ι → ι → ℝ) (C : ℝ) (p : ℝ → ℝ) : Prop :=
  a ≤ b →
  (∀ i, 0 < d i) →
  0 < C →
  (∀ x y, 0 ≤ K x y ∧ K x y = K y x) →
  (∀ x y, ∑ z, K x z * K z y ≤ C * K x y) →
  ContinuousOn p (Icc a b) →
  (∀ r ∈ Icc a b, 0 ≤ p r ∧ ∀ x y, Φ.pairStrength x y r ≤ p r * K x y) →
  ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧
    ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b →
      ∀ (X Y : Finset ι), Disjoint X Y →
        ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
          ‖⁅heisenberg U t s A, B⁆‖ ≤
            2 * ‖A‖ * ‖B‖ / C *
              (Real.exp (2 * C * (∫ r in (min s t)..(max s t), p r)) - 1) *
              min (pairWeight K (Φ.boundary X) Y) (pairWeight K X (Φ.boundary Y))

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
