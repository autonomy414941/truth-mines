/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Witness
public import TruthMines.Results.TripleProductFiberObstruction.Statement.Induction

/-!
# Finite recovery for the two local triple-product fiber operations

Getz–Gu–Hsu–Leslie, arXiv:2503.21648v3, §§11.1–11.3, propose piecing
together Fourier transforms on two bundles. Consider the ordinary
vector operation in fixed row frames, with identifications constant
on the first-block geometric orbit, and the contracted Hankel operation of Getz–Gu–Hsu,
arXiv:2608.09446v2, (9.0.4). Include linear frame operations, arbitrary
sums and coefficient limits, compact exhaustion, and zeta restriction.

The two dihedral planes, including their duals and all base character
twists, are identified with induction of the very lines used in the
Tate factors. The quotient retains the Frobenius degree and maps the
full unit group onto the specified inertia.

On a tame component at 19 no family of such observations suffices for
the triple-product Artin ratio on any set of positive measure, even
allowing exceptional corrections and arbitrary nonlinear readout. The
ordered bound is exact at the level of common Euler responses. The
nonzero example of the two operations is independent of that sharpness.

The conclusion concerns this local assembly on the specified component.
It does not decide the global Poisson conjecture or exclude operations
that mix the first group coordinates with the other variables.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory Chart
open scoped Classical

/-- On this component the product of the two first inducing parameters
is r. Its square is the unramified part of the central character of
the GL₄ block. Impose the inverse product on the auxiliary lines. -/
def centralSide (s : Circle × Circle) : Side := (s.1,s.2,(s.1^2*s.2)⁻¹)

/-- Forget ordering and the two unramified quadratic self-twists.
The unordered pair records the eigenvalues of squared Frobenius
on the two inducing lines. -/
def squaredPair (r x : Circle) : Set Circle := {x^2,(r/x)^2}

/-- Only agreement on some progression is required. The readout
may use any family of zeta integrals, the side coordinates, the
determinant and the direct and dual character twists. -/
def successes {U Z ι : Type} [TopologicalSpace U] [MeasurableSpace Z]
    {k : ℕ} (D : InducingData) (w : Side → Twists) (β : Side → Fin (k+1) → Circle)
    (d : ι → Data D U) (slices : ι → Slice Z U)
    (rule : Information → (ι → ℂ) → ℕ → ℂ) : Set Label :=
  {p | Realizes (triple D.root (twists p) (w p.2) (β p.2))
    (rule (info D p) (fun i => zeta (d i) (slices i) p))}

/-- The success set is allowed to be nonmeasurable. Both nullity
assertions use inner measure. The second tests the lower-dimensional
central-character locus using its own parameter measure. -/
def RecoveryBound {k : ℕ} (w : Side → Twists) (β : Side → Fin (k+1) → Circle)
    (μ : Measure Label) (S : Set Label) : Prop :=
  (∀ s : Side, let X := {x | (x,s) ∈ S}
    (∀ x ∈ X, X ⊆ (candidates x s.1 (w s) (β s) : Set Circle)) ∧
    X.encard ≤ ↑(8*(k+1)) ∧ (squaredPair s.1 '' X).encard ≤ ↑(2*(k+1))) ∧
  (∀ A : Set Label, MeasurableSet A → A ⊆ S → μ A = 0) ∧
  (∀ A : Set (Circle × Circle × Circle), MeasurableSet A →
    (∀ p ∈ A, (p.1,centralSide p.2) ∈ S) →
    (Measure.haar.prod Measure.haar) A = 0)

/-- Sharpness here is a statement about simultaneous realizability of
the target ratios, with no claim to construct a global readout. -/
def Sharp (D : InducingData) : Prop :=
  ∀ k : ℕ, ∃ (r : Circle) (w : Twists) (β : Fin (k+1) → Circle) (f : ℕ → ℂ)
    (x : Fin (8*(k+1)) → Circle),
    Function.Injective x ∧ ∀ i, Realizes (triple D.root (inducing (x i) r) w β) f

/-- A compact geometric input works uniformly for every readout and
every family of outputs. The third rank is k+1, including rank three
for the (4,4,3) triple product. -/
def Claim.fiberRecovery : Prop :=
  Nonempty InducingData ∧ ∀ D : InducingData,
    InductionModel D ∧ HasHankel D ∧ Sharp D ∧ Nonempty (Probes D) ∧
    ∀ W : Probes D, ∃ T : Test,
      (∀ p L t, forward D W T p L t = if L = 0 ∧ t ∈ window T.R then 1 else 0) ∧
      Active D W T ∧
      ∀ (U Z ι : Type) [TopologicalSpace U] [LocallyCompactSpace U]
        [MeasurableSpace U] [MeasurableSpace Z] (μ : Measure Label) (ν : Measure U)
        [ν.IsOpenPosMeasure], ae μ = ae reference →
        ∀ (d : ι → Data D U), (∀ i, Produced D W T μ ν (d i)) →
        ∀ (slices : ι → Slice Z U) (k : ℕ) (w : Side → Twists)
          (β : Side → Fin (k+1) → Circle) (rule : Information → (ι → ℂ) → ℕ → ℂ),
          RecoveryBound w β μ (successes D w β d slices rule)

end TruthMines.Results.TripleProductFiberObstruction
