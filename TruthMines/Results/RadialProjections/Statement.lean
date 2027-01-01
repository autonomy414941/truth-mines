module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import TruthMines.Results.Zolotarev.Statement

/-!
# Statement: Sharp dependence on the moment in quantitative Cramér–Wold recovery

Specification for `upper` and `lower`, along with `Recovers`, `Attains`,
`momentRate`, and `weakRate`.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Zolotarev
open TruthMines.CramerWold (gap)

def surplus (p : ℕ) (q : ℝ) := (q-p)/q

def Feasible {d : ℕ} (μ ν : Measure (Space d)) (p : ℕ) (T : ℝ) :=
  ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
    Integrable (fun z => dist z.1 z.2 ^ p) γ ∧ ∫ z, dist z.1 z.2 ^ p ∂γ ≤ T

/-- Simultaneous control of the full coordinate Zolotarev distance and the cost
of an actual coupling. The test functions can have unbounded lower derivatives. -/
def Recovers {d : ℕ} (μ ν : Measure (Space d)) (p : ℕ) (T : ℝ) :=
  (∀ f, Coordinate f p → Integrable f μ ∧ Integrable f ν ∧ |gap μ ν f| ≤ T) ∧
    Feasible μ ν p T

/-- A single test lies below the cost of *every* plan for this pair. -/
def Attains {d : ℕ} (μ ν : Measure (Space d)) (p : ℕ) (T : ℝ) :=
  ∃ f, Coordinate f p ∧ Integrable f μ ∧ Integrable f ν ∧ T ≤ gap μ ν f ∧
    ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
      Integrable (fun z => dist z.1 z.2 ^ p) γ ∧ gap μ ν f ≤ ∫ z, dist z.1 z.2 ^ p ∂γ

def portion (p : ℕ) (q D : ℝ) := D / (surplus p q + D)

def momentRate (d p : ℕ) (q D : ℝ) := (portion p q D) ^ exponent d p

def weakRate (d p : ℕ) (q D : ℝ) :=
  q/(q-p) * (min D 1) ^ exponent d p

end TruthMines.RadialProjections

namespace TruthMines.Results.RadialProjections

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport
open TruthMines.Core.Analysis.FourierTransport TruthMines.Zolotarev TruthMines.RadialProjections

def Claim.upper : Prop :=
  ∀ {p : ℕ} (d : ℕ) [NeZero d], 0 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ {D q : ℝ} {μ ν : Measure (Space d)}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], 0 < D → Angular μ ν p D →
      ((p:ℝ) ≤ q → Moment μ q → Moment ν q → Recovers μ ν p (C * momentRate d p q D)) ∧
      ((p:ℝ) < q → Tails μ q 1 → Tails ν q 1 → Recovers μ ν p (C * weakRate d p q D))

def Claim.lower : Prop :=
  ∀ {d p : ℕ}, 2 ≤ d → 0 < p →
    ∃ c : ℝ, 0 < c ∧ ∀ {D q : ℝ}, 0 < D →
      ((p:ℝ) ≤ q → ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Moment μ q ∧ Moment ν q ∧ Projected μ ν p D ∧ Attains μ ν p (c * momentRate d p q D)) ∧
      ((p:ℝ) < q → ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Tails μ q 1 ∧ Tails ν q 1 ∧ Projected μ ν p D ∧ Attains μ ν p (c * weakRate d p q D))

end TruthMines.Results.RadialProjections
