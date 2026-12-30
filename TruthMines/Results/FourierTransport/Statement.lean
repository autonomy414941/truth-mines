module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Statement: Sharp recovery of transport from Fourier distance

Specification for `quadratic`, `comparison`, `same_order`, `sharp_examples`,
and `quadratic_lower`, along with shared Fourier-discrepancy definitions.
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

def loss (d : ℕ) := (d:ℝ)/2

section Measures

variable {d : ℕ} (μ ν : Measure (Space d))

def error (ξ : Space d) := ‖charFun μ ξ - charFun ν ξ‖

def residual (ξ : Space d) := error μ ν ((2*π) • ξ)

/-- An upper bound for the Fourier distance of order p. This formulation also
accounts for pairs whose distance is infinite. -/
def Uniform (p D : ℝ) : Prop := 0 ≤ D ∧ ∀ ξ, error μ ν ξ ≤ D * ‖ξ‖ ^ p

/-- The weaker condition used in the upper bound. Only the mean square on
each frequency sphere is controlled. -/
structure Angular (p D : ℝ) : Prop where
  nn : 0 ≤ D
  bound : ∀ ξ, (∫ g, error μ ν (turn g ξ)^2 ∂orthHaar d) ≤ (D * ‖ξ‖ ^ p)^2

/-- The real-valued Fourier distance. Use under the hypothesis that some
finite uniform bound exists, as in the equal-barycentre case below. -/
def fourierDistance (p : ℝ) :=
  ⨆ ξ : Space d, error μ ν ξ / ‖ξ‖^p

end Measures

end TruthMines.FourierTransport

namespace TruthMines.Results.FourierTransport

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport TruthMines.FourierTransport

def Claim.quadratic : Prop :=
  ∀ {q : ℝ} (d : ℕ) [NeZero d], 2 < q →
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ},
    Integrable (fun x => ‖x‖^q) μ → Integrable (fun x => ‖x‖^q) ν →
    (∫ x, ‖x‖^q ∂μ) ≤ M → (∫ x, ‖x‖^q ∂ν) ≤ M →
    (∫ x, x ∂μ) = (∫ x, x ∂ν) →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ (2:ℕ)) η ∧
      ∫ z, dist z.1 z.2 ^ (2:ℕ) ∂η ≤
        C * M^((2 - 2 * (4/(4+d:ℝ)))/q) * fourierDistance μ ν 2 ^ (4/(4+d:ℝ))

def Claim.comparison : Prop :=
  ∀ {p q : ℝ} (d : ℕ) [NeZero d], 1 ≤ p → p < q →
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M D : ℝ},
    Tails μ q M → Tails ν q M → Angular μ ν p D →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (Scaling.point p (loss d) q)
        (Scaling.weakCost (loss d) q C M D) ∧
      ∀ t : ℝ, 0 < t → t < q → t ≠ Scaling.point p (loss d) q →
        Integrable (fun z => dist z.1 z.2 ^ t) η ∧
        ∫ z, dist z.1 z.2 ^ t ∂η ≤ Scaling.momentCost p (loss d) q C M D t

def Claim.same_order : Prop :=
  ∀ {p q : ℝ} (d : ℕ) [NeZero d], 1 ≤ p → p < q →
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M D : ℝ},
    Tails μ q M → Tails ν q M → Angular μ ν p D →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ p) η ∧
      ∫ z, dist z.1 z.2 ^ p ∂η ≤ C * M^((p - p * (2*p/(2*p+d)))/q) * D^(2*p/(2*p+d))

def Claim.sharp_examples : Prop :=
  ∀ {p : ℝ} (d : ℕ) [NeZero d], 0 < p →
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 < D → D ≤ 1 →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧ (∀ᵐ x ∂ν, ‖x‖ ≤ 1) ∧ Uniform μ ν p D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        (∀ᵐ z ∂η, c * D^((loss d+p)⁻¹) ≤ dist z.1 z.2) ∧
        ∀ t : ℝ, 0 < t → Integrable (fun z => dist z.1 z.2 ^ t) η ∧
          c^t * D^(t/(loss d+p)) ≤ ∫ z, dist z.1 z.2 ^ t ∂η

def Claim.quadratic_lower : Prop :=
  ∀ (d : ℕ) [NeZero d],
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 < D → D ≤ 1 →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧ (∀ᵐ x ∂ν, ‖x‖ ≤ 1) ∧
      (∫ x, x ∂μ) = (∫ x, x ∂ν) ∧ fourierDistance μ ν 2 ≤ D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ (2:ℕ)) η ∧
        c * D^(4/(4+d:ℝ)) ≤ ∫ z, dist z.1 z.2 ^ (2:ℕ) ∂η

end TruthMines.Results.FourierTransport
