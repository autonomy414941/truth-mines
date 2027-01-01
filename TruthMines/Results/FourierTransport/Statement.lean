module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling
public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic

/-!
# Statement: Sharp recovery of transport from Fourier distance

Specification for `quadratic`, `comparison`, `same_order`, `sharp_examples`,
and `quadratic_lower`, using the shared Core Fourier-discrepancy definitions.
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section


namespace TruthMines.Results.FourierTransport

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.Analysis.FourierTransport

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
