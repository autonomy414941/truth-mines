module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling
public import TruthMines.Results.SlicingSharpness.Statement
public import TruthMines.Results.FourierCritical.Statement
public import TruthMines.Results.MixedSlicing.Statement

/-!
# Statement: Sharp critical transport from mixed projected first distances

Specification for `sharp` and the admissibility/modulus definitions.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.Core.Analysis.SlicedTransport TruthMines.FourierCritical TruthMines.MixedSlicing

structure Setting (d : ℕ) (r q : ℝ) : Prop where
  dim : 2 < d
  low : 1 < r
  high : r < 2
  tail : 1 < q

/-- Power of the ratio of support radius to smoothing radius. -/
def spatial (d : ℕ) (r : ℝ) := 1 + tilt d r

def critical (d : ℕ) (r q : ℝ) := Scaling.point 1 (spatial d r) q

/-- The exact logarithmic powers in the original discrepancy variable. -/
def modulus (d : ℕ) (r q δ B : ℝ) :=
  let a := Scaling.weight (spatial d r) q
  (min B (depth δ))^(1-a) * (δ * (depth δ)^(1-r⁻¹))^a

/-- At and above log(1/δ) the upper bound only needs the weak tail. -/
structure Admissible {d : ℕ} (μ : Measure (Space d)) (q δ B : ℝ) : Prop where
  tail : Tails μ q 1
  moment : depth δ ≤ B ∨ (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ B)

end TruthMines.AngularMoments

namespace TruthMines.Results.AngularMoments

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport
open TruthMines.SlicingSharpness TruthMines.FourierCritical TruthMines.MixedSlicing
open TruthMines.AngularMoments

def Claim.sharp : Prop :=
  ∀ {d : ℕ} {r q : ℝ} [NeZero d] (_ : Setting d r q),
    let s := critical d r q
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {δ B : ℝ}, 0 < δ → 4*q ≤ depth δ → 1 ≤ B →
    (∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Admissible μ q δ B → Admissible ν q δ B → mixed μ ν r ≤ δ →
      ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        ∫ z, dist z.1 z.2 ^ s ∂γ ≤ C * modulus d r q δ B) ∧
    (∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R, Inside μ R ∧ Inside ν R) ∧ Tails μ q 1 ∧ Tails ν q 1 ∧
      (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ min B (depth δ)) ∧
      (Integrable (fun x => ‖x‖^q) ν ∧ ∫ x, ‖x‖^q ∂ν ≤ min B (depth δ)) ∧
      mixed μ ν r ≤ δ ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        c * modulus d r q δ B ≤ ∫ z, dist z.1 z.2 ^ s ∂γ)

end TruthMines.Results.AngularMoments
