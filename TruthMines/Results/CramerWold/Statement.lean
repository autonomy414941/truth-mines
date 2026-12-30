module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Statement: Quantitative Cramér–Wold with optimal dependence on the moment order

Specification for `finite_moment`, `max_sliced`, `weak_moment`, `max_sliced_weak`,
`examples`, `sharp_moment`, and `sharp_weak`, along with shared projected-line
and characteristic-function discrepancy vocabulary.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace

variable {d : ℕ}

def gap (μ ν : Measure (Space d)) (f : Space d → ℝ) := (∫ x, f x ∂μ) - ∫ x, f x ∂ν

def freq (ξ : Space d) := 2 * π * ‖ξ‖

def axis (i : Fin d) : Space d := EuclideanSpace.single i 1

def exponent (d : ℕ) := 2 / ((d:ℝ)+2)

structure Scalar where
  f : ℝ → ℝ
  zero : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ |x-y|

section Measures

variable (μ ν : Measure (Space d))

def phase (ξ : Space d) := charFun μ ((2*π) • ξ)

def defect (ξ : Space d) := ‖phase μ ξ - phase ν ξ‖ / freq ξ

def angular (ξ : Space d) := √(∫ g, defect μ ν (turn g ξ)^2 ∂orthHaar d)

/-- Supremum over frequency radii of the root-mean-square characteristic-function
difference divided by the frequency radius. -/
def discrepancy := ⨆ ξ, angular μ ν ξ

/-- The first Wasserstein distance in dual Lipschitz form. -/
def transport := ⨆ p : Probe d, |gap μ ν p.f|

/-- The dual first distance after orthogonal projection onto a unit direction. -/
def line (e : Space d) := ⨆ p : Scalar, |gap μ ν (fun x => p.f ⟪x,e⟫)|

/-- The max-sliced first distance. -/
def peak := ⨆ e : sphere (0:Space d) 1, line μ ν e.val

/-- The root mean square of the projected first distances. -/
def rms [NeZero d] := √(∫ g, line μ ν (turn g (e0 d))^2 ∂orthHaar d)

end Measures

end TruthMines.CramerWold

namespace TruthMines.Results.CramerWold

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport TruthMines.CramerWold

def Claim.finite_moment : Prop :=
  ∀ {d : ℕ} [NeZero d] {B q : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    0 < B → 1 < q →
    Integrable (fun x : Space d => ‖x‖^q) μ →
    Integrable (fun x : Space d => ‖x‖^q) ν →
    ∫ x, ‖x‖^q ∂μ ≤ B^q → ∫ x, ‖x‖^q ∂ν ≤ B^q →
    transport μ ν ≤ 83016 * B^(1-CramerWold.exponent d) * (lossFactor q * discrepancy μ ν)^CramerWold.exponent d ∧
    0 ≤ discrepancy μ ν ∧ discrepancy μ ν ≤ rms μ ν ∧ rms μ ν ≤ peak μ ν

def Claim.max_sliced : Prop :=
  ∀ {d : ℕ} [NeZero d] {B q : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    0 < B → 1 < q →
    Integrable (fun x : Space d => ‖x‖^q) μ →
    Integrable (fun x : Space d => ‖x‖^q) ν →
    ∫ x, ‖x‖^q ∂μ ≤ B^q → ∫ x, ‖x‖^q ∂ν ≤ B^q →
    transport μ ν ≤ 83016 * B^(1-CramerWold.exponent d) * (lossFactor q * peak μ ν)^CramerWold.exponent d

def Claim.weak_moment : Prop :=
  ∀ {d : ℕ} [NeZero d] {B q : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    0 < B → 1 < q →
    Tails μ q (B^q) → Tails ν q (B^q) →
    transport μ ν ≤ 83016 * lossFactor q * B^(1-CramerWold.exponent d) * discrepancy μ ν ^ CramerWold.exponent d ∧
    0 ≤ discrepancy μ ν ∧ discrepancy μ ν ≤ rms μ ν ∧ rms μ ν ≤ peak μ ν

def Claim.max_sliced_weak : Prop :=
  ∀ {d : ℕ} [NeZero d] {B q : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    0 < B → 1 < q →
    Tails μ q (B^q) → Tails ν q (B^q) →
    transport μ ν ≤ 83016 * lossFactor q * B^(1-CramerWold.exponent d) * peak μ ν ^ CramerWold.exponent d

def Claim.examples : Prop :=
  ∀ {d : ℕ} {q t : ℝ}, 2 ≤ d → 1 < q → 0 < t →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Tails μ q (t^q) ∧ Tails ν q (t^q) ∧
      Integrable (fun x : Space d => ‖x‖^q) μ ∧ Integrable (fun x : Space d => ‖x‖^q) ν ∧
      (∫ x, ‖x‖^q ∂μ) ≤ t^q * (2 * lossFactor q) ∧
      (∫ x, ‖x‖^q ∂ν) ≤ t^q * (2 * lossFactor q) ∧
      peak μ ν ≤ 4*t ∧ t * lossFactor q / 8 ≤ transport μ ν

def Claim.sharp_moment : Prop :=
  ∀ {d : ℕ} {q : ℝ}, 2 ≤ d → 1 < q →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : Space d => ‖x‖^q) μ ∧ Integrable (fun x : Space d => ‖x‖^q) ν ∧
      (∫ x, ‖x‖^q ∂μ) ≤ 1 ∧ (∫ x, ‖x‖^q ∂ν) ≤ 1 ∧
      peak μ ν ≤ 2 / lossFactor q ∧ 1/16 ≤ transport μ ν

def Claim.sharp_weak : Prop :=
  ∀ {d : ℕ} {q : ℝ}, 2 ≤ d → 1 < q →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Tails μ q 1 ∧ Tails ν q 1 ∧ peak μ ν ≤ 4 ∧ lossFactor q / 8 ≤ transport μ ν

end TruthMines.Results.CramerWold
