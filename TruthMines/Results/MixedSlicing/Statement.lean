module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Results.CriticalFourierDisk.Statement

/-!
# Statement: Critical mixed sliced transport with one coupling

Specification for `endpoint`, along with shared `axis`, `discrepancy`, `mixed`, and `tilt`.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.CramerWold

def axis {d : ℕ} [NeZero d] (g : Orth d) := turn g (e0 d)

def discrepancy {d : ℕ} [NeZero d] (μ ν : Measure (Space d)) (g : Orth d) := line μ ν (axis g)

/-- Angular $L^r$ norm of the one-dimensional first distances. -/
def mixed {d : ℕ} [NeZero d] (μ ν : Measure (Space d)) (r : ℝ) :=
  (∫ g, discrepancy μ ν g ^ r ∂orthHaar d) ^ r⁻¹

def tilt (d : ℕ) (r : ℝ) := ((d : ℝ) - 2) / r

end TruthMines.MixedSlicing

namespace TruthMines.Results.MixedSlicing

open MeasureTheory Real TruthMines.Core.Analysis.SlicedTransport TruthMines.CriticalFourierDisk TruthMines.MixedSlicing

def Claim.endpoint : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 < d →
    ∃ C : ℝ, 0 < C ∧ ∀ (μ ν : Measure (Disk d))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
        γ.fst = μ ∧ γ.snd = ν ∧
        ∀ r : ℝ, 1 < r → r < 2 →
          (∫ z, dist z.1 z.2 ^ (2 + ((d : ℝ)-2)/r) ∂γ) ≤
            C * (1/(r-1) + 1/√(2-r)) * mixed (realize μ) (realize ν) r

end TruthMines.Results.MixedSlicing
