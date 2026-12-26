module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sharp one-coordinate dimensional reduction for the real projective chordal metric

The domain is the actual Frobenius-metric space of real rank-one orthogonal
projectors. The conclusion quantifies over all maps, not only matrix projections.
-/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression

abbrev Coord (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Frobenius (k : ℕ) := EuclideanSpace ℝ (Fin k × Fin k)

/-- The rank-one projector onto the line of a real unit vector. -/
def projector {k : ℕ} (u : Metric.sphere (0 : Coord k) 1) : Frobenius k :=
  WithLp.toLp 2 (fun ij : Fin k × Fin k => (u : Coord k) ij.1 * (u : Coord k) ij.2)

/-- An unmarked real projective line, metrized by its projector's Frobenius norm. -/
abbrev Lines (k : ℕ) := Set.range (@projector k)

/-- The dimension after dropping one coordinate from the trace-one symmetric space. -/
def compressedDim (k : ℕ) : ℕ := k * (k + 1) / 2 - 2

/-- For a nonexpansive map, the best possible lower ratio of squared distances. -/
noncomputable def optimalSquaredFactor (k : ℕ) : ℝ :=
  1 - (k : ℝ) / (2 * (k / 2 : ℕ) * ((k + 1) / 2 : ℕ))

/-- The sharp squared ratio after dropping two coordinates. It vanishes for k = 3. -/
noncomputable def secondSquaredFactor (k : ℕ) : ℝ := 1 - (1 : ℝ) / ((k / 2 : ℕ) : ℝ)

/-- The optimum is attained, and every competitor has a witness at maximum
chordal distance, equivalently a pair of orthogonal lines. -/
def SharpAt (k m : ℕ) (factor : ℝ) : Prop :=
  IsGreatest
    { c : ℝ | ∃ f : Lines k → Coord m,
        (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
        ∀ x y, c * dist x y ^ 2 ≤ dist (f x) (f y) ^ 2 } factor ∧
  ∀ f : Lines k → Coord m, (∀ x y, dist (f x) (f y) ≤ dist x y) →
    ∃ x y, dist x y ^ 2 = 2 ∧ dist (f x) (f y) ^ 2 ≤ 2 * factor

/-- The two first critical dimension losses. Even dimensions have a plateau;
in odd dimension the second loss costs strictly more than the first. -/
def Claim.sharpProjectiveCompression : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    SharpAt k (compressedDim k) (optimalSquaredFactor k) ∧
    SharpAt k (compressedDim k - 1) (secondSquaredFactor k)

end TruthMines.Results.ProjectiveChordalCompression
