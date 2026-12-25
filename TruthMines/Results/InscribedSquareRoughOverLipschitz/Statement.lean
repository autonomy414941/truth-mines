module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

/-!
# Statements for Opposite-Arc Placement for Semigraphical Inscribed Squares and Rectangular Pegs

Self-contained definitions and headline claims for
`TruthMines.Results.InscribedSquareRoughOverLipschitz`.
-/

noncomputable section

open scoped NNReal

@[expose] public section

namespace TruthMines.Results.InscribedSquareRoughOverLipschitz

/-- Four planar points `(pBase, pRight, pTop, pLeft)` form a nondegenerate positively oriented
Euclidean rectangle of aspect ratio `κ = |pLeft - pBase| / |pRight - pBase| > 0` when `pBase ≠ pRight`,
`pLeft - pBase` is obtained from `pRight - pBase` by counterclockwise rotation by `π / 2` scaled by `κ`,
and `pTop - pBase = (pRight - pBase) + (pLeft - pBase)`. -/
def IsNondegeneratePositiveRectangle (κ : ℝ) (pBase pRight pTop pLeft : ℝ × ℝ) : Prop :=
  0 < κ ∧
    pBase ≠ pRight ∧
    pLeft.1 - pBase.1 = -κ * (pRight.2 - pBase.2) ∧
    pLeft.2 - pBase.2 = κ * (pRight.1 - pBase.1) ∧
    pTop.1 - pBase.1 = (pRight.1 - pBase.1) + (pLeft.1 - pBase.1) ∧
    pTop.2 - pBase.2 = (pRight.2 - pBase.2) + (pLeft.2 - pBase.2)

/-- Four planar points `(pBase, pRight, pTop, pLeft)` form a nondegenerate positively oriented
Euclidean square when they form a nondegenerate positively oriented rectangle of unit aspect ratio. -/
def IsNondegeneratePositiveSquare (pBase pRight pTop pLeft : ℝ × ℝ) : Prop :=
  IsNondegeneratePositiveRectangle 1 pBase pRight pTop pLeft

/-- The open graph arc `{(x, h x) | x ∈ (a, b)}` in `ℝ × ℝ`. -/
def OpenGraphArc (a b : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun x => (x, h x)) '' Set.Ioo a b

/-- The closed graph arc `{(x, h x) | x ∈ [a, b]}` in `ℝ × ℝ`. -/
def ClosedGraphArc (a b : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun x => (x, h x)) '' Set.Icc a b

/-- The Jordan curve formed by pasting the closed graphs of `f` and `g` over `[a, b]`. -/
def TwoGraphJordanCurve (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  ClosedGraphArc a b f ∪ ClosedGraphArc a b g

/-- Upper-left corner `pLeft` of the positively oriented `κ`-rectangle built on the lower-graph
chord from `pBase = (t, fExt t)` to `pRight = (u, fExt u)`. -/
def sourceCornerMap (κ : ℝ) (fExt : ℝ → ℝ) (tu : ℝ × ℝ) : ℝ × ℝ :=
  (tu.1 - κ * (fExt tu.2 - fExt tu.1), fExt tu.1 + κ * (tu.2 - tu.1))

/-- Orientation-preserving similarity mapping `(0, 0) ↦ A` and `(1, 0) ↦ B`. -/
def chordSimilarityMap (A B : ℝ × ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  (A.1 + xy.1 * (B.1 - A.1) - xy.2 * (B.2 - A.2),
   A.2 + xy.1 * (B.2 - A.2) + xy.2 * (B.1 - A.1))

/-- Upper branch with an infinite-slope square-root cusp at `x = 0⁺`:
`cuspUpperBranch f x = f x + √x * (1 - x)`. -/
def cuspUpperBranch (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x + Real.sqrt x * (1 - x)

/-- Two-peak tent function achieving the exact critical slope `L = √(1 + κ²) - κ`. -/
def criticalTwoPeakTent (κ : ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (1 + κ ^ 2) - κ) * max 0 (1 - |(|x - 2| - 1)|)

theorem criticalSlope_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < Real.sqrt (1 + κ ^ 2) - κ := by
  have hsq : κ ^ 2 < 1 + κ ^ 2 := by linarith
  have hsqrt_gt : κ < Real.sqrt (1 + κ ^ 2) := by
    calc
      κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq (le_of_lt hκ)).symm
      _ < Real.sqrt (1 + κ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg κ) hsq
  linarith

/-- **Opposite-Arc Semigraphical (Rough-Over-Lipschitz) Rectangular Peg Placement Theorem**. -/
def Claim.semigraphical_rectangular_peg_rough_over_lipschitz : Prop :=
  ∀ {a b κ : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ},
    a < b → 0 < κ →
    LipschitzOnWith L f (Set.Icc a b) →
    (L : ℝ) < Real.sqrt (1 + κ ^ 2) - κ →
    f a = 0 → f b = 0 →
    (∀ x ∈ Set.Icc a b, 0 ≤ f x) →
    ContinuousOn g (Set.Icc a b) →
    g a = 0 → g b = 0 →
    (∀ x ∈ Set.Ioo a b, f x < g x) →
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b f ∧
      pRight ∈ OpenGraphArc a b f ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft

/-- **Opposite-Arc Semigraphical (Rough-Over-Lipschitz) Square Peg Placement Theorem**. -/
def Claim.semigraphical_square_peg_rough_over_lipschitz : Prop :=
  ∀ {a b : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ},
    a < b →
    LipschitzOnWith L f (Set.Icc a b) →
    (L : ℝ) < Real.sqrt 2 - 1 →
    f a = 0 → f b = 0 →
    (∀ x ∈ Set.Icc a b, 0 ≤ f x) →
    ContinuousOn g (Set.Icc a b) →
    g a = 0 → g b = 0 →
    (∀ x ∈ Set.Ioo a b, f x < g x) →
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b f ∧
      pRight ∈ OpenGraphArc a b f ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      pBase ∈ TwoGraphJordanCurve a b f g ∧
      pRight ∈ TwoGraphJordanCurve a b f g ∧
      pTop ∈ TwoGraphJordanCurve a b f g ∧
      pLeft ∈ TwoGraphJordanCurve a b f g ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft

/-- **Arbitrary-Chord Continuous Opposite-Side Rectangular Peg Placement Theorem**. -/
def Claim.chord_closed_continuous_all_aspect_rectangles : Prop :=
  ∀ {A B : ℝ × ℝ}, A ≠ B → ∀ {g : ℝ → ℝ},
    ContinuousOn g (Set.Icc 0 1) →
    g 0 = 0 → g 1 = 0 →
    (∀ x ∈ Set.Ioo 0 1, 0 < g x) →
    ∀ (κ : ℝ), 0 < κ →
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 (fun _ => 0) ∧
      pRight ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 (fun _ => 0) ∧
      pTop ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 g ∧
      pLeft ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft

/-- **Non-Lipschitz Cusp Witness for Opposite-Arc Square Placement**. -/
def Claim.cusp_non_lipschitz_square_peg_witness : Prop :=
  ∀ {L : ℝ≥0} {f : ℝ → ℝ},
    LipschitzOnWith L f (Set.Icc 0 1) →
    (L : ℝ) < Real.sqrt 2 - 1 →
    f 0 = 0 → f 1 = 0 →
    (∀ x ∈ Set.Icc 0 1, 0 ≤ f x) →
    (∀ M : ℝ≥0, ¬ LipschitzOnWith M (cuspUpperBranch f) (Set.Icc 0 1)) ∧
    (∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc 0 1 f ∧
      pRight ∈ OpenGraphArc 0 1 f ∧
      pTop ∈ OpenGraphArc 0 1 (cuspUpperBranch f) ∧
      pLeft ∈ OpenGraphArc 0 1 (cuspUpperBranch f) ∧
      pBase ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pRight ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pTop ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pLeft ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft)

/-- **Exact Critical-Slope Injectivity Breakdown and Three-Vertex Witness**. -/
def Claim.critical_lipschitz_corner_transport_breakdown : Prop :=
  ∀ {κ : ℝ} (hκ : 0 < κ),
    LipschitzWith (⟨Real.sqrt (1 + κ ^ 2) - κ, le_of_lt (criticalSlope_pos hκ)⟩ : ℝ≥0)
        (criticalTwoPeakTent κ) ∧
    (∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
      sourceCornerMap κ (criticalTwoPeakTent κ) p₁ =
        sourceCornerMap κ (criticalTwoPeakTent κ) p₂) ∧
    (∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase.2 = (1 + Real.sqrt 2) * |pBase.1| ∧
      pRight.2 = (1 + Real.sqrt 2) * |pRight.1| ∧
      pLeft.2 = (1 + Real.sqrt 2) * |pLeft.1| ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft)

end TruthMines.Results.InscribedSquareRoughOverLipschitz

end
