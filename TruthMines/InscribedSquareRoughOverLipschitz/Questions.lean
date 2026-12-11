import TruthMines.Frontier
import TruthMines.InscribedSquareRoughOverLipschitz.SharpThresholdsAndNonLipschitzWitness

/-!
# Registered Open-Question Theorems: Semigraphical Inscribed Square & Rectangular Pegs

This module registers the primary proved theorems of `TruthMines.InscribedSquareRoughOverLipschitz`
with `@[open_question, search_keys ...]`:

1. `semigraphical_rectangular_peg_rough_over_lipschitz`: Every two-graph Jordan curve with
   `L`-Lipschitz lower branch `f ≥ 0` (`L < √(1 + κ²) - κ`) and merely `C⁰` continuous upper
   branch `g > f` on `(a, b)` (`f a = f b = g a = g b = 0`) inscribes a nondegenerate positively
   oriented `κ`-rectangle.
2. `semigraphical_square_peg_rough_over_lipschitz`: The `κ = 1` Toeplitz square peg specialization
   (`L < √2 - 1` on `f`, purely `C⁰` on `g`).
3. `chord_closed_continuous_all_aspect_rectangles`: Over any nondegenerate planar chord `[A, B]`,
   every chord-closed continuous Jordan curve simultaneously inscribes nondegenerate positively
   oriented rectangles of all aspect ratios `κ > 0`.
4. `cusp_non_lipschitz_square_peg_witness`: Explicit separation from Lipschitz-both-sides theorems
   via the non-Lipschitz cusp upper branch `cuspUpperBranch f`.
5. `critical_lipschitz_corner_transport_breakdown`: Exact sharpness of the lower-branch Lipschitz
   threshold `L = √(1 + κ²) - κ` for global injectivity of `sourceCornerMap`, paired with the
   three-square-vertex witness on `y = (1 + √2) |x|`.
-/

noncomputable section

open scoped NNReal

namespace TruthMines.InscribedSquareRoughOverLipschitz

/-- **Semigraphical (Rough-Over-Lipschitz) Rectangular Peg Theorem**: A two-graph Jordan curve
whose lower branch `f ≥ 0` is `L`-Lipschitz on `[a, b]` with `L < √(1 + κ²) - κ` and whose upper
branch `g > f` on `(a, b)` is merely continuous (`f a = f b = g a = g b = 0`, zero regularity beyond
`C⁰` on `g`) inscribes a nondegenerate positively oriented `κ`-rectangle. -/
@[open_question,
  search_keys "inscribed rectangle problem" "rectangular peg" "rough over Lipschitz"
    "asymmetric regularity" "Jordan curve"]
theorem semigraphical_rectangular_peg_rough_over_lipschitz
    {a b κ : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ}
    (hab : a < b) (hκ : 0 < κ)
    (hf_lip : LipschitzOnWith L f (Set.Icc a b))
    (hL_lt : (L : ℝ) < Real.sqrt (1 + κ ^ 2) - κ)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hfg : ∀ x ∈ Set.Ioo a b, f x < g x) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b f ∧
      pRight ∈ OpenGraphArc a b f ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft :=
  rough_over_lipschitz_inscribes_aspect_rectangle hab hκ hf_lip hL_lt hfa hfb hf_nonneg hg_cont
    hga hgb hfg

/-- **Semigraphical (Rough-Over-Lipschitz) Toeplitz Square Peg Theorem**: A two-graph Jordan curve
whose lower branch `f ≥ 0` is `L`-Lipschitz on `[a, b]` with `L < √2 - 1` and whose upper branch
`g > f` on `(a, b)` is merely continuous (`f a = f b = g a = g b = 0`) inscribes a nondegenerate
positively oriented Euclidean square. -/
@[open_question,
  search_keys "inscribed square problem" "Toeplitz conjecture" "square peg"
    "rough over Lipschitz" "continuous upper branch"]
theorem semigraphical_square_peg_rough_over_lipschitz
    {a b : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ}
    (hab : a < b)
    (hf_lip : LipschitzOnWith L f (Set.Icc a b))
    (hL_lt : (L : ℝ) < Real.sqrt 2 - 1)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hfg : ∀ x ∈ Set.Ioo a b, f x < g x) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b f ∧
      pRight ∈ OpenGraphArc a b f ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      pBase ∈ TwoGraphJordanCurve a b f g ∧
      pRight ∈ TwoGraphJordanCurve a b f g ∧
      pTop ∈ TwoGraphJordanCurve a b f g ∧
      pLeft ∈ TwoGraphJordanCurve a b f g ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft :=
  rough_over_lipschitz_inscribes_square hab hf_lip hL_lt hfa hfb hf_nonneg hg_cont hga hgb hfg

/-- **Arbitrary-Chord Continuous Rectangular Peg Theorem**: Over any nondegenerate planar chord
`[A, B]` (`A ≠ B`), every continuous curve parameterized in the chord frame `(0, 1) → (0, ∞)` with
vanishing endpoints simultaneously inscribes nondegenerate positively oriented Euclidean rectangles
of every aspect ratio `κ > 0`. -/
@[open_question,
  search_keys "inscribed rectangle problem" "chord closed curve" "all aspect ratios"
    "continuous Jordan curve"]
theorem chord_closed_continuous_all_aspect_rectangles
    {A B : ℝ × ℝ} (hAB : A ≠ B) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hg_pos : ∀ x ∈ Set.Ioo 0 1, 0 < g x)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 (fun _ => 0) ∧
      pRight ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 (fun _ => 0) ∧
      pTop ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 g ∧
      pLeft ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft :=
  arbitrary_chord_closed_curve_inscribes_all_rectangles hAB hg_cont hg0 hg1 hg_pos κ hκ

/-- **Non-Lipschitz Cusp Witness for the Square Peg Theorem**: For any `L`-Lipschitz lower branch
`f ≥ 0` on `[0, 1]` with `L < √2 - 1` and `f 0 = f 1 = 0`, the upper branch `cuspUpperBranch f`
fails to be `M`-Lipschitz for every `M : ℝ≥0`, yet `TwoGraphJordanCurve 0 1 f (cuspUpperBranch f)`
inscribes a nondegenerate positively oriented Euclidean square. -/
@[open_question,
  search_keys "inscribed square problem" "non-Lipschitz witness" "cusp upper branch"
    "beyond Lipschitz"]
theorem cusp_non_lipschitz_square_peg_witness
    {L : ℝ≥0} {f : ℝ → ℝ}
    (hf_lip : LipschitzOnWith L f (Set.Icc 0 1))
    (hL_lt : (L : ℝ) < Real.sqrt 2 - 1)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ f x) :
    (∀ M : ℝ≥0, ¬ LipschitzOnWith M (cuspUpperBranch f) (Set.Icc 0 1)) ∧
    (∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pRight ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pTop ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pLeft ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft) := by
  refine ⟨fun M => not_lipschitzOnWith_cuspUpperBranch hf_lip M, ?_⟩
  rcases cuspUpperBranch_inscribes_square hf_lip hL_lt hf0 hf1 hf_nonneg with
    ⟨pB, pR, pT, pL, _, _, _, _, hB, hR, hT, hL, hsq⟩
  exact ⟨pB, pR, pT, pL, hB, hR, hT, hL, hsq⟩

/-- **Exact Critical-Slope Injectivity Breakdown and Three-Vertex Witness**: At the exact critical
Lipschitz constant `L = √(1 + κ²) - κ`, `criticalTwoPeakTent κ` is globally `L`-Lipschitz, yet
`sourceCornerMap κ (criticalTwoPeakTent κ)` fails to be globally injective; moreover, at the
reciprocal Greene–Lobb critical slope `1 + √2`, `y = (1 + √2) |x|` already contains three vertices
of a nondegenerate positively oriented Euclidean square. -/
@[open_question,
  search_keys "inscribed square problem" "critical Lipschitz threshold" "corner transport"
    "three square vertices"]
theorem critical_lipschitz_corner_transport_breakdown {κ : ℝ} (hκ : 0 < κ) :
    LipschitzWith (⟨Real.sqrt (1 + κ ^ 2) - κ, le_of_lt (criticalSlope_pos hκ)⟩ : ℝ≥0)
        (criticalTwoPeakTent κ) ∧
    (∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
      sourceCornerMap κ (criticalTwoPeakTent κ) p₁ =
        sourceCornerMap κ (criticalTwoPeakTent κ) p₂) ∧
    (∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase.2 = (1 + Real.sqrt 2) * |pBase.1| ∧
      pRight.2 = (1 + Real.sqrt 2) * |pRight.1| ∧
      pLeft.2 = (1 + Real.sqrt 2) * |pLeft.1| ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft) :=
  ⟨lipschitzWith_criticalTwoPeakTent hκ,
    sourceCornerMap_not_injective_at_critical_threshold hκ,
    critical_single_graph_admits_three_square_vertices⟩

end TruthMines.InscribedSquareRoughOverLipschitz

end
