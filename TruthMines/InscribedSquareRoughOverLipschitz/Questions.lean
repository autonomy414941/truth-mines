import TruthMines.Frontier
import TruthMines.InscribedSquareRoughOverLipschitz.SharpThresholdsAndNonLipschitzWitness

/-!
# Registered Open-Question Theorems: Opposite-Arc Placement for Semigraphical Inscribed Squares & Rectangular Pegs

While ordinary existence of an inscribed rectangle of every prescribed aspect ratio `κ > 0`
(including a square) on any two-graph Jordan curve with continuous branches `f < g` on `(a, b)`
already follows from Asano–Ike, *Liouville regular Jordan curves* (`arXiv:2609.11598v3`,
Theorem 1.6(ii) and Corollary 1.8, since each graph arc has monotone horizontal coordinate and
continuous vertical coordinate) without specifying vertex locations, this module registers the
separated opposite-side open-arc placement and sharp-threshold theorems of
`TruthMines.InscribedSquareRoughOverLipschitz` with `@[open_question, search_keys ...]`:

1. `semigraphical_rectangular_peg_rough_over_lipschitz`: Under the one-sided lower-branch Lipschitz
   bound `L < √(1 + κ²) - κ` (`f ≥ 0`) and merely `C⁰` continuous upper branch `g > f` on `(a, b)`
   (`f a = f b = g a = g b = 0`), the curve inscribes a nondegenerate positively oriented
   `κ`-rectangle with one side's endpoints `(pBase, pRight)` in `OpenGraphArc a b f` and the
   opposite side's endpoints `(pTop, pLeft)` in `OpenGraphArc a b g`.
2. `semigraphical_square_peg_rough_over_lipschitz`: The `κ = 1` square specialization (`L < √2 - 1`
   on `f`, purely `C⁰` on `g`) with separated `(2, 2)` open-arc placement.
3. `chord_closed_continuous_all_aspect_rectangles`: Over any nondegenerate planar chord `[A, B]`,
   every chord-closed continuous Jordan curve simultaneously inscribes nondegenerate positively
   oriented rectangles of all aspect ratios `κ > 0` with one side on the open chord and the
   opposite side on the open continuous arc.
4. `cusp_non_lipschitz_square_peg_witness`: Explicit separation of opposite-arc `(2, 2)` placement
   from two-sided Lipschitz hypotheses via the non-Lipschitz cusp upper branch `cuspUpperBranch f`.
5. `critical_lipschitz_corner_transport_breakdown`: Exact sharpness of the lower-branch Lipschitz
   threshold `L = √(1 + κ²) - κ` for global injectivity of `sourceCornerMap`, paired with the
   three-square-vertex single-graph witness on `y = (1 + √2) |x|`.
-/

noncomputable section

open scoped NNReal

namespace TruthMines.InscribedSquareRoughOverLipschitz

/-- **Opposite-Arc Semigraphical (Rough-Over-Lipschitz) Rectangular Peg Placement Theorem**: A
two-graph Jordan curve whose lower branch `f ≥ 0` is `L`-Lipschitz on `[a, b]` with
`L < √(1 + κ²) - κ` and whose upper branch `g > f` on `(a, b)` is merely continuous
(`f a = f b = g a = g b = 0`) inscribes a nondegenerate positively oriented `κ`-rectangle with base
endpoints `(pBase, pRight)` in `OpenGraphArc a b f` and opposite top endpoints `(pTop, pLeft)` in
`OpenGraphArc a b g` (sharpening Asano–Ike Corollary 1.8's unlocalized rectangle existence on
continuous two-graph curves by certifying separated opposite-side open-arc placement). -/
@[open_question,
  search_keys "inscribed rectangle problem" "rectangular peg" "rough over Lipschitz"
    "opposite arc placement" "Jordan curve"]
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

/-- **Opposite-Arc Semigraphical (Rough-Over-Lipschitz) Square Peg Placement Theorem**: A two-graph
Jordan curve whose lower branch `f ≥ 0` is `L`-Lipschitz on `[a, b]` with `L < √2 - 1` and whose
upper branch `g > f` on `(a, b)` is merely continuous (`f a = f b = g a = g b = 0`) inscribes a
nondegenerate positively oriented Euclidean square with base endpoints `(pBase, pRight)` in
`OpenGraphArc a b f` and opposite top endpoints `(pTop, pLeft)` in `OpenGraphArc a b g`. -/
@[open_question,
  search_keys "inscribed square problem" "Toeplitz conjecture" "square peg"
    "opposite arc placement" "continuous upper branch"]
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

/-- **Arbitrary-Chord Continuous Opposite-Side Rectangular Peg Placement Theorem**: Over any
nondegenerate planar chord `[A, B]` (`A ≠ B`), every continuous curve parameterized in the chord
frame `(0, 1) → (0, ∞)` with vanishing endpoints simultaneously inscribes nondegenerate positively
oriented Euclidean rectangles of every aspect ratio `κ > 0` with one side on the open chord and the
opposite side on the open continuous graph arc. -/
@[open_question,
  search_keys "inscribed rectangle problem" "chord closed curve" "all aspect ratios"
    "opposite arc placement"]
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

/-- **Non-Lipschitz Cusp Witness for Opposite-Arc Square Placement**: For any `L`-Lipschitz lower
branch `f ≥ 0` on `[0, 1]` with `L < √2 - 1` and `f 0 = f 1 = 0`, the upper branch
`cuspUpperBranch f` fails to be `M`-Lipschitz for every `M : ℝ≥0`, yet
`TwoGraphJordanCurve 0 1 f (cuspUpperBranch f)` inscribes a nondegenerate positively oriented
Euclidean square with base side on `OpenGraphArc 0 1 f` and opposite top side on
`OpenGraphArc 0 1 (cuspUpperBranch f)` (strengthening Asano–Ike Corollary 1.8's unlocalized
existence on `cuspUpperBranch f` while separating the placement guarantee from two-sided Lipschitz
theorems). -/
@[open_question,
  search_keys "inscribed square problem" "non-Lipschitz witness" "cusp upper branch"
    "opposite arc placement"]
theorem cusp_non_lipschitz_square_peg_witness
    {L : ℝ≥0} {f : ℝ → ℝ}
    (hf_lip : LipschitzOnWith L f (Set.Icc 0 1))
    (hL_lt : (L : ℝ) < Real.sqrt 2 - 1)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ f x) :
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
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft) :=
  ⟨fun M => not_lipschitzOnWith_cuspUpperBranch hf_lip M,
    cuspUpperBranch_inscribes_square hf_lip hL_lt hf0 hf1 hf_nonneg⟩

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
