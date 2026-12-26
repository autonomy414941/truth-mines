module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Sections
public import TruthMines.Results.FesenkoCentralZeros.Statement.Integral
public import TruthMines.Results.FesenkoCentralZeros.Statement.Boundary
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Central annihilation in the adelic pole comparison for rank BSD
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open MeasureTheory ProbabilityTheory

/-- In the proposed comparison use the zero section and a basis modulo
torsion. For positive predicted pole order the two rank criteria are
incompatible, even allowing holomorphic changes and subtractions.
The conductor bound and the two-prime construction give a criterion for
a high zero independent of rank equality. The derivative ranks measure
the cost of matching the pole order and the principal part after division. -/
def Claim.centralAnnihilation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]
    (a b c : ℤ) [(curve a b c).IsElliptic]
    (A C : ℝ) (t D J : ℕ) (q : Fin J → ℕ) (F : ℂ → ℂ),
    0 < A → A ≤ 2^t → 0 < C → (∀ i, 1 < q i) → 0 < D →
    let W := (curve a b c).baseChange K
    IsCompletion W A F → TwistFactors K D →
    let h := basisSections W
    let u := NumberField.Units.rank K
    let H := horizontal K h
    let V := vertical K C A q F
    let I := H * V
    let I₀ := H * unitCorrected K C A q F
    ¬hasLogDensity V ∧
    ∃ l m : ℕ, analyticOrderAt H 1 = l ∧ 4*(D*h) ≤ l ∧
      analyticOrderAt F 1 = m ∧ m ≤ 2*t + 4*Module.finrank ℚ K ∧
      let p := 2*(J+m+1)
      meromorphicOrderAt I₀ 1 = ↑((l : ℤ) - p) ∧
      (m = Module.finrank ℤ W.toAffine.Point → u < h+J →
        ∀ U T : ℂ → ℂ, AnalyticAt ℂ U 1 → AnalyticAt ℂ T 1 →
          ↑(2*(u : ℤ) - 2*((h : ℤ)+J)) < meromorphicOrderAt (U * I - T) 1) ∧
      (∀ (X : ℕ) (P Q : Finset ℕ) (r : ℕ → ℤ),
        2*scale a b c < X → directions a b c X P Q r →
        (∀ v : ℤ, v.natAbs ≤ scale a b c * X → IsSquare (v : K)) →
        let R := countBound P Q (torsionSize W)
        R ≤ Module.finrank ℤ W.toAffine.Point ∧
        (2*t + 4*Module.finrank ℚ K + J < D*(R+1) →
          p + 2*(D*h) ≤ l ∧ ↑(2*(D*h)) ≤ analyticOrderAt I₀ 1)) ∧
      let N := l + 2*u - p
      0 < N →
      ↑N ≤ analyticOrderAt I 1 ∧ ↑((N : ℤ) - l) ≤ meromorphicOrderAt V 1 ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ], μ ≠ 0 →
        (0 : ℝ) ∈ interior (integrableExpSet id μ) →
        let ω := I - tail μ
        AnalyticAt ℂ ω 1 ∧ (ω 1).re < 0 ∧
        meromorphicOrderAt (ω / H) 1 = ↑(-(l : ℤ)) ∧
        ∀ B : ℂ → ℂ, AnalyticAt ℂ B 1 →
          (meromorphicOrderAt V 1 ≤ meromorphicOrderAt ((ω + B) / H) 1 →
            (jets ((N+1)/2) B).rank = (N+1)/2) ∧
          (0 ≤ meromorphicOrderAt ((ω + B) / H - V) 1 →
            (jets ((l+1)/2) B).rank = (l+1)/2)

end TruthMines.Results.FesenkoCentralZeros
