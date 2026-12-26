module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Integral
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Conditional comparison for the quaternionic rank test
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

/-- From the five central decisions, the quaternionic Artin inputs
and two independent sections, the boundary has no pole whatever
the remaining rank. Here the two split I₅ fibres have norm 11⁴.
The integrated tail is entire, but its germ suffices. -/
def Claim.centralAnnihilation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (a b c d e : ℂ → ℂ),
    NumberField.Units.rank K = 7 → TwistFactors K 1 →
    2 ≤ Module.finrank ℤ W.toAffine.Point →
    Differentiable ℂ a → Differentiable ℂ b → Differentiable ℂ c →
    Differentiable ℂ d → Differentiable ℂ e →
    a 1 ≠ 0 → b 1 ≠ 0 → c 1 = 0 → deriv c 1 ≠ 0 →
    d 1 = 0 → deriv d 1 ≠ 0 → e 1 ≠ 0 →
    (∀ s : ℂ, 3 / 2 < s.re →
      W.LSeries s = a s * b s * c s * d s * e s ^ 2) →
    let r := Module.finrank ℤ W.toAffine.Point
    let expected := 2 * (r + 1 + 8 - NumberField.Units.rank K)
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s) ∧
      analyticOrderAt L 1 = 2 ∧
      let I := horizontal K (r+1) * vertical K (11^40) (fun _ : Fin 8 ↦ 11^4) L
      8 ≤ expected ∧ (r = 2 → expected = 8) ∧
      ↑(4 * (r-1)) ≤ analyticOrderAt I 1 ∧
      ∀ T : ℂ → ℂ, AnalyticAt ℂ T 1 →
        AnalyticAt ℂ (I - T) 1 ∧ meromorphicOrderAt (I - T) 1 ≠ ↑(-(expected : ℤ))

end TruthMines.Results.FesenkoCentralZeros
