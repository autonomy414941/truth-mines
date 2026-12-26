module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Results.TwinPrimeActiveTubeBounds.Statement

/-!
# Statements for the 50-Site Threshold for the Enlarged Maynard Simplex

Defines the share statistic `share`, pairwise allowance `allowance`, clipped kernel row `row`,
and the one-dimensional certificate obligation `PairCertificate`, together with the headline
upper-bound reduction `Claim.enlargedMaynardConstant_le_of_pairCertificate`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open TruthMines.Results.TwinPrimeActiveTubeBounds

namespace TruthMines.Results.MaynardEnlargedCeiling

noncomputable section

/-- The one-variable statistic shared across coordinates. -/
def share (B x : ℝ) : ℝ := x / (x + B / 50)

/-- The affine allowance on each coordinate pair. -/
def allowance (B ε : ℝ) (p q : ℝ → ℝ → ℝ) (l z x : ℝ) : ℝ :=
  (9999 / 10000) * (4 * x + (3 * l + 2 * ε) / 48 + (x - (B - l) / 48) * p l z +
    (share B x - z / 48) * q l z)

/-- A clipped row of the two-coordinate kernel. -/
def row (g : ℝ × ℝ × ℝ → ℝ) (R S x y : ℝ) : ℝ :=
  if y ≤ R then g (R, S, y) / g (R, S, x) else 0

/-- This is the only external input. It involves scalar functions and
one-dimensional integrals. Here `R` is the free length, `S` is the sum of the
shares of the other coordinates and `x` is the kept coordinate. -/
def PairCertificate (ε : ℝ) : Prop :=
  let B := 1 - ε
  ∃ (p q : ℝ → ℝ → ℝ) (g : ℝ × ℝ × ℝ → ℝ),
    Measurable g ∧ (∀ t, 0 < g t) ∧
    ∀ R S x : ℝ, 0 ≤ R → R ≤ B → share B (B - R) ≤ S →
      S ≤ 47 * (B - R) / (B - R + 47 * (B / 50)) → 0 ≤ x → x ≤ R →
      IntervalIntegrable (row g R S x) volume 0 (R + 2 * ε - x) ∧
      (∫ y in (0 : ℝ)..(R + 2 * ε - x), row g R S x y) ≤
        allowance B ε p q (R - x) (S + share B x) x

/-- A one-dimensional certificate rules out the strict threshold in the
enlarged-simplex problem. Here `m + 2` is the tuple size. -/
def Claim.enlargedMaynardConstant_le_of_pairCertificate : Prop :=
  ∀ {m : ℕ}, m ≤ 47 →
    ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 → PairCertificate ε →
      enlargedMaynardConstant (m + 1) ε ≤ 19999 / 5000

end

end TruthMines.Results.MaynardEnlargedCeiling
