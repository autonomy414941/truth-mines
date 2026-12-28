module

public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Order.Basic
public import TruthMines.Core.NumberTheory.Campana.Powerful

/-!
# Statements for Squareful Values of Separable Binary Cubic Forms

Defines `BinaryCubic`, `BinaryCubic.eval`, `BinaryCubic.discr`, `BinaryCubic.Separable`,
`IsCanonical`, `height`, `heightBox`, `squarefulPoints`, `positiveSquareful`, and the leading
asymptotic constant `constant` (defined via `limUnder` to keep `Statement.lean` independent of
proof modules; `Solution.lean` proves `constant F = _root_.BinaryCubicCampana.constant F` for all
`F : BinaryCubic`).

Declares the four headline claims:

* `Claim.constant_nonneg`
* `Claim.power_saving`
* `Claim.asymptotic`
* `Claim.constant_pos_iff`
-/

@[expose] public section

open Filter Finset
open TruthMines.Core.NumberTheory
open scoped Classical Topology

noncomputable section

namespace BinaryCubicCampana

/-- Integer binary cubic form `c₃ X³ + c₂ X² Y + c₁ X Y² + c₀ Y³`. -/
structure BinaryCubic where
  c3 : ℤ
  c2 : ℤ
  c1 : ℤ
  c0 : ℤ
deriving DecidableEq

namespace BinaryCubic

/-- Homogeneous evaluation `F(x, y)`. -/
def eval (F : BinaryCubic) (p : ℤ × ℤ) : ℤ :=
  F.c3 * p.1 ^ 3 + F.c2 * p.1 ^ 2 * p.2 + F.c1 * p.1 * p.2 ^ 2 + F.c0 * p.2 ^ 3

/-- Classical cubic discriminant `Δ(F)`. -/
def discr (F : BinaryCubic) : ℤ :=
  F.c2 ^ 2 * F.c1 ^ 2 - 4 * F.c3 * F.c1 ^ 3 - 4 * F.c2 ^ 3 * F.c0 -
    27 * F.c3 ^ 2 * F.c0 ^ 2 + 18 * F.c3 * F.c2 * F.c1 * F.c0

/-- Separability of `F` over `ℚ` (three distinct geometric roots in `ℙ¹(ℚ̄)`). -/
def Separable (F : BinaryCubic) : Prop := F.discr ≠ 0

end BinaryCubic

/-- Canonical primitive representative of a point in `ℙ¹(ℚ)`. -/
def IsCanonical (p : ℤ × ℤ) : Prop :=
  IsCoprime p.1 p.2 ∧ (0 < p.2 ∨ (p.2 = 0 ∧ p.1 = 1))

/-- Naive projective Weil height `max(|x|, |y|)` on `ℙ¹(ℚ)`. -/
def height (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs p.2.natAbs

/-- Ambient integer box containing all pairs of naive height at most `B`. -/
def heightBox (B : ℝ) : Finset (ℤ × ℤ) :=
  let M : ℤ := ⌊B⌋₊
  Icc (-M) M ×ˢ Icc (-M) M

/-- Canonical projective representatives `p = (x, y)` of naive height at most `B` with
`F(x, y) ≠ 0` and `|F(x, y)|` squareful (`Campana.Full 2`). -/
def squarefulPoints (F : BinaryCubic) (B : ℝ) : Finset (ℤ × ℤ) :=
  (heightBox B).filter fun p =>
    IsCanonical p ∧ (height p : ℝ) ≤ B ∧ F.eval p ≠ 0 ∧ Campana.Full 2 (F.eval p).natAbs

/-- Primitive integer pairs of height at most `B` with strictly positive squareful `F(x, y)`. -/
def positiveSquareful (F : BinaryCubic) (B : ℝ) : Finset (ℤ × ℤ) :=
  (heightBox B).filter fun p =>
    IsCoprime p.1 p.2 ∧ (height p : ℝ) ≤ B ∧ 0 < F.eval p ∧ Campana.Full 2 (F.eval p).natAbs

end BinaryCubicCampana

namespace TruthMines.Results.BinaryCubicCampana

open _root_.BinaryCubicCampana

/-- Leading asymptotic density constant `c(F)` for squareful values of `F` on `ℙ¹(ℚ)`. -/
def constant (F : BinaryCubic) : ℝ :=
  if F.Separable then
    limUnder atTop (fun B : ℝ => (#(squarefulPoints F B) : ℝ) / Real.sqrt B)
  else 0

/-- Nonnegativity of `constant F`. -/
def Claim.constant_nonneg : Prop :=
  ∀ (F : BinaryCubic), 0 ≤ constant F

/-- Power-saving counting formula for squareful values of separable binary cubic forms. -/
def Claim.power_saving : Prop :=
  ∀ {F : BinaryCubic}, F.Separable →
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(squarefulPoints F B) : ℝ) - constant F * Real.sqrt B| ≤
        K * B ^ ((1 : ℝ) / 2 - δ)

/-- Normalized limit for squareful values of separable binary cubic forms. -/
def Claim.asymptotic : Prop :=
  ∀ {F : BinaryCubic}, F.Separable →
    Tendsto (fun B : ℝ => (#(squarefulPoints F B) : ℝ) / Real.sqrt B) atTop (𝓝 (constant F))

/-- Positivity criterion for `constant F`. -/
def Claim.constant_pos_iff : Prop :=
  ∀ {F : BinaryCubic}, F.Separable →
    (0 < constant F ↔
      ∃ p : ℤ × ℤ, IsCoprime p.1 p.2 ∧ F.eval p ≠ 0 ∧ Campana.Full 2 (F.eval p).natAbs)

end TruthMines.Results.BinaryCubicCampana

end
