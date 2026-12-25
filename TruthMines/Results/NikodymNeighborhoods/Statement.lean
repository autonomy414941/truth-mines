module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Statements for Neighborhoods of Truncated Planar Nikodym Sets

Declares the planar Nikodym slope field definitions (`Plane`, `square`, `ray`, `punctured`,
`truncated`, `IsNikodym`, `area`, `weighted`, `neighborhood`, `scaledArea`, `Uniform.both`,
`Uniform.whole`, `Uniform.scaledLines`) and the 7 main claims (`Claim.*`).
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

abbrev Plane := ℝ × ℝ

def square : Set Plane := Icc 0 1 ×ˢ Icc 0 1

def ray (z : Plane → ℝ) (p : Plane) (t : ℝ) : Plane := (p.1+t*z p,p.2+t)

def punctured (z : Plane → ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t ∈ Ioc (0:ℝ) 1, ray z p t = q}

def truncated (z : Plane → ℝ) (ε : ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t ∈ Icc ε 1, ray z p t = q}

structure IsNikodym (z : Plane → ℝ) : Prop where
  measurable : AEMeasurable z (volume.restrict square)
  null : volume (punctured z) = 0

def area (z : Plane → ℝ) (ε δ : ℝ) := volume (thickening δ (truncated z ε))

def weighted (z : Plane → ℝ) (ε δ : ℝ) :=
  ENNReal.ofReal (log (1/δ)) * area z ε δ

def neighborhood (δ : ℝ) (S : Set Plane) : Set Plane :=
  {u | ∃ p ∈ S, √((u.1-p.1)^2 + (u.2-p.2)^2) < δ}

def scaledArea (z : Plane → ℝ) (ε δ : ℝ) :=
  ENNReal.ofReal (log (1/δ)) * volume (neighborhood δ (truncated z ε))

namespace Uniform

def both (z : Plane → ℝ) (ε R : ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t : ℝ, |t| ∈ Icc ε R ∧ ray z p t = q}

def whole (z : Plane → ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t : ℝ, t ≠ 0 ∧ ray z p t = q}

def scaledLines (z : Plane → ℝ) (ε R δ : ℝ) :=
  ENNReal.ofReal (log (1/δ)) * volume (neighborhood δ (both z ε R))

end Uniform

/-- No function diverging at zero can be inserted as a universal gain over the reciprocal
logarithm in the maximum metric, even for bounded Borel slopes. -/
def Claim.sharp : Prop :=
  ∀ (G : ℝ → ℝ), Tendsto G (𝓝[>] 0) atTop →
    ∃ (z : Plane → ℝ) (δ : ℕ → ℝ), IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 2) ∧
    StrictAnti δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    ∀ ε > 0, Tendsto (fun j => weighted z ε (δ j) / ENNReal.ofReal (G (δ j))) atTop (𝓝 0)

/-- For every admissible slope field and every fixed truncation `0 < ε < 1`, the logarithmically
rescaled maximum-metric neighborhood area diverges as `δ ↓ 0`. -/
def Claim.divergence : Prop :=
  ∀ {z : Plane → ℝ}, IsNikodym z → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    Tendsto (weighted z ε) (𝓝[>] 0) (𝓝 ⊤)

/-- Divergence of the logarithmically rescaled Euclidean neighborhood area as `δ ↓ 0`. -/
def Claim.euclidean_divergence : Prop :=
  ∀ {z : Plane → ℝ}, IsNikodym z → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    Tendsto (scaledArea z ε) (𝓝[>] 0) (𝓝 ⊤)

/-- Failure of any prescribed universal divergent gain for Euclidean neighborhoods along a single
sequence of radii simultaneously for all fixed positive truncations. -/
def Claim.euclidean_sharp : Prop :=
  ∀ (G : ℝ → ℝ), Tendsto G (𝓝[>] 0) atTop →
    ∃ (z : Plane → ℝ) (δ : ℕ → ℝ), IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 2) ∧
    StrictAnti δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    ∀ ε > 0, Tendsto (fun j => scaledArea z ε (δ j) / ENNReal.ofReal (G (δ j))) atTop (𝓝 0)

/-- General all-radii upper control on two-sided truncated lines with shrinking inner cutoffs. -/
def Claim.all_scales : Prop :=
  ∀ {U F : ℝ → ℝ}, (∀ x ≥ 1, 1 ≤ U x) → (∀ x ≥ 1, 0 < F x) →
    MonotoneOn U (Ici 1) → MonotoneOn F (Ici 1) →
    Summable (fun k : ℕ => U (64 * 4^k) / F (4^k)) →
    Summable (fun k : ℕ => U (64 * 4^k) / 4^k) →
    ∃ z : Plane → ℝ, IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 4) ∧ volume (Uniform.whole z) = 0 ∧
      ∀ ε > 0, ∀ R ≥ 0, Tendsto (fun δ => Uniform.scaledLines z (ε / U (log (1/δ))) R δ /
        ENNReal.ofReal (F (log (1/δ)))) (𝓝[>] 0) (𝓝 0)

/-- All-radii upper control with shrinking gaps `ε / (log (1/δ))^α` and any summable `1 / G(k)`. -/
def Claim.shrinking : Prop :=
  ∀ {α : ℝ}, 0 ≤ α → α < 1 → ∀ {G : ℝ → ℝ},
    (∀ t ≥ 0, 0 < G t) → MonotoneOn G (Ici 0) →
    Summable (fun k : ℕ => (G k)⁻¹) →
    ∃ z : Plane → ℝ, IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 4) ∧ volume (Uniform.whole z) = 0 ∧
      ∀ ε > 0, ∀ R ≥ 0, Tendsto (fun δ => Uniform.scaledLines z (ε / log (1/δ)^α) R δ /
        ENNReal.ofReal (log (1/δ)^α * G (log (log (1/δ))))) (𝓝[>] 0) (𝓝 0)

/-- Explicit iterated-logarithm power rates for Euclidean neighborhoods of two-sided truncations. -/
def Claim.powers : Prop :=
  ∀ {α : ℝ}, 0 ≤ α → α < 1 → ∀ {q : ℝ}, 1 < q →
    ∃ z : Plane → ℝ, IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 4) ∧ volume (Uniform.whole z) = 0 ∧
      ∀ ε > 0, ∀ R ≥ 0, Tendsto (fun δ => Uniform.scaledLines z (ε / log (1/δ)^α) R δ /
        ENNReal.ofReal (log (1/δ)^α * (max 1 (log (log (1/δ))))^q))
          (𝓝[>] 0) (𝓝 0)

end TruthMines.Results.NikodymNeighborhoods
