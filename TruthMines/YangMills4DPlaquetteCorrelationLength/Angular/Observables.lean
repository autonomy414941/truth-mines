module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Connected

/-!
# The local Wilson action and its angular two-point profile

Both insertions are functions of the original infinite link configuration.
Use the six positively ordered coordinate planes once each, all based
at a common vertex. No projection, smearing or time ordering is imposed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Angular

open MeasureTheory Filter
open scoped Topology Real

open TruthMines.Core.MeasureTheory.GaugeTheory Mesoscopic

abbrev Point := Fin 4 → ℝ

variable {N : ℕ}

/-- Euclidean squared distance in four dimensions. -/
def lengthSq (z : Point) : ℝ := ∑ i, z i ^ 2

/-- The orthogonal reflection fixing the hyperplane perpendicular to z. -/
def mirror (z : Point) (i j : Fin 4) : ℝ :=
  (if i = j then 1 else 0) - 2 * z i * z j / lengthSq z

/-- The matrix element of the induced reflection on oriented two-planes. -/
def minor (z : Point) (a b : Cover.Direction) : ℝ :=
  mirror z a.val.1 b.val.1 * mirror z a.val.2 b.val.2 -
  mirror z a.val.1 b.val.2 * mirror z a.val.2 b.val.1

/-- A single plaquette contribution to the Wilson action. -/
def energy (β : ℝ) (x : SiteZ4) (a : Cover.Direction) (U : InfiniteGaugeConfig N) : ℝ :=
  β * (1 - (infinitePlaquetteHolonomy U x a.val.1 a.val.2).1.trace.re / N)

/-- Full local Wilson action at x. -/
def scalar (β : ℝ) (x : SiteZ4) (U : InfiniteGaugeConfig N) : ℝ :=
  ∑ a : Cover.Direction, energy β x a U

/-- Connected two-point function. -/
def connected (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (f g : InfiniteGaugeConfig N → ℝ) : ℝ :=
  (∫ U, f U * g U ∂(μ : Measure (InfiniteGaugeConfig N))) -
    (∫ U, f U ∂(μ : Measure (InfiniteGaugeConfig N))) *
    (∫ U, g U ∂(μ : Measure (InfiniteGaugeConfig N)))

/-- A growing separation with a resolvable two-point signal. -/
structure Window (β : ℕ → ℝ) (r : ℕ → ℕ) : Prop where
  weak : Tendsto β atTop atTop
  growing : Tendsto r atTop atTop
  small : Tendsto (fun k => (r k : ℝ) ^ 8 * rate (β k)) atTop (𝓝 0)

/-- Rescaled displacement between the two vertices. -/
def vector (r : ℕ) (x y : SiteZ4) : Point := fun i => ((y i : ℝ) - x i) / r

end TruthMines.YangMills4DPlaquetteCorrelationLength.Angular
