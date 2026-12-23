module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactCentralFourierAlgebra
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The compact-group orientable surface word measure

We use the actual product of independent normalized Haar handles. The scalar
Fourier multiplier for each handle is the reciprocal square of the
irreducible dimension (Frobenius; see Magee–Puder, *Surface words are
determined by word measures on groups*, introduction).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SurfaceHolonomy

/-- The conjugacy-equivariant word of a single oriented handle. -/
def handle {G : Type*} [Group G] (p : G × G) : G := p.1 * p.2 * p.1⁻¹ * p.2⁻¹

/-- Each genus step adds one independent Haar handle on the left. -/
def law {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 1
  | n+1 => Measure.map (fun q : (G × G) × G => handle q.1 * q.2) ((μ.prod μ).prod (law μ n))

end TruthMines.Core.MeasureTheory.GaugeTheory.SurfaceHolonomy
