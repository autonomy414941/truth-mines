module
public import TruthMines.Results.WilsonAdjointEdge.Statement
import TruthMines.Results.WilsonAdjointEdge.UpperLimit

/-!
# The sharp lower edge of the four-dimensional Wilson adjoint Laplacian

The normalization is per lattice site. Each positive edge contributes one
squared Euclidean distance in the Pauli coordinates. For the corresponding
matrix operator and low-mode counting problem see Greensite et al.,
arXiv:hep-lat/0606008, equations (2.2)–(2.4) and Section III. The limit
here uses the absolute energy measured from zero. It concerns the expected
number of modes, with no localization or transfer-spectrum conclusion.

## Proof structure

* `Support` and `Directions` prove the sharp support-volume inequality.
  Polarization preserves the mass and decreases averages of increments.
  A near-minimizer of the radial moment can be truncated inside a slightly
  larger ball. Smoothing then gives a test for the defining infimum.
* `GridBound` interpolates with tensor products of smoothed linear ramps.
  `Select` extracts many sites with four controlled outgoing edges and
  relatively few extra endpoints. `Trial` samples smooth ball tests by a
  common random shift to recover the same constant in the other direction.
* `Shell`, `Cylinder`, `Packing` and `Rare` quantify the cost of aligning
  spins. A spherical cap of radius proportional to √E costs order E per
  link under Haar. In four dimensions there are four outgoing links per
  site and roughly E⁻¹ possible direction labels per site. For the lower
  estimate one direction of internal links certifies disjointness of the
  coded events. Bounded Wilson interactions affect only lower-order terms.
* `UpperRank` uses a translated partition of unity. `LowerRank` uses
  separated windows. `Measurability` projects a closed set of orthonormal
  frames. `Counting` combines these ingredients into finite-volume estimates.
* `LowerLimit` and `UpperLimit` take the joint limit along arbitrary sequences.
  The radius grows as the inverse square root of E, so the hypotheses ensure the windows fit.

For comparison with scalar random magnetic flux, see S. Nakamura,
Ann. Henri Poincaré 1 (2000), 823–835, Theorem 1.
-/

open Filter
open scoped Topology

namespace TruthMines.Results.WilsonAdjointEdge

open _root_.TruthMines.Results.WilsonAdjointEdge.Lattice

public theorem adjointEdge : Claim.adjointEdge := by
  refine ⟨ballConstant_pos, ?_⟩
  intro B L β E hb he he' hl
  have hp : ∀ᶠ j in atTop, 0 < density (L j) (β j) (E j) :=
    (eventual_lower hb he he' hl (sub_one_lt (-3*ballConstant))).mono fun _ h => h.1
  refine ⟨hp,tendsto_order.mpr ⟨?_,?_⟩⟩
  · exact fun _ ha => (eventual_lower hb he he' hl ha).mono fun _ h => h.2
  · exact fun _ ha => eventual_upper hb he he' hl hp ha

end TruthMines.Results.WilsonAdjointEdge
