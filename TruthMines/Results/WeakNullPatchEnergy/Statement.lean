module

public import TruthMines.Results.WeakNullPatchEnergy.Statement.Metric
public import TruthMines.Results.WeakNullPatchEnergy.Statement.Curvature

/-!
# A patch obstruction to finite connection energy on a weak null face

Compare Sbierski (arXiv:2409.18838, Remark 3.38), Luk–Sbierski
(arXiv:2604.04877, Theorem 4.38), Li (hexagon:2612.01346v1, Corollary 4.4)
and Iarochkin–Mamleev–Solganik–Yurov (doi:10.5281/zenodo.25620798,
Theorem 1.5). The attachment hypothesis here is local but involves an
entire neighborhood. No statement deriving it from a single curve is made.
The obstruction uses *total* energy on one null hypersurface. It can apply
when every individual generator has finite energy.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.WeakNullPatchEnergy

/-- An attached chart with only first-power integrability of the connection. -/
def Chart.integrableConnection (g : Optical) (Y : Chart) : Prop :=
  Chart.Attached Y ∧ ∃ (K : ℝ) (G : Event → ℝ), 1 ≤ K ∧
    (∀ p ∈ slab, Chart.UniformAt g Y K p) ∧ ContinuousOn G slab ∧
    (∀ p ∈ slab, 0 ≤ G p ∧ Chart.ConnectionAt g Y (G p) p) ∧ IntegrableOn G slab

/-- Any attached chart of finite metric derivative or connection energy forces finite
optical energy on an open patch of the central null hypersurface and
finiteness in the unperturbed spatially averaged tidal test (4.39).
The second clause certifies the angular concentration phenomenon within
the same class, with a continuous nondegenerate metric and finite first-power
metric derivative integral. With zero shift, constant angles are actual
generators. No vacuum condition is asserted for the witness. -/
def Claim.weak_null_patch_energy : Prop :=
  (∀ (g : Optical) (Y : Chart), g.admissible →
    (Chart.finiteMetric g Y 2 ∨ Chart.finiteConnection g Y) →
    g.finitePatch ∧ g.finiteAverages) ∧
  ∃ (g : Optical) (Y : Chart), g.admissible ∧ Chart.finiteMetric g Y 1 ∧
    (∀ p ∈ slab, g.a p = 1 ∧ g.b p = 0) ∧
    (∀ u ∈ seg 1, ∀ x ∈ disc 1, IntegrableOn
      (fun v => g.size (v, x, u) ^ 2) (Ico (-1) 0)) ∧ ¬g.finitePatch

end TruthMines.Results.WeakNullPatchEnergy
