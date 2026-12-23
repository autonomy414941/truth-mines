module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.NetworkDuality

/-!
# The identity insertion, including thin periodic lattices

The spin-zero representation is identified by its true dimension and trace,
not by postulating any chosen matrix representative is definitionally trivial.
Oeckl–Pfeiffer's normalized dual expression then gives one, as it should.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.Network
open CompactGraph SiteLocal SU2WilsonBessel

private local instance : Unique (Fin (spinDualEquiv 0).dimension) := by
  rw [spinDualEquiv_dimension]
  infer_instance

private theorem zeroEntry (g : SUN 2) (i j : Fin (spinDualEquiv 0).dimension) :
    ((spinDualEquiv 0).representative.matrices g).1 i j = 1 := by
  have h := genuine_spin_trace 0 g
  rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, spinCharacter_zero, Complex.ofReal_one] at h
  simpa only [Subsingleton.elim i default, Subsingleton.elim j default] using h

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
abbrev trivialLabels (L : Fin 4 → ℕ) : LinkLabels L := fun _ => spinDualEquiv 0

/-- Unit external intertwiner on the trivial representation at every link. -/
def unitInsertion : SiteTensors (trivialLabels L) := fun x =>
  ⟨WithLp.toLp 2 (fun _ => (1 : ℂ)), by
    rw [mem_vertexInvariantSpace]
    intro g
    ext r
    rw [vertexTensorRep_apply_pointwise, Fintype.sum_unique]
    change vertexTensorMatrix (trivialLabels L) origin dest x g r default * 1 = 1
    rw [mul_one]
    apply Finset.prod_eq_one
    intro h _
    rcases h with ⟨e,he⟩ | ⟨e,he⟩
    · exact zeroEntry g _ _
    · change star (((spinDualEquiv 0).representative.matrices g).1 _ _) = 1
      rw [zeroEntry, star_one]⟩

/-- Empty spin-network insertion is pointwise one on the actual link configurations. -/
theorem observable_unit (U : GaugeConfig 2 L) : observable (trivialLabels L) unitInsertion U = 1 := by
  classical
  change (∑ p : GraphIndex (trivialLabels L), tensorWeight _ _ _ _ p * ∏ l, _) = _
  rw [Fintype.sum_unique]
  simp [trivialLabels, tensorWeight, unitInsertion, zeroEntry]

/-- The assembled dual normalized insertion recovers the identity expectation
for every β>0 and every torus, including periods one. -/
theorem unit_network_normalization (β : ℝ) (hβ : 0 < β) :
    HasSum (fun m : Plaquette4D L → ℕ =>
      term β m (trivialLabels L) unitInsertion / (partitionFunction 2 L β : ℂ)) 1 := by
  have h := (wilson_network_site_duality β hβ (trivialLabels L) unitInsertion).1
  convert h using 1
  unfold wilsonExpectationC
  simp only [observable_unit, mul_one, integral_complex_ofReal]
  change (1 : ℂ) = (partitionFunction 2 L β : ℂ) / _
  rw [div_self (by exact_mod_cast (partitionFunction_pos 2 L β).ne')]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.Network
