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

private local instance : Subsingleton (Fin (spinDualEquiv 0).dimension) := by
  rw [spinDualEquiv_dimension]
  change Subsingleton (Fin 1)
  infer_instance

private theorem zeroEntry (g : SUN 2) (i j : Fin (spinDualEquiv 0).dimension) :
    ((spinDualEquiv 0).representative.matrices g).1 i j = 1 := by
  have h := genuine_spin_trace 0 g
  rw [Matrix.trace, Fintype.sum_subsingleton _ i, Matrix.diag_apply, spinCharacter_zero, Complex.ofReal_one] at h
  rwa [Subsingleton.elim j i]

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
abbrev trivialLabels (L : Fin 4 → ℕ) : LinkLabels L := fun _ => spinDualEquiv 0

private local instance (x : Site4D L) : Subsingleton (VertexSlot (trivialLabels L) origin dest x) := by
  constructor
  intro a b
  funext h
  exact Subsingleton.elim (a h : Fin (spinDualEquiv 0).dimension) (b h)

private local instance : Subsingleton (GraphIndex (trivialLabels L)) := by
  constructor
  intro a b
  funext l
  exact Prod.ext (Subsingleton.elim ((a l).1 : Fin (spinDualEquiv 0).dimension) (b l).1)
    (Subsingleton.elim ((a l).2 : Fin (spinDualEquiv 0).dimension) (b l).2)

/-- Unit external intertwiner on the trivial representation at every link. -/
def unitInsertion : SiteTensors (trivialLabels L) := fun x =>
  ⟨WithLp.toLp 2 (fun _ => (1 : ℂ)), by
    rw [mem_vertexInvariantSpace]
    intro g
    ext r
    rw [vertexTensorRep_apply_pointwise, Fintype.sum_subsingleton _ r]
    change vertexTensorMatrix (trivialLabels L) origin dest x g r r * 1 = 1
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
  let z : GraphIndex (trivialLabels L) := fun _ => (⟨0,Nat.succ_pos _⟩,⟨0,Nat.succ_pos _⟩)
  rw [Fintype.sum_subsingleton _ z]
  change (∏ x : Site4D L, (1 : ℂ)) * ∏ l : Link4D L, ((spinDualEquiv 0).representative.matrices (U l)).1
    (z l).1 (z l).2 = 1
  simp only [zeroEntry, Finset.prod_const_one, one_mul]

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
