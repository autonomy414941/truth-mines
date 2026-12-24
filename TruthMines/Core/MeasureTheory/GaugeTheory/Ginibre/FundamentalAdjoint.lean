module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.CenterDomination
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.FreeEnergy
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual

/-!
# Genuine fundamental-adjoint center-vortex domination

The trace of the spin-one SU(2) representation is the existing degree-two
Chebyshev character. It is center-invariant. Including its usual adjoint
coupling, even of negative sign, therefore preserves the exact comparison
of the physical vortex cost with that of ferromagnetic Z2 gauge theory.
The pure fundamental specialization directly bounds the electric sector and
vortex free energy already used in the Wilson rectangle inequalities.

Classical center comparison: G. Mack and V. B. Petkova, Ann. Phys. 123
(1979), 442–467, doi:10.1016/0003-4916(79)90346-4 (modified model);
G. Mack, DESY 80-003 (1980), Sec. 5 (standard model).
The arbitrary signed coupling form is L. Eriksson, *Exact All-Coupling 't Hooft Center-Vortex
Free-Energy Bounds ...*, Theorem 4.1(1), Eq. (11), version 1,
https://doi.org/10.5281/zenodo.24653410 .
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory
open scoped BigOperators
open Ginibre SU2WilsonBessel

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem spinCharacter_two (g : SUN 2) :
    spinCharacter 2 g = 4 * (halfTrace g)^2 - 1 := by
  simp [spinCharacter, Polynomial.Chebyshev.U_two]

theorem spinCharacter_two_flip (b : Bool) (g : SUN 2) :
    spinCharacter 2 (flip b g) = spinCharacter 2 g := by
  simp only [spinCharacter_two]
  cases b <;> simp [halfTrace,neg_div]

/-- The true adjoint part of the Bhanot–Creutz action for SU(2).
The character is the standard spin-one trace and the divisor is its dimension. -/
noncomputable def adjointDensity (βA : ℝ) (U : GaugeConfig 2 L) : ℝ :=
  Real.exp ((βA / ((spinDualEquiv 2).dimension : ℝ)) *
    ∑ p : Plaquette4D L, ((CompactGraph.asRepresentation (spinDualEquiv 2).representative.matrices).character
      (plaquetteHolonomy U p)).re)

/-- The adopted compact unitary dual identifies the genuine spin-one
representation's character with the degree-two Chebyshev character. -/
theorem adjointDensity_eq_spinCharacter (βA : ℝ) (U : GaugeConfig 2 L) :
    adjointDensity βA U = Real.exp ((βA/3) *
      ∑ p : Plaquette4D L, spinCharacter 2 (plaquetteHolonomy U p)) := by
  simp [adjointDensity,spinDualEquiv_dimension,spinDualEquiv_character]

theorem continuous_adjointDensity (βA : ℝ) :
    Continuous (adjointDensity (L := L) βA) := by
  rw [show adjointDensity (L := L) βA = fun U => Real.exp ((βA/3) *
      ∑ p : Plaquette4D L, spinCharacter 2 (plaquetteHolonomy U p)) from
    funext (adjointDensity_eq_spinCharacter βA)]
  simp_rw [spinCharacter_two]
  apply Real.continuous_exp.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro p _
  exact (continuous_const.mul ((continuous_halfTrace.comp (continuous_plaquetteHolonomy p)).pow 2)).sub
    continuous_const

theorem adjointDensity_flipConfig (βA : ℝ) (s : Link4D L → Bool) (U : GaugeConfig 2 L) :
    adjointDensity βA (flipConfig s U) = adjointDensity βA U := by
  simp only [adjointDensity_eq_spinCharacter, plaquetteHolonomy_flipConfig, spinCharacter_two_flip]

/-- The actual fundamental-adjoint partition, with common Wilson
normalization (which cancels from the vortex free-energy ratio). -/
noncomputable def fundamentalAdjointPartition (βF βA : ℝ) (t : Plaquette4D L → Bool) : ℝ :=
  weightedPartition βF t (adjointDensity βA)

/-- Exact all-coupling center-vortex domination (Eriksson, Thm. 4.1(1)),
for any real fundamental and adjoint couplings on the periodic 4D SU(2)
lattice. The comparison uses the genuine independent Z2 gauge links. -/
theorem fundamentalAdjointVortex_ginibre (βF βA : ℝ) (t : Plaquette4D L → Bool) :
    -Real.log (fundamentalAdjointPartition βF βA t /
      fundamentalAdjointPartition (L := L) βF βA (fun _ => false)) ≤
      -Real.log (centerPartition |βF| t / centerPartition (L := L) |βF| (fun _ => false)) :=
  weightedVortex_ginibre βF t (adjointDensity βA) (continuous_adjointDensity βA)
    (fun _ => Real.exp_pos _) (adjointDensity_flipConfig βA)

@[simp] theorem weightedPartition_one (β : ℝ) (t : Plaquette4D L → Bool) :
    weightedPartition β t (fun _ => 1) = twistedPartition β t := by
  simp [weightedPartition,twistedPartition]

/-- The pure Wilson vortex free energy of the previously established
physical SU(2) package is bounded by the Z2 comparison at any coupling.
For a zero normal axis the center twist is trivial. -/
theorem centerVortex_ginibre_domination (β : ℝ) (d : Fin 4) :
    Vortex.vortexFreeEnergy (L := L) β d ≤
      -Real.log (centerPartition (L := L) |β| (stack d 0 0) /
        centerPartition (L := L) |β| (fun _ => false)) := by
  have h := weightedVortex_ginibre (L := L) β (stack d 0 0) (fun _ => 1)
    continuous_const (fun _ => zero_lt_one) (fun _ _ => rfl)
  simpa [Vortex.vortexFreeEnergy,Vortex.twistRatio] using h

/-- For every center-sheet representative, the original odd electric-sector
weight inherits the relative Z2 partition comparison, including the
trivial twist if the normal axis is zero. -/
theorem electricFlux_ginibre (β : ℝ) (d : Fin 4) (v : ZMod (L d)) :
    electricFlux β d v ≤ (1 - centerPartition |β| (stack d v 0) /
      centerPartition (L := L) |β| (fun _ => false))/2 := by
  have h := weightedPartition_ginibre β (stack d v 0) (fun _ => 1)
    continuous_const (fun _ => zero_le_one) (fun _ _ => rfl)
  simp only [weightedPartition_one, twistedPartition_false] at h
  have hr : centerPartition (L := L) |β| (stack d v 0) /
      centerPartition (L := L) |β| (fun _ => false) ≤
      twistedPartition (L := L) β (stack d v 0) / partitionFunction 2 L β :=
    (div_le_div_iff₀ (centerPartition_pos (L := L) |β| (fun _ => false))
      (partitionFunction_pos 2 L β)).mpr (by simpa only [mul_comm] using h)
  unfold electricFlux
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
