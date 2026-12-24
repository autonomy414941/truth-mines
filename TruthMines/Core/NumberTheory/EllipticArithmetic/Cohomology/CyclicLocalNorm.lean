/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.CFT.LocalIndex
public import TruthMines.Core.NumberTheory.Arith.Local.Action
public import TruthMines.Core.NumberTheory.Arith.Local.EquivariantExp
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.BrauerDirectLimit
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Cyclic local norm index and relative degree-two unit cohomology

Milne, *Class Field Theory*, III Lemma 2.5, using Hilbert 90 and the
native cyclic cohomology comparison. The finite extensions are arbitrary
p-adic fields, rather than assumed completions of global models.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section NormIndex

variable (p : ℕ) [Fact p.Prime]

/-- Cyclic norm index for actual finite extensions of p-adic fields;
no assumption of a global number-field model of either field. -/
theorem cyclic_norm_index_padic (K L : Type) [NormedField K] [NormedField L]
    [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let : NontriviallyNormedField K := padicAlgebra_nontrivial p K
  let : NontriviallyNormedField L := padicAlgebra_nontrivial p L
  let : IsUltrametricDist K := padicAlgebra_ultrametric p K
  let : FiniteDimensional ℚ_[p] L := FiniteDimensional.trans ℚ_[p] K L
  let : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  obtain ⟨f,r,hr,hf,hi,ho,hn,he⟩ := exists_equivariant_exponential p L
  refine nonarch_index K L IsUltrametricDist.norm_add_le_max f r hr hf hi ho hn ?_
  intro σ x hx
  exact he σ.toRingHom
    (TruthMines.Core.NumberTheory.Arith.Local.isometry_algHom σ.toAlgHom) x hx

end NormIndex

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
