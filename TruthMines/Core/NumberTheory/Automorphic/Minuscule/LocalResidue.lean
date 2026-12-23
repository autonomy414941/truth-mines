/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Cosets
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import TruthMines.Core.NumberTheory.Arith.Place.IntegerUniformizer

/-!
# The actual residue map of the finite-place integer matrix group

Use the same integer subring as for the finite ideles. In particular the
residue cardinality is attached to the original finite place, and residue
zero is divisibility by that place's chosen uniformizer.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- Convenient entrywise form of the residue criterion for conjugation by
a uniformizer diagonal. -/
theorem residue_eq_zero_iff_div_uniformizer_mem (v : FinPlace K) (x : Local.integers (Place.fin v).Completion) :
    IsLocalRing.residue _ x = 0 ↔ (x : (Place.fin v).Completion) / (v.uniformizer : (Place.fin v).Completion) ∈ Local.integers (Place.fin v).Completion := by
  rw [residue_eq_zero_iff_dvd_integerUniformizer]
  constructor
  · rintro ⟨y,hy⟩
    have hEq : (x : (Place.fin v).Completion) / (v.uniformizer : (Place.fin v).Completion) = (y : (Place.fin v).Completion) := by
      apply (div_eq_iff v.uniformizer.ne_zero).mpr
      rw [mul_comm]
      exact congrArg Subtype.val hy
    rw [hEq]
    exact y.property
  · intro h
    refine ⟨⟨(x : (Place.fin v).Completion) / (v.uniformizer : (Place.fin v).Completion),h⟩,Subtype.ext ?_⟩
    change (x : (Place.fin v).Completion) = (v.uniformizer : (Place.fin v).Completion) * ((x : (Place.fin v).Completion) / (v.uniformizer : (Place.fin v).Completion))
    field_simp [v.uniformizer.ne_zero]

/-- The abstract matrix group over the integer subring, identified with its
already established subgroup inside the local matrix group. -/
def finitePlaceIntegralEquiv (n : ℕ) (v : FinPlace K) :
    GeneralLinearGroup (Fin n) (Local.integers (Place.fin v).Completion) ≃*
      finitePlaceIntegralSubgroup n v := by
  let m := GeneralLinearGroup.map (Local.integers (Place.fin v).Completion).toSubring.subtype (n := Fin n)
  refine MonoidHom.ofInjective (f := m) ?_
  intro x y h
  have hM := congrArg (fun g : FinitePlaceGL n v => g.val) h
  exact Units.ext (Matrix.map_injective Subtype.val_injective hM)

/-- Reduction of a local integral linear automorphism modulo its maximal ideal. -/
def reduceIntegralGroup (n : ℕ) (v : FinPlace K) :
    finitePlaceIntegralSubgroup n v →* GeneralLinearGroup (Fin n) (Local.res ((Place.fin v).Completion)) :=
  (GeneralLinearGroup.map (IsLocalRing.residue (Local.integers (Place.fin v).Completion))).comp
    (finitePlaceIntegralEquiv n v).symm.toMonoidHom

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
