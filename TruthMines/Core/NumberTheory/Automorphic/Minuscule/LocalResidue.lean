/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Cosets
public import TruthMines.Core.NumberTheory.Arith.Place.Residue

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

/-- The normalized finite-place uniformizer as an element of the actual
integer subring. -/
def integerUniformizer (v : FinPlace K) : Local.integers (Place.fin v).Completion := by
  refine ⟨v.uniformizer, ?_⟩
  rw [Local.mem_integers, v.norm_eq, v.ord_uniformizer]
  calc
    _ ≤ v.step^(0 : ℤ) := (zpow_right_strictMono₀ v.one_lt_step).monotone (by norm_num)
    _ = 1 := zpow_zero _

/-- Reduction modulo the maximal ideal vanishes precisely on multiples of
the chosen uniformizer. -/
theorem residue_eq_zero_iff_dvd_integerUniformizer (v : FinPlace K) (x : Local.integers (Place.fin v).Completion) :
    IsLocalRing.residue _ x = 0 ↔ integerUniformizer v ∣ x := by
  rw [Local.residue_eq_zero_iff_norm, Local.dvd_iff_norm_le]
  change ‖(x : (Place.fin v).Completion)‖ < 1 ↔ ‖(x : (Place.fin v).Completion)‖ ≤ ‖(v.uniformizer : (Place.fin v).Completion)‖
  by_cases hx : (x : (Place.fin v).Completion) = 0
  · simp [hx,norm_nonneg]
  · let u : ((Place.fin v).Completion)ˣ := Units.mk0 (x : (Place.fin v).Completion) hx
    have h := v.norm_eq u
    change ‖(x : (Place.fin v).Completion)‖ = v.step^(- v.ord u) at h
    have hp : ‖(v.uniformizer : (Place.fin v).Completion)‖ = v.step^(- (1 : ℤ)) := by rw [v.norm_eq,v.ord_uniformizer]
    rw [h,hp,← zpow_zero v.step,
      (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
      (zpow_right_strictMono₀ v.one_lt_step).le_iff_le]
    omega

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
  refine MulEquiv.ofBijective m.rangeRestrict ⟨?_, ?_⟩
  · intro x y h
    have hM := congrArg (fun g : m.range => g.val.val) h
    exact Units.ext (Matrix.map_injective Subtype.val_injective hM)
  · rintro ⟨g, x, hx⟩
    exact ⟨x,Subtype.ext hx⟩

/-- Reduction of a local integral linear automorphism modulo its maximal ideal. -/
def reduceIntegralGroup (n : ℕ) (v : FinPlace K) :
    finitePlaceIntegralSubgroup n v →* GeneralLinearGroup (Fin n) (Local.res ((Place.fin v).Completion)) :=
  (GeneralLinearGroup.map (IsLocalRing.residue (Local.integers (Place.fin v).Completion))).comp
    (finitePlaceIntegralEquiv n v).symm.toMonoidHom

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
