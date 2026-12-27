/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.CrossedProduct

/-!
# The fifth-order character in inertia coordinates

Normalize the coordinate by the distinguished unit. The field
automorphism acts by negation in this coordinate.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

namespace InducingData

variable (D : InducingData)

private lemma exponent_exists (x : D.Eˣ) :
    ∃ i : ZMod 5, phase D.root i = (D.θ.toHom x : ℂ) := by
  have h : (D.θ.toHom x : ℂ) ^ 5 = 1 := by
    rw [← Units.val_pow_eq_pow_val, D.order, Units.val_one]
  obtain ⟨i,hi,he⟩ := D.primitive.eq_pow_of_pow_eq_one h
  refine ⟨i,?_⟩
  unfold phase
  rw [ZMod.val_natCast_of_lt hi]
  exact he

public def exponent (x : D.Eˣ) : ZMod 5 := (D.exponent_exists x).choose

public lemma exponent_phase (x : D.Eˣ) :
    phase D.root (D.exponent x) = (D.θ.toHom x : ℂ) := (D.exponent_exists x).choose_spec

private lemma phase_injective : Function.Injective (phase D.root) := by
  intro i j h
  exact ZMod.val_injective _ (D.primitive.pow_inj i.val_lt j.val_lt h)

public lemma exponent_mul (x y : D.Eˣ) :
    D.exponent (x*y) = D.exponent x + D.exponent y := by
  apply D.phase_injective
  rw [phase_add, D.exponent_phase, D.exponent_phase, D.exponent_phase, map_mul, Units.val_mul]

public lemma exponent_one : D.exponent 1 = 0 := by
  apply D.phase_injective
  rw [D.exponent_phase, map_one, Units.val_one]
  simp [phase]

public lemma exponent_prime : D.exponent (uniformizer19 D.E) = 0 := by
  apply D.phase_injective
  rw [D.exponent_phase, D.on_prime, Units.val_one]
  simp [phase]

public lemma exponent_unit : D.exponent D.unit = 1 := by
  apply D.phase_injective
  rw [D.exponent_phase]
  unfold phase
  rw [show (1 : ZMod 5).val = 1 by decide, pow_one]
  rfl

public lemma exponent_conj (c : Conjugation D) (x : D.Eˣ) :
    D.exponent (c.onUnits x) = - D.exponent x := by
  apply eq_neg_of_add_eq_zero_left
  apply D.phase_injective
  rw [phase_add, D.exponent_phase, D.exponent_phase,
    show D.θ.toHom (c.onUnits x) = (D.θ.toHom x)⁻¹ from D.theta_conjugate c.σ c.ne x,
    ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [phase]

public lemma unit_val : ordInt D.E D.unit = 0 := by
  have h := ordInt_pow D.E D.unit 5
  rw [D.unit_fifth,(ordInt_eq_zero_iff D.E 1).mpr (by simp)] at h
  omega

end InducingData

end TruthMines.Results.TripleProductFiberObstruction
