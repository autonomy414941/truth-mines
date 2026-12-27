/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.TameQuotient
public import TruthMines.Results.TripleProductFiberObstruction.Statement.Induction
import TruthMines.Results.TripleProductFiberObstruction.Invariants

/-!
# The Tate character and the two line coordinates

For the dual we evaluate at the first basis vector after translating
by the inverse group element. This inverts the inducing character but
does not invert the independent base twist.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

namespace Relative

variable {D : InducingData} (c : Conjugation D) (z : Circle)

def scalar (D : InducingData) (z : Circle) (x : D.Eˣ) : ℂ :=
  (z : ℂ) ^ (2 * ordInt D.E x) * (D.θ.toHom x : ℂ)

private lemma direct_apply (x : D.Eˣ) (v : Plane) :
    (plane D.root z (quotient c (incl c x)) v).1 = scalar D z x * v.1 := by
  rw [plane_apply,degree,quotient_even]
  change (z : ℂ) ^ (2 * ordInt D.E x) * (phase D.root (D.exponent x) * v.1) = _
  rw [D.exponent_phase, ← mul_assoc]
  rfl

private lemma unit_apply (x : D.Eˣ) :
    plane D.root z (quotient c (incl c x)) (1,0) = scalar D z x • ((1,0) : Plane) := by
  apply Prod.ext
  · exact direct_apply c z x _
  · rw [plane_apply,degree,quotient_even]
    change (z : ℂ) ^ (2 * ordInt D.E x) * (phase D.root (-D.exponent x) * 0) = _ * 0
    rw [mul_zero,mul_zero,mul_zero]

private lemma line_value (χ : BaseChar) (b : Bool) (x : D.Eˣ) :
    ((inducingLine D b χ z).toHom x : ℂ) =
      (χ.toHom (normUnitsHom (show ground ≤ D.E from bot_le) x) : ℂ) *
        scalar D z (if b then x⁻¹ else x) := by
  unfold inducingLine twisted
  rw [norm_twist]
  let t := χ.toHom (normUnitsHom (show ground ≤ D.E from bot_le) x)
  change (((if b then D.θ⁻¹ else D.θ).toHom x * t *
    (Circle.toUnits ((if b then z⁻¹ else z)^2) ^ ordInt D.E x) : ℂˣ) : ℂ) = _
  have val (w : Circle) : (Circle.toUnits w : ℂ) = (w : ℂ) := rfl
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, val, Circle.coe_pow]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, scalar, zpow_mul, zpow_ofNat]
    dsimp [t]
    ring
  · simp only [↓reduceIte, scalar, ordInt_inv, map_inv, Units.val_inv_eq_inv_val, Circle.coe_inv,
      show (D.θ⁻¹).toHom x = (D.θ.toHom x)⁻¹ from rfl, mul_neg, zpow_neg, zpow_mul,
      zpow_ofNat, inv_pow, inv_zpow]
    dsimp [t]
    ring

@[expose] public def evaluate : Module.Dual ℂ Plane →ₗ[ℂ] ℂ :=
  LinearMap.applyₗ (1,0)

variable (χ : BaseChar) (N : Relative c →* groundˣ)
  (hN : ∀ x, N (incl c x) = normUnitsHom (show ground ≤ D.E from bot_le) x)

include hN in
public lemma direct_coordinate (x : D.Eˣ) (v : Plane) :
    (χ.toHom (N (incl c x)) : ℂ) * (plane D.root z (quotient c (incl c x)) v).1 =
      ((inducingLine D false χ z).toHom x : ℂ) * v.1 := by
  rw [hN, direct_apply, line_value, mul_assoc]
  rfl

include hN in
public lemma dual_coordinate (x : D.Eˣ) (v : Module.Dual ℂ Plane) :
    (χ.toHom (N (incl c x)) : ℂ) * evaluate ((plane D.root z).dual (quotient c (incl c x)) v) =
      ((inducingLine D true χ z).toHom x : ℂ) * evaluate v := by
  change _ * v (plane D.root z (quotient c (incl c x))⁻¹ (1,0)) = _ * v (1,0)
  rw [hN, ← map_inv, ← map_inv, unit_apply, map_smul, smul_eq_mul, line_value, mul_assoc]
  rfl

end Relative

end TruthMines.Results.TripleProductFiberObstruction
