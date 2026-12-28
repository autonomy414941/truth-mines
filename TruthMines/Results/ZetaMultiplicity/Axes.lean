module

public import TruthMines.Results.ZetaMultiplicity.Affine
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# A finite action detecting semisimple elements of PSL₂

Use the conjugation action on trace-zero matrices with determinant
one or a specified nonsquare. Each nondegenerate line of trace-zero
matrices has exactly two representatives. This lets us count exceptional
orbits without extending the scalar field.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

abbrev Mat₂ (F : Type*) := Matrix (Fin 2) (Fin 2) F

/-- Two possible normalizations of the determinant, one per square class. -/
@[ext] structure Axis (d : F) where
  val : Mat₂ F
  trace_zero : val.trace = 0
  norm : val.det = 1 ∨ val.det = d

namespace Axis

variable {d : F}

instance [Finite F] : Finite (Axis d) :=
  Finite.of_injective Axis.val fun _ _ h => Axis.ext h

def action (d : F) : SL(2,F) →* Function.End (Axis d) where
  toFun g x := ⟨g.val * x.val * (g⁻¹).val, by
    rw [trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, one_mul, x.trace_zero], by
    rw [det_mul, det_mul, g.property, (g⁻¹).property, one_mul, mul_one]
    exact x.norm⟩
  map_one' := by
    funext x
    apply Axis.ext
    change (1 : SL(2,F)).val * x.val * ((1 : SL(2,F))⁻¹).val = x.val
    simp
  map_mul' := by
    intro g h
    funext x
    apply Axis.ext
    change (g*h).val * x.val * ((g*h)⁻¹).val = g.val * (h.val * x.val * (h⁻¹).val) * (g⁻¹).val
    simp [mul_assoc]

theorem central (d : F) : Subgroup.center SL(2,F) ≤ (action d).ker := by
  intro g hg
  have he : g ∈ (proj F).ker := by
    change g ∈ (QuotientGroup.mk' _).ker
    rwa [QuotientGroup.ker_mk']
  rw [MonoidHom.mem_ker]
  rcases proj_ker.mp he with rfl | rfl
  · exact map_one _
  funext x
  apply Axis.ext
  change (-1 : SL(2,F)).val * x.val * ((-1 : SL(2,F))⁻¹).val = x.val
  simp

instance : MulAction PSL(2,F) (Axis d) :=
  MulAction.ofEndHom (QuotientGroup.lift _ (action d) (central d))

theorem fixed_iff (g : SL(2,F)) (x : Axis d) :
    proj F g • x = x ↔ g.val * x.val = x.val * g.val := by
  change (action d g) x = x ↔ _
  rw [Axis.ext_iff]
  change g.val * x.val * (g⁻¹).val = x.val ↔ _
  constructor
  · intro h
    have hh := congrArg (· * g.val) h
    rwa [mul_assoc _ (g⁻¹).val, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, mul_one] at hh
  · intro h
    rw [h, mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, mul_one]

end Axis

/-- Twice the traceless component of the matrix. -/
def direction (g : SL(2,F)) : Mat₂ F := (2 : F) • g.val - g.val.trace • (1 : Mat₂ F)

@[simp] theorem direction_trace (g : SL(2,F)) : (direction g).trace = 0 := by
  simp [direction, trace_smul, trace_one, mul_comm]

theorem direction_det (g : SL(2,F)) : (direction g).det = 4 - g.val.trace ^ 2 := by
  have he : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := (det_fin_two _).symm.trans g.property
  simp [direction, det_fin_two, trace_fin_two]
  linear_combination 4 * he

theorem direction_comm (g : SL(2,F)) : g.val * direction g = direction g * g.val := by
  simp [direction, mul_sub, sub_mul]

end TruthMines.ZetaMultiplicity.Odd
