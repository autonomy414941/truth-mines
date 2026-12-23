module

public import TruthMines.BiquadraticDicksonK3.Rotation
public import TruthMines.BiquadraticDicksonK3.Middle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diagonal symmetry of the discriminant cover

All deck rotations fix the signed discriminant. A common rotation on
the two curves fixes both ratios as well.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Parameters

variable {K : Type*} [Field K] [CharZero K] (p : Parameters K) (g h : Deck K)

theorem rotation_z :
    p.rotation g h p.generic.z = p.const (g.ξ / h.ξ) * p.generic.z := by
  change p.rotation g h (p.generic.x / (p.const p.a * p.generic.y)) =
    p.const (g.ξ / h.ξ) * (p.generic.x / (p.const p.a * p.generic.y))
  rw [map_div₀, map_mul, rotation_const, rotation_x, rotation_y, map_div₀]
  field_simp [p.generic.y_ne, p.a_ne, h.ξ_ne]

theorem rotation_s :
    p.rotation g h p.generic.s = p.const (g.η / h.η) * p.generic.s := by
  change p.rotation g h (p.generic.v₁ / (p.const p.d * p.generic.v₂)) =
    p.const (g.η / h.η) * (p.generic.v₁ / (p.const p.d * p.generic.v₂))
  rw [map_div₀, map_mul, rotation_const, rotation_v₁, rotation_v₂, map_div₀]
  field_simp [p.generic.v₂_ne, p.d_ne, h.η_ne]

theorem rotation_vpow : p.rotation g h (p.generic.v₁ ^ 10) = p.generic.v₁ ^ 10 := by
  rw [map_pow, rotation_v₁, mul_pow, ← map_pow, g.η_pow, map_one, one_mul]

theorem rotation_W : p.rotation g h p.generic.W = p.generic.W := by
  have h₁ : p.rotation g h (p.generic.x ^ 8) = p.generic.x ^ 8 := by
    rw [map_pow, rotation_x, mul_pow, ← map_pow, g.ξ_pow, map_one, one_mul]
  have h₂ : p.rotation g h (p.generic.y ^ 8) = p.generic.y ^ 8 := by
    rw [map_pow, rotation_y, mul_pow, ← map_pow, h.ξ_pow, map_one, one_mul]
  have h₃ : p.rotation g h (p.generic.v₂ ^ 10) = p.generic.v₂ ^ 10 := by
    rw [map_pow, rotation_v₂, mul_pow, ← map_pow, h.η_pow, map_one, one_mul]
  simp only [Source.W, Source.delta, Parameters.map, map_div₀, map_sub, map_mul, map_one,
    h₁, h₂, h₃, rotation_const, rotation_vpow]

theorem diagonal_fixes (u : p.Middle) : p.rotation g g (p.middleMap u) = p.middleMap u := by
  have hz : p.rotation g g p.generic.z = p.generic.z := by
    rw [rotation_z, div_self g.ξ_ne, map_one, one_mul]
  have hs : p.rotation g g p.generic.s = p.generic.s := by
    rw [rotation_s, div_self g.η_ne, map_one, one_mul]
  apply FieldClosed.simple
    ((closed_equal (p.rotation g g).toRingHom (RingHom.id p.Product)).pull p.middleMap)
  · intro x
    change p.rotation g g (p.middleMap (p.baseIntoMiddle x)) = p.middleMap (p.baseIntoMiddle x)
    rw [p.middle_base]
    exact p.ratioMap.fixes (p.rotation g g).toRingHom (p.rotation_const g g) hz hs x
  · change p.rotation g g (p.middleMap p.signed) = p.middleMap p.signed
    rw [middle_root, rotation_W]

theorem diagonal_injective :
    Function.Injective (fun g : Deck K => (p.rotation g g).toRingHom) := by
  intro a b he
  have hx : p.rotation a a p.generic.x = p.rotation b b p.generic.x :=
    DFunLike.congr_fun he p.generic.x
  have hv : p.rotation a a p.generic.v₁ = p.rotation b b p.generic.v₁ :=
    DFunLike.congr_fun he p.generic.v₁
  rw [rotation_x, rotation_x] at hx
  rw [rotation_v₁, rotation_v₁] at hv
  exact Deck.ext (p.const.injective (mul_right_cancel₀ p.generic.x_ne hx))
    (p.const.injective (mul_right_cancel₀ p.generic.v₁_ne hv))

end Parameters


end TruthMines.BiquadraticDicksonK3
