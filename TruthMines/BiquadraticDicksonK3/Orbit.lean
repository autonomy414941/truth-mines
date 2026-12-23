module

public import TruthMines.BiquadraticDicksonK3.Volume
public import TruthMines.BiquadraticDicksonK3.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The orbit of the pulled back two-form

Use actual composites from the double-plane field to the product
field. Rotations preserve the logarithmic generator and act on the
rational coefficient by ordinary substitution.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L]

theorem Kills.log_invariant {i : K →+* L} {D : Tangent L} (h : Kills i D)
    {c : K} (hc : c ≠ 0) (x : L) : logD D (i c * x) = logD D x := by
  have he : i c ≠ 0 := by simpa using i.injective.ne hc
  rw [logD, logD, h.smul, mul_div_mul_left _ _ he]

theorem logarithmic_invariant (i : K →+* L) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x y : L) :
    logarithmic i (i a * x) (i b * y) = logarithmic i x y := by
  apply twoForm_ext
  intro f
  have d := tangent_kills i (f 0)
  have e := tangent_kills i (f 1)
  rw [evaluate_logarithmic, evaluate_logarithmic, d.log_invariant ha, d.log_invariant hb,
    e.log_invariant ha, e.log_invariant hb]

namespace Parameters

variable [CharZero K] (p : Parameters K) (g h : Deck K)

theorem rotation_z_image : p.rotation g h p.generic.z = (p.rotate g h).z := by
  simp only [Source.z, Parameters.map, map_div₀, map_mul, rotation_const, rotation_x, rotation_y]
  rfl

theorem rotation_s_image : p.rotation g h p.generic.s = (p.rotate g h).s := by
  simp only [Source.s, Parameters.map, map_div₀, map_mul, rotation_const, rotation_v₁, rotation_v₂]
  rfl

theorem rotation_delta_image : p.rotation g h p.generic.delta = (p.rotate g h).delta := by
  simp only [Source.delta, Parameters.map, map_div₀, map_mul, map_pow, map_sub,
    rotation_const, rotation_x, rotation_y, rotation_v₁, rotation_v₂]
  rfl

theorem rotate_regular : (p.rotate g h).Regular := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Source.q, map_add, map_inv₀, rotation_z_image, map_zero]
      using (p.rotation g h).injective.ne p.regular.q
  · simpa only [map_sub, map_inv₀, rotation_z_image, map_zero]
      using (p.rotation g h).injective.ne p.regular.z
  · simpa only [map_sub, map_pow, rotation_s_image, map_zero]
      using (p.rotation g h).injective.ne p.regular.s
  · simpa only [rotation_delta_image, map_zero]
      using (p.rotation g h).injective.ne p.regular.delta

/-- Pullback by the projection after the two deck rotations. -/
def orbit (g h : Deck K) : TwoForm p.const :=
  pullVolume p.const ((p.rotation g h).toRingHom.comp p.projection.hom)

theorem orbit_formula :
    p.orbit g h = p.rotation g h p.generic.coefficient • p.logs := by
  have ht : (p.map p.const).t = p.const p.t := rfl
  have hx : p.rotation g h p.generic.X = (p.rotate g h).X := by
    simp only [Source.X, map_add, map_inv₀, map_pow, rotation_s_image]
  have hr : p.rotation g h p.generic.r = (p.rotate g h).r := by
    simp only [Source.r, Source.q, map_add, map_inv₀, map_pow, rotation_z_image]
  have hw : p.rotation g h p.generic.w = (p.rotate g h).w := by
    simp only [Source.w, Source.W, Source.q, ht, map_add, map_inv₀, map_div₀,
      map_sub, map_mul, map_pow, map_one, rotation_const, rotation_z_image,
      rotation_s_image, rotation_delta_image]
  have hc : p.rotation g h p.generic.coefficient = (p.rotate g h).coefficient := by
    simp only [Source.coefficient, ht, map_div₀, map_sub, map_mul, map_pow,
      map_inv₀, map_ofNat, map_one, rotation_const, rotation_z_image, rotation_s_image, rotation_v₁]
    rfl
  have hl : logarithmic p.const (p.rotate g h).x (p.rotate g h).y = p.logs :=
    logarithmic_invariant p.const g.ξ_ne h.ξ_ne _ _
  simp only [orbit, pullVolume, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, PlaneMap.first, PlaneMap.second, PlaneMap.root,
    hx, hr, hw, Source.kaehler (p.rotate_regular g h), hl, hc]

end Parameters


end TruthMines.BiquadraticDicksonK3
