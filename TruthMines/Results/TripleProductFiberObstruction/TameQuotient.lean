/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.InertiaExponent

/-!
# The tame quotient of the relative Weil group

The inducing subgroup maps by its actual fifth-order character and
twice its valuation. Its units map onto the entire inertia subgroup.
The quotient keeps the Frobenius degree.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local
open DihedralGroup

namespace Relative

variable {D : InducingData} (c : Conjugation D)

private def even (D : InducingData) : D.Eˣ →* Ambient where
  toFun x := (r (D.exponent x), Multiplicative.ofAdd (2 * ordInt D.E x))
  map_one' := by
    rw [D.exponent_one, (ordInt_eq_zero_iff D.E 1).mpr (by simp), mul_zero]
    rfl
  map_mul' x y := by
    rw [D.exponent_mul, ordInt_mul, mul_add]
    rfl

private lemma even_sq : f₀ * f₀ = even D (uniformizer19 D.E) := by
  change _ = (r (D.exponent _), Multiplicative.ofAdd (2 * ordInt D.E _))
  rw [D.exponent_prime,order_prime D.unram]
  decide

private lemma even_relation (x : D.Eˣ) :
    f₀ * even D x = even D (c.onUnits x) * f₀ := by
  have h : ordInt D.E (c.onUnits x) = ordInt D.E x := ordInt_map_algEquiv c.σ x
  apply Prod.ext
  · change sr 0 * r (D.exponent x) = r (D.exponent (c.onUnits x)) * sr 0
    rw [D.exponent_conj, sr_mul_r, r_mul_sr, zero_add, zero_sub, neg_neg]
  · change Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (2 * ordInt D.E x) =
      Multiplicative.ofAdd (2 * ordInt D.E (c.onUnits x)) * Multiplicative.ofAdd 1
    rw [h, mul_comm]

private lemma even_factor (D : InducingData) (x : D.Eˣ) :
    even D x = i₀ ^ (D.exponent x).val * (f₀ ^ 2) ^ ordInt D.E x := by
  have hs : f₀ ^ 2 = (r 0, Multiplicative.ofAdd 2) := by decide
  rw [hs]
  apply Prod.ext
  · change r (D.exponent x) = (r (1 : ZMod 5)) ^ (D.exponent x).val *
      r 0 ^ ordInt D.E x
    rw [r_pow, r_zpow, zero_mul, one_mul, ZMod.natCast_zmod_val, r_mul_r, add_zero]
  · change Multiplicative.ofAdd (2 * ordInt D.E x) =
      1 ^ (D.exponent x).val * Multiplicative.ofAdd (2 : ℤ) ^ ordInt D.E x
    rw [one_pow, one_mul, ← ofAdd_zsmul, smul_eq_mul, mul_comm]

private def raw : Relative c →* Ambient :=
  extend c (even D) f₀ even_sq (even_relation c)

private lemma raw_incl (x : D.Eˣ) : raw c (incl c x) = even D x := mul_one _

private lemma raw_F : raw c (F c) = f₀ := by
  change even D 1 * f₀ = _
  rw [map_one, one_mul]

private lemma raw_unit : raw c (incl c D.unit) = i₀ := by
  rw [raw_incl, even_factor, D.unit_val, zpow_zero, mul_one, D.exponent_unit,
    show (1 : ZMod 5).val = 1 by decide, pow_one]

public def quotient : Relative c →* Tame :=
  (raw c).codRestrict tameGroup fun g => by
    have hf : f₀ ∈ tameGroup := frob.property
    rw [decompose c g, map_mul, raw_incl, even_factor]
    refine tameGroup.mul_mem (tameGroup.mul_mem (tameGroup.pow_mem tau.property _)
      (tameGroup.zpow_mem (tameGroup.pow_mem hf _) _)) ?_
    split
    · rwa [raw_F]
    · rw [map_one]
      exact tameGroup.one_mem

public theorem quotient_surjective : Function.Surjective (quotient c) := by
  have h : tameGroup ≤ (raw c).range := by
    apply (Subgroup.closure_le _).mpr
    rintro a (ha|ha)
    · exact ⟨incl c D.unit, (raw_unit c).trans ha.symm⟩
    · exact ⟨F c, (raw_F c).trans (Set.mem_singleton_iff.mp ha).symm⟩
  intro g
  obtain ⟨x,hx⟩ := h g.property
  exact ⟨x,Subtype.ext hx⟩

public theorem quotient_frob : quotient c (F c) = frob := Subtype.ext (raw_F c)

public theorem quotient_unit : quotient c (incl c D.unit) = tau := Subtype.ext (raw_unit c)

public theorem quotient_inertia : (unitGroup0 D.E).map ((quotient c).comp (incl c)) =
    inertia := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have h : quotient c (incl c x) = tau ^ (D.exponent x).val := by
      apply Subtype.ext
      change raw c (incl c x) = i₀ ^ _
      rw [raw_incl,even_factor,(ordInt_eq_zero_iff D.E x).mpr hx,zpow_zero,mul_one]
    change quotient c (incl c x) ∈ inertia
    rw [h]
    exact inertia.pow_mem (Subgroup.mem_zpowers _) _
  · exact Subgroup.zpowers_le.mpr
      ⟨D.unit,(ordInt_eq_zero_iff D.E D.unit).mp D.unit_val, quotient_unit c⟩

public lemma quotient_even (x : D.Eˣ) : (quotient c (incl c x)).val =
    (r (D.exponent x), Multiplicative.ofAdd (2 * ordInt D.E x)) := raw_incl c x

end Relative

end TruthMines.Results.TripleProductFiberObstruction
