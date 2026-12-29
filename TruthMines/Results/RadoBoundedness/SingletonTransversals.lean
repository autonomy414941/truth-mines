module

public import TruthMines.Results.RadoBoundedness.ValuationBlocks

/-!
# Eleven colours from a section of the unit group modulo a prime cube

Two tags in each of four valuation classes supply eight colours. The remaining
tag uses three colours indexed by the valuation modulo three. Multiplication
of the unit part by a coefficient-dependent unit at each third valuation step
absorbs the unit of the singleton coefficient.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

/-- The conditions on the three tags of the unit group. Tag two is used in
several valuation classes and must exclude three additional cancellations. -/
structure Tags (p : ℕ) (b : ZMod (p^3)) where
  tag : (ZMod (p^3))ˣ → Fin 3
  pair : ∀ x y, tag x = tag y → (x : ZMod (p^3)) + b * y ≠ 0
  rare : ∀ x y z, tag x = 2 → tag y = 2 → tag z = 2 →
    (x : ZMod (p^3)) + z ≠ 0 ∧ b * y + z ≠ 0 ∧ x + b * y + z ≠ 0

/-- A tag function for the normalized first two coefficients works for every
unit in the coefficient of valuation three. -/
theorem avoids_of_tags {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : vp p c = 0)
    {t b' : ZMod (p^3)} (hta : t*a = 1) (htb : t*(b : ZMod (p^3)) = b')
    (g : (ZMod (p^3))ˣ) (htc : t*(c : ZMod (p^3)) = (g : ZMod (p^3))) (T : Tags p b') :
    AvoidsThree a b ((p : ℤ)^3*c) 11 := by
  classical
  have unit {x : ZMod (p^3)} (hx : InBlock p 3 1 x) : IsUnit x := by
    obtain ⟨j,hj,u,rfl⟩ := hx
    have : j = 0 := by omega
    simp [this]
  let lift (x : ZMod (p^3)) := if h : IsUnit x then h.unit else 1
  have value {x : ZMod (p^3)} (hx : InBlock p 3 1 x) : (lift x : ZMod (p^3)) = x := by
    simp [lift, unit hx, IsUnit.unit_spec]
  let BT : BlockTags p 3 1 b' := {
    tag := fun x => T.tag (lift x)
    pair := fun x y hx hy ht => by simpa only [value hx, value hy] using T.pair (lift x) (lift y) ht
    rare := fun x y z hx hy hz htx hty htz => by
      simpa only [value hx, value hy, value hz] using T.rare (lift x) (lift y) (lift z) htx hty htz }
  exact avoids_of_block_tags hp (by decide) (by decide) ha hb hc hva hvb hvc hta htb g htc BT

/-- Normalized coefficients whose sum with one has valuation exactly two. -/
def CubeSections (p : ℕ) : Prop :=
  ∀ b : ZMod (p^3), (∃ k : ZMod (p^3), b+1 = (p : ZMod (p^3))^2*k) →
    b+1 ≠ 0 → Nonempty (Tags p b)

/-- The singleton prime cube criterion expressed in terms of the original coefficients. -/
theorem avoids_of_cube_sections {p : ℕ} (hp : p.Prime) (sections : CubeSections p)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : vp p c = 3)
    (hsum : vp p (a+b) = 2) : AvoidsThree a b c 11 := by
  let C := c / ((p^3 : ℕ) : ℤ)
  have hC : c = (p : ℤ)^3 * C := by
    simpa [C] using eq_pow_mul_ediv ((pow_dvd_iff_le_vp hp hc 3).mpr hvc.ge)
  obtain ⟨hcn, hcv⟩ := vp_ediv_pow hp hc (k := 3) hvc.ge
  have hc0 : vp p C = 0 := by simpa [C, hvc] using hcv
  let U := (isUnit_intCast_zmod_of_vp_zero (k := 3) hp ha hva).unit
  let V := (isUnit_intCast_zmod_of_vp_zero (k := 3) hp hcn hc0).unit
  let t : ZMod (p^3) := ↑(U⁻¹)
  have hU : (U : ZMod (p^3)) = a := IsUnit.unit_spec _
  have hV : (V : ZMod (p^3)) = C := IsUnit.unit_spec _
  have hta : t*a = 1 := by rw [← hU]; exact Units.inv_mul U
  let b' : ZMod (p^3) := t*b
  have hsum' : b'+1 = t*((a+b : ℤ) : ZMod (p^3)) := by
    push_cast
    rw [mul_add, hta]
    exact add_comm _ _
  obtain ⟨k,hk⟩ := (pow_dvd_iff_le_vp hp hab 2).mpr hsum.ge
  have hk' : ((a+b : ℤ) : ZMod (p^3)) = (p : ZMod (p^3))^2 * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod (p^3)) hk
  have hne : ((a+b : ℤ) : ZMod (p^3)) ≠ 0 := by
    intro h
    have H := (pow_dvd_iff_le_vp hp hab 3).mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    omega
  have hne' : b'+1 ≠ 0 := by
    rw [hsum']
    exact fun h => hne ((U⁻¹).isUnit.mul_left_cancel (by simpa [t] using h :
      (↑(U⁻¹) : ZMod (p^3)) * ((a+b : ℤ) : ZMod (p^3)) = ↑(U⁻¹) * 0))
  obtain ⟨T⟩ := sections b' ⟨t*k, by rw [hsum', hk']; ring⟩ hne'
  have htc : t*(C : ZMod (p^3)) = (↑(U⁻¹*V) : ZMod (p^3)) := by rw [← hV]; rfl
  rw [hC]
  exact avoids_of_tags hp ha hb hcn hva hvb hc0 hta rfl (U⁻¹*V) htc T

end TruthMines.RadoBoundedness.SingletonTransversals
