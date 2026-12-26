module

public import TruthMines.Results.FesenkoCentralZeros.Smooth

/-!
# Rigidity of two small solutions with a repeated prime divisor
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

variable {A B C a b c d : ℤ} {X p q t : ℕ} {r : ℕ → ℤ}

private def quotientCubic (A B a b c d : ℤ) : ℤ :=
  (a*d)^2 + a*d*(c*b) + (c*b)^2 + A*(b*d)*(a*d+c*b) + B*(b*d)^2

private theorem difference (A B C a b c d : ℤ) :
    binary A B C a b * d^3 - binary A B C c d * b^3 =
      (a*d-c*b) * quotientCubic A B a b c d := by
  unfold binary quotientCubic
  ring

private theorem determinant (hp : goodRoot A B C X r p)
    (u1 : ¬(p : ℤ) ∣ b) (u2 : ¬(p : ℤ) ∣ d)
    (r1 : reducesTo r p a b) (r2 : reducesTo r p c d)
    (h1 : (p : ℤ)^2 ∣ binary A B C a b)
    (h2 : (p : ℤ)^2 ∣ binary A B C c d) :
    (p : ℤ)^2 ∣ a*d-c*b := by
  have hi := int_prime hp.1
  apply hi.pow_dvd_of_dvd_mul_right (b := quotientCubic A B a b c d) 2
  · have hs := hp.2.2.2.2.1
    have hb : ¬(p : ℤ) ∣ (b*d)^2 := fun h ↦
      (hi.dvd_or_dvd (hi.dvd_of_dvd_pow h)).elim u1 u2
    have hn : ¬(p : ℤ) ∣ (b*d)^2 * (3*r p^2 + 2*A*r p + B) :=
      fun he ↦ (hi.dvd_or_dvd he).elim hb hs
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn ⊢
    unfold quotientCubic
    push_cast at hn ⊢
    rw [r1.cast, r2.cast]
    convert hn using 2
    ring
  · rw [← difference A B C]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

private theorem small_determinant (hp : p.Prime) (hx : 9 < X) (hp' : X < p)
    (ha : a.natAbs ≤ 2*X) (hb : b.natAbs ≤ 2*X)
    (hc : c.natAbs ≤ 2*X) (hd : d.natAbs ≤ 2*X)
    (he : (p : ℤ)^2 ∣ a*d-c*b)
    (h₉ : ((a : ZMod 9), (b : ZMod 9)) = ((c : ZMod 9), (d : ZMod 9))) :
    a*d-c*b = 0 := by
  have h9 : (9 : ℤ) ∣ a*d-c*b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Prod.mk.inj h₉ |>.1, Prod.mk.inj h₉ |>.2,
      sub_self]
  have hcop : p.Coprime 9 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 9) h
    omega)
  have hpn : p^2 ∣ (a*d-c*b).natAbs := Int.natCast_dvd.mp (by push_cast; exact he)
  have h9n : 9 ∣ (a*d-c*b).natAbs := Int.natCast_dvd.mp (by push_cast; exact h9)
  by_contra h
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr h)
    ((hcop.pow_left 2).mul_dvd_of_dvd_of_dvd hpn h9n)
  have hu := Int.natAbs_sub_le (a*d) (c*b)
  rw [Int.natAbs_mul, Int.natAbs_mul] at hu
  have hhi := hu.trans (Nat.add_le_add (Nat.mul_le_mul ha hd) (Nat.mul_le_mul hc hb))
  nlinarith

private theorem transfer (hq : goodRoot A B C X r q)
    (hu : ¬(q : ℤ) ∣ b) (hr : reducesTo r q a b)
    (he : a*d-c*b = 0) :
    (q : ℤ) ∣ binary A B C c d := by
  have h := difference A B C a b c d
  rw [he, zero_mul, sub_eq_zero] at h
  have hd : (q : ℤ) ∣ binary A B C c d * b^3 := h ▸ dvd_mul_of_dvd_left (hq.dvd hr) _
  exact ((int_prime hq.1).dvd_or_dvd hd).resolve_right fun hq' ↦
    hu ((int_prime hq.1).dvd_of_dvd_pow hq')

/-- The two coordinates modulo nine identify the other prime. -/
theorem other_prime (hx : 2*scale A B C < X)
    (hp : goodRoot A B C X r p) (hq : goodRoot A B C X r q)
    (ht : goodRoot A B C X r t) (hpq : p ≠ q) (hpt : p ≠ t)
    (h : Lift A B C X r p q a b) (k : Lift A B C X r p t c d)
    (h1 : (p : ℤ)^2 ∣ binary A B C a b) (h2 : (p : ℤ)^2 ∣ binary A B C c d)
    (h₉ : ((a : ZMod 9), (b : ZMod 9)) = ((c : ZMod 9), (d : ZMod 9))) :
    q = t := by
  have hX : 9 < X := by unfold scale at hx; omega
  have he := small_determinant hp.1 hX hp.2.1 h.smallA h.smallB k.smallA k.smallB
    (determinant hp h.unitP k.unitP h.redP k.redP h1 h2) h₉
  have hq' := transfer hq h.unitQ h.redQ he
  have ht' := ht.dvd k.redQ
  by_contra hn
  have hcop := (((Nat.coprime_primes hp.1 hq.1).mpr hpq).mul_right
    ((Nat.coprime_primes hp.1 ht.1).mpr hpt)).pow_left 2
  have hd : p^2 * (q*t) ∣ (binary A B C c d).natAbs :=
    hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (by push_cast; exact h2))
      (((Nat.coprime_primes hq.1 ht.1).mpr hn).mul_dvd_of_dvd_of_dvd
        (Int.natCast_dvd.mp hq') (Int.natCast_dvd.mp ht'))
  refine (k.small hx).1.not_ge (le_trans ?_ (Nat.le_of_dvd (Int.natAbs_pos.mpr k.nonzero) hd))
  rw [show X^4 = X^2 * (X*X) by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hp.2.1.le 2)
    (Nat.mul_le_mul hq.2.1.le ht.2.1.le)

end TruthMines.Results.FesenkoCentralZeros
