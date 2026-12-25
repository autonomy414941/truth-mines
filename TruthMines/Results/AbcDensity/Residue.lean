module

public import TruthMines.Results.AbcDensity.SquarePart

/-!
# Congruence classes of a split binary quadratic form

Modulo a squarefree coefficient q, a nonzero reference solution
separates the two possible signs prime by prime. The gcd of q
with the cross difference records exactly the primes using one
of the signs. This costs at most one class per divisor of q.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.AbcDensity

variable {q x y u v a b : ℕ}

def cross (x y a b : ℕ) : ℤ := (x:ℤ)*b - (y:ℤ)*a

def mark (q x y a b : ℕ) := Nat.gcd q (cross x y a b).natAbs

lemma mark_dvd (q x y a b : ℕ) : mark q x y a b ∣ q := Nat.gcd_dvd_left ..

lemma mark_minus (q x y a b : ℕ) : (mark q x y a b:ℤ) ∣ cross x y a b :=
  Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)

private lemma complement_dvd {r s : ℤ} (hq : 0 < q) (h : (q:ℤ) ∣ r*s) :
    ((q / q.gcd r.natAbs : ℕ):ℤ) ∣ s := by
  rw [Int.natCast_dvd,Int.natAbs_mul] at h
  have hp := Nat.gcd_pos_of_pos_left r.natAbs hq
  rw [Int.natCast_dvd]
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rwa [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

lemma mark_plus (hq : 0 < q)
    (h : (q:ℤ) ∣ ((x:ℤ)*b)^2 - ((y:ℤ)*a)^2) :
    ((q / mark q x y a b : ℕ):ℤ) ∣ (x:ℤ)*b + (y:ℤ)*a := by
  apply complement_dvd (r := cross x y a b) hq
  rwa [cross,mul_comm,← sq_sub_sq]

private lemma split_coprime {d : ℕ} (hq : Squarefree q) (hd : d ∣ q) :
    d.Coprime (q/d) := by
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  apply Nat.squarefree_iff_prime_squarefree.mp hq p hp
  exact (Nat.mul_dvd_mul h₁ h₂).trans (dvd_of_eq (Nat.mul_div_cancel' hd))

private lemma cancel_reference {d : ℕ} {a : ℤ} (hb : d.Coprime b)
    (h₁ : (d:ℤ) ∣ (x:ℤ)*b - (y:ℤ)*a) (h₂ : (d:ℤ) ∣ (u:ℤ)*b - (v:ℤ)*a) :
    (d:ℤ) ∣ cross x y u v := by
  apply hb.isCoprime.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (v:ℤ)) (dvd_mul_of_dvd_left h₂ (y:ℤ)) using 1
  unfold cross
  ring

lemma mark_eq_cross (hq : 0 < q) (hs : Squarefree q) (hb : q.Coprime b)
    (h₁ : (q:ℤ) ∣ ((x:ℤ)*b)^2 - ((y:ℤ)*a)^2)
    (h₂ : (q:ℤ) ∣ ((u:ℤ)*b)^2 - ((v:ℤ)*a)^2)
    (he : mark q x y a b = mark q u v a b) :
    (q:ℤ) ∣ cross x y u v := by
  have hd := mark_dvd q x y a b
  have hl := mark_minus q u v a b
  have hr := mark_plus hq h₂
  rw [← he] at hl hr
  have hm := cancel_reference (hb.of_dvd_left hd) (mark_minus ..) hl
  have hp : ((q / mark q x y a b:ℕ):ℤ) ∣ cross x y u v := by
    apply cancel_reference (a := -(a:ℤ)) (hb.of_dvd_left (Nat.div_dvd_of_dvd hd))
    · simpa only [mul_neg,sub_neg_eq_add] using mark_plus hq h₁
    · simpa only [mul_neg,sub_neg_eq_add] using hr
  have hh := (split_coprime hs hd).mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp hm) (Int.natCast_dvd.mp hp)
  rwa [Nat.mul_div_cancel' hd,← Int.natCast_dvd] at hh

end TruthMines.Results.AbcDensity
