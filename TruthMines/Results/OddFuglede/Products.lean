module

public import TruthMines.Results.OddFuglede.Squares

/-!
# Products between distinct siblings on one row class
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma equal_on_low [NeZero p] (hw : IsPrimitiveRoot z p) (hpn : (p : K) ≠ 0)
    (A : I → ℤ) (g : I → K) (u : ZMod p)
    (ht : ∀ t : ℕ, ¬p ∣ t → ∑ i, g i * z ^ ((t : ℤ)*A i) = 0) :
    ∑ i, g i = (p : K) * ∑ i : Class p A u, g i.val := by
  have hw' : IsPrimitiveRoot z (p*1) := by simpa
  have hh : ∀ x y : ZMod (p*1), partSum (p*1) A x g = partSum (p*1) A y g :=
    fun x y => weighted_equal hw' (by simpa) A _ ht (by simp [siblings])
  rw [mul_one] at hh
  rw [← partSum_all (m := p) A g, ← partSum_sub]
  exact (sum_congr rfl fun v _ => hh v u).trans (by rw [sum_const, card_univ,
    ZMod.card, nsmul_eq_mul])

lemma Pair.mixed_term [NeZero m] [NeZero p] (h : Pair K (p*m*b) A B)
    (hp : p.Prime) (hm : m = p^n) (hc : p.Coprime b)
    {c : ℤ} (hs : ((p*m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    (hz : IsPrimitiveRoot z (p*m*b)) (u : ZMod p) {l t : J}
    (hne : ¬ ((p*m : ℕ) : ℤ) ∣ B l - B t) (he : (m : ℤ) ∣ B l - B t)
    (i j : I) :
    ∑ a, (z^c)^((A i - A a)*B t) * (z^c)^((A a - A j)*B l) =
      (p : K) * ∑ a : Class p A u, (z^c)^((A i - A a.val)*B t) * (z^c)^((A a.val - A j)*B l) := by
  have hw : IsPrimitiveRoot (z^(m*b)) p := hz.pow h.pos (by ring)
  have hn := h.modulus
  rw [Nat.cast_mul, Nat.cast_mul] at hn
  have hpn := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  apply equal_on_low hw hpn A (fun a =>
    (z^c)^((A i - A a)*B t) * (z^c)^((A a - A j)*B l)) u
  intro s hsp
  have he' : ¬ ((p*m : ℕ) : ℤ) ∣ c * (B l - B t) + ((m*b : ℕ) : ℤ)*s :=
    mt (dvd_add_right (dvd_mul_of_dvd_left hs _)).mp (raise_shift hp (NeZero.ne m) hc hsp)
  have hshift := h.flip.shift hp hm hz hne he' (by
    convert dvd_add (show ((m*b : ℕ) : ℤ) ∣ (B l - B t) * (c-1) by
      rw [Nat.cast_mul]; exact mul_dvd_mul he hd) (dvd_mul_right _ (s : ℤ)) using 1
    ring)
  rw [← mul_zero (z ^ (c * (A i*B t - A j*B l))), ← hshift, mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [← zpow_natCast z (m*b), ← zpow_mul, ← zpow_add₀ (hz.ne_zero h.pos.ne')]
  congr 1
  ring

lemma Pair.mixed_product [NeZero m] [NeZero p] (h : Pair K (p*m*b) A B)
    (hp : p.Prime) (hm : m = p^n) (hc : p.Coprime b)
    {c : ℤ} (hs : ((p*m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    (hz : IsPrimitiveRoot z (p*m*b)) (u : ZMod p)
    {x y : ZMod (p*m)} (e : siblings m x y) (ne : x ≠ y) (i j : I) :
    ∑ a, block (z^c) (p*m) B x (A i - A a) * block (z^c) (p*m) B y (A a - A j) =
      (p : K) * ∑ a : Class p A u, block (z^c) (p*m) B x (A i - A a.val) *
        block (z^c) (p*m) B y (A a.val - A j) := by
  simp only [block_sum, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun (l : Class (p*m) B y) _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun (t : Class (p*m) B x) _ => ?_
  rw [← mul_sum]
  apply h.mixed_term hp hm hc hs hd hz u
  · rw [same_iff, l.property, t.property]
    exact ne.symm
  · rw [same_iff, ← map_intCast (parentDigit p m), ← map_intCast (parentDigit p m) (B t.val),
      l.property, t.property]
    exact ((sib_iff x y).mp e).symm

end TruthMines.Results.OddFuglede
