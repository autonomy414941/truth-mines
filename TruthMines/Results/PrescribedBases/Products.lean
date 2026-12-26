module

public import TruthMines.Results.PrescribedBases.Finite

/-! # Loss from enlarging a product of moduli -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {a P G x d h : ℕ}

private lemma product_step {u v t r : ℕ} (ht : t * P ≤ u * P + r * G * t)
    (ha : a ≤ v) (hp : P ≤ v) (hg : v ≤ a+G) :
    v*t*P ≤ a*u*P + (r+1)*G*(v*t) := by
  calc
    _ ≤ (a+G)*t*P := by gcongr
    _ = a*(t*P) + G*(P*t) := by ring
    _ ≤ a*(u*P + r*G*t) + G*(v*t) := by gcongr
    _ = a*u*P + r*G*(a*t) + G*(v*t) := by ring
    _ ≤ a*u*P + r*G*(v*t) + G*(v*t) := by gcongr
    _ = _ := by ring

lemma product_loss {I : Type} (m : I → ℕ) (s : Finset I)
    (ha : ∀ i, a ≤ m i) (hp : ∀ i, P ≤ m i) (hg : ∀ i, m i ≤ a+G) :
    (∏ i ∈ s, m i) * P ≤ a ^ s.card * P + s.card * G * (∏ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact product_step ih (ha i) (hp i) (hg i)

lemma power_increment (x d h : ℕ) :
    (x+d) ^ (h+1) ≤ x ^ (h+1) + (h+1)*d*(x+d)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      _ = x * (x+d)^(h+1) + d*(x+d)^(h+1) := by rw [pow_succ', add_mul]
      _ ≤ x * (x^(h+1) + (h+1)*d*(x+d)^h) + d*(x+d)^(h+1) := by gcongr
      _ = x^(h+1+1) + (h+1)*d*(x*(x+d)^h) + d*(x+d)^(h+1) := by
        rw [pow_succ' x (h+1)]
        ring
      _ ≤ x^(h+1+1) + (h+1)*d*((x+d)*(x+d)^h) + d*(x+d)^(h+1) := by gcongr; omega
      _ = _ := by rw [← pow_succ']; ring

lemma power_double (hx : 2 * (h+1) * d ≤ x) : (x+d) ^ (h+1) ≤ 2 * x ^ (h+1) := by
  have ha := power_increment x d h
  have hb : 2 * ((h+1)*d*(x+d)^h) ≤ (x+d)^(h+1) := by
    rw [← mul_assoc, ← mul_assoc, pow_succ']
    exact Nat.mul_le_mul_right _ (hx.trans (Nat.le_add_right _ _))
  omega

lemma scale_loss {V S : Type} {q b k B n : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B) (ha : a ≤ P) (hg : P+B ≤ a+G)
    (hn : q * a ^ dim q k ≤ n) :
    (q * F.M - n) * P ≤ q * dim q k * G * F.M := by
  have h := product_loss F.m univ (fun i => ha.trans (F.low i)) F.low
    (fun i => (F.high i).trans hg)
  rw [card_univ, card_addr, ← Plan.Frame.M] at h
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add, mul_assoc q F.M]
  calc
    _ ≤ q * (a ^ dim q k * P + dim q k * G * F.M) := Nat.mul_le_mul_left q h
    _ = q * dim q k * G * F.M + (q * a ^ dim q k) * P := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _

end TruthMines.Results.PrescribedBases
