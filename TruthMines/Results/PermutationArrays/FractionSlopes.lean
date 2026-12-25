module

public import TruthMines.Results.PermutationArrays.CoprimeGrid
public import TruthMines.Results.PermutationArrays.IntervalInsertion
import Mathlib.Tactic.Linarith

/-!
# Separating slopes from short denominators

For each reduced residue x in [1,d] take the representative t in (k,k+d].
The fraction t/d separates the k by k grid when k(t+d) ≤ p. Taking both
signs makes it possible to use the whole square of ordered coprime pairs.
-/

@[expose] public section

open Function Finset

namespace TruthMines.Results.PermutationArrays

variable {p k D b : ℕ} [Fact p.Prime]

theorem Separates.neg {a : ZMod p} (h : Separates k a) : Separates k (-a) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  have swap : (u,y) = (x,v) := by
    apply h
    simp only [neg_mul, sub_neg_eq_add] at eq
    exact sub_eq_sub_iff_add_eq_add.mpr eq
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp swap
  rfl

private theorem small_cast {a b : ℕ} (ha : a < p) (hb : b < p) (eq : (a : ZMod p) = b) :
    a = b := by
  have := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

private theorem cast_ne {d : ℕ} (hd : 0 < d) (lt : d < p) : (d : ZMod p) ≠ 0 :=
  fun eq => hd.ne' (small_cast lt (Fact.out : p.Prime).pos (by simpa using eq))

/-- After clearing the denominator there is no wraparound. Reducing
the resulting integer equality modulo t recovers the value coordinate. -/
theorem separates_fraction {d t : ℕ} (hd : 0 < d) (ht : k ≤ t)
    (cop : t.Coprime d) (size : (t + d) * k ≤ p) (lt : d < p) :
    Separates k ((t : ZMod p) / (d : ZMod p)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  have dn := cast_ne hd lt
  have bound (i j : Fin k) : d * i.val + t * j.val < p := by
    rw [add_mul, add_comm] at size
    exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left i.isLt hd) (Nat.mul_le_mul_left t j.isLt.le)) size
  have eq' : d * y.val + t * u.val = d * v.val + t * x.val := by
    apply small_cast (bound y u) (bound v x)
    have h := congrArg (fun z : ZMod p => (d : ZMod p) * z) eq
    simp only [mul_sub, ← mul_assoc, mul_div_cancel₀ _ dn] at h
    simp only [Nat.cast_add, Nat.cast_mul]
    exact sub_eq_sub_iff_add_eq_add.mp h
  have md : d * y.val ≡ d * v.val [MOD t] := by
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right t u.val)).symm.trans
      (eq' ▸ Nat.add_modEq_left_iff.mpr (dvd_mul_right t x.val))
  have yv := Fin.ext ((md.cancel_left_of_coprime cop).eq_of_lt_of_lt
    (y.isLt.trans_le ht) (v.isLt.trans_le ht))
  subst v
  have ux := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (x.isLt.trans_le ht)) (Nat.add_left_cancel eq')
  exact Prod.ext (Fin.ext ux.symm) rfl

namespace FractionSlopes

private def top (k x d : ℕ) := x + d * ((k - x) / d + 1)

private structure Residue (D x d : ℕ) : Prop where
  pos : 1 ≤ x
  le : x ≤ d
  bound : d ≤ D
  cop : x.Coprime d

variable {x d y e : ℕ}

private lemma Residue.den (h : Residue D x d) : 0 < d := h.pos.trans h.le

private lemma Residue.top_range (h : Residue D x d) (hk : D ≤ k) :
    k < top k x d ∧ top k x d ≤ k + D := by
  have lower := Nat.lt_mul_div_succ (k - x) h.den
  have upper := Nat.mul_div_le (k - x) d
  have := h.le.trans h.bound
  have := h.bound
  unfold top
  rw [Nat.mul_add, Nat.mul_one] at lower ⊢
  omega

private lemma Residue.reduced (h : Residue D x d) : (top k x d).Coprime d :=
  (Nat.coprime_add_mul_left_left _ _ _).mpr h.cop

private lemma top_inj (h : Residue D x d) (h' : Residue D y d)
    (eq : top k x d = top k y d) : x = y := by
  have rem (u : ℕ) : top k u d ≡ u [MOD d] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have he := rem x
  rw [eq] at he
  have xy := he.symm.trans (rem y)
  exact le_antisymm (xy.le_of_lt_add (by have := h.le; have := h'.pos; omega))
    (xy.symm.le_of_lt_add (by have := h'.le; have := h.pos; omega))

private def frac (p k x d : ℕ) [Fact p.Prime] : ZMod p := (top k x d : ZMod p) / d

variable (hk : D ≤ k) (space : 2 * (k + D) * D < p)
include hk space

omit [Fact p.Prime] in
private lemma den_lt (h : Residue D x d) : d < p := by
  have : 1 ≤ 2 * (k + D) := by have := h.den; have := h.bound; omega
  exact h.bound.trans_lt ((Nat.le_mul_of_pos_left D this).trans_lt space)

private lemma frac_inj (h : Residue D x d) (h' : Residue D y e)
    (eq : frac p k x d = frac p k y e) : x = y ∧ d = e := by
  have small : (k + D) * D < p := by nlinarith
  have eq' := (div_eq_div_iff (cast_ne h.den (den_lt hk space h))
    (cast_ne h'.den (den_lt hk space h'))).mp eq
  have cross : top k x d * e = top k y e * d := by
    apply small_cast ((Nat.mul_le_mul (h.top_range hk).2 h'.bound).trans_lt small)
      ((Nat.mul_le_mul (h'.top_range hk).2 h.bound).trans_lt small)
    simpa only [Nat.cast_mul] using eq'
  have de : d ∣ e := (h.reduced (k := k)).symm.dvd_of_dvd_mul_left
    (cross.symm ▸ dvd_mul_left d (top k y e))
  have ed : e ∣ d := (h'.reduced (k := k)).symm.dvd_of_dvd_mul_left
    (cross ▸ dvd_mul_left e (top k x d))
  have := Nat.dvd_antisymm de ed
  subst e
  exact ⟨top_inj h h' (Nat.eq_of_mul_eq_mul_right h.den cross), rfl⟩

private lemma frac_not_neg (h : Residue D x d) (h' : Residue D y e) :
    frac p k x d ≠ -frac p k y e := by
  intro eq
  unfold frac at eq
  rw [← neg_div] at eq
  have eq' := (div_eq_div_iff (cast_ne h.den (den_lt hk space h))
    (cast_ne h'.den (den_lt hk space h'))).mp eq
  have pos := Nat.mul_pos (Nat.zero_lt_of_lt (h.top_range hk).1) h'.den
  have lt : top k x d * e + top k y e * d < p := by
    have le := Nat.add_le_add (Nat.mul_le_mul (h.top_range hk).2 h'.bound)
      (Nat.mul_le_mul (h'.top_range hk).2 h.bound)
    rw [mul_assoc, two_mul] at space
    exact le.trans_lt space
  apply cast_ne (by omega : 0 < top k x d * e + top k y e * d) lt
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, eq', neg_mul, neg_add_cancel]

private def slope (p k : ℕ) [Fact p.Prime] (z : ℕ × ℕ) :=
  if z.1 ≤ z.2 then frac p k z.1 z.2 else -frac p k z.2 z.1

private theorem slope_inj : Set.InjOn (slope p k) ↑(coprimeGrid D) := by
  rintro ⟨x,d⟩ h ⟨y,e⟩ h' eq
  obtain ⟨⟨hx,hxD⟩,⟨hd,hdD⟩,cop⟩ := mem_coprimeGrid.mp h
  obtain ⟨⟨hy,hyD⟩,⟨he,heD⟩,cop'⟩ := mem_coprimeGrid.mp h'
  simp only [slope] at eq
  split_ifs at eq with hxd hye hye
  · exact Prod.ext_iff.mpr (frac_inj hk space ⟨hx,hxd,hdD,cop⟩ ⟨hy,hye,heD,cop'⟩ eq)
  · exact (frac_not_neg hk space ⟨hx,hxd,hdD,cop⟩
      ⟨he,le_of_not_ge hye,hyD,cop'.symm⟩ eq).elim
  · exact (frac_not_neg hk space ⟨hy,hye,heD,cop'⟩
      ⟨hd,le_of_not_ge hxd,hxD,cop.symm⟩ eq.symm).elim
  · have eq' := frac_inj hk space ⟨hd,le_of_not_ge hxd,hxD,cop.symm⟩
      ⟨he,le_of_not_ge hye,hyD,cop'.symm⟩ (neg_injective eq)
    exact Prod.ext eq'.2 eq'.1

private theorem slope_good (size : (k + 2 * D) * k ≤ p) {z : ℕ × ℕ}
    (hz : z ∈ coprimeGrid D) : Separates k (slope p k z) := by
  have good {x d : ℕ} (h : Residue D x d) : Separates k (frac p k x d) := by
    have := h.top_range hk
    have := h.bound
    exact separates_fraction h.den (h.top_range hk).1.le h.reduced
      ((Nat.mul_le_mul_right _ (by omega)).trans size) (den_lt hk space h)
  obtain ⟨⟨hx,hxD⟩,⟨hd,hdD⟩,cop⟩ := mem_coprimeGrid.mp hz
  unfold slope
  split
  · exact good ⟨hx,by assumption,hdD,cop⟩
  · exact (good ⟨hd,by omega,hxD,cop.symm⟩).neg

end FractionSlopes

omit [Fact p.Prime] in
open FractionSlopes in
/-- Each ordered coprime pair supplies a distinct separating slope. -/
theorem fraction_array (hp : p.Prime) (hk : D ≤ k) (hk' : 2 ≤ k)
    (fit : b * k ≤ p) (space : 2 * (k + D) * D < p) (size : (k + 2 * D) * k ≤ p)
    (count : b ≤ #(coprimeGrid D)) :
    HasParallelInsertion p 1 (b * k ^ 2) ∧ HasArray (p + 1) (b * k ^ 2 + p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b) ≤ Fintype.card (coprimeGrid D) by simpa using count)
  let a : Fin b ↪ ZMod p := ⟨fun i => slope p k (f i), fun i j eq =>
    f.injective (Subtype.ext (slope_inj hk space (f i).property (f j).property eq))⟩
  exact interval_array fit hk' a (fun i => slope_good hk space size (f i).property)

end TruthMines.Results.PermutationArrays
