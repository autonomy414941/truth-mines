module

public import TruthMines.Results.OddFuglede.Children

/-!
# Four rules for lifting complements through a prime quotient
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

structure Complete (N : ℕ) {I L : Type} [Fintype I] [Fintype L] (A : I → ℤ)
    (D : L → ℤ) : Prop where
  size : Fintype.card I * Fintype.card L = N
  sep : ∀ ⦃i j x y⦄, (N : ℤ) ∣ A i - A j + (D x - D y) → i = j ∧ x = y

def raiseD (p : ℕ) {L : Type} (D : L → ℤ) (x : L) := (p : ℤ) * D x
def spread (p m : ℕ) {L : Type} (D : L → ℤ) (x : L × ZMod p) :=
  D x.1 + (m : ℤ) * (x.2.cast : ℤ)

lemma Complete.expand [NeZero p] (hm : m ≠ 0) (h : Complete m A D) :
    Complete (p*m) A (spread p m D) := by
  constructor
  · rw [Fintype.card_prod, ZMod.card, ← mul_assoc, h.size, mul_comm]
  rintro i j ⟨x, u⟩ ⟨y, v⟩ hd
  change ((p*m : ℕ) : ℤ) ∣ A i - A j +
    (D x + (m : ℤ) * u.cast - (D y + (m : ℤ) * v.cast)) at hd
  have he := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)) hd
  obtain ⟨rfl, rfl⟩ := h.sep (i := i) (j := j) (x := x) (y := y) (by
    convert dvd_sub he (dvd_mul_right (m : ℤ) (u.cast - v.cast : ℤ)) using 1
    ring)
  have he' : (m : ℤ) * p ∣ (m : ℤ) * (u.cast - v.cast : ℤ) := by
    rw [Nat.cast_mul, mul_comm] at hd
    convert hd using 1
    ring
  have hu := cast_sep p (i := u) (j := v) (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hm) he')
  simp [hu]

lemma Complete.inflate [NeZero p] (hf : Flat p A) (h : Complete m (down p A) D) :
    Complete (p*m) A (spread p 1 (raiseD p D)) := by
  constructor
  · rw [Fintype.card_prod, ZMod.card, ← mul_assoc, h.size, mul_comm]
  rintro i j ⟨x, u⟩ ⟨y, v⟩ hd
  rw [delta (hf i j), Nat.cast_mul] at hd
  simp only [spread, raiseD, Nat.cast_one, one_mul] at hd
  have he : (p : ℤ) ∣ (u.cast - v.cast : ℤ) := by
    convert dvd_sub (dvd_trans (dvd_mul_right (p : ℤ) m) hd)
      (dvd_mul_right (p : ℤ) (down p A i - down p A j + (D x - D y))) using 1
    ring
  obtain rfl := cast_sep p (i := u) (j := v) he
  have hh : (p : ℤ) * m ∣ (p : ℤ) * (down p A i - down p A j + (D x - D y)) := by
    convert hd using 1
    ring
  have hh' := h.sep (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast NeZero.ne p) hh)
  exact ⟨hh'.1, by rw [hh'.2]⟩

lemma Complete.classes [NeZero p] (h : ∀ u, Complete m (child p A u) D) :
    Complete (p*m) A (raiseD p D) := by
  constructor
  · rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p))),
      Fintype.card_sigma, sum_mul]
    exact (sum_congr rfl (fun u _ => (h u).size)).trans (by simp [ZMod.card])
  intro i j x y hd
  rw [Nat.cast_mul] at hd
  unfold raiseD at hd
  have he : (p : ℤ) ∣ A i - A j := by
    convert dvd_sub (dvd_trans (dvd_mul_right (p : ℤ) m) hd)
      (dvd_mul_right (p : ℤ) (D x - D y)) using 1
    ring
  let u := (A j : ZMod p)
  let a : Class p A u := ⟨i, (same_iff _ _ _).mp he⟩
  let b : Class p A u := ⟨j, rfl⟩
  rw [delta he, ← mul_sub, ← mul_add] at hd
  obtain ⟨hab, hxy⟩ := (h u).sep (i := a) (j := b) (x := x) (y := y)
    (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast NeZero.ne p) hd)
  exact ⟨congrArg Subtype.val hab, hxy⟩

lemma Complete.packets [NeZero p] (hm : m ≠ 0) (hc : Cycles p m A) (hs : Sep (p*m) A)
    (h : Complete m (short m A) D) : Complete (p*m) A D := by
  constructor
  · rw [hc.count hm hs, mul_comm _ p, mul_assoc, h.size]
  intro i j x y hd
  have he := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)) hd
  obtain ⟨_, rfl⟩ := h.sep (i := slot m A i) (j := slot m A j) (x := x) (y := y) (by
    convert dvd_sub he (dvd_sub (into_slot m A i) (into_slot m A j)) using 1
    ring)
  exact ⟨hs (by simpa using hd), rfl⟩

end TruthMines.Results.OddFuglede
