module

public import TruthMines.Results.OddFuglede.Lifts

/-!
# Retaining injectivity on the prime-power component
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

omit [Fintype I] in
lemma Sep.up [NeZero p] (hf : Flat p A) (hs : Sep m (down p A)) :
    Sep (p*m) A := by
  intro i j hd
  rw [delta (hf i j), Nat.cast_mul] at hd
  exact hs (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast NeZero.ne p) hd)

omit [Fintype I] in
lemma Sep.classes [NeZero p] (hs : ∀ u, Sep m (child p A u)) : Sep (p*m) A := by
  intro i j hd
  have he := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right p m)) hd
  let u := (A j : ZMod p)
  let a : Class p A u := ⟨i, (same_iff _ _ _).mp he⟩
  let b : Class p A u := ⟨j, rfl⟩
  rw [delta he, Nat.cast_mul] at hd
  exact congrArg Subtype.val (hs u (i := a) (j := b)
    (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast NeZero.ne p) hd))

omit [Fintype I] in
lemma Sep.compact (hc : p.Coprime r) (ha : Sep (p*(r*m)) A)
    (hs : Sep m (short (r*m) A)) : Sep (p*m) A := by
  intro i j hd
  have hm := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)) hd
  have eq := hs (i := slot (r*m) A i) (j := slot (r*m) A j) (by
    convert dvd_sub hm (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m r))
      (dvd_sub (into_slot (r*m) A i) (into_slot (r*m) A j))) using 1
    ring)
  have he : ((r*m : ℕ) : ℤ) ∣ A i - A j :=
    (same_iff _ _ _).mpr (congrArg Subtype.val eq)
  have cp : IsCoprime (r : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hc.symm.gcd_eq_one
  apply ha
  obtain ⟨u, v, huv⟩ := cp
  obtain ⟨x, hx⟩ := hd
  obtain ⟨y, hy⟩ := he
  refine ⟨u*x + v*y, ?_⟩
  push_cast at hx hy ⊢
  linear_combination u * (r : ℤ) * hx + v * (p : ℤ) * hy - (A i - A j) * huv

omit [Fintype I] in
lemma Sep.pull (hr : r.Coprime m) (hf : Flat r A) (hs : Sep m (down r A)) : Sep m A := by
  intro i j hd
  rw [delta (hf i j)] at hd
  have hc : IsCoprime (m : ℤ) r := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hr.symm.gcd_eq_one
  exact hs (hc.dvd_of_dvd_mul_left hd)

lemma Pair.one (h : Pair K N A B) (hf : Flat N A) : Fintype.card J = 1 := by
  have : Subsingleton I := ⟨fun i j => h.sep (hf i j)⟩
  have ht := Fintype.card_le_one_iff_subsingleton.mpr this
  rw [h.card] at ht
  exact Nat.le_antisymm ht (Nat.pos_of_ne_zero (cast_ne h.size))

lemma Sep.of_one (he : Fintype.card I = 1) (N : ℕ) : Sep N A := by
  have hs : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp he.le
  exact fun _ _ _ => Subsingleton.elim _ _

lemma Pair.pure (h : Pair K (p * p^n) A B) (hp : p.Prime) (ha : ¬Flat p A) :
    Cycles p (p^n) B := by
  unfold Flat at ha
  push Not at ha
  obtain ⟨i, j, hd⟩ := ha
  exact h.forceCycles hp (r := 1) (n := n) (by ring) (.inl rfl)
    ⟨i, j, hd, by simp⟩ ⟨i, j, hd, by simp⟩

omit [Fintype J] in
lemma Cycles.conflict [Nonempty J] (hp : 1 < p) (hm : m ≠ 0) (hc : Cycles p m B) :
    ¬ Sep m B := by
  intro hs
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨i, he⟩ := hc j 1
  rw [one_mul] at he
  have h := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)) he
  obtain rfl := hs (i := i) (j := j) (by convert dvd_add h (dvd_refl (m : ℤ)) using 1; ring)
  rw [sub_add_cancel_left, dvd_neg, Nat.cast_mul] at he
  have hd : (m : ℤ) * p ∣ (m : ℤ) * 1 := by simpa [mul_comm] using he
  have h1 := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hm) hd
  have h2 : p ∣ 1 := by exact_mod_cast h1
  exact (Nat.not_dvd_of_pos_of_lt one_pos hp) h2

end TruthMines.Results.OddFuglede
