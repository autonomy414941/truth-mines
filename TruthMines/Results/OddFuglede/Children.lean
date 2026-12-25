module

public import TruthMines.Results.OddFuglede.Packets

/-!
# Taking residue classes and dividing out one prime
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

def down (p : ℕ) {I : Type} (A : I → ℤ) (i : I) := A i / (p : ℤ)
abbrev Class (p : ℕ) {I : Type} (A : I → ℤ) (u : ZMod p) :=
  { i // (A i : ZMod p) = u }

def child (p : ℕ) {I : Type} (A : I → ℤ) (u : ZMod p) (x : Class p A u) : ℤ :=
  down p A x.val

omit [Fintype I] in
lemma delta {i j : I} (h : (p : ℤ) ∣ A i - A j) :
    A i - A j = p * (down p A i - down p A j) := by
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mp ((same_iff _ _ _).mp h)
  have he' : A i % (p : ℤ) = A j % (p : ℤ) := he
  unfold down
  linear_combination Int.emod_add_mul_ediv (A j) (p : ℤ) -
    Int.emod_add_mul_ediv (A i) (p : ℤ) + he'

omit [Fintype I] in
lemma delta_child {u : ZMod p} (i j : Class p A u) :
    A i.val - A j.val = p * (child p A u i - child p A u j) :=
  delta ((same_iff _ _ _).mpr (i.property.trans j.property.symm))

lemma Pair.lower (h : Pair K (p*m) A B) (hf : Flat p A) : Pair K m (down p A) B := by
  have hn := h.modulus
  rw [Nat.cast_mul] at hn
  refine ⟨right_ne_zero_of_mul hn, h.size, h.card, ?_⟩
  intro z hz i j ne
  obtain ⟨w, hw, rfl⟩ := lift_root h.modulus hz
  rw [← h.rows w hw i j ne]
  refine sum_congr rfl fun t _ => ?_
  rw [delta (hf i j), mul_assoc, zpow_mul w (p : ℤ), zpow_natCast]

lemma Pair.part (h : Pair K (p*m) A B) (hc : Cycles p m B) (u : ZMod p) :
    Ortho K m (child p A u) (short m B) := by
  have hm := Nat.pos_of_mul_pos_left h.pos
  have hp := Nat.pos_of_mul_pos_right h.pos
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨f, hf⟩ := hc.index hm.ne' h.flip.sep
  intro z hz i j ne
  obtain ⟨w, hw, rfl⟩ := lift_root h.modulus hz
  have he := h.rows w hw i.val j.val (fun e => ne (Subtype.ext e))
  rw [← Equiv.sum_comp f, Fintype.sum_prod_type] at he
  have E (x : packet m B) (t : ZMod p) :
      w ^ ((A i.val - A j.val) * B (f (x,t))) =
      (w ^ p) ^ ((child p A u i - child p A u j)* short m B x) := by
    rw [delta_child i j, mul_assoc, zpow_mul w (p : ℤ), zpow_natCast]
    apply phase_eq hz hm.ne'
    have hh := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)) (hf x t)
    have hd : (m : ℤ) ∣ B (f (x,t)) - short m B x := by
      convert dvd_add hh (dvd_mul_left (m : ℤ) (t.cast : ℤ)) using 1
      ring
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hd _
  simp only [E, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum] at he
  have hn := h.modulus
  rw [Nat.cast_mul] at hn
  exact (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hn)

lemma Pair.reduce [NeZero p] (h : Pair K (p*m) A B) (hc : Cycles p m B) (u : ZMod p) :
    Pair K m (child p A u) (short m B) := by
  have hn := h.modulus
  rw [Nat.cast_mul] at hn
  have ec := hc.count (Nat.pos_of_mul_pos_left h.pos).ne' h.flip.sep
  have es := h.size
  rw [ec, Nat.cast_mul] at es
  refine ⟨right_ne_zero_of_mul hn, left_ne_zero_of_mul es, ?_, h.part hc u⟩
  have hle (v : ZMod p) : Fintype.card (Class p A v) ≤ Fintype.card (packet m B) :=
    (h.part hc v).le (right_ne_zero_of_mul hn) (left_ne_zero_of_mul es)
  have he : ∑ v, Fintype.card (Class p A v) = ∑ _v : ZMod p, Fintype.card (packet m B) := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p))),
      h.card, ec, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
  exact (sum_eq_sum_iff_of_le (fun v _ => hle v)).mp he u (mem_univ _)

end TruthMines.Results.OddFuglede
