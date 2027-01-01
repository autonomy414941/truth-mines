module

import TruthMines.Core.NumberTheory.MixedRadix
public import TruthMines.Results.CyclicTripleBasis.Encoding

/-! # What equality of two three-term sums implies in each row -/

@[expose] public section

open TruthMines.Core.NumberTheory.MixedRadix

namespace TruthMines.Results.CyclicTripleBasis.Encoding

variable {T : Type} {L K C R : ℕ} {w : T} (E : Encoding w L K C R)

def Agree (u v z x y r : E.U) (t : Stage L K) :=
  u t = x t ∧ v t = y t ∧ z t = r t

def Collision (i j k : Tag T) (u v z x y r : E.U) : Prop :=
  (E.points i u - E.points i x) + (E.points j v - E.points j y) +
    (E.points k z - E.points k r) = 0

def gap (t : Stage L K) (i : Tag T) (u x : E.U) : ℤ :=
  E.first t i (u t) - E.first t i (x t)

variable {E} {i j k : Tag T} {u v z x y r : E.U}

lemma collision_of_sum (he : sums E.points i j k (u, v, z) = sums E.points i j k (x, y, r)) :
    E.Collision i j k u v z x y r := by
  unfold Collision
  rw [show (E.points i u - E.points i x) + (E.points j v - E.points j y) +
      (E.points k z - E.points k r) = sums E.points i j k (u, v, z) -
        sums E.points i j k (x, y, r) by unfold sums; dsimp; abel, he, sub_self]

lemma Collision.first (h : E.Collision i j k u v z x y r) (t : Stage L K)
    (ht : Stage.Earlier (E.Agree u v z x y r) t) :
    (E.low t : ℤ) ∣ E.gap t i u x + E.gap t j v y + E.gap t k z r := by
  cases t with
  | inl l =>
    let f (m : Tag T) (a : E.U) (j : Fin (L + 1)) := E.first (.inl j) m (a (.inl j))
    have he := congrArg Prod.fst h
    change (pack E.radix (f i u) - pack E.radix (f i x)) +
      (pack E.radix (f j v) - pack E.radix (f j y)) +
      (pack E.radix (f k z) - pack E.radix (f k r)) = 0 at he
    rw [← map_sub, ← map_sub, ← map_sub, ← map_add, ← map_add] at he
    apply read_pack E.radix E.radix_pos _ he l
    intro m hm
    obtain ⟨hu, hv, hz⟩ := ht m hm
    simp [f, hu, hv, hz]
  | inr l =>
    have he := congrFun (congrArg Prod.snd h) (.inr (.inr l))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold gap
    rw [Int.cast_add, Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub]
    exact he

lemma Collision.second (h : E.Collision i j k u v z x y r) (t : Stage L K) :
    ((E.second t i (u t) : ZMod (E.aux t)) - (E.second t i (x t) : ℤ)) +
      ((E.second t j (v t) : ZMod (E.aux t)) - (E.second t j (y t) : ℤ)) +
      ((E.second t k (z t) : ZMod (E.aux t)) - (E.second t k (r t) : ℤ)) = 0 :=
  congrFun (congrArg Prod.snd h) (.inr (.inl t))

lemma Collision.high (h : E.Collision i j k u v z x y r) (t : Stage L K) :
    (E.highRow t i u - E.highRow t i x) + (E.highRow t j v - E.highRow t j y) +
      (E.highRow t k z - E.highRow t k r) = 0 :=
  congrFun (congrArg Prod.snd h) (.inl t)

variable (E)

lemma high_special (t : Stage L K) (b : Bool) (a : E.U) :
    E.highRow t (.inl b) a = E.instant t (.inl b) (a t) := by
  simp [highRow, delay]

lemma high_ord (t : Stage L K) (i : T) (a : E.U) :
    E.highRow t (.inr i) a =
      (((E.a.d (Stage.prev t) i).b * dig (a (Stage.prev t)) : ℤ) : ZMod (E.high t)) := by
  have H : E.instant t (.inr i) (a t) = 0 := by cases t <;> rfl
  simp only [highRow, H, zero_add, delay]

lemma gap_ord (t : Stage L K) (i : T) (u x : E.U) :
    E.gap t (.inr i) u x = (E.a.d t i).m * delta (u t) (x t) := by
  simp [gap, first, delta, mul_sub]

lemma instant_inj (t : Stage L K) (b : Bool) :
    Function.Injective (E.instant t (.inl b)) := by
  intro u v he
  cases t with
  | inl l =>
    cases b
    · exact (E.graph (.inl l)).inj (neg_injective he)
    · exact (E.graph (.inl l)).inj he
  | inr j =>
    have hp := E.prime (.inl (.inr j))
    cases b
    · exact single_decode (a := 2) (by decide)
        (lt_of_le_of_lt E.bound.two_le (E.prime_gt _)) hp.1 hp.above.le (sub_eq_zero.mpr he)
    · exact single_decode (a := 1) (by decide)
        (lt_of_le_of_lt (by simpa using Nat.le_of_succ_le E.bound.two_le) (E.prime_gt _))
        hp.1 hp.above.le (by rw [one_mul, one_mul]; exact sub_eq_zero.mpr he)

end TruthMines.Results.CyclicTripleBasis.Encoding
