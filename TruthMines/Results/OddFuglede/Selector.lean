module

public import TruthMines.Results.OddFuglede.Exchange

/-!
# A choice avoiding all exclusive residual labels
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma choose_again [NeZero p] [NeZero m] [NeZero R] (hc : m.Coprime R)
    (hlt : R < p) (B : J → ℤ) (x : ZMod m) :
    ∃ t : ZMod p, ∀ j : Class (p*m) B (assemble x t),
      ∃ l, ¬ ((p*m : ℕ) : ℤ) ∣ B l - B j.val ∧ ((m*R : ℕ) : ℤ) ∣ B l - B j.val := by
  by_contra! h
  choose j hj using h
  obtain ⟨s, t, ne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s => (B (j s).val : ZMod R)) (by rw [ZMod.card, ZMod.card]; exact hlt)
  apply hj t (j s).val
  · intro hd
    apply ne
    rw [same_iff, (j s).property, (j t).property] at hd
    exact digit_inj x hd
  rw [Nat.cast_mul]
  apply (cop_int hc).mul_dvd _ ((same_iff _ _ _).mpr he)
  rw [same_iff, ← map_intCast (parentDigit p m), ← map_intCast (parentDigit p m) (B (j t).val),
    (j s).property, (j t).property, parentDigit_assemble, parentDigit_assemble]

lemma repeated_choice [NeZero p] [NeZero m] [NeZero R] (hc : m.Coprime R)
    (hlt : R < p) (B : J → ℤ) : ∃ f : ZMod m → ZMod p, Repeats R B f := by
  choose f hf using choose_again hc hlt B
  exact ⟨f, fun j => hf j.1 j.2⟩

lemma Sep.slice_bound [NeZero R] (hs : Sep (N*R) B) (hc : N.Coprime R)
    (x : ZMod N) : Fintype.card (Class N B x) ≤ R := by
  rw [← ZMod.card R]
  apply Fintype.card_le_of_injective (fun j => (B j.val : ZMod R))
  intro i j he
  apply Subtype.ext
  apply hs
  rw [Nat.cast_mul]
  exact (cop_int hc).mul_dvd ((same_iff _ _ _).mpr (i.property.trans j.property.symm))
    ((same_iff _ _ _).mpr he)

def AllLow (p : ℕ) (A : I → ℤ) := ∀ u : ZMod p, Nonempty (Class p A u)

lemma Pair.allLow [IsAlgClosed K] (h : Pair K (p*m*R) A B) (hp : p.Prime)
    (hm : m = p^n) (hc : p.Coprime R) {f : ZMod m → ZMod p} (hr : Repeats R B f)
    (j : Pick B f) (u : ZMod p) : (Fintype.card (Class p A u) : K) ≠ 0 := by
  have : NeZero ((p*m*R : ℕ) : K) := ⟨h.modulus⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p*m*R)
  obtain ⟨l, hl, hr'⟩ := hr j
  exact h.low_size hp hm hc hz (j := l) (k := j.2.val) hl hr' u

lemma Pair.missing [IsAlgClosed K] (h : Pair K (p*m*R) A B) (hp : p.Prime)
    (hm : m = p^n) (hc : p.Coprime R) (hlt : R < p) (hn : ¬AllLow p A) :
    ∀ x : ZMod m, ∃ t : ZMod p, IsEmpty (Class (p*m) B (assemble x t)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero m := ⟨hm ▸ pow_ne_zero _ hp.ne_zero⟩
  have : NeZero R := ⟨right_ne_zero_of_mul h.pos.ne'⟩
  obtain ⟨f, hf⟩ := repeated_choice (show m.Coprime R by rw [hm]; exact hc.pow_left _) hlt B
  intro x
  refine ⟨f x, ⟨fun j => hn ?_⟩⟩
  intro u
  exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (cast_ne (h.allLow hp hm hc hf ⟨x,j⟩ u)))

lemma Pair.low_bound [IsAlgClosed K] [NeZero p] [NeZero m] (h : Pair K (p*m*R) A B)
    (hp : p.Prime) (hm : m = p^n) (hc : p.Coprime R) (hlt : R < p)
    (he : EvenHigh p m B) (u : ZMod p) :
    Fintype.card I ≤ p * Fintype.card (Class p A u) := by
  have : NeZero R := ⟨right_ne_zero_of_mul h.pos.ne'⟩
  obtain ⟨f, hf⟩ := repeated_choice (show m.Coprime R by rw [hm]; exact hc.pow_left _) hlt B
  have hn := cast_ne h.size
  rw [he.count f] at hn
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (right_ne_zero_of_mul hn))
  rw [h.card, he.count f]
  exact Nat.mul_le_mul_left _ ((h.low_ortho hp hm hc hf u).le h.modulus (h.allLow hp hm hc hf j u))

end TruthMines.Results.OddFuglede
