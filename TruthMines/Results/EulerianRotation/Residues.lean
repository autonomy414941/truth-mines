module

public import TruthMines.Results.EulerianRotation.Rotation

/-!
For length d the two exceptional positions are separated by D = ud
modulo n in the scaled coordinate. These D visit all nonzero residues
once. Growth starts the next path at index 2u or 2u+1.
-/

@[expose] public section

namespace TruthMines.Results.EulerianRotation

variable {n u d e : ℕ} [NeZero n] {s : ZMod n}

def entry (u D : ℕ) : ℤ := if D ≤ u ∨ 2*u ≤ D then 2*(u:ℤ)+1 else 2*(u:ℤ)

lemma residue_lt (n : ℕ) [NeZero n] (u d : ℕ) : residue n u d < n := ZMod.val_lt _

lemma Parameters.inj (h : Parameters s u) (hd : d < n) (he : e < n)
    (hde : residue n u d = residue n u e) : d = e := by
  have hh : (d : ZMod n) = e := by rw [← h.scale d,← h.scale e,hde]
  rw [← ZMod.val_natCast_of_lt hd,hh,ZMod.val_natCast_of_lt he]

lemma Parameters.positive (h : Parameters s u) (hd : 1 ≤ d) (hn : d < n) :
    1 ≤ residue n u d := by
  by_contra! hz
  have he : residue n u d = residue n u 0 := by
    rw [show residue n u 0 = 0 by simp [residue]]
    omega
  have := h.inj hn (by omega) he
  omega

lemma Parameters.nonzero (h : Parameters s u) (hd : 1 ≤ d) (hn : d < n) :
    (residue n u d : ZMod n) ≠ 0 := by
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (residue_lt ..),ZMod.val_zero] at hh
  have := h.positive hd hn
  omega

lemma Parameters.one (h : Parameters s u) : residue n u 1 = u := by
  have := h.size
  rw [residue,Nat.cast_one,mul_one,ZMod.val_natCast_of_lt (by omega)]

lemma Parameters.two (h : Parameters s u) : residue n u 2 = 2*u := by
  have := h.size
  rw [residue,mul_comm,← Nat.cast_mul,ZMod.val_natCast_of_lt (by omega)]

lemma Parameters.ne_one (h : Parameters s u) (hd : 2 ≤ d) (hn : d < n) :
    residue n u d ≠ u := by
  intro he
  have := h.inj hn (by omega : 1 < n) (he.trans h.one.symm)
  omega

lemma residue_add (n : ℕ) [NeZero n] (u d : ℕ) :
    (residue n u (d+1) : ZMod n) = (residue n u d : ZMod n)+u := by
  rw [cast_residue,cast_residue,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

lemma Parameters.next_residue (h : Parameters s u) (d : ℕ) :
    residue n u (d+1) = residue n u d+u ∨ residue n u (d+1)+n = residue n u d+u := by
  have hn := h.size
  have hh := congrArg ZMod.val (residue_add n u d)
  rw [ZMod.val_natCast_of_lt (residue_lt ..)] at hh
  have hv := ZMod.val_natCast_of_lt (show u < n by omega)
  have hw := ZMod.val_natCast_of_lt (residue_lt n u d)
  by_cases ha : residue n u d + u < n
  · rw [ZMod.val_add_of_lt (by rwa [hw,hv]),hw,hv] at hh
    exact .inl hh
  rw [ZMod.val_add_of_le (by rw [hw,hv]; omega),hw,hv] at hh
  omega

lemma Parameters.entry_next (h : Parameters s u) (hd : 2 ≤ d) (hn : d < n) :
    entry u (residue n u (d+1)) =
      if u < residue n u d then 2*(u:ℤ)+1 else 2*(u:ℤ) := by
  have := h.pos
  have := h.size
  have := h.positive (by omega) hn
  have := h.ne_one hd hn
  have := residue_lt n u d
  have := h.next_residue d
  unfold entry
  split_ifs <;> omega

end TruthMines.Results.EulerianRotation
