module

public import Mathlib.Data.Nat.ChineseRemainder
public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette

/-!
# Adding character indices at coprime periods

For steps nonzero in both coordinates, division by the step reduces the
two progressions to ordinary windows. Their starts combine by CRT and
dilation adds one constant to the sum of the two indices. We therefore
check consecutive windows for every possible sum. Neither zero residue
is used as a witness in this test.

When one component of the step vanishes, the other character must meet
every label on its own. This is the single-prime window hypothesis.
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenGroupedCharacters

open TruthMines.Core.Combinatorics.VanDerWaerden

variable {h p q u z k : ℕ} {v w : ℕ → ℕ}

def unionBits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => unionBits f n ||| f n

private theorem bit_union {x n : ℕ} {f : ℕ → ℕ} (hit : (unionBits f n).testBit x) :
    ∃ j < n, (f j).testBit x := by
  induction n with
  | zero => simp [unionBits] at hit
  | succ n ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with hit | hit
    · obtain ⟨j, hj, hj'⟩ := ih hit
      exact ⟨j, by omega, hj'⟩
    exact ⟨n, by omega, hit⟩

/-- All starts in one product period in parallel, with enough extra bits
for windows which cross the end of the period. -/
def sumCheck (p q h k : ℕ) (v w : ℕ → ℕ) : Bool :=
  let n := p*q+k
  allBelow (fun c =>
    let bits := unionBits (fun j =>
      stretch p (v j) ((n/p).log2+1) &&&
      stretch q (w ((c+h-j)%h)) ((n/q).log2+1)) h
    (seen k bits &&& low (p*q)) == low (p*q)) h

private theorem sum_hits (hk : 0 < k) (ok : sumCheck p q h k v w = true)
    {s c : ℕ} (hs : s < p*q) (hc : c < h) :
    ∃ i < k, ∃ j < h, ∃ l < h, (v j).testBit ((s+i)%p) ∧ (w l).testBit ((s+i)%q) ∧
      (j+l)%h = c := by
  unfold sumCheck at ok
  have line := allBelow_spec ok hc
  rw [beq_iff_eq] at line
  have chk := congrArg (fun x : ℕ => x.testBit s) line
  simp only [Nat.testBit_and, bit_low, decide_eq_true hs, Bool.and_true] at chk
  obtain ⟨i, hi, hit⟩ := bit_seen hk chk
  obtain ⟨j, hj, pair⟩ := bit_union hit
  rw [Nat.testBit_and, Bool.and_eq_true] at pair
  refine ⟨i, hi, j, hj, (c+h-j)%h, Nat.mod_lt _ (by omega), bit_stretch pair.1,
    bit_stretch pair.2, ?_⟩
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : j ≤ c+h), Nat.add_mod_right,
    Nat.mod_eq_of_lt hc]

private noncomputable def index (hh : 0 < h) (p : ℕ) (v : ℕ → ℕ) (x : ℕ) : ZMod h :=
  (label h hh v (x%p)).val

private theorem single (hh : 0 < h) (win : Windows p h 1 v k u) (g : Generator p u)
    {a d : ℕ} (dp : d%p ≠ 0) (dq : d%q = 0) (c : ZMod h) :
    ∃ i < k, index hh p v (a+i*d) + index hh q w (a+i*d) = c := by
  have : NeZero h := ⟨hh.ne'⟩
  let t := c - index hh q w a
  obtain ⟨i, hi, _, bit⟩ := win.progression g a d dp 0 (by decide) t.val t.val_lt
  rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt t.val_lt] at bit
  have fixed : index hh q w (a+i*d) = index hh q w a := by
    unfold index
    rw [Nat.add_mod, Nat.mul_mod, dq, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  refine ⟨i, hi, ?_⟩
  rw [fixed, index, label_of_bit win.unique hh t.val_lt bit, ZMod.natCast_zmod_val]
  exact sub_add_cancel _ _

theorem sum_block (hh : 0 < h) (hk : 0 < k)
    (left : Windows p h 1 v k u) (gp : Generator p u)
    (right : Windows q h 1 w k z) (gq : Generator q z) (co : p.Coprime q)
    (ok : sumCheck p q h k v w = true) : Polychromatic (p*q) h k := by
  have : NeZero h := ⟨hh.ne'⟩
  let f := fun x => index hh p v x + index hh q w x
  refine ⟨fun x => ⟨(f x).val, ZMod.val_lt _⟩, ?_, ?_⟩
  · intro a
    apply Fin.ext
    simp only [f, index, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q p)]
  intro a d hd c
  suffices hit : ∃ i < k, f (a+i*d) = (c.val : ZMod h) by
    obtain ⟨i, hi, e⟩ := hit
    exact ⟨i, hi, Fin.ext ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt c.isLt))⟩
  by_cases dp : d%p = 0
  · have dq : d%q ≠ 0 := fun eq => hd (Nat.mod_eq_zero_of_dvd (co.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero dp) (Nat.dvd_of_mod_eq_zero eq)))
    obtain ⟨i, hi, hit⟩ := single (w := v) (a := a) hh right gq dq dp c.val
    exact ⟨i, hi, by unfold f; rwa [add_comm]⟩
  by_cases dq : d%q = 0
  · exact single hh left gp dp dq c.val
  obtain ⟨x, m, hp⟩ := Windows.normalize hh left gp a d dp
  obtain ⟨y, n, hq⟩ := Windows.normalize hh right gq a d dq
  let s := Nat.chineseRemainder co x y
  have lt := Nat.chineseRemainder_lt_mul co x y gp.prime.ne_zero gq.prime.ne_zero
  let t : ZMod h := c.val - ((m : ZMod h) + n)
  obtain ⟨i, hi, j, hj, l, hl, one, two, sum⟩ := sum_hits hk ok (s := s.val) lt t.val_lt
  rw [show (s.val+i)%p = (x+i)%p from s.property.1.add_right i] at one
  rw [show (s.val+i)%q = (y+i)%q from s.property.2.add_right i] at two
  have et : (j : ZMod h) + l = t := by
    rw [← Nat.cast_add, ← ZMod.natCast_mod (j+l) h, sum, ZMod.natCast_zmod_val]
  refine ⟨i, hi, ?_⟩
  unfold f index
  rw [(hp i j hj one).2, (hq i l hl two).2, ZMod.natCast_mod, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_add, add_add_add_comm, et]
  exact sub_add_cancel _ _

end TruthMines.Results.VanDerWaerdenGroupedCharacters
