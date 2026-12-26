module

public import TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows

/-!
# Comparing two periodic binary words

At each pair of window starts we look for both parities of the sum of
the labels, optionally twisted by the parity of the offset. Unlabelled
entries cannot be witnesses. The simultaneous test runs over one product
period, in chunks to keep the size of the kernel's integers bounded.
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenJacobi

open TruthMines.Core.Combinatorics.VanDerWaerden

export TruthMines.Core.Combinatorics.VanDerWaerden
  (stretch bit_stretch spread seen bit_seen)

/-- Take enough copies for a chunk and its right overhang. Truncation
can only lose hits, so the soundness proof needs no size assumption. -/
def portion (p w start size : Nat) : Nat :=
  stretch p w ((size / p + 1).log2 + 1) >>> (start % p)

private theorem bit_portion {p w start size x : Nat} (h : (portion p w start size).testBit x) :
    w.testBit ((start + x) % p) := by
  rw [portion, Nat.testBit_shiftRight] at h
  simpa only [Nat.mod_add_mod] using bit_stretch h

/-- The two rows for sum zero and sum one, before twisting. -/
def joint (p q : Nat) (v w : Nat → Nat) (start size c : Nat) :=
  let a := fun j => portion p (v j) start size
  let b := fun j => portion q (w j) start size
  (a 0 &&& b c) ||| (a 1 &&& b ((c + 1) % 2))

private theorem bit_joint {p q start size c x : Nat} {v w : Nat → Nat}
    (hc : c < 2) (h : (joint p q v w start size c).testBit x) :
    ∃ j < 2, ∃ l < 2, (v j).testBit ((start + x) % p) ∧ (w l).testBit ((start + x) % q) ∧
      (j + l) % 2 = c := by
  simp only [joint, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨0, by decide, c, hc, bit_portion a, bit_portion b, by omega⟩
  · exact ⟨1, by decide, (c + 1) % 2, by omega, bit_portion a, bit_portion b, by omega⟩

/-- Keep the rows whose sum, plus `t` times the local position, is `c` modulo two. -/
def twisted (r : Nat → Nat) (size t c : Nat) :=
  if t = 0 then r c
  else
    let odd := stretch 2 2 (size.log2 + 1)
    (r c &&& (odd >>> 1)) ||| (r ((c + 1) % 2) &&& odd)

private theorem bit_twisted {r : Nat → Nat} {size t c x : Nat} (ht : t < 2) (hc : c < 2)
    (h : (twisted r size t c).testBit x) :
    ∃ j < 2, (r j).testBit x ∧ (j + x * t) % 2 = c := by
  unfold twisted at h
  split at h
  · exact ⟨c, hc, h, by simp [‹t = 0›, Nat.mod_eq_of_lt hc]⟩
  have eq : t = 1 := by omega
  rw [eq, Nat.mul_one]
  have odd (i : Nat) (bit : (stretch 2 2 (size.log2 + 1)).testBit i) : i % 2 = 1 := by
    have := bit_stretch bit
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [e] at this
      contradiction
    exact e
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have := odd _ b
    exact ⟨c, hc, a, by omega⟩
  · have := odd _ b
    exact ⟨(c + 1) % 2, by omega, a, by omega⟩

def chunk (p q : Nat) (v w : Nat → Nat) (b k start width : Nat) : Bool :=
  let size := width + k
  let r := joint p q v w start size
  allBelow (fun t =>
    allBelow (fun c => (seen k (twisted r size t c) &&& low width) == low width) 2) b

/-- The normalized pair test, expressed independently of the packing. -/
def Paired (p q : Nat) (v w : Nat → Nat) (b k : Nat) : Prop :=
  ∀ y < p * q, ∀ t < b, ∀ c < 2, ∃ i < k, ∃ j < 2, ∃ l < 2,
    (v j).testBit ((y + i) % p) ∧ (w l).testBit ((y + i) % q) ∧ (j + l + i * t) % 2 = c

theorem paired_of_chunks {p q b k width count : Nat} {v w : Nat → Nat}
    (hk : 0 < k) (hb : b ≤ 2) (hw : 0 < width) (len : p * q ≤ count * width)
    (ok : allBelow (fun a => chunk p q v w b k (a * width) width) count = true) :
    Paired p q v w b k := by
  intro y hy t ht c hc
  let a := y / width
  let x := y % width
  have hx : x < width := Nat.mod_lt _ hw
  have ha : a < count := (Nat.div_lt_iff_lt_mul hw).mpr (Nat.lt_of_lt_of_le hy len)
  have e : y = a * width + x := by
    dsimp [a, x]
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have passed := allBelow_spec ok ha
  simp only [chunk] at passed
  have line := allBelow_spec passed ht
  have test := allBelow_spec line (Nat.mod_lt (c + x * t) (by decide : 0 < 2))
  rw [beq_iff_eq] at test
  have bit := congrArg (fun z : Nat => z.testBit x) test
  simp only [Nat.testBit_and, bit_low, decide_eq_true hx, Bool.and_true] at bit
  obtain ⟨i, hi, hit⟩ := bit_seen hk bit
  obtain ⟨s, hs, pair, he⟩ := bit_twisted (by omega : t < 2) (Nat.mod_lt _ (by decide : 0 < 2)) hit
  obtain ⟨j, hj, l, hl, left, right, sum⟩ := bit_joint hs pair
  rw [Nat.add_mul, ← sum, Nat.mod_add_mod] at he
  refine ⟨i, hi, j, hj, l, hl, ?_, ?_, by omega⟩
  · rwa [e, Nat.add_assoc]
  · rwa [e, Nat.add_assoc]

end TruthMines.Results.VanDerWaerdenJacobi
