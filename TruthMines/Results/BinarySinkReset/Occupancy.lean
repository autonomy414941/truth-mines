module

public import TruthMines.Results.BinarySinkReset.Compression
public import TruthMines.Results.BinarySinkReset.Corridor
public import TruthMines.Results.BinarySinkReset.Potential

@[expose] public section

/-!
# Relating the local potential to the full automaton

The preimage of each control state is known, including the last
corridor position that can enter control state 4 on A. The number
of surviving points decreases exactly on A with state 0 occupied.
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset

variable {m : ℕ}

abbrev Live (m : ℕ) := Finset (Slot m)

def bit (S : Live m) (x : Slot m) := decide (x ∈ S)

def bits (S : Live m) : Bits :=
  ⟨bit S (core 0), bit S (core 1), bit S (core 2), bit S (core 3),
   bit S (core 4), bit S (core 5), bit S (core 6), bit S (core 7)⟩

private lemma enters (S : Live m) (b : Bool) (x y : Slot m)
    (h : (engine m).step x b = y) :
    y ∈ S.image (fun z => (engine m).step z b) ↔ x ∈ S := by
  constructor
  · intro hm
    obtain ⟨z,hz,he⟩ := mem_image.mp hm
    rwa [← (engine m).inj b (he.trans h.symm)]
  exact fun hx => mem_image.mpr ⟨x,hx,h⟩

private lemma occ (S : Live m) (b : Bool) (x : Slot m) (i : Fin 8)
    (h : (engine m).step x b = core i) :
    bit ((engine m).update S b) (core i) = bit S x := by
  simp only [bit,Body.update,mem_erase,enters S b x _ h]
  simp [core]

lemma shift_bits {S : Live m} (hs : none ∉ S) :
    bits ((engine m).update S false) = (bits S).move (bit S (track (Fin.last m))) := by
  have he : (engine m).step (track (Fin.last m)) false = core 4 := by
    simp [engine,shift,track]
  have hn : bit S none = false := by simp [bit,hs]
  unfold Bits.move bits
  rw [occ S false none 0 rfl,hn,occ S false (core 1) 1 rfl,occ S false (core 6) 2 rfl,
    occ S false (core 3) 3 rfl,occ S false _ 4 he,occ S false (core 5) 5 rfl,
    occ S false (core 2) 6 rfl,occ S false (core 4) 7 rfl]

lemma turn_bits (S : Live m) :
    bits ((engine m).update S true) = (bits S).flip := by
  unfold Bits.flip bits
  rw [occ S true (core 1) 0 rfl,occ S true (core 2) 1 rfl,occ S true (core 3) 2 rfl,
    occ S true (core 0) 3 rfl,occ S true (core 6) 4 rfl,occ S true (core 4) 5 rfl,
    occ S true (core 7) 6 rfl,occ S true (core 5) 7 rfl]

lemma shift_card (S : Live m) :
    ((engine m).update S false).card + (if (bits S).x0 then 1 else 0) = S.card := by
  have hc := card_image_of_injective S ((engine m).inj false)
  unfold Body.update
  have he := enters S false (core 0) none rfl
  by_cases hx : core 0 ∈ S
  · have hh := card_erase_add_one (he.mpr hx)
    simpa [bits,bit,hx,hc] using hh
  rw [erase_eq_of_notMem (mt he.mp hx),hc]
  simp [bits,bit,hx]

lemma turn_card {S : Live m} (hs : none ∉ S) :
    ((engine m).update S true).card = S.card := by
  have he := enters S true none none rfl
  unfold Body.update
  rw [erase_eq_of_notMem (mt he.mp hs)]
  exact card_image_of_injective S ((engine m).inj true)

end TruthMines.Results.BinarySinkReset
