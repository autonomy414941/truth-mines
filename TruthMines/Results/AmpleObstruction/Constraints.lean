module

public import TruthMines.Results.AmpleObstruction.Gadget

/-!
# Local checks for relative assignments

The two tests at a mask are absence of the selected inside pattern
from the first class and absence of the outside pattern from the second.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

def possible (s v : Word) : Bool :=
  allWords fun w => ((v &&& s != w &&& s) || !firstCode.testBit w.toNat) &&
    ((v &&& (~~~s) != w &&& (~~~s)) || !secondCode.testBit w.toNat)

theorem possible_iff (s v : Word) : possible s v = true ↔
    Miss firstClass (word s) (word v) ∧ Cube secondClassᶜ (word s) (word v) := by
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨w, rfl⟩ : ∃ w, word w = x := ⟨pack x, word_pack x⟩
      intro hx
      have hw := (Bool.and_eq_true _ _).mp (allWords_spec h w)
      simpa [firstClass, (agree_iff _ _ _).mp hx] using hw.1
    · intro x
      obtain ⟨w, rfl⟩ : ∃ w, word w = x := ⟨pack x, word_pack x⟩
      intro hx
      have hw := (Bool.and_eq_true _ _).mp (allWords_spec h w)
      simpa [secondClass, (off_iff _ _ _).mp hx] using hw.2
  · rintro ⟨hd, hf⟩
    have test (w : Word) : ((v &&& s != w &&& s) || !firstCode.testBit w.toNat) &&
        ((v &&& (~~~s) != w &&& (~~~s)) || !secondCode.testBit w.toNat) = true := by
      rw [Bool.and_eq_true]
      constructor
      · by_cases he : v &&& s = w &&& s
        · have hn := hd _ ((agree_iff _ _ _).mpr he)
          simpa [firstClass, he] using hn
        · simp [he]
      · by_cases he : v &&& (~~~s) = w &&& (~~~s)
        · have hn := hf _ ((off_iff _ _ _).mpr he)
          simpa [secondClass, he] using hn
        · simp [he]
    exact List.all_eq_true.mpr (fun j _ => test (BitVec.ofNat 7 j))

theorem gap_of_witness (s v : Word) (h : possible s v = true) :
    Gap secondClassᶜ firstClass (word s) := by
  obtain ⟨hd, hf⟩ := (possible_iff _ _).mp h
  exact ⟨hf.sh, hd.not_sh⟩

def clause (s : Word) (i : Point) (b : Bool) (j : Point) (c : Bool) : Bool :=
  allWords fun v => (word v i != b) || (word v j == c) || !(possible s v)

variable {p : Row Point → Row Point}

theorem force (h : Relative secondClassᶜ firstClass p)
    (s : Word) (i : Point) (b : Bool) (j : Point) (c : Bool)
    (hs : Gap secondClassᶜ firstClass (word s))
    (ok : clause s i b j c = true) (hi : p (word s) i = b) :
    p (word s) j = c := by
  have v := (possible_iff s (pack (p (word s)))).mpr
    (by simpa only [word_pack] using And.intro (h.miss _ hs) (h.cube _ hs))
  simpa [v, hi] using allWords_spec ok (pack (p (word s)))

def adjacent (s t : Word) (i : Point) : Bool :=
  (word s i != word t i) &&
    (List.range 7).all fun j => (j == index i) || (s.getLsbD j == t.getLsbD j)

theorem index_inj : Function.Injective index := by
  intro i j h
  let y : Row Point := fun z => decide (i = z)
  have he : word (pack y) i = word (pack y) j := by simp [word, h]
  simpa [y] using he

theorem across (h : Relative secondClassᶜ firstClass p)
    (s t : Word) (i : Point) (b : Bool)
    (hs : Gap secondClassᶜ firstClass (word s)) (ht : Gap secondClassᶜ firstClass (word t))
    (ha : adjacent s t i = true) (hi : p (word s) i = b) :
    p (word t) i = !b := by
  obtain ⟨hn, hw⟩ := (Bool.and_eq_true _ _).mp ha
  have he := h.edge _ _ hs ht i (by simpa using hn) (by
    intro j hj
    have hj' : index j ≠ index i := fun e => hj (index_inj e)
    simpa [word, hj'] using List.all_eq_true.mp hw (index j) (List.mem_range.mpr (index_lt j)))
  rw [hi] at he
  cases b <;> cases ht' : p (word t) i <;> simp_all

end TruthMines.Results.AmpleObstruction
