module

public import TruthMines.Results.AmpleObstruction.Words

/-!
# Two disjoint seven-coordinate classes

The integers are bit sets of the rows, with bit number `v` indicating
membership of the seven-bit word `v`. The two arrays give a witness at
every mask. In the class, it specifies a cube. Outside the class, it
specifies a missing trace.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

def firstCode : ℕ := 123607819019447134320081597627543715874
def secondCode : ℕ := 170144442184118841216365491056349020160

def firstClass := encoded firstCode
def secondClass := encoded secondCode

def allWords (p : Word → Bool) : Bool :=
  (List.range 128).all fun j => p (BitVec.ofNat 7 j)

theorem allWords_spec {p : Word → Bool} (h : allWords p = true) (w : Word) :
    p w = true := by
  have hw : w.toNat < 128 := w.isLt
  have ht := List.all_eq_true.mp h w.toNat (List.mem_range.mpr hw)
  simpa using ht

def centerTest (m : ℕ) (s u : Word) : Bool :=
  if m.testBit u.toNat then
    allWords fun w => (w &&& (~~~s) != u &&& (~~~s)) || m.testBit w.toNat
  else allWords fun w => (w &&& s != u &&& s) || !(m.testBit w.toNat)

theorem checked_center {m : ℕ} {s u : Word} (h : centerTest m s u = true) :
    Cube (encoded m) (word s) (word u) ∨ Miss (encoded m) (word s) (word u) := by
  unfold centerTest at h
  split at h
  · left
    intro y
    obtain ⟨v, rfl⟩ : ∃ v, word v = y := ⟨pack y, word_pack y⟩
    intro hy
    have e := (off_iff s u v).mp hy
    simpa [e] using allWords_spec h v
  · right
    intro y
    obtain ⟨v, rfl⟩ : ∃ v, word v = y := ⟨pack y, word_pack y⟩
    intro hy
    have e := (agree_iff s u v).mp hy
    simpa [e] using allWords_spec h v

def centerCheck (m : ℕ) (w : Array Word) : Bool :=
  allWords fun s => centerTest m s (w.getD s.toNat 0)

theorem checked_ample {m : ℕ} {w : Array Word} (h : centerCheck m w = true) :
    Ample (encoded m) := by
  intro t
  obtain ⟨s, rfl⟩ : ∃ s, word s = t := ⟨pack t, word_pack t⟩
  rcases checked_center (allWords_spec h s) with hc | hn
  · exact Or.inl ⟨_, hc⟩
  · exact Or.inr ⟨_, hn⟩

private def firstCenters : Array Word :=
  #[1, 58, 49, 116, 1, 114, 113, 0, 51, 114, 116, 9, 114, 13, 8, 0,
    1, 68, 69, 2, 65, 0, 2, 0, 68, 9, 10, 2, 8, 0, 2, 0,
    1, 84, 85, 2, 81, 0, 2, 0, 84, 9, 10, 2, 8, 0, 2, 0,
    1, 32, 34, 2, 36, 0, 2, 0, 40, 9, 10, 2, 8, 0, 2, 0,
    1, 58, 49, 0, 1, 4, 6, 0, 51, 0, 8, 0, 12, 0, 6, 0,
    1, 0, 2, 0, 20, 0, 2, 0, 8, 0, 2, 0, 8, 0, 2, 0,
    17, 0, 2, 0, 36, 0, 2, 0, 8, 0, 2, 0, 8, 0, 2, 0,
    96, 0, 2, 0, 20, 0, 2, 0, 8, 0, 2, 0, 8, 0, 2, 0]

private def secondCenters : Array Word :=
  #[18, 28, 28, 28, 18, 34, 97, 0, 18, 38, 101, 0, 18, 9, 8, 0,
    34, 46, 77, 0, 34, 17, 16, 0, 38, 17, 16, 0, 8, 8, 8, 0,
    18, 30, 77, 32, 18, 1, 0, 0, 22, 1, 0, 0, 40, 1, 0, 0,
    79, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    29, 30, 29, 64, 35, 64, 0, 0, 39, 64, 0, 0, 72, 9, 0, 0,
    47, 64, 0, 0, 80, 17, 0, 0, 80, 17, 0, 0, 8, 8, 0, 0,
    31, 96, 32, 32, 64, 1, 0, 0, 64, 1, 0, 0, 40, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 1200000 in
theorem first_ample : Ample firstClass :=
  checked_ample (w := firstCenters) (m := firstCode) (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem second_ample : Ample secondClass :=
  checked_ample (w := secondCenters) (m := secondCode) (by decide +kernel)

theorem disjoint_base {x : Row Point} (hx : x ∈ firstClass) : x ∉ secondClass := by
  obtain ⟨v, rfl⟩ : ∃ v, word v = x := ⟨pack x, word_pack x⟩
  have h : allWords (fun w => !firstCode.testBit w.toNat || !secondCode.testBit w.toNat)
      = true := by decide +kernel
  have he : firstCode.testBit v.toNat = true := (mem_encoded _ _).mp hx
  simpa [secondClass, he] using allWords_spec h v

private theorem live_of_check (m : ℕ) (b : Bool)
    (h : allWords (fun w => !m.testBit w.toNat ||
      [0, 1, 2].any fun j : Fin 3 => word w (some (b, j))) = true)
    {x : Row Point} (hx : x ∈ encoded m) : Live x b := by
  obtain ⟨v, rfl⟩ : ∃ v, word v = x := ⟨pack x, word_pack x⟩
  have he := (mem_encoded _ _).mp hx
  have hw := allWords_spec h v
  simp only [he, Bool.not_true, Bool.false_or, List.any_eq_true] at hw
  obtain ⟨j, _, hj⟩ := hw
  exact ⟨j, hj⟩

theorem first_live {x : Row Point} (hx : x ∈ firstClass) : Live x false :=
  live_of_check firstCode false (by decide +kernel) hx

theorem second_live {x : Row Point} (hx : x ∈ secondClass) : Live x true :=
  live_of_check secondCode true (by decide +kernel) hx

end TruthMines.Results.AmpleObstruction
