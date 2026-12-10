import TruthMines.FanSubfieldObstruction.GlynnIncidenceCoordinates

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Finset Matrix GlynnIncidenceData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev Column := BitVec 252 × BitVec 252

private def entry (c : Column) (i : Fin 252) : F9 :=
  if c.1.getLsbD i.val then 1 else if c.2.getLsbD i.val then -1 else 0

private def plus (a b : Column) : Column :=
  let az := ~~~(a.1 ||| a.2)
  let bz := ~~~(b.1 ||| b.2)
  let an := a.2 &&& ~~~a.1
  let bn := b.2 &&& ~~~b.1
  ((az &&& b.1) ||| (a.1 &&& bz) ||| (an &&& bn),
   (az &&& bn) ||| (an &&& bz) ||| (a.1 &&& b.1))

private theorem entry_plus (a b : Column) (i : Fin 252) :
    entry (plus a b) i = entry a i + entry b i := by
  unfold entry plus
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt,
    decide_true, Bool.true_and]
  cases a.1.getLsbD i.val <;> cases a.2.getLsbD i.val <;>
    cases b.1.getLsbD i.val <;> cases b.2.getLsbD i.val <;> decide

private def basisColumn (j : Fin 77) : Column :=
  (BitVec.ofNat 252 (basisOne j.val), BitVec.ofNat 252 (basisTwo j.val))

private def combineColumn (s : Fin 210) : Column :=
  (BitVec.ofNat 252 (combineOne s.val), BitVec.ofNat 252 (combineTwo s.val))

/-- Systematic basis in lexicographic row order. -/
def basisEntry (i : Fin 252) (j : Fin 77) : F9 := entry (basisColumn j) i
private def p (i : Fin 252) (s : Fin 210) : F9 := entry (combineColumn s) i

private def slot (d : Fin 252) := (freeIndex d.val)
private def free (j : Fin 77) : Fin 252 := Fin.ofNat 252 (freeRow j.val)

private theorem slot_free : ∀ j, slot (free j) = j.val := by decide +kernel
private theorem decode_slot : ∀ d, (h : slot d < 77) → free ⟨_,h⟩ = d := by decide +kernel

private def residualColumn (d : Fin 252) : Column :=
  if h : slot d < 77 then basisColumn ⟨_,h⟩ else (0,0)

private theorem packed_reconstruction : ∀ d,
    let c := fun j => combineColumn (del d j)
    plus (residualColumn d) (plus (c 0) (plus (c 1) (plus (c 2) (plus (c 3) (c 4))))) =
      (BitVec.twoPow 252 d.val, 0) := by decide +kernel

private theorem reconstruction (d i : Fin 252) :
    (if h : slot d < 77 then basisEntry i ⟨_,h⟩ else 0) + (∑ j : Fin 5, p i (del d j)) =
      (if i = d then 1 else 0) := by
  have h := congrArg (fun c => entry c i) (packed_reconstruction d)
  simp only [entry_plus] at h
  have hu : entry (BitVec.twoPow 252 d.val, 0) i = if i = d then 1 else 0 := by
    simp [entry, Fin.ext_iff, eq_comm]
  rw [hu] at h
  have hr : entry (residualColumn d) i = (if h : slot d < 77 then basisEntry i ⟨_,h⟩ else 0) := by
    unfold residualColumn
    split <;> simp_all [entry, basisEntry]
  rw [hr] at h
  simpa [p, Fin.sum_univ_succ] using h

private def extnSum (s : Fin 210) (k : Fin 77) : F9 :=
  basisEntry (extn s 0) k + basisEntry (extn s 1) k + basisEntry (extn s 2) k +
  basisEntry (extn s 3) k + basisEntry (extn s 4) k + basisEntry (extn s 5) k

private def chunkCol (c : Fin 8) (j : Fin 10) : Fin 77 :=
  Fin.ofNat 77 (10 * c.val + j.val)

private theorem extnSum_zero_0 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 0 j) = 0 := by decide +kernel
private theorem extnSum_zero_1 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 1 j) = 0 := by decide +kernel
private theorem extnSum_zero_2 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 2 j) = 0 := by decide +kernel
private theorem extnSum_zero_3 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 3 j) = 0 := by decide +kernel
private theorem extnSum_zero_4 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 4 j) = 0 := by decide +kernel
private theorem extnSum_zero_5 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 5 j) = 0 := by decide +kernel
private theorem extnSum_zero_6 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 6 j) = 0 := by decide +kernel
private theorem extnSum_zero_7 : ∀ (s : Fin 210) (j : Fin 10), extnSum s (chunkCol 7 j) = 0 := by decide +kernel

private theorem boundary_zero_chunk (c : Fin 8) (s : Fin 210) (j : Fin 10) :
    extnSum s (chunkCol c j) = 0 := by
  fin_cases c
  · exact extnSum_zero_0 s j
  · exact extnSum_zero_1 s j
  · exact extnSum_zero_2 s j
  · exact extnSum_zero_3 s j
  · exact extnSum_zero_4 s j
  · exact extnSum_zero_5 s j
  · exact extnSum_zero_6 s j
  · exact extnSum_zero_7 s j

private theorem boundary_zero (s : Fin 210) (k : Fin 77) :
    (∑ j : Fin 6, basisEntry (extn s j) k) = 0 := by
  rw [Fin.sum_univ_six]
  let c : Fin 8 := ⟨k.val / 10, by omega⟩
  let j : Fin 10 := ⟨k.val % 10, by omega⟩
  have hk : chunkCol c j = k := by
    apply Fin.ext
    change (10 * (k.val / 10) + k.val % 10) % 77 = k.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt k.isLt]
  rw [← hk]
  exact boundary_zero_chunk c s j

private theorem systematic : ∀ (j k : Fin 77), basisEntry (free j) k = (if j = k then 1 else 0) := by decide +kernel

/-- The 77 systematic columns for the fixed unsigned boundary. -/
noncomputable def basis : Matrix GlynnRow (Fin 77) F9 := fun C => basisEntry (row.symm C)

/-- Read off the free coordinates in the verifier's column order. -/
noncomputable def extract : Matrix (Fin 77) GlynnRow F9 :=
  fun j D => if free j = row.symm D then 1 else 0

/-- The pivot-row combinations of the 210 face equations. -/
noncomputable def combine : Matrix GlynnRow GlynnFace F9 := fun C S => p (row.symm C) (face.symm S)

/-- The certificate reconstructs every coordinate modulo the face equations. -/
theorem reconstruct : basis * extract + combine * glynnIncidence = 1 := by
  apply Matrix.ext
  intro C D
  obtain ⟨i, rfl⟩ := row.surjective C
  obtain ⟨d, rfl⟩ := row.surjective D
  have hN : (basis * extract) (row i) (row d) =
      (if h : slot d < 77 then basisEntry i ⟨_, h⟩ else 0) := by
    simp only [Matrix.mul_apply, basis, extract, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero]
    by_cases h : slot d < 77
    · simp only [dite_eq_left h]
      let j : Fin 77 := ⟨_,h⟩
      have hj : free j = d := decode_slot d h
      have hiff (k : Fin 77) : free k = d ↔ k = j := by
        constructor
        · intro he
          apply Fin.ext
          exact (slot_free k).symm.trans (congrArg slot he)
        · rintro rfl
          exact hj
      simp [hiff, j]
    · have hn (j : Fin 77) : free j ≠ d := by
        intro he
        have hj : slot d = j.val := he ▸ slot_free j
        exact h (hj ▸ j.isLt)
      simp [h, hn]
  have hP : (combine * glynnIncidence) (row i) (row d) = ∑ j, p i (del d j) := by
    apply sum_supported (fun j => face (del d j)) (face.injective.comp (del_inj d))
      (fun S => combine (row i) S * glynnIncidence S (row d))
    · intro j
      rw [incidence_eq, ite_eq_left ((delete_cover _ _).mpr ⟨j,rfl⟩), mul_one]
      simp [combine]
    · intro S hn
      rw [incidence_eq, ite_eq_right (fun h => by obtain ⟨j,hj⟩ := (delete_cover _ _).mp h; exact hn j hj),
        mul_zero]
  simpa [Matrix.add_apply, hN, hP, Matrix.one_apply] using reconstruction d i

/-- All columns satisfy the actual unsigned incidence equations. -/
theorem annihilated : glynnIncidence * basis = 0 := by
  apply Matrix.ext
  intro S k
  obtain ⟨s,rfl⟩ := face.surjective S
  refine Eq.trans (sum_supported (fun j => row (extn s j)) (row.injective.comp (extn_inj s))
    (fun C => glynnIncidence (face s) C * basis C k) (fun j => basisEntry (extn s j) k) ?_ ?_)
    (boundary_zero s k)
  · intro j
    rw [incidence_eq, ite_eq_left ((extension_cover _ _).mpr ⟨j,rfl⟩), one_mul]
    simp [basis]
  · intro C hn
    rw [incidence_eq, ite_eq_right (fun h => by obtain ⟨j,hj⟩ := (extension_cover _ _).mp h; exact hn j hj),
      zero_mul]

/-- The free coordinates distinguish the 77 columns. -/
theorem left_inverse : extract * basis = 1 := by
  apply Matrix.ext
  intro j k
  have he (C : GlynnRow) : free j = row.symm C ↔ C = row (free j) := by
    rw [← Equiv.apply_eq_iff_eq row, Equiv.apply_symm_apply, eq_comm]
  simpa [Matrix.mul_apply, extract, he, ite_mul, basis, Matrix.one_apply] using systematic j k

end TruthMines.FanSubfieldObstruction.GlynnBoundary
