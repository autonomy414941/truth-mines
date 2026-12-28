module

public import TruthMines.Results.FanSubfieldObstruction.GlynnIncidenceCoordinates

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Finset Matrix GlynnIncidenceData

abbrev Column := BitVec 252 × BitVec 252

def entry (c : Column) (i : Fin 252) : F9 :=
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

def basisColumn (j : Fin 77) : Column :=
  (BitVec.ofNat 252 (basisOne j.val), BitVec.ofNat 252 (basisTwo j.val))

def combineColumn (s : Fin 210) : Column :=
  (BitVec.ofNat 252 (combineOne s.val), BitVec.ofNat 252 (combineTwo s.val))

/-- Systematic basis in lexicographic row order. -/
def basisEntry (i : Fin 252) (j : Fin 77) : F9 := entry (basisColumn j) i

theorem basisEntry_eq (i : Fin 252) (j : Fin 77) :
    basisEntry i j =
      if (basisOne j.val).testBit i.val then 1
      else if (basisTwo j.val).testBit i.val then -1 else 0 := by
  simp only [basisEntry, entry, basisColumn, BitVec.getLsbD, BitVec.toNat_ofNat,
    Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and]

def p (i : Fin 252) (s : Fin 210) : F9 := entry (combineColumn s) i

private def slot (d : Fin 252) := (freeIndex d.val)
def free (j : Fin 77) : Fin 252 := Fin.ofNat 252 (freeRow j.val)

private theorem check_slot_free :
    allRange 0 77 (fun j => freeIndex (freeRow j % 252) == j) = true := rfl

private theorem check_decode_slot :
    allRange 0 252 (fun d => let s := freeIndex d; if s < 77 then freeRow s % 252 == d else true) = true := rfl

private theorem slot_free : ∀ j, slot (free j) = j.val := by
  intro j
  have h := allRange_sound check_slot_free j.val j.isLt
  simp only [Nat.zero_add, beq_iff_eq] at h
  exact h

private theorem decode_slot : ∀ d, (h : slot d < 77) → free ⟨_,h⟩ = d := by
  intro d hd
  have h := allRange_sound check_decode_slot d.val d.isLt
  simp only [Nat.zero_add] at h
  change (if freeIndex d.val < 77 then freeRow (freeIndex d.val) % 252 == d.val else true) = true at h
  have hd' : freeIndex d.val < 77 := hd
  simp only [hd', ↓reduceIte, beq_iff_eq] at h
  exact Fin.ext h

private def residualColumn (d : Fin 252) : Column :=
  if h : slot d < 77 then basisColumn ⟨_,h⟩ else (0,0)

private def m252 : Nat := (1 <<< 252) - 1

private def plusNat (a b : Nat × Nat) : Nat × Nat :=
  let az := m252 ^^^ (a.1 ||| a.2)
  let bz := m252 ^^^ (b.1 ||| b.2)
  let an := a.2 &&& (m252 ^^^ a.1)
  let bn := b.2 &&& (m252 ^^^ b.1)
  ((az &&& b.1) ||| (a.1 &&& bz) ||| (an &&& bn),
   (az &&& bn) ||| (an &&& bz) ||| (a.1 &&& b.1))

private def ofNatCol (c : Nat × Nat) : Column :=
  (BitVec.ofNat 252 c.1, BitVec.ofNat 252 c.2)

private theorem ofNatCol_plusNat (a b : Nat × Nat) :
    ofNatCol (plusNat a b) = plus (ofNatCol a) (ofNatCol b) := by
  have hm (k : Nat) (hk : k < 252) : m252.testBit k = true := by
    rw [m252, show (1 <<< 252) - 1 = 2 ^ 252 - 1 by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one]
    simp [hk]
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => ?_) (BitVec.eq_of_getLsbD_eq fun k hk => ?_) <;>
    simp only [ofNatCol, plusNat, plus, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_xor, hm k hk, hk, decide_true, Bool.true_and, Bool.true_xor]

private theorem check_recon :
    allRange 0 252 (fun d =>
      let res := if freeIndex d < 77 then (basisOne (freeIndex d), basisTwo (freeIndex d)) else (0, 0)
      let c (j : Nat) := let f := deletions (5 * d + j) % 210; (combineOne f, combineTwo f)
      let p := plusNat res (plusNat (c 0) (plusNat (c 1) (plusNat (c 2) (plusNat (c 3) (c 4)))))
      ((p.1 &&& m252) == (1 <<< d)) && ((p.2 &&& m252) == 0)) = true := rfl

private theorem packed_reconstruction : ∀ d,
    let c := fun j => combineColumn (del d j)
    plus (residualColumn d) (plus (c 0) (plus (c 1) (plus (c 2) (plus (c 3) (c 4))))) =
      (BitVec.twoPow 252 d.val, 0) := by
  intro d
  have h := allRange_sound check_recon d.val d.isLt
  simp only [Nat.zero_add, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩
  have hres : residualColumn d =
      ofNatCol (if freeIndex d.val < 77 then (basisOne (freeIndex d.val), basisTwo (freeIndex d.val)) else (0, 0)) := by
    unfold residualColumn slot
    split_ifs <;> rfl
  have hc (j : Fin 5) : combineColumn (del d j) =
      ofNatCol (combineOne (deletions (5 * d.val + j.val) % 210),
                combineTwo (deletions (5 * d.val + j.val) % 210)) := rfl
  dsimp only
  rw [hres, hc 0, hc 1, hc 2, hc 3, hc 4]
  simp only [← ofNatCol_plusNat]
  have hm252_eq : ∀ x, x &&& m252 = x % 2 ^ 252 := by
    intro x
    rw [m252, show (1 <<< 252) - 1 = 2 ^ 252 - 1 by simp [Nat.shiftLeft_eq],
        Nat.and_two_pow_sub_one_eq_mod]
  rw [hm252_eq] at h1 h2
  have hv0 : (0 : Fin 5).val = 0 := rfl
  have hv1 : (1 : Fin 5).val = 1 := rfl
  have hv2 : (2 : Fin 5).val = 2 := rfl
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  rw [hv0, hv1, hv2, hv3, hv4]
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
  · simp only [ofNatCol, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) d.isLt)]
  · simp only [ofNatCol, BitVec.toNat_ofNat]
    rw [h2]; rfl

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

private def basisVal (k d : Nat) : Nat :=
  if (basisOne k).testBit d then 1 else if (basisTwo k).testBit d then 2 else 0

private def checkExtnCol (k : Nat) : Bool :=
  allRange 0 210 fun s =>
    let v (j : Nat) := basisVal k (extensions (6 * s + j) % 252)
    (v 0 + v 1 + v 2 + v 3 + v 4 + v 5) % 3 == 0

private theorem check_extn_0 : allRange 0 20 checkExtnCol = true := rfl
private theorem check_extn_1 : allRange 20 20 checkExtnCol = true := rfl
private theorem check_extn_2 : allRange 40 20 checkExtnCol = true := rfl
private theorem check_extn_3 : allRange 60 17 checkExtnCol = true := rfl

private theorem basisEntry_eq_cast (d : Fin 252) (k : Fin 77) :
    basisEntry d k = ((basisVal k.val d.val : Nat) : F9) := by
  rw [basisEntry_eq, basisVal]
  split_ifs <;> decide

private theorem boundary_zero (s : Fin 210) (k : Fin 77) :
    (∑ j : Fin 6, basisEntry (extn s j) k) = 0 := by
  have hfk : checkExtnCol k.val = true := by
    by_cases c0 : k.val < 20
    · simpa using allRange_sound check_extn_0 k.val c0
    · by_cases c1 : k.val < 40
      · have h := allRange_sound check_extn_1 (k.val - 20) (by omega)
        rwa [show 20 + (k.val - 20) = k.val by omega] at h
      · by_cases c2 : k.val < 60
        · have h := allRange_sound check_extn_2 (k.val - 40) (by omega)
          rwa [show 40 + (k.val - 40) = k.val by omega] at h
        · have h := allRange_sound check_extn_3 (k.val - 60) (by have := k.isLt; omega)
          rwa [show 60 + (k.val - 60) = k.val by omega] at h
  have hmod := allRange_sound hfk s.val s.isLt
  simp only [Nat.zero_add, Nat.add_zero, beq_iff_eq] at hmod
  rw [Fin.sum_univ_six]
  have hf3 : (3 : Fin 6).val = 3 := rfl
  have hf4 : (4 : Fin 6).val = 4 := rfl
  have hf5 : (5 : Fin 6).val = 5 := rfl
  simp only [basisEntry_eq_cast, extn, Fin.val_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue, hf3, hf4, hf5, Nat.add_zero]
  rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
  have h3 : ((3 : Nat) : F9) = 0 := by decide
  have hdiv := Nat.div_add_mod
    (basisVal k.val (extensions (6 * s.val) % 252) +
     basisVal k.val (extensions (6 * s.val + 1) % 252) +
     basisVal k.val (extensions (6 * s.val + 2) % 252) +
     basisVal k.val (extensions (6 * s.val + 3) % 252) +
     basisVal k.val (extensions (6 * s.val + 4) % 252) +
     basisVal k.val (extensions (6 * s.val + 5) % 252)) 3
  rw [hmod, Nat.add_zero] at hdiv
  rw [← hdiv, Nat.cast_mul, h3, zero_mul]

private theorem check_sys :
    allRange 0 77 (fun k => allRange 0 77 (fun j =>
      basisVal k (freeRow j % 252) == if j == k then 1 else 0)) = true := rfl

private theorem systematic : ∀ (j k : Fin 77), basisEntry (free j) k = (if j = k then 1 else 0) := by
  intro j k
  have hk := allRange_sound check_sys k.val k.isLt
  simp only [Nat.zero_add] at hk
  have hv := allRange_sound hk j.val j.isLt
  simp only [Nat.zero_add, beq_iff_eq] at hv
  rw [basisEntry_eq_cast]
  change ((basisVal k.val (freeRow j.val % 252) : Nat) : F9) = _
  rw [hv]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : j.val ≠ k.val := fun he => hjk (Fin.ext he)
    simp [hjk, hne]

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
