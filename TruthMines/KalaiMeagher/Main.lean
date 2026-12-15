import TruthMines.EarIntersectingTriangulations.Main
import TruthMines.KalaiMeagher.PathCertificateData
import TruthMines.KalaiMeagher.IntervalCertificateData
import TruthMines.KalaiMeagher.BlockWalk
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Two adjacent ears and intersecting triangulations
Formalization of the 13 December 2026 draft. The last two theorems give the
unrestricted bound and its equality case.
For search, see §1 (counts), §3 (forcing), §4–7 (intervals), §2 (polygon), and Main.
All path positions use the paper's one-based indexing. All sums of weights are in ℤ.
-/

set_option autoImplicit false
noncomputable section
open Finset TruthMines.EarIntersectingTriangulations
open scoped Classical

namespace TruthMines.KalaiMeagher

abbrev Family (n : ℕ) := Finset (Triangulation n)
abbrev Record := Finset ℕ
variable {n s : ℕ}

/-- The usual distinct-pair condition, including for the final theorem. -/
def Intersecting (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ d : Chord n, d ∈ A.val ∧ d ∈ B.val

def MeetsOn (E : Finset (Chord n)) (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ d ∈ E, d ∈ A.val ∧ d ∈ B.val

/-- A chord of a convex `sides`-gon is an *ear* (cuts off a single apex vertex) if its endpoints
lie at cyclic distance `2`: either `chord.hi = chord.lo + 2` or `chord.lo + sides = chord.hi + 2`. -/
def IsEar {sides : ℕ} (chord : Chord sides) : Prop :=
  chord.hi.val = chord.lo.val + 2 ∨ chord.lo.val + sides = chord.hi.val + 2

/-- A family `fam` of triangulations of a convex `sides`-gon is the *full ear-star* of a chord
`ear` if `fam` consists of exactly every triangulation containing `ear`. -/
def IsEarStar {sides : ℕ} (ear : Chord sides) (fam : Finset (Triangulation sides)) : Prop :=
  ∀ tri : Triangulation sides, tri ∈ fam ↔ ear ∈ tri.val

/-- `IsEar` coincides with membership in `allEars sides hsides` for every `sides ≥ 4`. -/
theorem isEar_iff_mem_allEars {sides : ℕ} (hsides : 4 ≤ sides) (chord : Chord sides) :
    IsEar chord ↔ chord ∈ allEars sides hsides := by
  constructor
  · rintro (hInt | hWrap)
    · have hHiLt : chord.hi.val < sides := chord.hi.isLt
      let apex : Fin sides := ⟨chord.lo.val + 1, by omega⟩
      have hVals :=
        earChord_interior_vals hsides apex (by dsimp [apex]; omega) (by dsimp [apex]; omega)
      have hEq : earChord sides hsides apex = chord := by
        apply Chord.ext <;> apply Fin.ext
        · exact hVals.1.trans (Nat.add_sub_cancel chord.lo.val 1)
        · rw [hVals.2]; dsimp [apex]; omega
      rw [← hEq]
      exact earChord_mem_allEars sides hsides apex
    · have hLoLe : chord.lo.val + 2 ≤ chord.hi.val := chord.lo_add_pair_le
      have hHiLt : chord.hi.val < sides := chord.hi.isLt
      by_cases hZero : chord.lo.val = 0
      · have hEq : topEar sides hsides = chord := by
          apply Chord.ext <;> apply Fin.ext
          · rw [topEar_lo_val]; omega
          · rw [topEar_hi_val]; omega
        rw [← hEq]
        exact earChord_mem_allEars sides hsides (topApex sides hsides)
      · have hOne : chord.lo.val = 1 := by omega
        have hHi : chord.hi.val = sides - 1 := by omega
        let apex0 : Fin sides := ⟨0, by omega⟩
        have hPred0 : (cyclicPred apex0).val = sides - 1 := by
          simp only [cyclicPred_val, apex0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
        have hSucc0 : (cyclicSucc apex0).val = 1 := by
          simp only [cyclicSucc_val, apex0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < sides)]
        have hEq : earChord sides hsides apex0 = chord := by
          apply Chord.ext <;> apply Fin.ext
          · unfold earChord mkChord
            rw [dite_eq_right (by omega : ¬ (cyclicPred apex0).val < (cyclicSucc apex0).val)]
            rw [hSucc0, hOne]
          · unfold earChord mkChord
            rw [dite_eq_right (by omega : ¬ (cyclicPred apex0).val < (cyclicSucc apex0).val)]
            rw [hPred0, hHi]
        rw [← hEq]
        exact earChord_mem_allEars sides hsides apex0
  · intro hMem
    rcases Finset.mem_image.mp hMem with ⟨apex, _, rfl⟩
    by_cases hZero : apex.val = 0
    · right
      have hPred : (cyclicPred apex).val = sides - 1 := by
        simp only [cyclicPred_val, hZero, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
      have hSucc : (cyclicSucc apex).val = 1 := by
        simp only [cyclicSucc_val, hZero, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < sides)]
      have hLo : (earChord sides hsides apex).lo.val = 1 := by
        unfold earChord mkChord
        rw [dite_eq_right (by omega : ¬ (cyclicPred apex).val < (cyclicSucc apex).val)]
        exact hSucc
      have hHi : (earChord sides hsides apex).hi.val = sides - 1 := by
        unfold earChord mkChord
        rw [dite_eq_right (by omega : ¬ (cyclicPred apex).val < (cyclicSucc apex).val)]
        exact hPred
      omega
    · by_cases hTop : apex.val + 1 = sides
      · right
        have hApexEq : apex = topApex sides hsides := Fin.ext (by dsimp [topApex]; omega)
        rw [hApexEq]
        have hLo := topEar_lo_val sides hsides
        have hHi := topEar_hi_val sides hsides
        change (topEar sides hsides).lo.val + sides = (topEar sides hsides).hi.val + 2
        omega
      · left
        have hApLt := apex.isLt
        have hVals := earChord_interior_vals hsides apex (by omega) (by omega)
        omega

/-- `IsEarStar ear fam` coincides with `fam = earStar sides ear`. -/
theorem isEarStar_iff_eq_earStar {sides : ℕ} (ear : Chord sides)
    (fam : Finset (Triangulation sides)) :
    IsEarStar ear fam ↔ fam = earStar sides ear := by
  constructor
  · intro hStar
    ext tri
    simp only [earStar, Finset.mem_filter, Finset.mem_univ, true_and, mem_triangulation_iff]
    exact hStar tri
  · rintro rfl tri
    simp only [earStar, Finset.mem_filter, Finset.mem_univ, true_and, mem_triangulation_iff]

private theorem shiftChord_succ_vals {sides : ℕ} (chord : Chord sides) :
    (chord.hi.val + 1 < sides ∧
      (shiftChord 1 chord).lo.val = chord.lo.val + 1 ∧
      (shiftChord 1 chord).hi.val = chord.hi.val + 1) ∨
    (chord.hi.val + 1 = sides ∧
      (shiftChord 1 chord).lo.val = 0 ∧
      (shiftChord 1 chord).hi.val = chord.lo.val + 1) := by
  have hLoLt : chord.lo.val < chord.hi.val := chord_lo_lt_hi chord
  have hHiLt : chord.hi.val < sides := chord.hi.isLt
  have hLoNoWrap : (rotateVertex sides 1 chord.lo).val = chord.lo.val + 1 := by
    simp [rotateVertex_apply, cyclicShift_val, Nat.mod_eq_of_lt (by omega : chord.lo.val + 1 < sides)]
  by_cases hWrap : chord.hi.val + 1 < sides
  · left
    have hHiNoWrap : (rotateVertex sides 1 chord.hi).val = chord.hi.val + 1 := by
      simp [rotateVertex_apply, cyclicShift_val, Nat.mod_eq_of_lt hWrap]
    have hPair := mkChord_lo_hi_of_lt
      (by omega : (rotateVertex sides 1 chord.lo).val < (rotateVertex sides 1 chord.hi).val)
      (fun h => chord_lo_ne_hi chord ((rotateVertex sides 1).injective h))
      (fun h => chord_not_cyclicAdj chord ((cyclicAdj_rotateVertex_iff sides 1 _ _).mp h))
    refine ⟨hWrap, ?_, ?_⟩
    · change (mkChord _ _ _ _).lo.val = _; rw [hPair.1, hLoNoWrap]
    · change (mkChord _ _ _ _).hi.val = _; rw [hPair.2, hHiNoWrap]
  · right
    have hTop : chord.hi.val + 1 = sides := by omega
    have hHiWrap : (rotateVertex sides 1 chord.hi).val = 0 := by
      simp [rotateVertex_apply, cyclicShift_val, hTop, Nat.mod_self]
    have hNotLt : ¬ (rotateVertex sides 1 chord.lo).val < (rotateVertex sides 1 chord.hi).val := by
      omega
    refine ⟨hTop, ?_, ?_⟩
    · unfold shiftChord mkChord
      rw [dite_eq_right hNotLt]
      exact hHiWrap
    · unfold shiftChord mkChord
      rw [dite_eq_right hNotLt]
      exact hLoNoWrap

private theorem exists_interior_ear (sides : ℕ) (hsides : 4 ≤ sides) (tri : Triangulation sides) :
    ∃ apex : Fin sides, 1 ≤ apex.val ∧ apex.val + 1 < sides ∧
      earChord sides hsides apex ∈ tri := by
  by_cases hQuad : sides = 4
  · subst hQuad
    have hCard : tri.val.card = 1 := tri.property.1
    obtain ⟨c, hIn⟩ := Finset.card_pos.mp (by omega : 0 < tri.val.card)
    have hLo := c.lo_add_pair_le
    have hWrap := c.hi_add_succ_lt
    have hHiLt := c.hi.isLt
    by_cases hAtOrigin : c.lo.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
      have hInt := earChord_interior_vals hsides ⟨1, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega)
      dsimp only at hInt
      have hEq : earChord 4 hsides ⟨1, by omega⟩ = c :=
        Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rwa [hEq]
    · refine ⟨⟨2, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
      have hInt := earChord_interior_vals hsides ⟨2, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega)
      dsimp only at hInt
      have hEq : earChord 4 hsides ⟨2, by omega⟩ = c :=
        Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rwa [hEq]
  · have hFive : 5 ≤ sides := by omega
    have hTwo := pair_le_card_ears hFive tri
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((allEars sides hsides).filter (· ∈ tri)).card)
    obtain ⟨hE₁, hIn₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨hE₂, hIn₂⟩ := Finset.mem_filter.mp he₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hE₂
    by_cases hInt₁ : 1 ≤ a₁.val ∧ a₁.val + 1 < sides
    · exact ⟨a₁, hInt₁.1, hInt₁.2, hIn₁⟩
    by_cases hInt₂ : 1 ≤ a₂.val ∧ a₂.val + 1 < sides
    · exact ⟨a₂, hInt₂.1, hInt₂.2, hIn₂⟩
    exfalso
    have hBoundary : ∀ a : Fin sides, ¬ (1 ≤ a.val ∧ a.val + 1 < sides) →
        a = ⟨0, by omega⟩ ∨ a = topApex sides hsides := by
      intro a hna
      have hlt := a.isLt
      by_cases hz : a.val = 0
      · left; exact Fin.ext hz
      · right; exact Fin.ext (by dsimp [topApex]; omega)
    have hCross0Top : ChordsCross (topEar sides hsides) (earChord sides hsides ⟨0, by omega⟩) := by
      have hTopLo := topEar_lo_val sides hsides
      have hTopHi := topEar_hi_val sides hsides
      have hPred0 : (cyclicPred (⟨0, by omega⟩ : Fin sides)).val = sides - 1 := by
        simp only [cyclicPred_val, Nat.zero_add, Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
      have hSucc0 : (cyclicSucc (⟨0, by omega⟩ : Fin sides)).val = 1 := by
        simp only [cyclicSucc_val, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < sides)]
      have hZeroLo : (earChord sides hsides ⟨0, by omega⟩).lo.val = 1 := by
        unfold earChord mkChord
        rw [dite_eq_right (by omega : ¬ (cyclicPred (⟨0, by omega⟩ : Fin sides)).val < (cyclicSucc (⟨0, by omega⟩ : Fin sides)).val)]
        exact hSucc0
      have hZeroHi : (earChord sides hsides ⟨0, by omega⟩).hi.val = sides - 1 := by
        unfold earChord mkChord
        rw [dite_eq_right (by omega : ¬ (cyclicPred (⟨0, by omega⟩ : Fin sides)).val < (cyclicSucc (⟨0, by omega⟩ : Fin sides)).val)]
        exact hPred0
      left
      omega
    rcases hBoundary a₁ hInt₁ with rfl | rfl <;> rcases hBoundary a₂ hInt₂ with rfl | rfl
    · exact hne rfl
    · exact tri.property.2 _ hIn₂ _ hIn₁ hCross0Top
    · exact tri.property.2 _ hIn₁ _ hIn₂ hCross0Top
    · exact hne rfl

def FullStar (F : Family n) : Prop :=
  ∃ e : Chord n, IsEar e ∧ IsEarStar e F

/-- `IsEarIntersecting` quantifies over equal pairs as well; the diagonal case uses an ear. -/
theorem ear_case (hn : 4 ≤ n) {F : Family n} (h : MeetsOn (allEars n hn) F) :
    IsEarIntersecting hn F := by
  intro A ha B hb
  by_cases he : A = B
  · subst B
    obtain ⟨v, hv⟩ := exists_ear_mem hn A
    exact ⟨_, earChord_mem_allEars n hn v, hv, hv⟩
  exact h A ha B hb he

theorem fullStar_card (hn : 4 ≤ n) {F : Family n} (h : FullStar F) :
    F.card = catalan (n - 3) := by
  obtain ⟨e, he, hF⟩ := h
  rw [(isEarStar_iff_eq_earStar e F).mp hF,
    card_earStar hn ((isEar_iff_mem_allEars hn e).mp he)]
  unfold polyTriangCount
  exact congrArg catalan (by omega)

/-! ## §1. Records and the exact cut inequality -/

def positions (s : ℕ) : Record := Ico 1 s
def Adj (i j : ℕ) : Prop := i + 1 = j ∨ j + 1 = i
instance (i j : ℕ) : Decidable (Adj i j) := inferInstanceAs (Decidable (_ ∨ _))

private theorem Adj.symm {i j : ℕ} : Adj i j → Adj j i := Or.symm

def Stable (S : Record) : Prop := ∀ i ∈ S, i + 1 ∉ S

instance (S : Record) : Decidable (Stable S) := decidableDforallFinset

def records (s : ℕ) := (positions s).powerset.filter Stable
def moves (s : ℕ) (S : Record) : Record :=
  (positions s).filter fun i => i ∉ S ∧ Stable (insert i S)

/-- Offsets are measured from vertex a, in the forward cyclic order. -/
def tips (s : ℕ) (a : Fin n) (T : Triangulation n) : Record :=
  (positions s).filter fun i =>
    ∃ hn : 4 ≤ n, earChord n hn (cyclicShift i a) ∈ T.val

def countAt (s r : ℕ) (S : Record) : ℕ :=
  (univ.filter fun T : Triangulation (r+1) => tips s 0 T = S).card

def u (s : ℕ) (S : Record) : ℤ := countAt s s S
def w (s : ℕ) (S : Record) : ℤ := countAt s (s+1) S

def p (s i : ℕ) : ℤ := if i = 1 ∨ i + 1 = s then 3 else 4
def mass (s : ℕ) (S : Record) : ℤ := ∑ i ∈ S, p s i
def total (s : ℕ) := mass s (positions s)
def excess (s : ℕ) (S : Record) := total s * u s S - mass s S * w s S

theorem mem_positions {i : ℕ} : i ∈ positions s ↔ 1 ≤ i ∧ i < s :=
  mem_Ico

theorem mem_records {S : Record} : S ∈ records s ↔ S ⊆ positions s ∧ Stable S := by
  simp [records]

theorem insert_stable {S : Record} {i : ℕ} (h : Stable S)
    (hne : ∀ j ∈ S, ¬ Adj i j) : Stable (insert i S) := by
  intro j hj hj'
  rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hj' with he | hj'
  · omega
  · exact hne _ hj' (Or.inl rfl)
  · exact hne _ hj (Or.inr he)
  · exact h _ hj hj'

theorem moves_iff {S : Record} {i : ℕ} (hs : Stable S) :
    i ∈ moves s S ↔ i ∈ positions s ∧ i ∉ S ∧ ∀ j ∈ S, ¬ Adj i j := by
  simp only [moves, mem_filter]
  constructor
  · rintro ⟨hi, hni, ht⟩
    refine ⟨hi, hni, fun j hj h => ?_⟩
    rcases h with he | he
    · exact ht i (mem_insert_self _ _) (he ▸ mem_insert_of_mem hj)
    · exact ht j (mem_insert_of_mem hj) (he.symm ▸ mem_insert_self _ _)
  · rintro ⟨hi, hni, hne⟩
    exact ⟨hi, hni, insert_stable hs hne⟩

theorem move_record {S : Record} {i : ℕ} (hS : S ∈ records s) (hi : i ∈ moves s S) :
    insert i S ∈ records s := by
  obtain ⟨hi, _, ht⟩ := mem_filter.mp hi
  exact mem_records.mpr ⟨insert_subset_iff.mpr ⟨hi, (mem_records.mp hS).1⟩, ht⟩

theorem erase_move {S : Record} {i : ℕ} (hS : S ∈ records s) (hi : i ∈ S) :
    S.erase i ∈ records s ∧ i ∈ moves s (S.erase i) := by
  obtain ⟨hpos, hstab⟩ := mem_records.mp hS
  exact ⟨mem_records.mpr
    ⟨(erase_subset _ _).trans hpos, fun j hj hj' =>
      hstab j (mem_of_mem_erase hj) (mem_of_mem_erase hj')⟩,
    mem_filter.mpr ⟨hpos hi, notMem_erase _ _, by simpa only [insert_erase hi] using hstab⟩⟩

private theorem p_eq_sub (s i : ℕ) :
    p s i = 4 - (if i = 1 ∨ i+1 = s then 1 else 0) := by
  unfold p
  split_ifs <;> decide

private theorem endpoints_filter (hs : 3 ≤ s) :
    (positions s).filter (fun i => i = 1 ∨ i+1 = s) = {1, s-1} := by
  ext i
  simp only [mem_filter, mem_positions, mem_insert, mem_singleton]
  omega

theorem total_eq (hs : 3 ≤ s) : total s = 4 * (s : ℤ) - 6 := by
  simp only [total, mass, p_eq_sub, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_filter]
  rw [endpoints_filter hs, card_pair (by omega),
    positions, Nat.card_Ico]
  simp only [Nat.cast_ofNat, mul_one]
  omega

private theorem offset_ear_vals {sides : ℕ} (hn : 4 ≤ sides)
    {i : ℕ} (hi : 1 ≤ i) (hj : i+1 < sides) :
    (earChord sides hn (cyclicShift i (⟨0, by omega⟩ : Fin sides))).lo.val = i-1 ∧
    (earChord sides hn (cyclicShift i (⟨0, by omega⟩ : Fin sides))).hi.val = i+1 := by
  have hv : (cyclicShift i (⟨0, by omega⟩ : Fin sides)).val = i := by
    rw [cyclicShift_val]
    exact (by simpa only [zero_add] using Nat.mod_eq_of_lt (by omega : i < sides))
  simpa only [hv] using earChord_interior_vals hn (cyclicShift i (⟨0, by omega⟩ : Fin sides))
    (hv.symm ▸ hi) (hv.symm ▸ hj)

private theorem offset_ears_cross_iff {sides : ℕ} (hn : 4 ≤ sides)
    {i j : ℕ} (hi : 1 ≤ i) (hi' : i+1 < sides) (hj : 1 ≤ j) (hj' : j+1 < sides) :
    ChordsCross (earChord sides hn (cyclicShift i (⟨0, by omega⟩ : Fin sides)))
      (earChord sides hn (cyclicShift j (⟨0, by omega⟩ : Fin sides))) ↔ Adj i j := by
  unfold ChordsCross Adj
  have ⟨hlo, hhi⟩ := offset_ear_vals hn hi hi'
  have ⟨hlo', hhi'⟩ := offset_ear_vals hn hj hj'
  change (_ < _ ∧ _ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _ ∧ _ < _) ↔ _
  simp only [hlo, hhi, hlo', hhi']
  omega

theorem tips_mem {sides : ℕ} (hn : 4 ≤ sides) (h : s < sides) (a : Fin sides)
    (T : Triangulation sides) : tips s a T ∈ records s := by
  refine mem_records.mpr ⟨filter_subset _ _, ?_⟩
  intro i hi hj
  obtain ⟨hi, hni, hTi⟩ := mem_filter.mp hi
  obtain ⟨hj, hnj, hTj⟩ := mem_filter.mp hj
  have hx := mem_positions.mp hi
  have hy := mem_positions.mp hj
  have hcross := (offset_ears_cross_iff hn hx.1 (by omega) hy.1 (by omega)).mpr (Or.inl rfl)
  have eq (k : ℕ) : rotateVertex sides a.val (cyclicShift k (⟨0, by omega⟩ : Fin sides)) = cyclicShift k a := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, zero_add]
    rw [Nat.mod_add_mod, Nat.add_comm]
  have hcross' := (chordsCross_rotateChord_iff sides a.val _ _).mpr hcross
  rw [rotateChord_earChord, rotateChord_earChord, eq, eq] at hcross'
  exact T.property.2 _ hTi _ hTj hcross'

private theorem countAt_upper {r : ℕ} (hs : 3 ≤ s) (hr : s ≤ r) {D : Record}
    (hD : D ∈ records s) :
    ∑ S ∈ (records s).filter (D ⊆ ·), countAt s r S = catalan (r-1-D.card) := by
  let ear := fun i : ℕ => earChord (r+1) (by omega) (cyclicShift i (0 : Fin (r+1)))
  obtain ⟨hpos, hstab⟩ := mem_records.mp hD
  have hvals (i : ℕ) (hi : i ∈ D) :
      (ear i).lo.val = i-1 ∧ (ear i).hi.val = i+1 := by
    obtain ⟨hl, hlt⟩ := mem_positions.mp (hpos hi)
    exact offset_ear_vals _ hl (by omega)
  have hcard : (D.image ear).card = D.card :=
    card_image_of_injOn fun i hi j hj eq => by
      have hp := congrArg (fun c : Chord (r+1) => c.hi.val) eq
      rw [(hvals i hi).2, (hvals j hj).2] at hp
      omega
  have hears : D.image ear ⊆ allEars (r+1) (by omega) := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact earChord_mem_allEars _ _ _
  have hnc : ∀ c ∈ D.image ear, ∀ d ∈ D.image ear, ¬ ChordsCross c d := by
    intro c hc d hd hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    obtain ⟨hil, hir⟩ := mem_positions.mp (hpos hi)
    obtain ⟨hjl, hjr⟩ := mem_positions.mp (hpos hj)
    have ha := (offset_ears_cross_iff (by omega : 4 ≤ r+1) hil (by omega)
      hjl (by omega)).mp hx
    rcases ha with he | he
    · exact hstab i hi (he.symm ▸ hj)
    · exact hstab j hj (he.symm ▸ hi)
  have hmem (T : Triangulation (r+1)) :
      tips s 0 T ∈ (records s).filter (D ⊆ ·) ↔ D.image ear ⊆ T.val := by
    rw [mem_filter]
    constructor
    · rintro ⟨_, ht⟩ c hc
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      obtain ⟨_, _, hm⟩ := mem_filter.mp (ht hi)
      exact hm
    · intro ht
      refine ⟨tips_mem (by omega) (by omega) _ _, ?_⟩
      intro i hi
      exact mem_filter.mpr ⟨hpos hi, by omega, ht (mem_image_of_mem ear hi)⟩
  simp only [countAt, sum_card_fiberwise_eq_card_filter]
  simp_rw [hmem]
  rw [card_triangulations_superset_noncrossing _ _ _ hears hnc, hcard, polyTriangCount]
  exact congrArg catalan (by omega)

theorem prescribed (hs : 3 ≤ s) {D : Record} (hD : D ∈ records s) :
    (∑ S ∈ (records s).filter (D ⊆ ·), u s S) = (catalan (s-1-D.card) : ℤ) ∧
    (∑ S ∈ (records s).filter (D ⊆ ·), w s S) = (catalan (s-D.card) : ℤ) := by
  constructor
  · unfold u
    exact_mod_cast (countAt_upper hs (Nat.le_refl s) hD)
  · unfold w
    have h := countAt_upper hs (show s ≤ s+1 by omega) hD
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h

theorem u_pos_nonempty (hs : 3 ≤ s) {S : Record} (h : 0 < u s S) : S.Nonempty := by
  unfold u at h
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < countAt s s S by exact_mod_cast h)
  have heq := (mem_filter.mp hT).2
  obtain ⟨v, hv, hv', hmem⟩ := exists_interior_ear (s+1) (by omega) T
  refine ⟨v.val, heq ▸ (mem_filter.mpr ⟨mem_positions.mpr ⟨hv, by omega⟩, by omega, ?_⟩ :
    v.val ∈ tips s 0 T)⟩
  have hval : cyclicShift v.val (0 : Fin (s+1)) = v := by
    apply Fin.ext
    simp [cyclicShift_val, Nat.mod_eq_of_lt v.isLt]
  simpa only [hval, mem_triangulation_iff] using hmem

def exits (s : ℕ) (M : Finset Record) (S : Record) :=
  (moves s S).filter fun i => insert i S ∉ M

/-- Lemma 1.9 multiplied by 3, with the first term moved to the left. -/
def PathBound (s : ℕ) : Prop :=
  ∀ M : Finset Record, M ⊆ records s →
    3 * (∑ S ∈ M, excess s S) ≤ 
      (if s ≤ 12 then 6 else 8) * ∑ S ∈ M, ∑ _i ∈ exits s M S, w s S

/-! ## §3. Cancellation of opposite exchanges -/

def force (S : Record) (i : ℕ) : Record :=
  insert i (S.filter fun j => ¬ Adj i j)

private theorem stable_subset {A B : Record} (hB : Stable B) (h : A ⊆ B) :
    Stable A := fun i hi hj => hB i (h hi) (h hj)

private theorem stable_not_adj {S : Record} (hS : Stable S) {i j : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) : ¬ Adj i j := by
  rintro (h | h)
  · exact hS i hi (h.symm ▸ hj)
  · exact hS j hj (h.symm ▸ hi)

private theorem record_subset {A B : Record} (hB : B ∈ records s) (h : A ⊆ B) :
    A ∈ records s :=
  mem_records.mpr ⟨h.trans (mem_records.mp hB).1, stable_subset (mem_records.mp hB).2 h⟩

/-- Equality of all sums over supersets determines a function on a finite collection. -/
private theorem exact_of_upper {C : Finset Record} {f g : Record → ℤ}
    (h : ∀ D ∈ C, (∑ S ∈ C.filter (D ⊆ ·), f S) = ∑ S ∈ C.filter (D ⊆ ·), g S) :
    ∀ D ∈ C, f D = g D := by
  intro D hD
  by_contra hn
  obtain ⟨T, hT, hmax⟩ := (C.filter (fun S => f S ≠ g S)).exists_max_image card
    ⟨D, mem_filter.mpr ⟨hD, hn⟩⟩
  obtain ⟨hTC, hTne⟩ := mem_filter.mp hT
  have ht : T ∈ C.filter (T ⊆ ·) := mem_filter.mpr ⟨hTC, Subset.rfl⟩
  have heq : (∑ S ∈ (C.filter (T ⊆ ·)).erase T, f S) =
      ∑ S ∈ (C.filter (T ⊆ ·)).erase T, g S := by
    apply sum_congr rfl
    intro S hS
    obtain ⟨hne, hS⟩ := mem_erase.mp hS
    obtain ⟨hSC, hsub⟩ := mem_filter.mp hS
    by_contra hne'
    exact (not_le_of_gt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)))
      (hmax S (mem_filter.mpr ⟨hSC, hne'⟩))
  have hf := sum_erase_add (C.filter (T ⊆ ·)) f ht
  have hg := sum_erase_add (C.filter (T ⊆ ·)) g ht
  have hu := h T hTC
  omega

private theorem force_record {i : ℕ} (hi : i ∈ positions s) {S : Record} (hS : S ∈ records s) :
    force S i ∈ records s := by
  obtain ⟨hsp, hst⟩ := mem_records.mp hS
  exact mem_records.mpr ⟨insert_subset_iff.mpr ⟨hi, (filter_subset _ _).trans hsp⟩,
    insert_stable (stable_subset hst (filter_subset _ _)) fun j hj => (mem_filter.mp hj).2⟩

private theorem subset_force_iff {D S : Record} {i : ℕ} (hD : Stable D) (hi : i ∈ D) :
    D ⊆ force S i ↔ D.erase i ⊆ S := by
  constructor
  · intro h j hj
    rcases mem_insert.mp (h (mem_of_mem_erase hj)) with he | hs
    · exact ((mem_erase.mp hj).1 he).elim
    · exact (mem_filter.mp hs).1
  · intro h j hj
    by_cases he : j = i
    · subst j
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨h (mem_erase.mpr ⟨he, hj⟩), stable_not_adj hD hi hj⟩)

theorem forcing (hs : 3 ≤ s) {T : Record} (hT : T ∈ records s)
    {i : ℕ} (hi : i ∈ T) :
    ∑ S ∈ (records s).filter (fun S => force S i = T), u s S = w s T := by
  let C := (records s).filter (i ∈ ·)
  have hi' := (mem_records.mp hT).1 hi
  apply exact_of_upper (C := C) (g := w s) _ T (mem_filter.mpr ⟨hT, hi⟩)
  intro D hD
  obtain ⟨hD, hiD⟩ := mem_filter.mp hD
  change (∑ A ∈ C.filter (D ⊆ ·),
    ∑ S ∈ (records s).filter (fun S => force S i = A), u s S) = _
  rw [sum_fiberwise_eq_sum_filter]
  have leftEq : ((records s).filter (fun S => force S i ∈ C.filter (D ⊆ ·))) =
      (records s).filter (D.erase i ⊆ ·) := by
    apply filter_congr
    intro S hS
    simp [C, force_record hi' hS,
      show i ∈ force S i from mem_insert_self _ _,
      subset_force_iff (mem_records.mp hD).2 hiD]
  have rightEq : C.filter (D ⊆ ·) = (records s).filter (D ⊆ ·) := by
    ext S
    simp only [C, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hiD⟩, h.2⟩⟩
  rw [leftEq, rightEq, (prescribed hs (erase_move hD hiD).1).1, (prescribed hs hD).2,
    card_erase_of_mem hiD]
  have := card_pos.mpr ⟨i, hiD⟩
  congr 2
  omega

def outside (S : Record) (i j : ℕ) : Record :=
  S.filter fun k => k ≠ i ∧ k ≠ j ∧ ¬ Adj i k ∧ ¬ Adj j k

private theorem outside_record {S : Record} (hS : S ∈ records s) (i j : ℕ) :
    outside S i j ∈ records s := record_subset hS (filter_subset _ _)

private theorem outside_self {S : Record} {i j : ℕ} : outside (outside S i j) i j = outside S i j := by
  simp [outside]

private theorem outside_symm {S : Record} {i j : ℕ} : outside S i j = outside S j i := by
  ext k
  simp only [outside, mem_filter]
  tauto

private theorem sum_at_outside_upper (hs : 3 ≤ s) {i j : ℕ} (hi : i ∈ positions s)
    {D : Record} (hD : D ∈ records s) (hfix : outside D i j = D) :
    (∑ U ∈ ((records s).filter (i ∈ ·)).filter (fun S => D ⊆ outside S i j), u s U) =
      (catalan (s-2-D.card) : ℤ) := by
  have hout {k : ℕ} (hk : k ∈ D) : k ≠ i ∧ k ≠ j ∧ ¬ Adj i k ∧ ¬ Adj j k :=
    (mem_filter.mp (hfix.symm ▸ hk : k ∈ outside D i j)).2
  have hni : i ∉ D := fun h => (hout h).1 rfl
  have hrec : insert i D ∈ records s := move_record hD (moves_iff (mem_records.mp hD).2 |>.mpr
    ⟨hi, hni, fun k hk => (hout hk).2.2.1⟩)
  have heq : ((records s).filter (i ∈ ·)).filter (fun S => D ⊆ outside S i j) =
      (records s).filter (insert i D ⊆ ·) := by
    ext S
    simp only [mem_filter, insert_subset_iff]
    constructor
    · rintro ⟨⟨hS, hiS⟩, hsub⟩
      exact ⟨hS, hiS, hsub.trans (filter_subset _ _)⟩
    · rintro ⟨hS, hiS, hsub⟩
      exact ⟨⟨hS, hiS⟩, fun k hk => mem_filter.mpr ⟨hsub hk, hout hk⟩⟩
  rw [heq, (prescribed hs hrec).1, card_insert_of_notMem hni]
  congr 2
  omega

theorem swap_counts (hs : 3 ≤ s) {i j : ℕ} (hi : i ∈ positions s)
    (hj : j ∈ positions s) (_hij : Adj i j) (D : Record) :
    (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ i ∈ S), u s S) =
    (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ j ∈ S), u s S) := by
  let C := (records s).filter (fun U => outside U i j = U)
  change (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ i ∈ S), u s S) = _
  have hone (k : ℕ) : ((records s).filter (fun S => outside S i j = D ∧ k ∈ S)) =
      ((records s).filter (k ∈ ·)).filter (fun S => outside S i j = D) := by
    ext S
    simp only [mem_filter]
    tauto
  rw [hone i, hone j]
  by_cases hD : D ∈ C
  · apply exact_of_upper (C := C) _ D hD
    intro U hU
    obtain ⟨hU, hfix⟩ := mem_filter.mp hU
    rw [sum_fiberwise_eq_sum_filter, sum_fiberwise_eq_sum_filter]
    simp only [C, filter_filter, mem_filter]
    have haux (k : ℕ) :
        ((records s).filter fun S => k ∈ S ∧
          outside S i j ∈ records s ∧ outside (outside S i j) i j = outside S i j ∧
            U ⊆ outside S i j) =
        ((records s).filter (k ∈ ·)).filter (fun S => U ⊆ outside S i j) := by
      simp only [filter_filter]
      apply filter_congr
      intro S hS
      simp [outside_record hS, outside_self]
    rw [haux i, haux j, sum_at_outside_upper hs hi hU hfix]
    rw [outside_symm (i := i) (j := j)] at hfix
    simp_rw [outside_symm (i := i) (j := j)]
    exact (sum_at_outside_upper hs hj hU hfix).symm
  · have hempty (k : ℕ) : (((records s).filter (k ∈ ·)).filter
        (fun S => outside S i j = D)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hS, he⟩ := mem_filter.mp hS
      exact hD (he ▸ mem_filter.mpr
        ⟨outside_record (mem_filter.mp hS).1 i j, outside_self⟩)
    simp only [hempty, sum_empty]

def V (s : ℕ) (S : Record) (i : ℕ) : ℤ :=
  if i ∈ moves s S then u s (insert i S) else 0

def X (s : ℕ) (S : Record) (i : ℕ) : ℤ :=
  p s i * u s S + ∑ j ∈ (positions s).filter (Adj i),
    ((p s i - 2) * V s S j - (p s j - 2) * V s S i)

/-- Compute the imbalance by summing over the maps that force a single position. -/
theorem force_departures (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ S ∈ records s, excess s S * h S) =
      ∑ i ∈ positions s, ∑ S ∈ records s, p s i * u s S * (h S - h (force S i)) := by
  have harr (i : ℕ) (hi : i ∈ positions s) :
      (∑ S ∈ records s, u s S * h (force S i)) =
        ∑ T ∈ (records s).filter (i ∈ ·), w s T * h T := by
    have hf (S : Record) (hS : S ∈ records s) :
        force S i ∈ (records s).filter (i ∈ ·) :=
      mem_filter.mpr ⟨force_record hi hS, mem_insert_self _ _⟩
    rw [← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro T hT
    rw [← forcing hs (mem_filter.mp hT).1 (mem_filter.mp hT).2, Finset.sum_mul]
    apply sum_congr rfl
    intro S hS
    rw [(mem_filter.mp hS).2]
  have hmiddle : (∑ i ∈ positions s, p s i * (∑ T ∈ (records s).filter (i ∈ ·), w s T*h T)) =
      ∑ T ∈ records s, mass s T * w s T * h T := by
    simp only [Finset.mul_sum, sum_filter, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro T hT
    simp only [mass, Finset.sum_mul, ← sum_filter, mul_assoc]
    have ht : (positions s).filter (· ∈ T) = T := by
      ext i
      exact ⟨fun hi => (mem_filter.mp hi).2, fun hi =>
        mem_filter.mpr ⟨(mem_records.mp hT).1 hi, hi⟩⟩
    rw [ht]
  have hdep : (∑ i ∈ positions s, ∑ S ∈ records s, p s i * u s S * h S) =
      ∑ S ∈ records s, total s * u s S * h S := by
    rw [sum_comm]
    simp only [total, mass, Finset.sum_mul]
  have hin : (∑ i ∈ positions s, ∑ S ∈ records s, p s i * u s S * h (force S i)) =
      ∑ S ∈ records s, mass s S * w s S * h S := by
    rw [← hmiddle]
    apply sum_congr rfl
    intro i hi
    simp only [Finset.mul_sum, ← harr i hi, mul_assoc]
  simp only [excess, sub_mul, sum_sub_distrib, mul_sub, hdep, hin]

private theorem swap_weighted (hs : 3 ≤ s) {i j : ℕ} (hi : i ∈ positions s)
    (hj : j ∈ positions s) (hij : Adj i j) (g : Record → ℤ) :
    (∑ S ∈ (records s).filter (i ∈ ·), u s S * g (outside S i j)) =
      ∑ S ∈ (records s).filter (j ∈ ·), u s S * g (outside S i j) := by
  have hf (k : ℕ) : ∀ S ∈ (records s).filter (k ∈ ·), outside S i j ∈ records s :=
    fun S hS => outside_record (mem_filter.mp hS).1 i j
  rw [← sum_fiberwise_of_maps_to (hf i), ← sum_fiberwise_of_maps_to (hf j)]
  apply sum_congr rfl
  intro D hD
  have hsubs (k : ℕ) : (((records s).filter (k ∈ ·)).filter (fun S => outside S i j = D)) =
      (records s).filter (fun S => outside S i j = D ∧ k ∈ S) := by
    ext S; simp only [mem_filter]; tauto
  have hsum (k : ℕ) :
      (∑ S ∈ ((records s).filter (k ∈ ·)).filter (fun S => outside S i j = D),
        u s S * g (outside S i j)) =
      (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ k ∈ S), u s S)*g D := by
    rw [← hsubs, Finset.sum_mul]
    exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
  rw [hsum i, hsum j, swap_counts hs hi hj hij D]

/-- All ordered pairs in the support of the random choice. -/
def choices (s : ℕ) : Finset (ℕ × ℕ) :=
  ((positions s) ×ˢ (positions s)).filter fun ij => Adj ij.1 ij.2

private theorem mem_choices {ij : ℕ × ℕ} :
    ij ∈ choices s ↔ ij.1 ∈ positions s ∧ ij.2 ∈ positions s ∧ Adj ij.1 ij.2 := by
  simp only [choices, mem_filter, mem_product]
  tauto

private theorem neighbors (s i : ℕ) :
    (positions s).filter (Adj i) = ({i-1, i+1} : Record) ∩ positions s := by
  ext j
  simp only [mem_filter, mem_inter, mem_insert, mem_singleton, mem_positions, Adj]
  omega

private theorem sum_first_choice {i : ℕ} (hi : i ∈ positions s) (f : ℕ × ℕ → ℤ) :
    (∑ ij ∈ (choices s).filter (fun ij => ij.1 = i), f ij) =
      ∑ j ∈ (positions s).filter (Adj i), f (i,j) := by
  refine sum_nbij' Prod.snd (fun j => (i,j)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    have hh := mem_filter.mp hab
    rcases hh.2 with rfl
    exact mem_filter.mpr ⟨(mem_choices.mp hh.1).2.1, (mem_choices.mp hh.1).2.2⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_choices.mpr ⟨hi, mem_filter.mp hj⟩, rfl⟩
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl
  · intro j hj; rfl
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl

/-- Opposite exchanges have zero total contribution for any function on records. -/
theorem swaps_cancel (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ ij ∈ choices s, ∑ S ∈ (records s).filter (ij.2 ∈ ·),
      2 * u s S * (h (insert ij.2 (outside S ij.1 ij.2)) -
                   h (insert ij.1 (outside S ij.1 ij.2)))) = 0 := by
  let f := fun ij : ℕ × ℕ => ∑ S ∈ (records s).filter (ij.2 ∈ ·),
    2 * u s S * (h (insert ij.2 (outside S ij.1 ij.2)) -
                 h (insert ij.1 (outside S ij.1 ij.2)))
  have hswap (ij : ℕ × ℕ) (hi : ij ∈ choices s) : ij.swap ∈ choices s := by
    obtain ⟨hi, hj, ha⟩ := mem_choices.mp hi
    exact mem_choices.mpr ⟨hj, hi, ha.symm⟩
  have hf (ij : ℕ × ℕ) (hi : ij ∈ choices s) : f ij = -f ij.swap := by
    obtain ⟨hi, hj, ha⟩ := mem_choices.mp hi
    dsimp [f]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← swap_weighted hs hi hj ha (fun U => h (insert ij.2 U) - h (insert ij.1 U))]
    rw [← mul_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro S hS
    rw [outside_symm (i := ij.2) (j := ij.1)]
    ring
  have hsum : ∑ ij ∈ choices s, f ij = ∑ ij ∈ choices s, -f ij :=
    sum_nbij' Prod.swap Prod.swap hswap hswap (fun _ _ => rfl) (fun _ _ => rfl) hf
  rw [sum_neg_distrib] at hsum
  change (∑ ij ∈ choices s, f ij) = 0
  omega

private theorem sum_insert_as_erase (f : Record → ℕ → ℤ) :
    (∑ S ∈ records s, ∑ i ∈ moves s S, f S i) =
      ∑ T ∈ records s, ∑ i ∈ T, f (T.erase i) i := by
  simp only [sum_sigma']
  refine sum_nbij' (fun a => ⟨insert a.2 a.1, a.2⟩) (fun b => ⟨b.1.erase b.2, b.2⟩)
    (fun a ha => ?_) (fun b hb => ?_) (fun a ha => ?_) (fun b hb => ?_) (fun a ha => ?_)
  · obtain ⟨hS, hi⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr ⟨move_record hS hi, mem_insert_self _ _⟩
  · exact mem_sigma.mpr (erase_move (mem_sigma.mp hb).1 (mem_sigma.mp hb).2)
  · simp [erase_insert (mem_filter.mp (mem_sigma.mp ha).2).2.1]
  · simp [insert_erase (mem_sigma.mp hb).2]
  · rw [erase_insert (mem_filter.mp (mem_sigma.mp ha).2).2.1]

private def blockers (S : Record) (i : ℕ) : Record := S.filter (Adj i)

private def edgeDifference (h : Record → ℤ) (S : Record) (i : ℕ) : ℤ :=
  h S - h (insert i S)

private theorem blockers_cases {i : ℕ} (hi : 1 ≤ i) (S : Record) :
    blockers S i = ∅ ∨ (∃ j, blockers S i = {j}) ∨ blockers S i = {i-1,i+1} := by
  have hN : blockers S i = ({i-1,i+1} : Record) ∩ S := by
    ext j
    have hAdj : Adj i j ↔ j = i-1 ∨ j = i+1 := by unfold Adj; omega
    simp only [blockers, mem_filter, mem_inter, mem_insert, mem_singleton, hAdj, and_comm]
  rw [hN]
  by_cases hl : i-1 ∈ S <;> by_cases hr : i+1 ∈ S
  · right; right
    exact inter_eq_left.mpr (insert_subset_iff.mpr ⟨hl, singleton_subset_iff.mpr hr⟩)
  · right; left
    exact ⟨i-1, by ext j; simp [hl,hr]⟩
  · right; left
    exact ⟨i+1, by ext j; simp [hl,hr]⟩
  · left
    ext j
    simp [hl,hr]

private theorem outside_eq_sdiff {S : Record} {i j : ℕ}
    (hS : Stable S) (hj : j ∈ blockers S i) :
    outside S i j = S \ blockers S i := by
  obtain ⟨hjS, hij⟩ := mem_filter.mp hj
  ext k
  simp only [outside, blockers, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hk, _, _, ha, _⟩
    exact ⟨hk, fun hh => ha hh.2⟩
  · rintro ⟨hk, hh⟩
    exact ⟨hk, fun he => (stable_not_adj hS hjS hk) (he ▸ hij.symm),
      fun he => hh ⟨hk, he ▸ hij⟩, fun ha => hh ⟨hk, ha⟩, stable_not_adj hS hjS hk⟩

private theorem force_eq_insert_sdiff (S : Record) (i : ℕ) :
    force S i = insert i (S \ blockers S i) := by
  unfold force
  congr 1
  ext j
  simp only [blockers, mem_filter, mem_sdiff]
  tauto

private theorem move_iff_clear {s i : ℕ} {S : Record} (hi : i ∈ positions s)
    (hS : Stable S) : i ∈ moves s S ↔ i ∉ S ∧ blockers S i = ∅ := by
  rw [moves_iff hS, and_iff_right hi, eq_empty_iff_forall_notMem]
  simp only [blockers, mem_filter, not_and]

/-- Split the change in a record into insertion, erasure, and exchange terms. -/
private theorem force_route {i : ℕ} {S : Record} (hS : S ∈ records s) (hi : i ∈ positions s)
    (h : Record → ℤ) :
    p s i * (h S - h (force S i)) =
      (if i ∈ moves s S then p s i * edgeDifference h S i else 0) +
      ∑ j ∈ blockers S i,
        ((p s i - 2) * (h S - h (S.erase j)) +
         (if i ∈ moves s (S.erase j) then (p s i - 2) * edgeDifference h (S.erase j) i else 0) +
         2 * (h (insert j (outside S i j)) - h (insert i (outside S i j)))) := by
  obtain ⟨hpos, hst⟩ := mem_records.mp hS
  have he (j : ℕ) (hj : j ∈ blockers S i) := outside_eq_sdiff hst hj
  rcases blockers_cases (mem_positions.mp hi).1 S with hh | ⟨j, hh⟩ | hh
  · rw [force_eq_insert_sdiff]
    by_cases hm : i ∈ S
    · have hn : i ∉ moves s S := fun hm' => ((move_iff_clear hi hst).mp hm').1 hm
      simp [hh, hn, insert_eq_of_mem hm]
    · have hm' := (move_iff_clear hi hst).mpr ⟨hm, hh⟩
      simp [hh, hm', edgeDifference]
  · have hj : j ∈ blockers S i := hh.symm ▸ mem_singleton_self _
    obtain ⟨hjS, hji⟩ := mem_filter.mp hj
    have hni := fun hm => stable_not_adj hst hm hjS hji
    have hclear : blockers (S.erase j) i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk', hka⟩ := mem_filter.mp hk
      have hn : k ∈ blockers S i := mem_filter.mpr ⟨mem_of_mem_erase hk', hka⟩
      exact (mem_erase.mp hk').1 (mem_singleton.mp (hh ▸ hn))
    have hmi : i ∈ moves s (S.erase j) := (move_iff_clear hi
      (stable_subset hst (erase_subset _ _))).mpr ⟨fun hm => hni (mem_of_mem_erase hm), hclear⟩
    have hmi' : i ∉ moves s S := fun hm => by
      have hs' := ((move_iff_clear hi hst).mp hm).2
      exact notMem_empty j (hs' ▸ hj)
    rw [force_eq_insert_sdiff, hh, sum_singleton, he j hj]
    simp only [hh, sdiff_singleton_eq_erase, insert_erase hjS,
      ite_eq_right hmi', ite_eq_left hmi, edgeDifference, zero_add]
    ring
  · have hj : i-1 ∈ blockers S i := hh.symm ▸ mem_insert_self _ _
    have hk : i+1 ∈ blockers S i := hh.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨hjS, hji⟩ := mem_filter.mp hj
    obtain ⟨hkS, hki⟩ := mem_filter.mp hk
    have hjk : i-1 ≠ i+1 := by omega
    have hp : p s i = 4 := by
      have hj' := mem_positions.mp (hpos hjS)
      have hk' := mem_positions.mp (hpos hkS)
      unfold p
      rw [ite_eq_right (by omega)]
    have hmi' : i ∉ moves s S := fun hm => (notMem_empty (i-1))
      (((move_iff_clear hi hst).mp hm).2 ▸ hj)
    have hmj : i ∉ moves s (S.erase (i-1)) := fun hm =>
      (moves_iff (stable_subset hst (erase_subset _ _))).mp hm |>.2.2 _
        (mem_erase.mpr ⟨Ne.symm hjk,hkS⟩) hki
    have hmk : i ∉ moves s (S.erase (i+1)) := fun hm =>
      (moves_iff (stable_subset hst (erase_subset _ _))).mp hm |>.2.2 _
        (mem_erase.mpr ⟨hjk,hjS⟩) hji
    have hrj : insert (i-1) (S \ blockers S i) = S.erase (i+1) := by
      ext x
      rw [hh]
      simp only [mem_insert, mem_sdiff, mem_singleton, mem_erase]
      by_cases hx : x = i-1
      · simp [hx,hjk,hjS]
      · simp [hx, and_comm]
    have hrk : insert (i+1) (S \ blockers S i) = S.erase (i-1) := by
      ext x
      rw [hh]
      simp only [mem_insert, mem_sdiff, mem_singleton, mem_erase]
      by_cases hx : x = i+1
      · simp [hx,Ne.symm hjk,hkS]
      · simp [hx, and_comm]
    rw [force_eq_insert_sdiff, hp, ite_eq_right hmi']
    conv_rhs => rw [hh, sum_pair hjk]
    rw [he _ hj, he _ hk, hrj, hrk, ite_eq_right hmj, ite_eq_right hmk]
    ring

private theorem sum_blockers (f : ℕ → Record → ℕ → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, f i S j) =
      ∑ S ∈ records s, ∑ j ∈ S, ∑ i ∈ (positions s).filter (Adj j), f i S j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  simp only [blockers, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    by_cases ha : Adj i j
    · simp [ha,ha.symm]
    · have ha' : ¬ Adj j i := fun hb => ha hb.symm
      simp [ha,ha']

private theorem sum_exchange (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i,
      2*u s S*(h (insert j (outside S i j)) - h (insert i (outside S i j)))) = 0 := by
  let f := fun i S j => 2*u s S*(h (insert j (outside S i j)) - h (insert i (outside S i j)))
  have he : (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, f i S j) =
      ∑ i ∈ positions s, ∑ j ∈ (positions s).filter (Adj i),
        ∑ S ∈ (records s).filter (j ∈ ·), f i S j := by
    apply sum_congr rfl
    intro i hi
    have hb (S : Record) (hS : S ∈ records s) :
        blockers S i = ((positions s).filter (Adj i)).filter (· ∈ S) := by
      ext j
      simp only [blockers, mem_filter]
      have hsub := (mem_records.mp hS).1
      exact ⟨fun h => ⟨⟨hsub h.1, h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    calc
      _ = ∑ S ∈ records s, ∑ j ∈ (positions s).filter (Adj i),
          if j ∈ S then f i S j else 0 := by
        apply sum_congr rfl
        intro S hS
        rw [hb S hS, sum_filter]
      _ = _ := by rw [sum_comm]; simp only [sum_filter]
  rw [he]
  calc
    _ = ∑ i ∈ positions s, ∑ ij ∈ (choices s).filter (fun ij => ij.1 = i),
        ∑ S ∈ (records s).filter (ij.2 ∈ ·), f ij.1 S ij.2 := by
      exact sum_congr rfl fun i hi =>
        (sum_first_choice hi (fun ij => ∑ S ∈ (records s).filter (ij.2 ∈ ·), f ij.1 S ij.2)).symm
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (fun ij hij => (mem_choices.mp hij).1)]
      exact swaps_cancel hs h


private theorem sum_erase_as_insert (f : Record → ℕ → ℤ) :
    (∑ S ∈ records s, ∑ j ∈ S, f S j) =
      ∑ S ∈ records s, ∑ j ∈ moves s S, f (insert j S) j := by
  rw [sum_insert_as_erase]
  exact sum_congr rfl fun S _ => sum_congr rfl fun j hj => by rw [insert_erase hj]

private def erasureTerm (s : ℕ) (h : Record → ℤ) (i : ℕ) (S : Record) (j : ℕ) :=
  (p s i-2) * u s S * (h S - h (S.erase j))

private def insertionTerm (s : ℕ) (h : Record → ℤ) (i : ℕ) (S : Record) (j : ℕ) :=
  if i ∈ moves s (S.erase j) then (p s i-2) * u s S * edgeDifference h (S.erase j) i else 0

private theorem sum_erasure (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, erasureTerm s h i S j) =
      -(∑ S ∈ records s, ∑ j ∈ moves s S, ∑ i ∈ (positions s).filter (Adj j),
        (p s i-2) * V s S j * edgeDifference h S j) := by
  rw [sum_blockers, sum_erase_as_insert]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  simp only [erasureTerm, V, edgeDifference, ite_eq_left hj,
    erase_insert (mem_filter.mp hj).2.1]
  ring

private theorem sum_mask_mem (A B : Record) (hB : B ⊆ A) (f : ℕ → ℤ) :
    (∑ x ∈ A, if x ∈ B then f x else 0) = ∑ x ∈ B, f x := by
  rw [← sum_filter]
  congr 1
  ext x
  exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨hB hx,hx⟩⟩

private theorem sum_insertion (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, insertionTerm s h i S j) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, ∑ j ∈ (positions s).filter (Adj i),
        (p s i-2) * V s S j * edgeDifference h S i := by
  rw [sum_blockers, sum_erase_as_insert]
  apply sum_congr rfl
  intro S hS
  let f := fun i j => (p s i-2) * V s S j * edgeDifference h S i
  calc
    _ = ∑ j ∈ moves s S, ∑ i ∈ moves s S, if Adj j i then f i j else 0 := by
      apply sum_congr rfl
      intro j hj
      simp only [insertionTerm, V, f, ite_eq_left hj, erase_insert (mem_filter.mp hj).2.1,
        sum_filter]
      rw [← sum_mask_mem (positions s) (moves s S) (filter_subset _ _) (fun i =>
        if Adj j i then (p s i-2)*u s (insert j S)*edgeDifference h S i else 0)]
      exact sum_congr rfl fun i _ => by
        by_cases ha : Adj j i <;> simp [ha]
    _ = ∑ i ∈ moves s S, ∑ j ∈ moves s S, if Adj i j then f i j else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        simp only [show Adj j i ↔ Adj i j from ⟨Adj.symm,Adj.symm⟩]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      apply sum_subset_zero_on_sdiff (filter_subset_filter _ (filter_subset _ _))
      · intro j hj
        have hn : j ∉ moves s S := fun hm =>
          (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hm,(mem_filter.mp (mem_sdiff.mp hj).1).2⟩)
        simp [V,hn]
      · intro j hj
        rfl

private theorem sum_direct (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s,
      if i ∈ moves s S then p s i * u s S * edgeDifference h S i else 0) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, p s i * u s S * edgeDifference h S i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  exact sum_mask_mem _ _ (filter_subset _ _) _

private theorem force_route_weighted {i : ℕ} {S : Record} (hS : S ∈ records s) (hi : i ∈ positions s)
    (h : Record → ℤ) :
    p s i * u s S * (h S - h (force S i)) =
      (if i ∈ moves s S then p s i * u s S * edgeDifference h S i else 0) +
      (∑ j ∈ blockers S i, erasureTerm s h i S j) +
      (∑ j ∈ blockers S i, insertionTerm s h i S j) +
      (∑ j ∈ blockers S i, 2*u s S*(h (insert j (outside S i j)) -
        h (insert i (outside S i j)))) := by
  have he := congrArg (fun x : ℤ => u s S * x) (force_route hS hi h)
  simp only [erasureTerm, insertionTerm, mul_add, Finset.mul_sum, sum_add_distrib, mul_ite,
    mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] at he ⊢
  omega

theorem cancellation (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ S ∈ records s, excess s S * h S) =
    ∑ S ∈ records s, ∑ i ∈ moves s S, X s S i * (h S - h (insert i S)) := by
  rw [force_departures hs h]
  have he := sum_congr rfl (fun i (hi : i ∈ positions s) =>
    sum_congr rfl (fun S (hS : S ∈ records s) => force_route_weighted hS hi h))
  rw [he]
  simp only [sum_add_distrib, sum_direct, sum_erasure, sum_insertion, sum_exchange hs h, add_zero]
  simp only [← sum_neg_distrib, ← sum_add_distrib, edgeDifference, X,
    add_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro i hi
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  ring

/-! ## §§4–5. A gap consists of the unused points a+1 through a+L+1.
Its L insertion positions are a+1 through a+L. -/

def used (S : Record) : Record := S ∪ S.image (fun i => i+1)
def IsGap (s : ℕ) (S : Record) (a L : ℕ) : Prop :=
  1 ≤ L ∧ a+L+1 ≤ s ∧
  (∀ k ∈ Icc (a+1) (a+L+1), k ∉ used S) ∧
  (a = 0 ∨ a ∈ used S) ∧ (a+L+1 = s ∨ a+L+2 ∈ used S)

/-- A common combination of rows with m steps, valid on all terminal heights. -/
def Rows (m : ℕ) (R : ℕ → ℤ) : Prop :=
  ∃ H : ℕ, ∃ c : ℕ → ℕ, ∀ j, R j = ∑ h ∈ range H, (c h : ℤ) * walk m h j

def layers (L : ℕ) (R : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ a ∈ range (min i (L+1-i)), R (L-1-2*a)

/-- The shared walk profile of a gap and all of its insertions. -/
def GapProfile (s : ℕ) (S : Record) (a L : ℕ) : Prop :=
  ∃ R : ℕ → ℤ, Rows (s-2) R ∧
    (S = ∅ → ∀ j, R j = (walk (s-2) 0 j : ℤ)) ∧
    u s S = R (L+1) ∧ ∀ i ∈ Icc 1 L, V s S (a+i) = layers L R i

def GapProfiles (s : ℕ) : Prop :=
  ∀ S ∈ records s, ∀ a L, IsGap s S a L → GapProfile s S a L

theorem walk_zero_of_far (m h j : ℕ) (hx : h > m+j) :
    walk m h j = 0 := by
  induction m generalizing j with
  | zero => simp [walk, show h ≠ j by omega]
  | succ m ih =>
    rw [walk, ih (j+1) (by omega)]
    split_ifs with hj
    · rfl
    · simpa only [zero_add] using ih (j-1) (by omega)

theorem walk_zero_of_high (m h j : ℕ) (hx : j > m+h) :
    walk m h j = 0 := by
  induction m generalizing j with
  | zero => simp [walk, show h ≠ j by omega]
  | succ m ih =>
    rw [walk, ih (j+1) (by omega), ite_eq_right (by omega : j ≠ 0), ih (j-1) (by omega)]

theorem walk_zero_of_parity (m h j : ℕ) (hx : (m+h)%2 ≠ j%2) :
    walk m h j = 0 := by
  induction m generalizing j with
  | zero => simp [walk, show h ≠ j by omega]
  | succ m ih =>
    rw [walk, ih (j+1) (by omega)]
    split_ifs with hj
    · rfl
    · simpa only [zero_add] using ih (j-1) (by omega)

private theorem walk_convolution (a b h H j : ℕ) (hH : h+a < H) :
    walk (a+b) h j = ∑ k ∈ range H, walk a h k * walk b k j := by
  induction b generalizing j with
  | zero =>
    simp only [Nat.add_zero, walk, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' _ _ _]
    split_ifs with hj
    · rfl
    · exact walk_zero_of_high _ _ _ (by have := not_lt.mp (fun e => hj (mem_range.mpr e)); omega)
  | succ b ih =>
    rw [Nat.add_succ, walk, ih]
    simp only [walk, mul_add, sum_add_distrib]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ite_false]
      rw [ih]

theorem rows_shorten {m r : ℕ} {R : ℕ → ℤ} (h : Rows m R) (hr : r ≤ m) :
    Rows r R := by
  obtain ⟨H, c, hc⟩ := h
  refine ⟨H+(m-r), fun k => ∑ h ∈ range H, c h * walk (m-r) h k, ?_⟩
  intro j
  rw [hc]
  have hconv (k : ℕ) (hk : k ∈ range H) :
      walk m k j = ∑ h ∈ range (H+(m-r)), walk (m-r) k h * walk r h j := by
    have hh := mem_range.mp hk
    rw [← walk_convolution _ _ _ _ _ (by omega : k+(m-r) < H+(m-r))]
    congr 1
    omega
  calc
    _ = ∑ k ∈ range H, ∑ h ∈ range (H+(m-r)),
        (c k : ℤ) * walk (m-r) k h * walk r h j := by
      apply sum_congr rfl
      intro k hk
      simp only [hconv k hk, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [sum_comm]; simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]

private def chooseInt (m : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (m.choose k.toNat : ℤ) else 0

private theorem chooseInt_step (m : ℕ) (k : ℤ) :
    chooseInt (m+1) k = chooseInt m (k-1) + chooseInt m k := by
  by_cases hn : k < 0
  · simp only [chooseInt, ite_eq_right (show ¬ 0 ≤ k by omega),
      ite_eq_right (show ¬ 0 ≤ k-1 by omega), add_zero]
  by_cases he : k = 0
  · subst k
    simp [chooseInt]
  have hk : k.toNat = (k-1).toNat + 1 := by omega
  simp only [chooseInt, ite_eq_left (show 0 ≤ k by omega),
    ite_eq_left (show 0 ≤ k-1 by omega)]
  rw [hk, Nat.choose_succ_succ]
  push_cast
  rfl

private theorem walk_binomial (m j : ℕ) (hp : j%2 = m%2) :
    (walk m 0 j : ℤ) = chooseInt m (((m : ℤ)-j)/2) -
      chooseInt m (((m : ℤ)-j)/2-1) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j =>
      rw [walk, ite_eq_right (Ne.symm (Nat.succ_ne_zero j))]
      unfold chooseInt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
  | succ m ih =>
    rw [walk]
    by_cases hz : j = 0
    · subst j
      simp only [ite_true, add_zero, Nat.cast_zero, sub_zero, Nat.cast_succ]
      rw [ih 1 (by omega), chooseInt_step m ((m+1 : ℤ)/2),
        chooseInt_step m ((m+1 : ℤ)/2-1)]
      have he : (m+1 : ℤ)/2-1 = ((m : ℤ)-1)/2 := by omega
      have hsym : chooseInt m ((m+1 : ℤ)/2) = chooseInt m (((m : ℤ)-1)/2) := by
        have hm : 1 ≤ m := by omega
        simp only [chooseInt, ite_eq_left (show 0 ≤ (m+1 : ℤ)/2 by omega),
          ite_eq_left (show 0 ≤ ((m : ℤ)-1)/2 by omega)]
        have ht : m - (((m : ℤ)-1)/2).toNat = ((m+1 : ℤ)/2).toNat := by omega
        rw [← ht, Nat.choose_symm (by omega)]
      simp only [Nat.cast_succ, he]
      rw [hsym]
      simp only [Nat.cast_zero, zero_add]
      omega
    · rw [ite_eq_right hz, Nat.cast_add, ih _ (by omega), ih _ (by omega)]
      simp only [Nat.cast_succ]
      let k : ℤ := ((m+1 : ℤ)-j)/2
      have hk1 : ((m : ℤ)-((j : ℤ)+1))/2 = k-1 := by dsimp [k]; omega
      have hk2 : ((m : ℤ)-(↑(j-1) : ℤ))/2 = k := by dsimp [k]; omega
      rw [hk1, hk2]
      change _ = chooseInt (m+1) k - chooseInt (m+1) (k-1)
      rw [chooseInt_step, chooseInt_step]
      omega

theorem walk_reflect (m j : ℕ) (hp : j % 2 = m % 2) (hj : j ≤ m) :
    walk m 0 j + (if (m-j)/2 = 0 then 0 else m.choose ((m-j)/2-1)) =
      m.choose ((m-j)/2) := by
  have h := walk_binomial m j hp
  have hk : (((m : ℤ)-j)/2).toNat = (m-j)/2 := by omega
  simp only [chooseInt, ite_eq_left (show 0 ≤ ((m : ℤ)-j)/2 by omega), hk] at h
  split_ifs with hz
  · have hn : ¬ 0 ≤ ((m : ℤ)-j)/2-1 := by omega
    rw [ite_eq_right hn, sub_zero] at h
    omega
  · have hn : 0 ≤ ((m : ℤ)-j)/2-1 := by omega
    have hk' : (((m : ℤ)-j)/2-1).toNat = (m-j)/2-1 := by omega
    rw [ite_eq_left hn, hk'] at h
    omega

/-- Two starting heights in the same parity class give ordered two-by-two minors. -/
private theorem walk_order (m lo hi : ℕ) (hstart : lo ≤ hi)
    {k j : ℕ} (hle : k ≤ j) (hp : k % 2 = j % 2) :
    walk m hi k * walk m lo j ≤ walk m hi j * walk m lo k := by
  induction m generalizing k j with
  | zero =>
    by_cases he : k = j
    · subst j; exact le_rfl
    simp only [walk]
    by_cases h1 : hi = k <;> by_cases h2 : lo = j <;> simp [h1, h2]
    omega
  | succ m ih =>
    by_cases he : k = j
    · subst j; exact le_rfl
    have hsep : k+2 ≤ j := by omega
    have h11 := ih (k := k+1) (j := j+1) (by omega) (by omega)
    have h12 := ih (k := k+1) (j := j-1) (by omega) (by omega)
    have hJ : j ≠ 0 := by omega
    cases k with
    | zero =>
      simp only [walk, hJ, ite_false, ite_true, add_zero, Nat.zero_add]
      simpa only [Nat.mul_add, ← Nat.add_mul] using Nat.add_le_add h11 h12
    | succ k =>
      have h21 := ih (k := k) (j := j+1) (by omega) (by omega)
      have h22 := ih (k := k) (j := j-1) (by omega) (by omega)
      simp only [walk, hJ, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
        Nat.mul_add, Nat.add_mul]
      omega

theorem tail_exchange (m h j : ℕ) (hj : 2 ≤ j) (_hp : (m+h) % 2 = j % 2) :
    walk m h (j-2) * walk m (h%2) j ≤ walk m h j * walk m (h%2) (j-2) := by
  exact walk_order m (h%2) h (Nat.mod_le _ _) (by omega) (by omega)

/-- Cross-multiplied form of the walk estimate, including m = r+1. -/
private theorem walk_ballot_mul (m j : ℕ) (hj : j ≤ m) (hp : j%2 = m%2) :
    ((m : ℤ)+1) * walk m 0 j =
      ((j : ℤ)+1) * (m+1).choose ((m-j)/2) := by
  let k := (m-j)/2
  have hk : k ≤ m := by dsimp [k]; omega
  have hk' : (j : ℤ)+1 = (m : ℤ)+1-2*k := by dsimp [k]; omega
  have hx := walk_binomial m j hp
  change (walk m 0 j : ℤ) = chooseInt m _ - chooseInt m _ at hx
  have he : ((m : ℤ)-j)/2 = k := by dsimp [k]; omega
  rw [he] at hx
  have hx' : (walk m 0 j : ℤ) = 2*chooseInt m k - chooseInt (m+1) k := by
    rw [chooseInt_step]
    linarith only [hx]
  have hy : ((m : ℤ)+1) * (m.choose k : ℤ) =
      ((m : ℤ)+1-k) * ((m+1).choose k : ℤ) := by
    have h := congrArg (fun z : ℕ => (z : ℤ)) (Nat.choose_mul_succ_eq m k)
    simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub (show k ≤ m+1 by omega), mul_comm] using h
  have hn (m : ℕ) : chooseInt m k = (m.choose k : ℤ) := by simp [chooseInt]
  rw [hn, hn] at hx'
  rw [hx', hk']
  change _ = _ * ((m+1).choose k : ℤ)
  calc
    _ = 2*(((m : ℤ)+1)*(m.choose k : ℤ)) - ((m : ℤ)+1)*((m+1).choose k : ℤ) := by ring
    _ = _ := by rw [hy]; ring

/-! ### The two counting profiles -/

namespace BlockWalk

private def dropPositions (k : ℕ) (S : Record) : Record :=
  (S.filter (k < ·)).image (· - k)

private def addPositions (k : ℕ) (S : Record) : Record := S.image (· + k)

private def leftPositions (i : ℕ) (S : Record) : Record := S.filter (· < i)

private theorem mem_dropPositions {k j : ℕ} {S : Record} :
    j ∈ dropPositions k S ↔ 1 ≤ j ∧ j+k ∈ S := by
  simp only [dropPositions,mem_image,mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hik⟩,he⟩
    exact ⟨by omega,(show i = j+k by omega) ▸ hi⟩
  · rintro ⟨hj,hi⟩
    exact ⟨j+k,⟨hi,by omega⟩,by omega⟩

private theorem mem_addPositions {k j : ℕ} {S : Record} :
    j ∈ addPositions k S ↔ k ≤ j ∧ j-k ∈ S := by
  simp only [addPositions,mem_image]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨by omega,(show i = j-k by omega) ▸ hi⟩
  · rintro ⟨hj,hi⟩
    exact ⟨j-k,hi,by omega⟩

private theorem addPositions_card (k : ℕ) (S : Record) :
    (addPositions k S).card = S.card :=
  card_image_of_injective S (fun _ _ h => Nat.add_right_cancel h)

private theorem dropPositions_record {s k : ℕ} {S : Record} (hS : S ∈ records s) :
    dropPositions k S ∈ records (s-k) := by
  obtain ⟨hpos,hstable⟩ := mem_records.mp hS
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hj,hjk⟩ := mem_dropPositions.mp hj
    have := mem_positions.mp (hpos hjk)
    exact mem_positions.mpr (by omega)
  · intro j hj hn
    have hj' := (mem_dropPositions.mp hj).2
    have hn' := (mem_dropPositions.mp hn).2
    exact hstable (j+k) hj' ((show j+1+k = j+k+1 by omega) ▸ hn')

private theorem addPositions_record {s k : ℕ} {S : Record} (hS : S ∈ records s) :
    addPositions k S ∈ records (s+k) := by
  obtain ⟨hpos,hstable⟩ := mem_records.mp hS
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hj,hjk⟩ := mem_addPositions.mp hj
    have := mem_positions.mp (hpos hjk)
    exact mem_positions.mpr (by omega)
  · intro j hj hn
    obtain ⟨hj,hjk⟩ := mem_addPositions.mp hj
    have hn' := (mem_addPositions.mp hn).2
    exact hstable (j-k) hjk ((show j+1-k = j-k+1 by omega) ▸ hn')

private theorem drop_addPositions {s k : ℕ} {S : Record} (hS : S ∈ records s) :
    dropPositions k (addPositions k S) = S := by
  ext i
  simp only [mem_dropPositions,mem_addPositions,Nat.add_sub_cancel,Nat.le_add_left,true_and]
  exact ⟨And.right, fun hi => ⟨(mem_positions.mp ((mem_records.mp hS).1 hi)).1,hi⟩⟩

private theorem add_dropPositions {k : ℕ} {S : Record} (hS : ∀ i ∈ S, k < i) :
    addPositions k (dropPositions k S) = S := by
  ext i
  simp only [mem_addPositions,mem_dropPositions]
  constructor
  · rintro ⟨hi,_,hm⟩
    rwa [Nat.sub_add_cancel hi] at hm
  · intro hi
    have hk := hS i hi
    exact ⟨by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : k ≤ i)]⟩

private theorem dropPositions_dropPositions (a b : ℕ) (S : Record) :
    dropPositions a (dropPositions b S) = dropPositions (a+b) S := by
  ext i
  simp only [mem_dropPositions,Nat.add_assoc]
  constructor
  · rintro ⟨hi,_,hm⟩
    exact ⟨hi,hm⟩
  · rintro ⟨hi,hm⟩
    exact ⟨hi,by omega,hm⟩

private theorem dropPositions_leftPositions {k i : ℕ} {S : Record} (hki : k ≤ i) :
    dropPositions k (leftPositions i S) = leftPositions (i-k) (dropPositions k S) := by
  ext j
  simp only [leftPositions,mem_filter,mem_dropPositions]
  constructor
  · rintro ⟨hi,hm,hlt⟩
    exact ⟨⟨hi,hm⟩,by omega⟩
  · rintro ⟨⟨hi,hm⟩,hlt⟩
    exact ⟨hi,hm,by omega⟩

private theorem leftPositions_record {s i : ℕ} {S : Record} (hS : S ∈ records s) (hi : i ∈ S) :
    leftPositions i S ∈ records (i-1) := by
  obtain ⟨hsp,hst⟩ := mem_records.mp hS
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    have hjpos := mem_positions.mp (hsp hj)
    have hne : j+1 ≠ i := fun h => hst j hj (h.symm ▸ hi)
    exact mem_positions.mpr (by omega)
  · intro j hj hnext
    exact hst j (mem_filter.mp hj).1 (mem_filter.mp hnext).1

private def joinPositions (i : ℕ) (A B : Record) : Record :=
  insert i (A ∪ addPositions (i+1) B)

private theorem joinPositions_record {s i : ℕ} (hi : i ∈ positions s)
    {A B : Record} (hA : A ∈ records (i-1)) (hB : B ∈ records (s-i-1)) :
    joinPositions i A B ∈ records s := by
  obtain ⟨hip,his⟩ := mem_positions.mp hi
  obtain ⟨hap,has⟩ := mem_records.mp hA
  obtain ⟨hbp,hbs⟩ := mem_records.mp (addPositions_record (k := i+1) hB)
  have hright (j : ℕ) (hj : j ∈ addPositions (i+1) B) : i+2 ≤ j ∧ j < s := by
    obtain ⟨hj',hm⟩ := mem_addPositions.mp hj
    have h := mem_positions.mp ((mem_records.mp hB).1 hm)
    omega
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hi
    rcases mem_union.mp hj with hj | hj
    · have := mem_positions.mp (hap hj)
      exact mem_positions.mpr (by omega)
    · have := hright j hj
      exact mem_positions.mpr (by omega)
  · intro j hj hn
    have cases_mem (k : ℕ) (hk : k ∈ joinPositions i A B) :
        (k = i) ∨ (k ∈ A ∧ k < i-1) ∨ (k∈addPositions (i+1) B ∧ i+2 ≤ k) := by
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inl rfl
      rcases mem_union.mp hk with hk | hk
      · exact Or.inr (Or.inl ⟨hk,(mem_positions.mp (hap hk)).2⟩)
      · exact Or.inr (Or.inr ⟨hk,(hright k hk).1⟩)
    rcases cases_mem j hj with h | ⟨h,hl⟩ | ⟨h,hr⟩ <;>
      rcases cases_mem (j+1) hn with h' | ⟨h',hl'⟩ | ⟨h',hr'⟩
    all_goals first | exact has j h h' | exact hbs j h h' | omega

private theorem split_joinPositions {s i : ℕ} {A B : Record}
    (hA : A ∈ records (i-1)) (hB : B ∈ records (s-i-1)) :
    leftPositions i (joinPositions i A B) = A ∧
      dropPositions (i+1) (joinPositions i A B) = B := by
  have hap (j : ℕ) (h : j ∈ A) := mem_positions.mp ((mem_records.mp hA).1 h)
  have hbp (j : ℕ) (h : j ∈ B) := mem_positions.mp ((mem_records.mp hB).1 h)
  constructor
  · ext j
    simp only [leftPositions,joinPositions,mem_filter,mem_insert,mem_union,mem_addPositions]
    constructor
    · rintro ⟨rfl | h | ⟨h,_⟩,hi⟩
      · omega
      · exact h
      · omega
    · intro h
      exact ⟨Or.inr (Or.inl h),by have := hap j h; omega⟩
  · ext j
    simp only [mem_dropPositions,joinPositions,mem_insert,mem_union,mem_addPositions,
      Nat.add_sub_cancel,Nat.le_add_left,true_and]
    constructor
    · rintro ⟨_,h | h | h⟩
      · omega
      · have := hap _ h
        omega
      · exact h
    · intro h
      exact ⟨(hbp j h).1,Or.inr (Or.inr h)⟩

private theorem join_splitPositions {S : Record} {s i : ℕ} (hS : S ∈ records s) (hi : i ∈ S) :
    joinPositions i (leftPositions i S) (dropPositions (i+1) S) = S := by
  ext j
  simp only [joinPositions,leftPositions,mem_insert,mem_union,mem_filter,mem_addPositions,
    mem_dropPositions]
  constructor
  · rintro (rfl | ⟨hj,_⟩ | ⟨hle,_,hj⟩)
    · exact hi
    · exact hj
    · rwa [Nat.sub_add_cancel hle] at hj
  · intro hj
    have hn : j ≠ i+1 := fun he => (mem_records.mp hS).2 i hi (he ▸ hj)
    rcases (show j = i ∨ j < i ∨ i+2 ≤ j by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hj,h⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,(Nat.sub_add_cancel (by omega : i+1 ≤ j)).symm ▸ hj⟩)

private theorem joinPositions_card {s i : ℕ} {A B : Record}
    (hA : A ∈ records (i-1)) (_hB : B ∈ records (s-i-1)) :
    (joinPositions i A B).card = A.card+B.card+1 := by
  have hap (j : ℕ) (h : j ∈ A) := mem_positions.mp ((mem_records.mp hA).1 h)
  have hn : i ∉ A ∪ addPositions (i+1) B := by
    simp only [mem_union,mem_addPositions]
    rintro (h | h)
    · have := hap i h
      omega
    · omega
  have hd : Disjoint A (addPositions (i+1) B) := by
    rw [disjoint_left]
    intro j ha hb
    have := hap j ha
    have := (mem_addPositions.mp hb).1
    omega
  rw [joinPositions,card_insert_of_notMem hn,card_union_of_disjoint hd,addPositions_card]

private theorem records_zero : records 0 = {∅} := by
  ext S
  simp only [mem_records,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := mem_positions.mp (h hi)
    omega
  · rintro rfl
    simp [Stable]

private theorem records_one : records 1 = {∅} := by
  ext S
  simp only [mem_records,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := mem_positions.mp (h hi)
    omega
  · rintro rfl
    simp [Stable]

/-- Scan a row, multiplying by the polynomial of each unused block.
The first g points are an already scanned prefix of unused points. -/
private def recordPoly : ℕ → ℕ → Record → Polynomial ℤ
  | g, 0, _ => block g
  | g, 1, _ => block (g+1)
  | g, k+2, S => if 1 ∈ S then block g * recordPoly 0 k (dropPositions 2 S)
    else recordPoly (g+1) (k+1) (dropPositions 1 S)

private theorem recordPoly_take {g s : ℕ} {S : Record} (hs : 2 ≤ s) (h : 1 ∈ S) :
    recordPoly g s S = block g * recordPoly 0 (s-2) (dropPositions 2 S) := by
  obtain ⟨k,rfl⟩ : ∃ k, s = k+2 := ⟨s-2,by omega⟩
  simp [recordPoly,h]

private theorem recordPoly_skip {g s : ℕ} {S : Record} (hs : 1 ≤ s) (h : 1 ∉ S) :
    recordPoly g s S = recordPoly (g+1) (s-1) (dropPositions 1 S) := by
  rcases s with _ | _ | s
  · omega
  · rfl
  · simp [recordPoly,h]

private theorem recordPoly_empty (g s : ℕ) : recordPoly g s ∅ = block (g+s) := by
  induction s using Nat.strong_induction_on generalizing g with
  | h s ih =>
    rcases s with _ | _ | s
    · simp [recordPoly]
    · rfl
    · rw [recordPoly_skip (by omega) (notMem_empty _)]
      simp only [dropPositions,filter_empty,image_empty]
      rw [ih _ (by omega)]
      congr 1
      omega

private theorem recordPoly_positive (g s : ℕ) (S : Record) : BlockPositive (recordPoly g s S) := by
  induction s using Nat.strong_induction_on generalizing g S with
  | h s ih =>
    rcases s with _ | _ | s
    · exact BlockPositive.of_block _
    · exact BlockPositive.of_block _
    · by_cases h : 1∈S
      · rw [recordPoly_take (by omega) h]
        exact (BlockPositive.of_block _).mul (ih _ (by omega) _ _)
      · rw [recordPoly_skip (by omega) h]
        exact ih _ (by omega) _ _

private theorem recordPoly_split {s i : ℕ} {S : Record} (g : ℕ)
    (hS : S ∈ records s) (hi : i ∈ S) :
    recordPoly g s S =
      recordPoly g (i-1) (leftPositions i S) *
        recordPoly 0 (s-i-1) (dropPositions (i+1) S) := by
  induction s using Nat.strong_induction_on generalizing i S g with
  | h s ih =>
    have hip := mem_positions.mp ((mem_records.mp hS).1 hi)
    by_cases he : i = 1
    · subst i
      rw [recordPoly_take (by omega) hi,show s-1-1 = s-2 by omega]
      rfl
    have h₁ (k : ℕ) (hk : k < i) :
        i-k ∈ dropPositions k S := mem_dropPositions.mpr ⟨by omega,by rwa [Nat.sub_add_cancel hk.le]⟩
    by_cases hm : 1∈S
    · have hn : i ≠ 2 := by
        intro h
        exact (mem_records.mp hS).2 1 hm (by simpa [h] using hi)
      rw [recordPoly_take (s := s) (by omega) hm,
        recordPoly_take (by omega : 2 ≤ i-1) (S := leftPositions i S) (mem_filter.mpr ⟨hm,by omega⟩),
        ih (s-2) (by omega) 0 (dropPositions_record hS) (h₁ 2 (by omega)),mul_assoc,
        dropPositions_leftPositions (by omega),dropPositions_dropPositions,
        show i-1-2 = i-2-1 by omega,show s-2-(i-2)-1 = s-i-1 by omega,
        show i-2+1+2 = i+1 by omega]
    · rw [recordPoly_skip (s := s) (by omega) hm,
        recordPoly_skip (by omega : 1 ≤ i-1) (S := leftPositions i S) (fun h => hm (mem_filter.mp h).1),
        ih (s-1) (by omega) (g+1) (dropPositions_record hS) (h₁ 1 (by omega)),
        dropPositions_leftPositions (by omega),dropPositions_dropPositions,
        show s-1-(i-1)-1 = s-i-1 by omega,show i-1+1+1 = i+1 by omega]

private theorem joinPositions_mono {i : ℕ} {A A' B B' : Record}
    (ha : A ⊆ A') (hb : B ⊆ B') : joinPositions i A B ⊆ joinPositions i A' B' := by
  intro j hj
  simp only [joinPositions,mem_insert,mem_union,mem_addPositions] at hj ⊢
  exact hj.imp_right (fun h => h.imp (fun h => ha h) (fun h => ⟨h.1,hb h.2⟩))

private theorem leftPositions_mono {i : ℕ} {A B : Record} (h : A ⊆ B) :
    leftPositions i A ⊆ leftPositions i B :=
  fun _ hj => mem_filter.mpr ⟨h (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

private theorem dropPositions_mono {i : ℕ} {A B : Record} (h : A ⊆ B) :
    dropPositions i A ⊆ dropPositions i B :=
  fun _ hj => mem_dropPositions.mpr ⟨(mem_dropPositions.mp hj).1,h (mem_dropPositions.mp hj).2⟩

private theorem records_first_present (s : ℕ) :
    (records (s+2)).filter (1 ∈ ·) = (records s).image (joinPositions 1 ∅) := by
  ext T
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨hT,h₁⟩
    have hl := leftPositions_record hT h₁
    simp only [Nat.sub_self,records_zero,mem_singleton] at hl
    refine ⟨dropPositions 2 T,?_,?_⟩
    · simpa using (dropPositions_record (k := 2) hT)
    · simpa only [hl] using join_splitPositions hT h₁
  · rintro ⟨B,hB,rfl⟩
    refine ⟨joinPositions_record (mem_positions.mpr (by omega)) ?_ ?_,
      mem_insert_self _ _⟩
    · simp [records_zero]
    · simpa using hB

set_option maxHeartbeats 500000 in
private theorem records_first_absent (s : ℕ) :
    (records (s+2)).filter (1 ∉ ·) = (records (s+1)).image (addPositions 1) := by
  ext T
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨hT,h₁⟩
    refine ⟨dropPositions 1 T,?_,add_dropPositions ?_⟩
    · simpa using (dropPositions_record (k := 1) hT)
    · intro i hi
      have hpos := mem_positions.mp ((mem_records.mp hT).1 hi)
      have hn : i ≠ 1 := fun h => h₁ (h ▸ hi)
      omega
  · rintro ⟨B,hB,rfl⟩
    have hT := addPositions_record (k := 1) hB
    refine ⟨hT,?_⟩
    intro he
    have hm := (mem_addPositions.mp he).2
    have := mem_positions.mp ((mem_records.mp hB).1 hm)
    omega

private def totalPoly (g s : ℕ) : Polynomial ℤ := ∑ S ∈ records s, recordPoly g s S

private theorem totalPoly_step (g s : ℕ) :
    totalPoly g (s+2) = block g * totalPoly 0 s + totalPoly (g+1) (s+1) := by
  unfold totalPoly
  rw [← sum_filter_add_sum_filter_not (records (s+2)) (1 ∈ ·) (recordPoly g (s+2)),
    records_first_present,records_first_absent]
  have htake :
      (∑ x ∈ (records s).image (joinPositions 1 ∅), recordPoly g (s+2) x) =
        block g * ∑ S ∈ records s, recordPoly 0 s S := by
    rw [sum_image,Finset.mul_sum]
    · apply sum_congr rfl
      intro T hT
      have h := (split_joinPositions (s := s+2) (i := 1) (A := ∅) (B := T)
        (by simp [records_zero]) (by simpa using hT)).2
      rw [recordPoly_take (S := joinPositions 1 ∅ T) (by omega) (mem_insert_self _ _),h,Nat.add_sub_cancel]
    · intro A hA B hB he
      have hA' := (split_joinPositions (s := s+2) (i := 1) (A := ∅) (B := A)
        (by simp [records_zero]) (by simpa using hA)).2
      have hB' := (split_joinPositions (s := s+2) (i := 1) (A := ∅) (B := B)
        (by simp [records_zero]) (by simpa using hB)).2
      rw [← hA',← hB',he]
  have hskip :
      (∑ x ∈ (records (s+1)).image (addPositions 1), recordPoly g (s+2) x) =
        ∑ S ∈ records (s+1), recordPoly (g+1) (s+1) S := by
    rw [sum_image]
    · apply sum_congr rfl
      intro T hT
      have hn : 1 ∉ addPositions 1 T := fun h => by
        have := mem_positions.mp ((mem_records.mp hT).1 (mem_addPositions.mp h).2)
        omega
      rw [recordPoly_skip (by omega) hn, drop_addPositions hT,show s+2-1 = s+1 by omega]
    · intro A hA B hB he
      rw [← drop_addPositions (k := 1) hA,← drop_addPositions (k := 1) hB,he]
  rw [htake,hskip]

private theorem totalPoly_succ (g s : ℕ) :
    totalPoly g (s+1) =
      block g*Polynomial.X^(s+1) - (if g = 0 then 0 else block (g-1)*Polynomial.X^s) := by
  induction s using Nat.strong_induction_on generalizing g with
  | h s ih =>
    rcases s with _ | s
    ·
      rw [totalPoly,records_one,sum_singleton]
      simp only [recordPoly,pow_zero,mul_one]
      cases g with
      | zero => simp
      | succ g =>
        rw [show g+1+1 = g+2 by omega,block_succ_succ]
        simp [mul_comm]
    · rw [totalPoly_step g s, ih s (by omega) (g+1)]
      have h₀ : totalPoly 0 s = Polynomial.X^s := by
        cases s with
        | zero => simp [totalPoly,records_zero,recordPoly]
        | succ s => simpa using ih s (by omega) 0
      rw [h₀]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [add_comm (block g * Polynomial.X^s), sub_add_cancel]
      cases g with
      | zero => simp [pow_succ']
      | succ g =>
        rw [show g+1+1 = g+2 by omega,block_succ_succ,pow_succ' Polynomial.X (s+1)]
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        ring

private theorem totalPoly_zero_prefix (s : ℕ) : totalPoly 0 s = Polynomial.X^s := by
  cases s with
  | zero => simp [totalPoly,records_zero,recordPoly]
  | succ s => simpa using totalPoly_succ 0 s

private theorem record_double_card {s : ℕ} {D : Record} (hD : D ∈ records s) :
    2*D.card ≤ s := by
  obtain ⟨hpos,hstab⟩ := mem_records.mp hD
  have hd : Disjoint D (addPositions 1 D) := by
    rw [disjoint_left]
    intro j hj hk
    obtain ⟨h,jh⟩ := mem_addPositions.mp hk
    exact hstab (j-1) jh ((show j = j-1+1 by omega) ▸ hj)
  have hsub : D ∪ addPositions 1 D ⊆ Icc 1 s := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · have := mem_positions.mp (hpos hj)
      exact mem_Icc.mpr (by omega)
    · obtain ⟨hj,hj'⟩ := mem_addPositions.mp hj
      have := mem_positions.mp (hpos hj')
      exact mem_Icc.mpr (by omega)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,addPositions_card,Nat.card_Icc,Nat.add_sub_cancel] at h
  omega

/-- Summing over stable records containing D removes the block restrictions
after the prescribed pairs have been deleted. -/
private theorem recordPoly_upper {s : ℕ} {D : Record} (hD : D ∈ records s) :
    (∑ S ∈ (records s).filter (D ⊆ ·), recordPoly 0 s S) = Polynomial.X^(s-2*D.card) := by
  induction s using Nat.strong_induction_on generalizing D with
  | h s ih =>
    by_cases hd : D=∅
    · subst D
      simpa [totalPoly] using totalPoly_zero_prefix s
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hd
    have hip := (mem_records.mp hD).1 hi
    have hip' := mem_positions.mp hip
    let A := leftPositions i D
    let B := dropPositions (i+1) D
    have ha : A ∈ records (i-1) := leftPositions_record hD hi
    have hb : B ∈ records (s-i-1) := by
      simpa only [Nat.sub_add_eq] using (dropPositions_record (k := i+1) hD)
    have hb_record {T : Record} (hT : T∈records s) :
        dropPositions (i+1) T ∈ records (s-i-1) := by
      simpa only [Nat.sub_add_eq] using (dropPositions_record (k := i+1) hT)
    let left := (records (i-1)).filter (A ⊆ ·)
    let right := (records (s-i-1)).filter (B ⊆ ·)
    have hsum :
        (∑ S ∈ (records s).filter (D ⊆ ·), recordPoly 0 s S) =
          ∑ p ∈ left ×ˢ right, recordPoly 0 (i-1) p.1 * recordPoly 0 (s-i-1) p.2 := by
      apply sum_bij (fun T _ => (leftPositions i T,dropPositions (i+1) T))
      · intro T hT
        obtain ⟨hT,hsub⟩ := mem_filter.mp hT
        exact mem_product.mpr ⟨mem_filter.mpr ⟨leftPositions_record hT (hsub hi),
          leftPositions_mono hsub⟩,mem_filter.mpr ⟨hb_record hT,dropPositions_mono hsub⟩⟩
      · intro S hS T hT he
        obtain ⟨hS,hsubS⟩ := mem_filter.mp hS
        obtain ⟨hT,hsubT⟩ := mem_filter.mp hT
        have hs := join_splitPositions hS (hsubS hi)
        have ht := join_splitPositions hT (hsubT hi)
        rw [← hs,← ht]
        exact congrArg (fun p : Record×Record => joinPositions i p.1 p.2) he
      · rintro ⟨C,E⟩ hCE
        obtain ⟨hC,hE⟩ := mem_product.mp hCE
        obtain ⟨hC,hAC⟩ := mem_filter.mp hC
        obtain ⟨hE,hBE⟩ := mem_filter.mp hE
        have hu : D ⊆ joinPositions i C E := by
          rw [← join_splitPositions hD hi]
          exact joinPositions_mono hAC hBE
        obtain ⟨hL,hR⟩ := split_joinPositions hC hE
        exact ⟨joinPositions i C E, mem_filter.mpr ⟨joinPositions_record hip hC hE,hu⟩,
          Prod.ext hL hR⟩
      · intro T hT
        obtain ⟨hT,hsub⟩ := mem_filter.mp hT
        exact recordPoly_split 0 hT (hsub hi)
    rw [hsum,sum_product]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    dsimp only [left,right]
    rw [ih (i-1) (by omega) ha,ih (s-i-1) (by omega) hb,← pow_add]
    have hcard : D.card = A.card+B.card+1 := by
      have h := joinPositions_card ha hb
      rw [join_splitPositions hD hi] at h
      exact h
    have ha' := record_double_card ha
    have hb' := record_double_card hb
    congr 1
    omega

end BlockWalk

/-- A walk returning to zero in 2r steps is counted by the r-th Catalan number. -/
theorem walk_catalan (r : ℕ) : (walk (2*r) 0 0 : ℤ) = catalan r := by
  have hw := walk_ballot_mul (2*r) 0 (by omega) (by omega)
  simp only [Nat.cast_zero,zero_add,one_mul,Nat.sub_zero,Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at hw
  have hc := Nat.choose_mul_succ_eq (2*r) r
  rw [show 2*r+1-r=r+1 by omega] at hc
  have hc' := congrArg (fun k : ℕ => (k : ℤ)) hc
  push_cast at hc'
  have hC := congrArg (fun k : ℕ => (k : ℤ)) (succ_mul_catalan_eq_centralBinom r)
  simp only [Nat.centralBinom,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hC
  apply (mul_right_inj' (show ((2*r : ℕ) : ℤ)+1 ≠ 0 by omega)).mp
  apply (mul_right_inj' (show (r : ℤ)+1 ≠ 0 by omega)).mp
  push_cast at hw ⊢
  rw [hw]
  calc
    _ = ((2*r+1).choose r : ℤ) * ((r : ℤ)+1) := by ring
    _ = ((2*r).choose r : ℤ) * (2*(r : ℤ)+1) := hc'.symm
    _ = _ := by rw [← hC]; ring

namespace BlockWalk

private def recordValue (s m : ℕ) (S : Record) : ℤ :=
  value (recordPoly 0 s S*Polynomial.X^m) 0 0

private theorem recordValue_upper {s m : ℕ} {D : Record} (hD : D ∈ records s) :
    (∑ S ∈ (records s).filter (D ⊆ ·), recordValue s m S) = (walk (s-2*D.card+m) 0 0 : ℤ) := by
  unfold recordValue
  rw [← value_sum,← Finset.sum_mul,recordPoly_upper hD,← pow_add,value_X_pow]

private theorem count_model {s : ℕ} (hs : 3 ≤ s) {S : Record} (hS : S ∈ records s) :
    u s S = recordValue s (s-2) S ∧ w s S = recordValue s s S := by
  constructor
  · refine exact_of_upper (C := records s) ?_ S hS
    intro D hD
    rw [(prescribed hs hD).1,recordValue_upper hD]
    have := record_double_card hD
    rw [show s-2*D.card+(s-2)=2*(s-1-D.card) by omega,walk_catalan]
  · refine exact_of_upper (C := records s) ?_ S hS
    intro D hD
    rw [(prescribed hs hD).2,recordValue_upper hD]
    have := record_double_card hD
    rw [show s-2*D.card+s=2*(s-D.card) by omega,walk_catalan]

private theorem recordValue_combination (m : ℕ) {s H : ℕ} {S : Record} {c : ℕ → ℕ}
    (hc : recordPoly 0 s S = ∑ j ∈ range H, c j • block j) :
    recordValue s m S = ∑ j ∈ range H, (c j : ℤ)*walk m 0 j := by
  unfold recordValue
  rw [hc,Finset.sum_mul,value_sum]
  apply sum_congr rfl
  intro j hj
  rw [smul_mul_assoc,value_nsmul,mul_comm (block j),value_mul_block,value_X_pow]

end BlockWalk

private theorem mem_used_of_mem {S : Record} {i : ℕ} (hi : i ∈ S) : i ∈ used S :=
  mem_union_left _ hi

private theorem succ_mem_used {S : Record} {i : ℕ} (hi : i ∈ S) : i+1 ∈ used S :=
  mem_union_right _ (mem_image_of_mem _ hi)

private theorem moves_iff_unused {S : Record} (hS : S ∈ records s) {i : ℕ} :
    i ∈ moves s S ↔ i ∈ positions s ∧ i ∉ used S ∧ i+1 ∉ used S := by
  rw [moves_iff (mem_records.mp hS).2]
  constructor
  · rintro ⟨hi,hnot,hAdj⟩
    refine ⟨hi,?_,?_⟩
    · simp only [used,mem_union,mem_image]
      rintro (hn | ⟨j,hj,he⟩)
      · exact hnot hn
      · exact hAdj j hj (Or.inr he)
    · simp only [used,mem_union,mem_image]
      rintro (hn | ⟨j,hj,he⟩)
      · exact hAdj (i+1) hn (Or.inl rfl)
      · exact hnot (show i ∈ S from (show j=i by omega) ▸ hj)
  · rintro ⟨hi,hfree,hfree'⟩
    refine ⟨hi,fun h => hfree (mem_used_of_mem h),?_⟩
    intro j hj ha
    rcases ha with he | he
    · exact hfree' (he.symm ▸ mem_used_of_mem hj)
    · exact hfree (he ▸ succ_mem_used hj)

private theorem gap_left_border {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) (ha : a ≠ 0) :
    a-1 ∈ S ∧ 2 ≤ a ∧ a ∈ positions s ∧ p s a = 4 ∧ V s S a = 0 := by
  obtain ⟨hL,hr,hfree,hl,_⟩ := g
  have haUsed := hl.resolve_left ha
  have haNot : a ∉ S := fun h => hfree (a+1) (mem_Icc.mpr (by omega)) (succ_mem_used h)
  rcases mem_union.mp haUsed with h | h
  · exact (haNot h).elim
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hip := mem_positions.mp ((mem_records.mp hS).1 hi)
  have hap : a ∈ positions s := mem_positions.mpr (by omega)
  refine ⟨(show i=a-1 by omega) ▸ hi,by omega,hap,?_,?_⟩
  · simp [p,show a ≠ 1 by omega, show a+1 ≠ s by omega]
  · exact ite_eq_right (fun hu => (moves_iff_unused hS).mp hu |>.2.1 <| haUsed)

private theorem gap_right_border {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) (hr : a+L+1 ≠ s) :
    a+L+2 ∈ S ∧ a+L+3 ≤ s ∧ (a+L+1) ∈ positions s ∧
      p s (a+L+1) = 4 ∧ V s S (a+L+1) = 0 := by
  obtain ⟨hL,hr',hfree,_,hused⟩ := g
  have hu := hused.resolve_left hr
  have hmem : a+L+2 ∈ S := by
    rcases mem_union.mp hu with h | h
    · exact h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (hfree i (mem_Icc.mpr (by omega)) (mem_used_of_mem hi)).elim
  have hp := mem_positions.mp ((mem_records.mp hS).1 hmem)
  refine ⟨hmem,by omega,mem_positions.mpr (by omega),?_,?_⟩
  · rw [p,ite_eq_right (by omega : ¬(a+L+1=1 ∨ a+L+1+1=s))]
  · exact ite_eq_right (fun hm => (moves_iff_unused hS).mp hm |>.2.2 <|
      (show a+L+2=a+L+1+1 by omega) ▸ hu)

private theorem gap_empty_record {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) : S = ∅ ↔ L+1=s := by
  constructor
  · intro h
    have h' : used S = ∅ := by simp [used,h]
    obtain ⟨_,_,_,hl,hr⟩ := g
    simp only [h',notMem_empty,or_false] at hl hr
    omega
  · intro h
    have ha : a=0 := by have := g.2.1; omega
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hp := mem_positions.mp ((mem_records.mp hS).1 hi)
    exact g.2.2.1 i (mem_Icc.mpr (by omega)) (mem_used_of_mem hi)

private theorem gap_move {S : Record} (hS : S ∈ records s) {a L i : ℕ}
    (g : IsGap s S a L) (hi : i ∈ Icc (a+1) (a+L)) : i ∈ moves s S := by
  have hi' := mem_Icc.mp hi
  have hr := g.2.1
  exact (moves_iff_unused hS).mpr ⟨mem_positions.mpr (by omega),
    g.2.2.1 i (mem_Icc.mpr (by omega)),g.2.2.1 (i+1) (mem_Icc.mpr (by omega))⟩

namespace BlockWalk

private theorem recordPoly_singleton {s i : ℕ} (hi : i ∈ positions s) :
    recordPoly 0 s {i} = block (i-1) * block (s-i-1) := by
  have hS : ({i} : Record) ∈ records s := mem_records.mpr
    ⟨by simpa using hi,by simp [Stable]⟩
  have hl : leftPositions i {i} = ∅ := by
    ext j
    simp only [leftPositions,mem_filter,mem_singleton,notMem_empty,iff_false]
    omega
  have hr : dropPositions (i+1) {i} = ∅ := by
    ext j
    simp only [mem_dropPositions,mem_singleton,notMem_empty,iff_false]
    omega
  rw [recordPoly_split 0 hS (mem_singleton_self i),hl,hr,recordPoly_empty,recordPoly_empty]
  simp

/-- Isolate an initial block and the first prescribed pair after it, if any. -/
private theorem recordPoly_initial {s W : ℕ} {S : Record} (hS : S ∈ records s)
    (hW : W ≤ s) (hfree : ∀ i ∈ S, W < i) (hr : W = s ∨ W+1 ∈ S) :
    ∃ p : Polynomial ℤ, BlockPositive p ∧ (S=∅ → p=1) ∧
      recordPoly 0 s S = p * block W ∧
      ∀ i, 1 ≤ i → i+1 ≤ W →
        recordPoly 0 s (insert i S) = p * (block (i-1)*block (W-i-1)) := by
  rcases hr with rfl | hr
  · have he : S=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      have := hfree _ hi
      have := mem_positions.mp ((mem_records.mp hS).1 hi)
      omega
    subst S
    refine ⟨1,BlockPositive.one,fun _ => rfl,by simp [recordPoly_empty],?_⟩
    intro i hi hip
    rw [insert_empty,one_mul,recordPoly_singleton (mem_positions.mpr (by omega))]
  · let p := recordPoly 0 (s-(W+1)-1) (dropPositions (W+2) S)
    have hl : leftPositions (W+1) S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,hil⟩ := mem_filter.mp hi
      have := hfree i hi
      omega
    refine ⟨p,recordPoly_positive _ _ _,?_,?_,?_⟩
    · rintro rfl
      exact (notMem_empty _ hr).elim
    · rw [recordPoly_split 0 hS hr,hl,recordPoly_empty,show 0+(W+1-1)=W by omega]
      exact mul_comm _ _
    · intro i hi hik
      have hi' : i ∈ positions s := mem_positions.mpr (by omega)
      have hm : i ∈ moves s S := by
        apply (moves_iff (mem_records.mp hS).2).mpr
        refine ⟨hi',fun h => by have := hfree i h; omega,?_⟩
        intro j hj hn
        have := hfree j hj
        unfold Adj at hn
        omega
      have left : leftPositions (W+1) (insert i S) = {i} := by
        ext j
        simp only [leftPositions,mem_filter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨rfl | hj,hn⟩
          · rfl
          · have := hfree j hj
            omega
        · rintro rfl
          exact ⟨Or.inl rfl,by omega⟩
      have right : dropPositions (W+2) (insert i S) = dropPositions (W+2) S := by
        ext j
        simp only [mem_dropPositions,mem_insert]
        constructor
        · rintro ⟨hj,he | hj'⟩
          · omega
          · exact ⟨hj,hj'⟩
        · rintro ⟨hj,hj'⟩
          exact ⟨hj,Or.inr hj'⟩
      rw [recordPoly_split 0 (move_record hS hm) (mem_insert_of_mem hr),left,
        show W+1-1=W by omega,recordPoly_singleton (mem_positions.mpr (by omega)),
        show W+1+1=W+2 by omega,right]
      exact mul_comm _ _

private theorem dropPositions_insert {a i : ℕ} {S : Record} (hi : 1 ≤ i) :
    dropPositions a (insert (a+i) S) = insert i (dropPositions a S) := by
  ext j
  simp only [mem_dropPositions,mem_insert]
  constructor
  · rintro ⟨hj,he | hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hj,hm⟩
  · rintro (rfl | ⟨hj,hm⟩)
    · exact ⟨hi,Or.inl (by omega)⟩
    · exact ⟨hj,Or.inr hm⟩

private theorem leftPositions_insert {b i : ℕ} {S : Record} (h : b ≤ i) :
    leftPositions b (insert i S) = leftPositions b S := by
  ext j
  simp only [leftPositions,mem_filter,mem_insert]
  constructor
  · rintro ⟨rfl | hj,hj'⟩
    · omega
    · exact ⟨hj,hj'⟩
  · rintro ⟨hj,hj'⟩
    exact ⟨Or.inr hj,hj'⟩

/-- Factor out the unused block. Inserting a pair replaces it by the two
blocks on either side and preserves the polynomial of the other blocks. -/
private theorem recordPoly_gap {s a L : ℕ} {S : Record} (hS : S ∈ records s)
    (g : IsGap s S a L) :
    ∃ p : Polynomial ℤ, BlockPositive p ∧ (S=∅ → p=1) ∧
      recordPoly 0 s S = p*block (L+1) ∧
      ∀ i ∈ Icc 1 L, recordPoly 0 s (insert (a+i) S) =
        p*(block (i-1)*block (L-i)) := by
  have hL := g.1
  have hW := g.2.1
  have hr : a+L+1=s ∨ a+L+2∈S := by
    by_cases h : a+L+1=s
    · exact Or.inl h
    · exact Or.inr (gap_right_border hS g h).1
  by_cases ha : a=0
  · subst a
    simp only [zero_add] at hr hW ⊢
    have hf (i : ℕ) (hi : i ∈ S) : L+1 < i := by
      have hp := mem_positions.mp ((mem_records.mp hS).1 hi)
      by_contra! he
      exact g.2.2.1 i (mem_Icc.mpr (by omega)) (mem_used_of_mem hi)
    obtain ⟨p,hp,hempty,h,hins⟩ := recordPoly_initial (W := L+1) hS hW hf hr
    refine ⟨p,hp,hempty,h,?_⟩
    intro i hi
    have hi' := mem_Icc.mp hi
    simpa only [show L+1-i-1=L-i by omega] using hins i hi'.1 (by omega)
  · obtain ⟨hb,ha₂,_,_,_⟩ := gap_left_border hS g ha
    let T := dropPositions a S
    have hT : T ∈ records (s-a) := dropPositions_record hS
    have hf (i : ℕ) (hi : i ∈ T) : L+1 < i := by
      obtain ⟨hi,hiS⟩ := mem_dropPositions.mp hi
      by_contra! he
      exact g.2.2.1 (i+a) (mem_Icc.mpr (by omega)) (mem_used_of_mem hiS)
    have htr : L+1=s-a ∨ L+1+1∈T := by
      rcases hr with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (mem_dropPositions.mpr ⟨by omega,by rwa [show L+1+1+a=a+L+2 by omega]⟩)
    obtain ⟨q,hq,_,ht,hins⟩ := recordPoly_initial (W := L+1) hT (by omega) hf htr
    let r := recordPoly 0 (a-2) (leftPositions (a-1) S)
    have hsplit (U : Record) (hU : U ∈ records s) (hu : a-1 ∈ U) :
        recordPoly 0 s U = recordPoly 0 (a-2) (leftPositions (a-1) U) *
          recordPoly 0 (s-a) (dropPositions a U) := by
      simpa only [show a-1-1=a-2 by omega,show s-(a-1)-1=s-a by omega,
        show a-1+1=a by omega] using recordPoly_split 0 hU hu
    refine ⟨r*q,(recordPoly_positive _ _ _).mul hq,?_,?_,?_⟩
    · rintro rfl
      exact (notMem_empty _ hb).elim
    · rw [hsplit S hS hb]
      change r * recordPoly 0 (s-a) T = _
      rw [ht,mul_assoc]
    · intro i hi
      have hi' := mem_Icc.mp hi
      have hmove := gap_move hS g (i := a+i) (mem_Icc.mpr (by omega))
      rw [hsplit _ (move_record hS hmove) (mem_insert_of_mem hb),
        leftPositions_insert (by omega),dropPositions_insert hi'.1]
      change r * recordPoly 0 (s-a) (insert i T) = _
      rw [hins i hi'.1 (by omega),show L+1-i-1=L-i by omega,mul_assoc]

private theorem polynomial_rows (m : ℕ) {p : Polynomial ℤ} (hp : BlockPositive p) :
    Rows m (fun j => value (p*Polynomial.X^m) 0 j) := by
  obtain ⟨H,c,rfl⟩ := hp.coefficients
  refine ⟨H,c,?_⟩
  intro j
  simp only [Finset.sum_mul,value_sum,smul_mul_assoc,value_nsmul,value_block_mul,value_X_pow]

end BlockWalk

/-- The same walk profile governs the count of a gap and its legal insertions. -/
theorem gap_profile (hs : 3 ≤ s) {S : Record} (hS : S ∈ records s)
    {a L : ℕ} (g : IsGap s S a L) : GapProfile s S a L := by
  obtain ⟨p,hp,hempty,hgap,hinsert⟩ := BlockWalk.recordPoly_gap hS g
  let R := fun j => BlockWalk.value (p*Polynomial.X^(s-2)) 0 j
  refine ⟨R,BlockWalk.polynomial_rows _ hp,?_,?_,?_⟩
  · intro h j
    simp only [R,hempty h,one_mul,BlockWalk.value_X_pow]
  · rw [(BlockWalk.count_model hs hS).1,BlockWalk.recordValue,hgap]
    rw [mul_right_comm,BlockWalk.value_mul_block]
  · intro i hi
    have hi' := mem_Icc.mp hi
    have hm := gap_move hS g (i := a+i) (mem_Icc.mpr (by omega))
    rw [V,ite_eq_left hm,(BlockWalk.count_model hs (move_record hS hm)).1,BlockWalk.recordValue,
      hinsert i hi,BlockWalk.block_mul, mul_right_comm,Finset.mul_sum,BlockWalk.value_sum]
    unfold layers
    rw [show min (i-1) (L-i)+1=min i (L+1-i) by omega]
    apply sum_congr rfl
    intro k hk
    rw [show i-1+(L-i)-2*k=L-1-2*k by omega,BlockWalk.value_mul_block]

private theorem walk_baseline_pos (m j : ℕ) (hj : j ≤ m) (hp : j%2 = m%2) :
    0 < (walk m 0 j : ℤ) := by
  have hh := walk_ballot_mul m j hj hp
  have hpos : (0 : ℤ) < ((j : ℤ)+1) * (m+1).choose ((m-j)/2) :=
    mul_pos (by omega) (by exact_mod_cast Nat.choose_pos (n := m+1) (k := (m-j)/2) (by omega))
  rw [← hh] at hpos
  exact pos_of_mul_pos_right hpos (by omega)

private theorem walk_baseline_ratio (m j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
    (hp : j%2 = m%2) :
    ((j : ℤ)+1) * ((m : ℤ)-j+2) * (walk m 0 (j-2) : ℤ) =
      ((j : ℤ)-1) * ((m : ℤ)+j+2) * (walk m 0 j : ℤ) := by
  let k := (m-j)/2
  have he : (m-(j-2))/2 = k+1 := by dsimp [k]; omega
  have ha := walk_ballot_mul m j hjm hp
  have hb := walk_ballot_mul m (j-2) (by omega) (by omega)
  change ((m : ℤ)+1) * _ = _ * ((m+1).choose k : ℤ) at ha
  rw [he, Nat.cast_sub hj] at hb
  have hn : k ≤ m+1 := by dsimp [k]; omega
  have hc : ((m+1).choose (k+1) : ℤ) * ((k : ℤ)+1) =
      ((m+1).choose k : ℤ) * ((m : ℤ)+1-k) := by
    have hz := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq (m+1) k)
    simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub hn] using hz

  have hk1 : (m : ℤ)-j+2 = 2*((k : ℤ)+1) := by dsimp [k]; omega
  have hk2 : (m : ℤ)+j+2 = 2*((m : ℤ)+1-k) := by dsimp [k]; omega
  apply (mul_right_inj' (show (m : ℤ)+1 ≠ 0 by omega)).mp
  rw [hk1, hk2]
  calc
    _ = 2*((j : ℤ)+1)*((k : ℤ)+1)*(((m : ℤ)+1)*(walk m 0 (j-2) : ℤ)) := by ring
    _ = 2*((j : ℤ)+1)*((j : ℤ)-1)*(((m+1).choose (k+1) : ℤ)*((k : ℤ)+1)) := by
      rw [hb]
      push_cast
      ring
    _ = 2*((j : ℤ)-1)*((m : ℤ)+1-k)*(((j : ℤ)+1)*((m+1).choose k : ℤ)) := by
      rw [hc]
      ring
    _ = _ := by rw [← ha]; ring

private theorem walk_prepend_one (r j : ℕ) : walk r 1 j = walk (r+1) 0 j := by
  rw [Nat.add_comm r 1, walk_convolution 1 r 0 2 j (by decide)]
  simp [sum_range_succ, walk]

theorem walk_comparison {r m j : ℕ} {R : ℕ → ℤ} (hR : Rows r R)
    (hj : 2 ≤ j) (hjm : j ≤ m) (hm : m ≤ r+1) (hp : j%2 = m%2) :
    ((j : ℤ)+1) * ((m : ℤ)-j+2) * R (j-2) ≤ 
    ((j : ℤ)-1) * ((m : ℤ)+j+2) * R j := by
  obtain ⟨H, c, hR⟩ := hR
  rw [hR, hR]
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro h hh
  by_cases hpar : (r+h)%2 = j%2
  · let t := r + h%2
    have hjt : j ≤ t := by dsimp [t]; omega
    have hmt : m ≤ t := by dsimp [t]; omega
    have hpt : j%2 = t%2 := by dsimp [t]; omega
    have he (k : ℕ) : walk r (h%2) k = walk t 0 k := by
      have hδ : h%2 = 0 ∨ h%2 = 1 := by omega
      rcases hδ with hδ | hδ
      · simp [t,hδ]
      · simpa [t,hδ] using walk_prepend_one r k
    have hcross := tail_exchange r h j hj hpar
    simp only [he] at hcross
    have hcross' : (walk r h (j-2) : ℤ) * walk t 0 j ≤ 
        (walk r h j : ℤ) * walk t 0 (j-2) := by exact_mod_cast hcross
    let A := fun x : ℕ => ((j : ℤ)+1)*((x : ℤ)-j+2)
    let B := fun x : ℕ => ((j : ℤ)-1)*((x : ℤ)+j+2)
    have hA : 0 < A t := mul_pos (by omega) (by omega)
    have hAm : 0 ≤ A m := mul_nonneg (by omega) (by omega)
    have hpos := walk_baseline_pos t j hjt hpt
    have hratio := walk_baseline_ratio t j hj hjt hpt
    have hab : A m * B t ≤ B m * A t := by
      have hd : B m * A t - A m * B t =
          2 * (j : ℤ) * (j-1 : ℤ) * (j+1 : ℤ) * ((t : ℤ)-m) := by dsimp [A,B]; ring
      have h0 : 0 ≤ 2 * (j : ℤ) * (j-1 : ℤ) * (j+1 : ℤ) * ((t : ℤ)-m) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega))
          (by omega)) (by omega)) (by omega)
      omega
    have hratio' : A m * (walk t 0 (j-2) : ℤ) ≤ B m * (walk t 0 j : ℤ) := by
      apply (mul_le_mul_iff_right₀ hA).mp
      calc
        _ = A m * (A t * (walk t 0 (j-2) : ℤ)) := by ring
        _ = A m * (B t * (walk t 0 j : ℤ)) := by rw [show _ = _ from hratio]
        _ = (A m * B t) * (walk t 0 j : ℤ) := by ring
        _ ≤ (B m * A t) * (walk t 0 j : ℤ) := mul_le_mul_of_nonneg_right hab hpos.le
        _ = _ := by ring
    change A m * ((c h : ℤ) * walk r h (j-2)) ≤ B m * ((c h : ℤ) * walk r h j)
    rw [mul_left_comm (A m), mul_left_comm (B m)]
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = A m * ((walk r h (j-2) : ℤ) * walk t 0 j) := by ring
      _ ≤ A m * ((walk r h j : ℤ) * walk t 0 (j-2)) := mul_le_mul_of_nonneg_left hcross' hAm
      _ = (walk r h j : ℤ) * (A m * walk t 0 (j-2)) := by ring
      _ ≤ (walk r h j : ℤ) * (B m * walk t 0 j) := mul_le_mul_of_nonneg_left hratio' (Int.natCast_nonneg _)
      _ = _ := by ring
  · simp [walk_zero_of_parity _ _ _ hpar,
      walk_zero_of_parity r h (j-2) (by omega)]

/-- Increasing the length by two at least triples the count of nonnegative
walks from zero to a fixed terminal height. -/
theorem walk_growth (m j : ℕ) (hm : 11 ≤ m) :
    3*(walk m 0 j : ℤ) ≤ walk (m+2) 0 j := by
  by_cases hj : j ≤ m
  swap
  · rw [walk_zero_of_high _ _ _ (by omega),Nat.cast_zero,mul_zero]
    exact Int.natCast_nonneg _
  by_cases hp : j%2 = m%2
  swap
  · rw [walk_zero_of_parity _ _ _ (by omega),Nat.cast_zero,mul_zero]
    exact Int.natCast_nonneg _
  let k := (m-j)/2
  let a : ℤ := (k : ℤ)+1
  let b : ℤ := (m : ℤ)+2-k
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b,k]; omega
  have h₀ := walk_ballot_mul m j hj hp
  have h₂ := walk_ballot_mul (m+2) j (by omega) (by omega)
  rw [show (m+2-j)/2=k+1 by dsimp [k]; omega] at h₂
  change ((m : ℤ)+1)*(walk m 0 j : ℤ) = ((j : ℤ)+1)*((m+1).choose k : ℤ) at h₀
  have h₂' : ((m : ℤ)+3)*(walk (m+2) 0 j : ℤ) =
      ((j : ℤ)+1)*((m+3).choose (k+1) : ℤ) := by
    rw [show m+2+1=m+3 by omega] at h₂
    push_cast at h₂
    linarith only [h₂]
  have hchoose₁ : ((m+3).choose (k+1) : ℤ)*a = ((m+2).choose k : ℤ)*((m : ℤ)+3) := by
    have hn := (Nat.choose_succ_right_eq (m+3) k).trans
      (Nat.choose_mul_succ_eq (m+2) k).symm
    rw [show m+2+1=m+3 by omega] at hn
    have h := congrArg (fun t : ℕ => (t : ℤ)) hn
    push_cast at h
    dsimp [a]
    linarith only [h]
  have hchoose₂ : ((m+2).choose k : ℤ)*b = ((m+1).choose k : ℤ)*((m : ℤ)+2) := by
    have hn := Nat.choose_mul_succ_eq (m+1) k
    rw [show m+1+1=m+2 by omega] at hn
    have h := congrArg (fun t : ℕ => (t : ℤ)) hn
    push_cast [Nat.cast_sub (show k ≤ m+2 by dsimp [k]; omega)] at h
    dsimp [b]
    linarith only [h]
  have he : a*b*(walk (m+2) 0 j : ℤ) = ((m : ℤ)+2)*((m : ℤ)+1)*(walk m 0 j : ℤ) := by
    apply (mul_right_inj' (show (m : ℤ)+3 ≠ 0 by omega)).mp
    calc
      _ = ((m : ℤ)+3)*(walk (m+2) 0 j : ℤ)*a*b := by ring
      _ = ((j : ℤ)+1)*(((m+3).choose (k+1) : ℤ)*a)*b := by rw [h₂']; ring
      _ = ((j : ℤ)+1)*(((m+2).choose k : ℤ)*b)*((m : ℤ)+3) := by rw [hchoose₁]; ring
      _ = ((m : ℤ)+2)*(((j : ℤ)+1)*((m+1).choose k : ℤ))*((m : ℤ)+3) := by rw [hchoose₂]; ring
      _ = _ := by rw [← h₀]; ring
  have hc : 3*(a*b) ≤ ((m : ℤ)+2)*((m : ℤ)+1) := by
    have h := sq_nonneg (a-b)
    have h' := mul_nonneg (show 0 ≤ (m : ℤ)-11 by omega) (show 0 ≤ (m : ℤ)+5 by omega)
    have hsum : a+b=(m : ℤ)+3 := by dsimp [a,b]; ring
    -- Four times the product is bounded by the square of the sum.
    have hsq : (a+b)^2 = ((m : ℤ)+3)^2 := congrArg (·^2) hsum
    nlinarith only [h,h',hsq]
  apply (mul_le_mul_iff_left₀ (mul_pos ha hb)).mp
  calc
    _ = (3*(a*b))*(walk m 0 j : ℤ) := by ring
    _ ≤ ((m : ℤ)+2)*((m : ℤ)+1)*(walk m 0 j : ℤ) :=
      mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _)
    _ = _ := by rw [← he]; ring

/-- The same coefficients count the restricted blocks for both lengths
of the unrestricted part. -/
def ExpansionProfile (s : ℕ) (S : Record) : Prop :=
  ∃ H : ℕ, ∃ c : ℕ → ℕ,
    u s S = ∑ j ∈ range H, (c j : ℤ) * walk (s-2) 0 j ∧
    w s S = ∑ j ∈ range H, (c j : ℤ) * walk s 0 j

theorem expansion_profile (hs : 13 ≤ s) {S : Record} (hS : S ∈ records s) :
    ExpansionProfile s S := by
  obtain ⟨H,c,hc⟩ := BlockWalk.BlockPositive.coefficients (BlockWalk.recordPoly_positive 0 s S)
  have hcount := BlockWalk.count_model (s := s) (by omega) hS
  exact ⟨H,c,hcount.1.trans (BlockWalk.recordValue_combination (s-2) hc),
    hcount.2.trans (BlockWalk.recordValue_combination s hc)⟩

theorem expansion_factor_of_profile (hs : 13 ≤ s) {S : Record}
    (hS : ExpansionProfile s S) : 3 * u s S ≤ w s S := by
  obtain ⟨H,c,hu,hw⟩ := hS
  rw [hu,hw,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (walk_growth (s-2) j (by omega)) (Int.natCast_nonneg (c j))
  rw [show s-2+2=s by omega] at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

theorem expansion_factor (hs : 13 ≤ s) {S : Record} (hS : S ∈ records s) :
    3 * u s S ≤ w s S := expansion_factor_of_profile hs (expansion_profile hs hS)

/-! ## §§4–7. Local inequalities, scaled by four as in verify.py.
The left end is free in the one-border case. Reflect a right-free gap first. -/
inductive Ends where
  | whole    -- no bordering pair
  | one      -- one border on the right
  | tight    -- two borders and exactly four points outside the gap
  | inner    -- two borders and at least five points outside
  deriving DecidableEq, Repr

def Ends.outsideMin : Ends → ℕ
  | .whole => 0 | .one => 2 | .tight => 4 | .inner => 5

def Ends.tau4 : Ends → ℤ
  | .whole => 0 | .one => 6 | .tight => 6 | .inner => 8

def Ends.pair4 (e : Ends) (i j : ℕ) : ℤ :=
  match e with
  | .whole => 6
  | .one => if i = 1 ∨ j = 1 then 3 else 4
  | _ => 4

def Ends.localWeight (e : Ends) (L i : ℕ) : ℤ :=
  if (i = 1 ∧ (e = .whole ∨ e = .one)) ∨ (i = L ∧ e = .whole) then 3 else 4

def BinaryOn (L : ℕ) (z : ℕ → ℤ) : Prop := ∀ i ∈ Icc 1 L, z i = 0 ∨ z i = 1
def Mixed (L : ℕ) (z : ℕ → ℤ) : Prop := ∃ i ∈ Icc 1 L, ∃ j ∈ Icc 1 L, z i ≠ z j

def pairSum (L : ℕ) (c : ℕ → ℕ → ℤ) (v z : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i - z j|

/-- Equation (4). The constant term is required only for mixed labels. -/
def Middle (L : ℕ) (whole : Bool) (R : ℕ → ℤ) : Prop :=
  ∀ z : ℕ → ℤ, BinaryOn L z → Mixed L z →
    let v := layers L R
    |8 * ∑ i ∈ Ico 1 L, (v (i+1) - v i) * (z i - z (i+1))| + 8 * R (L-1) ≤ 
      pairSum L (fun _ _ => if whole then 6 else 4) v z

def midSteps (L : ℕ) (whole : Bool) := if whole then L+1 else L+3
def row (m h j : ℕ) : ℤ := walk m h j

private theorem chooseInt_symm (m : ℕ) (k : ℤ) : chooseInt m ((m : ℤ)-k) = chooseInt m k := by
  by_cases hk : k < 0
  · simp only [chooseInt, ite_eq_left (show 0 ≤ (m : ℤ)-k by omega),
      ite_eq_right (not_le.mpr hk)]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  by_cases hm : (m : ℤ) < k
  · simp only [chooseInt, ite_eq_right (show ¬ 0 ≤ (m : ℤ)-k by omega),
      ite_eq_left (show 0 ≤ k by omega)]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  simp only [chooseInt, ite_eq_left (show 0 ≤ k by omega),
    ite_eq_left (show 0 ≤ (m : ℤ)-k by omega)]
  rw [show ((m : ℤ)-k).toNat = m-k.toNat by omega, Nat.choose_symm (by omega)]

private theorem chooseInt_zero (k : ℤ) : chooseInt 0 k = if k = 0 then 1 else 0 := by
  by_cases he : k = 0
  · subst k
    decide
  by_cases hl : k < 0
  · simp only [chooseInt, ite_eq_right (not_le.mpr hl), ite_eq_right he]
  simp only [chooseInt, ite_eq_left (show 0 ≤ k by omega), ite_eq_right he]
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Reflection with arbitrary initial height. -/
private theorem walk_reflection (m h j : ℕ) (hp : (m+h)%2 = j%2) :
    (walk m h j : ℤ) = chooseInt m (((m : ℤ)+h-j)/2) -
      chooseInt m (((m : ℤ)-h-j)/2-1) := by
  induction m generalizing j with
  | zero =>
    simp only [walk, chooseInt_zero, Nat.cast_zero, zero_add]
    have hn : ((0 : ℤ)-h-j)/2-1 ≠ 0 := by omega
    by_cases he : h = j
    · subst h
      have hneg : ((- (j : ℤ) - j)/2-1) ≠ 0 := by omega
      simp [hneg]
    · have hz : ((h : ℤ)-j)/2 ≠ 0 := by omega
      rw [ite_eq_right hn, ite_eq_right hz, ite_eq_right he, sub_zero, Nat.cast_zero]
  | succ m ih =>
    rw [walk]
    by_cases hj : j=0
    · subst j
      simp only [ite_true, add_zero, Nat.cast_succ, Nat.cast_zero, sub_zero]
      let k : ℤ := ((m : ℤ)+1+h)/2
      let l : ℤ := ((m : ℤ)+1-h)/2-1
      rw [ih 1 (by omega)]
      have hk : ((m : ℤ)+h-↑(1:ℕ))/2 = k-1 := by dsimp [k]; omega
      have hl : ((m : ℤ)-h-↑(1:ℕ))/2-1 = l-1 := by dsimp [l]; omega
      have he : l = (m : ℤ)-k := by dsimp [k,l]; omega
      change _ = chooseInt (m+1) k - chooseInt (m+1) l
      rw [hk,hl,chooseInt_step m k,chooseInt_step m l]
      have hs : chooseInt m l = chooseInt m k := by rw [he,chooseInt_symm]
      omega
    · rw [ite_eq_right hj, Nat.cast_add, ih (j+1) (by omega), ih (j-1) (by omega)]
      simp only [Nat.cast_succ]
      let k : ℤ := ((m : ℤ)+1+h-j)/2
      let l : ℤ := ((m : ℤ)+1-h-j)/2-1
      have hk₁ : ((m : ℤ)+h-((j : ℤ)+1))/2 = k-1 := by dsimp [k]; omega
      have hk₂ : ((m : ℤ)+h-(j-1 : ℕ))/2 = k := by dsimp [k]; omega
      have hl₁ : ((m : ℤ)-h-((j : ℤ)+1))/2-1 = l-1 := by dsimp [l]; omega
      have hl₂ : ((m : ℤ)-h-(j-1 : ℕ))/2-1 = l := by dsimp [l]; omega
      rw [hk₁,hk₂,hl₁,hl₂]
      change _ = chooseInt (m+1) k - chooseInt (m+1) l
      rw [chooseInt_step m k,chooseInt_step m l]
      omega

/-- The closed form makes verification of the finite certificates inexpensive. -/
private def fastRow (m h j : ℕ) : ℤ :=
  if (m+h)%2 = j%2 then
    (if 0 ≤ ((m : ℤ)+h-j)/2 then (Nat.fast_choose m (((m : ℤ)+h-j)/2).toNat : ℤ) else 0) -
      (if 0 ≤ ((m : ℤ)-h-j)/2-1 then
        (Nat.fast_choose m (((m : ℤ)-h-j)/2-1).toNat : ℤ) else 0)
  else 0

private theorem fastRow_eq (m h : ℕ) : fastRow m h = row m h := by
  funext j
  unfold fastRow row
  by_cases hp : (m+h)%2 = j%2
  · rw [ite_eq_left hp,walk_reflection m h j hp]
    simp only [chooseInt,← Nat.choose_eq_fast_choose]
  · rw [ite_eq_right hp,walk_zero_of_parity _ _ _ hp,Nat.cast_zero]

/-- A linear expression in the row values commutes with finite combinations. -/
private def ProfileLinear (f : (ℕ → ℤ) → ℤ) : Prop :=
  ∀ (H : ℕ) (c : ℕ → ℤ) (P : ℕ → ℕ → ℤ),
    f (fun j => ∑ h ∈ range H, c h * P h j) = ∑ h ∈ range H, c h * f (P h)

private theorem ProfileLinear.eval (j : ℕ) : ProfileLinear (fun R => R j) :=
  fun _ _ _ => rfl

private theorem ProfileLinear.scale {f : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f) (a : ℤ) :
    ProfileLinear (fun R => a*f R) := by
  intro H c P
  dsimp only
  rw [hf, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem ProfileLinear.add {f g : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f)
    (hg : ProfileLinear g) : ProfileLinear (fun R => f R+g R) := by
  intro H c P
  dsimp only
  rw [hf, hg]
  simp only [mul_add, sum_add_distrib]

private theorem ProfileLinear.sub {f g : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f)
    (hg : ProfileLinear g) : ProfileLinear (fun R => f R-g R) := by
  intro H c P
  dsimp only
  rw [hf, hg]
  simp only [mul_sub, sum_sub_distrib]

private theorem ProfileLinear.sum {α : Type} (I : Finset α) {f : α → (ℕ → ℤ) → ℤ}
    (hf : ∀ i ∈ I, ProfileLinear (f i)) : ProfileLinear (fun R => ∑ i ∈ I, f i R) := by
  intro H c P
  calc
    _ = ∑ i ∈ I, ∑ h ∈ range H, c h * f i (P h) := sum_congr rfl fun i hi => hf i hi H c P
    _ = _ := by rw [sum_comm]; simp only [Finset.mul_sum]

private theorem layerLinear (L i : ℕ) : ProfileLinear (fun R => layers L R i) :=
  ProfileLinear.sum _ fun _ _ => ProfileLinear.eval _

private theorem layers_order (L i j : ℕ) {R : ℕ → ℤ} (hR : ∀ k, 0 ≤ R k)
    (hij : min i (L+1-i) ≤ min j (L+1-j)) :
    layers L R i ≤ layers L R j :=
  sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun _ _ _ => hR _)

private def smallerLayer (L i j : ℕ) : ℕ :=
  if min i (L+1-i) ≤ min j (L+1-j) then i else j

private theorem min_layers (L i j : ℕ) {R : ℕ → ℤ} (hR : ∀ k, 0 ≤ R k) :
    min (layers L R i) (layers L R j) = layers L R (smallerLayer L i j) := by
  unfold smallerLayer
  split_ifs with he
  · exact min_eq_left (layers_order L i j hR he)
  · exact min_eq_right (layers_order L j i hR (le_of_not_ge he))

private def linearPairs (L : ℕ) (c : ℕ → ℕ → ℤ) (z R : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * layers L R (smallerLayer L i j) * |z i-z j|

private theorem linearPairs_eq (L : ℕ) (c : ℕ → ℕ → ℤ) (z R : ℕ → ℤ) (hR : ∀ k, 0 ≤ R k) :
    linearPairs L c z R = pairSum L c (layers L R) z := by
  simp only [linearPairs, pairSum, min_layers L _ _ hR]

private theorem linearPairsLinear (L : ℕ) (c : ℕ → ℕ → ℤ) (z : ℕ → ℤ) :
    ProfileLinear (linearPairs L c z) := by
  unfold linearPairs
  apply ProfileLinear.sum
  intro i _
  apply ProfileLinear.sum
  intro j _
  conv => enter [1,R]; rw [mul_comm _ |z i-z j|]
  exact ((layerLinear L (smallerLayer L i j)).scale (c i j)).scale |z i-z j|

private theorem sum_linear_abs_le {m : ℕ} {R : ℕ → ℤ} (hR : Rows m R)
    {f g b : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f) (hg : ProfileLinear g)
    (hb : ProfileLinear b)
    (h : ∀ a : ℕ, |f (row m a)| + g (row m a) ≤ b (row m a)) :
    |f R| + g R ≤ b R := by
  obtain ⟨H, c, hc⟩ := hR
  have he : R = fun j => ∑ a ∈ range H, (c a : ℤ) * row m a j := funext hc
  rw [he, hf, hg, hb]
  calc
    _ ≤ (∑ a ∈ range H, |(c a : ℤ)*f (row m a)|) +
        ∑ a ∈ range H, (c a : ℤ)*g (row m a) :=
      add_le_add_left (abs_sum_le_sum_abs _ _) _
    _ ≤ _ := by
      simp_rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (c _)), ← sum_add_distrib, ← mul_add]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (Int.natCast_nonneg _)

private theorem rows_nonneg {m : ℕ} {R : ℕ → ℤ} (hR : Rows m R) (j : ℕ) : 0 ≤ R j := by
  obtain ⟨H, c, hc⟩ := hR
  rw [hc]
  exact sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

private theorem layers_zero (L i : ℕ) {R : ℕ → ℤ}
    (h : ∀ j ≤ L-1, j%2 = (L-1)%2 → R j = 0) : layers L R i = 0 := by
  apply sum_eq_zero
  intro a ha
  have hlt := mem_range.mp ha
  have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
  exact h _ (by omega) (by omega)

private def middleLinear (L : ℕ) (z R : ℕ → ℤ) : ℤ :=
  8 * ∑ i ∈ Ico 1 L, (layers L R (i+1)-layers L R i)*(z i-z (i+1))

private theorem middleLinear_linear (L : ℕ) (z : ℕ → ℤ) :
    ProfileLinear (middleLinear L z) := by
  unfold middleLinear
  apply ProfileLinear.scale _ 8
  apply ProfileLinear.sum
  intro i _
  simpa only [mul_comm _ (z i-z (i+1))] using
    ((layerLinear L (i+1)).sub (layerLinear L i)).scale (z i-z (i+1))

/-- The signed amount leaving a position along the comparison edges. -/
private def divergence (L : ℕ) (x : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  (∑ j ∈ Icc (i+2) L, x i j) - ∑ j ∈ Icc 1 (i-2), x j i

private theorem divergence_sum (L : ℕ) (x : ℕ → ℕ → ℤ) (z : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, divergence L x i * z i) =
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, x i j * (z i-z j) := by
  simp only [divergence,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub]
  congr 1
  calc
    _ = ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, if j+2 ≤ i then x j i*z i else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_Icc] at hi ⊢
      omega
    _ = ∑ j ∈ Icc 1 L, ∑ i ∈ Icc 1 L, if j+2 ≤ i then x j i*z i else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_Icc]
      omega

private theorem divergence_bound (L : ℕ) (x c : ℕ → ℕ → ℤ) (z : ℕ → ℤ)
    (hc : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc (i+2) L, |x i j| ≤ c i j) :
    |∑ i ∈ Icc 1 L, divergence L x i * z i| ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * |z i-z j| := by
  rw [divergence_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i hi j hj) (abs_nonneg _)

private def adjacentDivergence (L : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  (if i < L then x i else 0) - (if 1 < i then x (i-1) else 0)

private theorem adjacentDivergence_sum (L : ℕ) (x z : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, adjacentDivergence L x i * z i) =
      ∑ i ∈ Ico 1 L, x i * (z i - z (i+1)) := by
  simp only [adjacentDivergence,sub_mul,Finset.sum_sub_distrib,mul_sub,ite_mul,zero_mul,← sum_filter]
  have h : (Icc 1 L).filter (· < L) = Ico 1 L := by ext k; simp [mem_Icc]; omega
  rw [h]
  congr 1
  refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_Icc] at hi
    exact mem_Ico.mpr (by omega)
  · intro i hi
    simp only [mem_Ico] at hi
    simp only [mem_filter,mem_Icc]
    omega
  · intro i hi
    simp only [mem_filter,mem_Icc] at hi
    omega
  · intro i _
    omega
  · intro i hi
    simp only [mem_filter,mem_Icc] at hi
    rw [show i-1+1 = i by omega]

private def comparisonPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 L ×ˢ Icc 1 L).filter (fun ij => ij.1+2 ≤ ij.2)

private theorem comparisonPairs_sum (L : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ ij ∈ comparisonPairs L, f ij.1 ij.2) =
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, f i j := by
  simp only [comparisonPairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_Icc]
  omega

private def cycleVertex (L i : ℕ) : ℕ :=
  (if L = 12 then #[1,12,2,4,6,8,10,3,5,7,9,11]
    else #[1,13,2,4,6,8,10,12,3,5,7,9,11])[i]?.getD 0

private def cyclePair (L i : ℕ) : ℕ × ℕ :=
  (min (cycleVertex L i) (cycleVertex L ((i+1)%L)),
    max (cycleVertex L i) (cycleVertex L ((i+1)%L)))

private def cyclePairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (cyclePair L)

private theorem cycle_valid {L : ℕ} (hL : L = 12 ∨ L = 13) :
    (∀ i ∈ Icc 1 L, ∃ k ∈ range L, cycleVertex L k = i) ∧
    (∀ i ∈ range L, cyclePair L i ∈ comparisonPairs L) ∧
    (∀ i ∈ range L, ∀ j ∈ range L, cyclePair L i = cyclePair L j → i=j) := by
  rcases hL with rfl | rfl <;> decide +kernel

private theorem abs_min_max_sub (a b : ℕ) (z : ℕ → ℤ) :
    |z (min a b) - z (max a b)| = |z a - z b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,abs_sub_comm]

private theorem cycle_sum_next (L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℤ) :
    (∑ i ∈ range L, f ((i+1)%L)) = ∑ i ∈ range L, f i := by
  refine sum_nbij' (fun i => (i+1)%L) (fun i => if i=0 then L-1 else i-1) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro i hi
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro i hi
    simp only [mem_range] at hi ⊢
    split_ifs <;> omega
  · intro i hi
    have hi' := mem_range.mp hi
    by_cases he : i+1 = L
    · rw [he,Nat.mod_self,ite_eq_left rfl]
      omega
    · rw [Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
      omega
  · intro i hi
    have hi' := mem_range.mp hi
    by_cases he : i=0
    · subst i
      rw [ite_eq_left rfl,show L-1+1=L by omega,Nat.mod_self]
    · rw [ite_eq_right he,show i-1+1=i by omega,Nat.mod_eq_of_lt hi']

private theorem cycle_cuts (L : ℕ) (hL : L = 12 ∨ L = 13) (z : ℕ → ℤ)
    (hm : Mixed L z) :
    2 ≤ ∑ ij ∈ cyclePairs L, |z ij.1-z ij.2| := by
  obtain ⟨hc,he,hinj⟩ := cycle_valid hL
  have hp : 1 ≤ L := by omega
  let d := fun i => z (cycleVertex L i) - z (cycleVertex L ((i+1)%L))
  have h0 : ∑ i ∈ range L, d i = 0 := by
    dsimp only [d]
    rw [sum_sub_distrib,cycle_sum_next L hp (fun i => z (cycleVertex L i)),sub_self]
  have hx : ∃ i ∈ range L, d i ≠ 0 := by
    by_contra! hh
    have hconst (j : ℕ) (hj : j < L) :
        z (cycleVertex L j) = z (cycleVertex L 0) := by
      induction j with
      | zero => rfl
      | succ i ih =>
        have hd := hh i (mem_range.mpr (by omega))
        dsimp only [d] at hd
        rw [Nat.mod_eq_of_lt hj] at hd
        exact (sub_eq_zero.mp hd).symm.trans (ih (by omega))
    obtain ⟨i,hi,j,hj,hz⟩ := hm
    obtain ⟨i',hi',rfl⟩ := hc i hi
    obtain ⟨j',hj',rfl⟩ := hc j hj
    exact hz ((hconst i' (mem_range.mp hi')).trans (hconst j' (mem_range.mp hj')).symm)
  obtain ⟨i,hi,hd⟩ := hx
  have hd1 : 1 ≤ |d i| := by
    by_cases h : 0 ≤ d i
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg (by omega : d i < 0)]; omega
  have hsum := sum_erase_add (range L) d hi
  rw [h0,add_eq_zero_iff_eq_neg] at hsum
  have hrest := abs_sum_le_sum_abs d ((range L).erase i)
  rw [hsum,abs_neg] at hrest
  have htot := sum_erase_add (range L) (fun i => |d i|) hi
  have h' : 2 ≤ ∑ j ∈ range L, |d j| := by omega
  unfold cyclePairs
  rw [sum_image (fun i hi j hj hij => hinj i hi j hj hij)]
  simpa only [cyclePair,d,abs_min_max_sub] using h'

private def IntervalTransferData.at (D : IntervalTransferData) (i : ℕ) : ℤ :=
  D.values[i]?.getD 0

private def IntervalTransferData.send (D : IntervalTransferData) (i j : ℕ) : ℤ :=
  (D.transfers[i]?.getD #[])[j]?.getD 0

private def middleSlope (v : ℕ → ℤ) (i : ℕ) : ℤ := 8*(v (i+1)-v i)

private def MiddleCertificate (L : ℕ) (whole : Bool) (R : ℕ → ℤ)
    (D : IntervalTransferData) : Prop :=
  (∀ i ∈ Icc 1 L, D.at i = layers L R i) ∧
  D.terminal = R (L-1) ∧
  (∀ i ∈ Icc 1 L, divergence L D.send i = adjacentDivergence L (middleSlope D.at) i) ∧
  ∀ i ∈ Icc 1 L, ∀ j ∈ Icc (i+2) L,
    |D.send i j| ≤ (if whole then 6 else 4) * min (D.at i) (D.at j) -
      (if (i,j) ∈ cyclePairs L then 4 * D.terminal else 0)

private instance (L : ℕ) (whole : Bool) (R : ℕ → ℤ) (D : IntervalTransferData) :
    Decidable (MiddleCertificate L whole R D) := by
  unfold MiddleCertificate
  infer_instance

private theorem middle_of_certificate {L : ℕ} {whole : Bool} {R : ℕ → ℤ}
    (hL : L = 12 ∨ L = 13) (hR : 0 ≤ R (L-1)) {D : IntervalTransferData}
    (hc : MiddleCertificate L whole R D) : Middle L whole R := by
  obtain ⟨hv,ht,hd,hcap⟩ := hc
  intro z hz hm
  let c : ℤ := if whole then 6 else 4
  change |middleLinear L z R| + 8*R (L-1) ≤ pairSum L (fun _ _ => c) (layers L R) z
  have hlinear : middleLinear L z R = ∑ i ∈ Icc 1 L, divergence L D.send i*z i := by
    unfold middleLinear
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Ico 1 L, middleSlope D.at i * (z i-z (i+1)) := by
        apply sum_congr rfl
        intro i hi
        have h := mem_Ico.mp hi
        simp only [middleSlope,hv i (mem_Icc.mpr (by omega)),hv (i+1) (mem_Icc.mpr (by omega)),mul_assoc]
      _ = _ := by
        rw [← adjacentDivergence_sum]
        exact sum_congr rfl fun i hi => by rw [hd i hi]
  rw [hlinear]
  have hb := divergence_bound L D.send
    (fun i j => c * min (D.at i) (D.at j) -
      (if (i,j) ∈ cyclePairs L then 4*D.terminal else 0)) z hcap
  simp only [sub_mul,sum_sub_distrib] at hb
  have hfull : (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c * min (D.at i) (D.at j) * |z i-z j|) =
      pairSum L (fun _ _ => c) (layers L R) z := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hj' := mem_Icc.mp hj
    rw [hv i hi,hv j (mem_Icc.mpr (by omega))]
  obtain ⟨_,he,_⟩ := cycle_valid hL
  have hsub : cyclePairs L ⊆ comparisonPairs L := by
    intro ij hij
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hij
    exact he i hi
  have hres : (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L,
      (if (i,j) ∈ cyclePairs L then 4*D.terminal else 0) * |z i-z j|) =
      (4*R (L-1))*∑ ij ∈ cyclePairs L, |z ij.1-z ij.2| := by
    rw [← comparisonPairs_sum]
    simp only [ite_mul,zero_mul,← sum_filter,ht,Finset.mul_sum]
    congr 1
    ext ij
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hsub h,h⟩⟩
  rw [hfull,hres] at hb
  have he' := mul_le_mul_of_nonneg_left (cycle_cuts L hL z hm) (show 0 ≤ 4*R (L-1) by omega)
  linarith only [hb,he']

private def ValidMiddleTable (L : ℕ) (whole : Bool) : Prop :=
  ∀ h ∈ range (midSteps L whole + L), (h + midSteps L whole)%2 = (L-1)%2 →
    MiddleCertificate L whole (fastRow (midSteps L whole) h)
      (intervalData (if whole then 1 else 0) L h)

private instance (L : ℕ) (whole : Bool) : Decidable (ValidMiddleTable L whole) :=
  decidableDforallFinset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem valid_middle_table {L : ℕ} (hL : L = 12 ∨ L = 13) (whole : Bool) :
    ValidMiddleTable L whole := by
  rcases hL with rfl | rfl <;> cases whole <;> decide +kernel

/-- The 56 single-walk instances. Both parities of L are needed. -/
theorem middle_finite (L : ℕ) (whole : Bool) (hL : L = 12 ∨ L = 13)
    (h : ℕ) (hh : h ≤ midSteps L whole + (L-1))
    (hp : (h + midSteps L whole)%2 = (L-1)%2) :
    Middle L whole (row (midSteps L whole) h) := by
  have hc := valid_middle_table hL whole h (mem_range.mpr (by omega)) hp
  exact middle_of_certificate (whole := whole) (D := intervalData (if whole then 1 else 0) L h)
    hL (show 0 ≤ row (midSteps L whole) h (L-1) from Int.natCast_nonneg _)
    (fastRow_eq (midSteps L whole) h ▸ hc)

theorem middle_base (L : ℕ) (whole : Bool) (hL : L = 12 ∨ L = 13)
    (R : ℕ → ℤ) (hR : Rows (midSteps L whole) R) : Middle L whole R := by
  intro z hz hm
  let p := fun _ _ : ℕ => if whole then (6 : ℤ) else 4
  change |middleLinear L z R| + 8*R (L-1) ≤ pairSum L p (layers L R) z
  rw [← linearPairs_eq L p z R (rows_nonneg hR)]
  apply sum_linear_abs_le hR (middleLinear_linear _ _)
    ((ProfileLinear.eval (L-1)).scale 8) (linearPairsLinear _ _ _)
  intro a
  rw [linearPairs_eq L p z (row (midSteps L whole) a) (fun _ => Int.natCast_nonneg _)]
  by_cases hh : a ≤ midSteps L whole + (L-1)
  · by_cases hp : (a + midSteps L whole)%2 = (L-1)%2
    · exact middle_finite L whole hL a hh hp z hz hm
    · have h (k : ℕ) (hk : k ≤ L-1) (hpar : k%2 = (L-1)%2) :
          row (midSteps L whole) a k = 0 := by unfold row; rw [walk_zero_of_parity _ _ _ (by omega), Nat.cast_zero]
      simp [middleLinear, pairSum, layers_zero L _ h, h (L-1) le_rfl rfl]
  · have h (k : ℕ) (hk : k ≤ L-1) (_ : k%2 = (L-1)%2) :
        row (midSteps L whole) a k = 0 := by unfold row; rw [walk_zero_of_far _ _ _ (by omega), Nat.cast_zero]
    simp [middleLinear, pairSum, layers_zero L _ h, h (L-1) le_rfl rfl]

/-- The two rows of edge-disjoint paths on page 5, in triangle inequality form. -/
private abbrev Edge := Σ _ : ℕ, ℕ

private def comparisonEdges (L : ℕ) : Finset Edge :=
  (Icc 1 L).sigma (fun i => Icc (i+2) L)

private def detourPlus (L : ℕ) : Finset Edge :=
  insert ⟨1,L-1⟩ (((Icc 4 (L-2)).image (fun k => ⟨1,k⟩)) ∪
    ((Icc 3 (L-3)).image (fun k => ⟨k,L-1⟩)))
private def detourMinus (L : ℕ) : Finset Edge :=
  insert ⟨2,L⟩ (((Icc 4 (L-2)).image (fun k => ⟨2,k⟩)) ∪
    ((Icc 3 (L-3)).image (fun k => ⟨k,L⟩)))

private theorem mem_detourPlus (L i j : ℕ) :
    (⟨i,j⟩ : Edge) ∈ detourPlus L ↔
      (i = 1 ∧ (j = L-1 ∨ 4 ≤ j ∧ j ≤ L-2)) ∨ (3 ≤ i ∧ i ≤ L-3 ∧ j = L-1) := by
  simp only [detourPlus, mem_insert, mem_union, mem_image, Sigma.mk.injEq,
    heq_eq_eq, mem_Icc]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k,hk,rfl,rfl⟩) <;> tauto
  · rintro (⟨rfl, (rfl | hj)⟩ | ⟨ha,hb,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨_,hj,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,⟨ha,hb⟩,rfl,rfl⟩)

private theorem mem_detourMinus (L i j : ℕ) :
    (⟨i,j⟩ : Edge) ∈ detourMinus L ↔
      (i = 2 ∧ (j = L ∨ 4 ≤ j ∧ j ≤ L-2)) ∨ (3 ≤ i ∧ i ≤ L-3 ∧ j = L) := by
  simp only [detourMinus, mem_insert, mem_union, mem_image, Sigma.mk.injEq,
    heq_eq_eq, mem_Icc]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k,hk,rfl,rfl⟩) <;> tauto
  · rintro (⟨rfl, (rfl | hj)⟩ | ⟨ha,hb,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨_,hj,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,⟨ha,hb⟩,rfl,rfl⟩)

private theorem detour_signed (L : ℕ) (hL : 6 ≤ L) (z : ℕ → ℤ) :
    (∑ e ∈ detourPlus L, (z e.1-z e.2)) - (∑ e ∈ detourMinus L, (z e.1-z e.2)) =
      ((L : ℤ)-4) * (z 1 + z L - z 2 - z (L-1)) := by
  have hePlus : Disjoint ((Icc 4 (L-2)).image (fun k => (⟨1,k⟩ : Edge)))
      ((Icc 3 (L-3)).image (fun k => (⟨k,L-1⟩ : Edge))) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    obtain ⟨a, ha, h⟩ := mem_image.mp hi
    obtain ⟨b, hb, h'⟩ := mem_image.mp hj
    simp only [Sigma.mk.injEq, heq_eq_eq, mem_Icc] at h h' hb
    omega
  have heMinus : Disjoint ((Icc 4 (L-2)).image (fun k => (⟨2,k⟩ : Edge)))
      ((Icc 3 (L-3)).image (fun k => (⟨k,L⟩ : Edge))) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    obtain ⟨a, ha, h⟩ := mem_image.mp hi
    obtain ⟨b, hb, h'⟩ := mem_image.mp hj
    simp only [Sigma.mk.injEq, heq_eq_eq, mem_Icc] at h h' hb
    omega
  have hnPlus : (⟨1,L-1⟩ : Edge) ∉
      (Icc 4 (L-2)).image (fun k => (⟨1,k⟩ : Edge)) ∪
      (Icc 3 (L-3)).image (fun k => (⟨k,L-1⟩ : Edge)) := by
    simp only [mem_union, mem_image, Sigma.mk.injEq, heq_eq_eq, mem_Icc]
    rintro (⟨k,hk,_,h⟩ | ⟨k,hk,h,_⟩) <;> omega
  have hnMinus : (⟨2,L⟩ : Edge) ∉
      (Icc 4 (L-2)).image (fun k => (⟨2,k⟩ : Edge)) ∪
      (Icc 3 (L-3)).image (fun k => (⟨k,L⟩ : Edge)) := by
    simp only [mem_union, mem_image, Sigma.mk.injEq, heq_eq_eq, mem_Icc]
    rintro (⟨k,hk,_,h⟩ | ⟨k,hk,h,_⟩) <;> omega
  rw [detourPlus, detourMinus, sum_insert hnPlus, sum_insert hnMinus,
    sum_union hePlus, sum_union heMinus]
  have fstInj (i : ℕ) : Function.Injective (fun k => (⟨i,k⟩ : Edge)) :=
    fun a b h => (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq
  have sndInj (j : ℕ) : Function.Injective (fun k => (⟨k,j⟩ : Edge)) :=
    fun a b h => congrArg Sigma.fst h
  rw [sum_image (fstInj 1).injOn, sum_image (fstInj 2).injOn,
    sum_image (sndInj (L-1)).injOn, sum_image (sndInj L).injOn]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc]
  have h1 : L-2+1-4 = L-5 := by omega
  have h2 : L-3+1-3 = L-5 := by omega
  rw [h1,h2, Nat.cast_sub (by omega : 5 ≤ L)]
  push_cast
  ring

private theorem detour_used (L : ℕ) (hL : 6 ≤ L) (z : ℕ → ℤ) :
    ((L : ℤ)-4) * |z 1 + z L - z 2 - z (L-1)| ≤ 
      ∑ e ∈ detourPlus L ∪ detourMinus L, |z e.1-z e.2| := by
  have hd : Disjoint (detourPlus L) (detourMinus L) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    rw [mem_detourPlus] at hi
    rw [mem_detourMinus] at hj
    omega
  have hh : 0 ≤ (L : ℤ)-4 := by omega
  rw [show ((L : ℤ)-4) * |z 1 + z L - z 2 - z (L-1)| =
    |((L : ℤ)-4) * (z 1 + z L - z 2 - z (L-1))| by rw [abs_mul, abs_of_nonneg hh],
    ← detour_signed L hL z, sum_union hd]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))

theorem detour (L : ℕ) (hL : 6 ≤ L) (z : ℕ → ℤ) :
    ((L : ℤ)-4) * |z 1 + z L - z 2 - z (L-1)| ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i - z j| := by
  refine (detour_used L hL z).trans ?_
  rw [sum_sigma' (Icc 1 L) (fun i => Icc (i+2) L) (fun i j => |z i-z j|)]
  apply sum_le_sum_of_subset_of_nonneg
  · rintro ⟨i,j⟩ h
    simp only [mem_union, mem_detourPlus, mem_detourMinus, mem_sigma, mem_Icc] at h ⊢
    omega
  · exact fun _ _ _ => abs_nonneg _

private theorem layers_first (L : ℕ) (R : ℕ → ℤ) (hL : 1 ≤ L) :
    layers L R 1 = R (L-1) := by
  rw [layers,show min 1 (L+1-1) = 1 by omega]
  simp

private theorem layers_last (L : ℕ) (R : ℕ → ℤ) (hL : 1 ≤ L) :
    layers L R L = R (L-1) := by
  rw [layers,show min L (L+1-L) = 1 by omega]
  simp

private theorem layers_trim {L i : ℕ} (hL : 2 ≤ L) (hi : i ∈ Icc 1 L)
    (R : ℕ → ℤ) : layers L R i = R (L-1) + layers (L-2) R (i-1) := by
  have h := mem_Icc.mp hi
  unfold layers
  rw [show min i (L+1-i) = min (i-1) (L-2+1-(i-1))+1 by omega, sum_range_succ']
  simp only [mul_zero,Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro a ha
  congr 1
  omega

private theorem layers_second {L : ℕ} (hL : 3 ≤ L) (R : ℕ → ℤ) :
    layers L R 2 = R (L-1) + R (L-3) := by
  rw [layers_trim (by omega : 2 ≤ L) (mem_Icc.mpr (by omega)), layers_first _ _ (by omega)]
  congr 2

private theorem layers_penultimate {L : ℕ} (hL : 3 ≤ L) (R : ℕ → ℤ) :
    layers L R (L-1) = R (L-1) + R (L-3) := by
  rw [layers_trim (by omega : 2 ≤ L) (mem_Icc.mpr (by omega)),
    show L-1-1=L-2 by omega, layers_last _ _ (by omega)]
  congr 2

private theorem trim_Icc_sum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (f : ℕ → ℤ) :
    (∑ i ∈ Icc (a-1) (b-1), f (i+1)) = ∑ i ∈ Icc a b, f i := by
  refine sum_nbij' (·+1) (·-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro i hi; simp only [mem_Icc] at hi ⊢; omega

private theorem pairSum_trim {L : ℕ} (hL : 4 ≤ L) (R z : ℕ → ℤ)
    (hR : ∀ j, 0 ≤ R j) (c : ℕ → ℕ → ℤ) (c₀ : ℤ)
    (hc : ∀ i j, 2 ≤ i → i+2 ≤ j → j ≤ L-1 → c i j = c₀) :
    pairSum L c (layers L R) z =
      pairSum (L-2) (fun _ _ => c₀) (layers (L-2) R) (fun i => z (i+1)) +
        R (L-1) * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * |z i-z j|) := by
  let v := fun i => layers (L-2) R (i-1)
  have hsplit :
      pairSum L c (layers L R) z = pairSum L c v z +
        R (L-1) * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * |z i-z j|) := by
    unfold pairSum
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hj' : j ∈ Icc 1 L := by
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      obtain ⟨_,_⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr (by omega)
    rw [layers_trim (by omega) hi,layers_trim (by omega) hj', min_add_add_left]
    unfold v
    ring
  rw [hsplit]
  congr 1
  have h0 : v 1 = 0 := by simp [v,layers]
  have hlast : v L = 0 := by simp [v,layers,show L-2+1-(L-1) = 0 by omega]
  have hv (i : ℕ) : 0 ≤ v i := sum_nonneg (fun _ _ => hR _)
  unfold pairSum
  have houter :
      (∑ i ∈ Icc 2 (L-1), ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i-z j|) =
        ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i-z j| := by
    apply sum_subset
    · intro i hi
      exact mem_Icc.mpr (by have := mem_Icc.mp hi; omega)
    · intro i hi hi'
      simp only [mem_Icc] at hi hi'
      have h : v i = 0 := by
        rcases (show i=1 ∨ i=L by omega) with rfl | rfl
        · exact h0
        · exact hlast
      simp [h,min_eq_left (hv _)]
  rw [← houter]
  have hindex : (∑ i ∈ Icc 1 (L-2), ∑ j ∈ Icc (i+2) (L-2),
      c₀ * min (layers (L-2) R i) (layers (L-2) R j) * |z (i+1)-z (j+1)|) =
      ∑ i ∈ Icc 2 (L-1), ∑ j ∈ Icc (i+2) (L-1), c₀ * min (v i) (v j) * |z i-z j| := by
    conv_rhs =>
      rw [← trim_Icc_sum (a := 2) (b := L-1) (by omega) (by omega)]
    apply sum_congr (by congr 1)
    intro i hi
    rw [← trim_Icc_sum (a := i+1+2) (b := L-1) (by omega) (by omega)]
    apply sum_congr (by congr 1)
    intro j hj
    simp [v]
  rw [hindex]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_Icc.mp hi
  have hinner :
      (∑ j ∈ Icc (i+2) (L-1), c i j * min (v i) (v j) * |z i-z j|) =
        ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i-z j| := by
    apply sum_subset
    · intro j hj
      exact mem_Icc.mpr (by have := mem_Icc.mp hj; omega)
    · intro j hj hj'
      simp only [mem_Icc] at hj hj'
      rw [show j=L by omega,hlast,min_eq_right (hv _)]
      simp
  rw [← hinner]
  apply sum_congr rfl
  intro j hj
  rw [hc i j hi'.1 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2]


private theorem middleLinear_trim {L : ℕ} (hL : 4 ≤ L) (R z : ℕ → ℤ) :
    middleLinear L z R =
      middleLinear (L-2) (fun i => z (i+1)) R +
        8 * R (L-3) * (z 1 + z L - z 2 - z (L-1)) := by
  let f := fun i => (layers L R (i+1)-layers L R i)*(z i-z (i+1))
  unfold middleLinear
  change 8 * (∑ i ∈ Ico 1 L, f i) = _
  have he := sum_Ico_succ_top (by omega : 1 ≤ L-1) f
  rw [show L-1+1=L by omega] at he
  rw [he]
  rw [← sum_Ico_consecutive f (by omega : 1 ≤ 2) (by omega : 2 ≤ L-1)]
  rw [show Ico 1 2 = {1} by decide,sum_singleton]
  have hs :
      (∑ i ∈ Ico 2 (L-1), f i) =
        ∑ i ∈ Ico 1 (L-2),
          (layers (L-2) R (i+1)-layers (L-2) R i)*(z (i+1)-z (i+1+1)) := by
    rw [show 2=1+1 by omega,show L-1=(L-2)+1 by omega,← sum_Ico_add' f 1 (L-2) 1]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    unfold f
    rw [layers_trim (i := i+1+1) (by omega) (mem_Icc.mpr (by omega)),
      layers_trim (i := i+1) (by omega) (mem_Icc.mpr (by omega))]
    simp
  rw [hs]
  simp only [f, show L-1+1=L by omega]
  rw [layers_first L R (by omega),layers_last L R (by omega),
    layers_second (by omega : 3 ≤ L) R,layers_penultimate (by omega : 3 ≤ L) R]
  ring

private theorem mem_comparisonPairs (L i j : ℕ) :
    (i,j) ∈ comparisonPairs L ↔ 1 ≤ i ∧ i+2 ≤ j ∧ j ≤ L := by
  simp only [comparisonPairs,mem_filter,mem_product,mem_Icc]
  omega

private theorem two_erasures_card (B : Finset ℕ) (i : ℕ) :
    (B.card : ℤ)-2 ≤ (((B.erase (i-1)).erase (i+1)).card : ℤ) := by
  have h₁ := pred_card_le_card_erase (s := B) (a := i-1)
  have h₂ := pred_card_le_card_erase (s := B.erase (i-1)) (a := i+1)
  omega

private theorem comparison_card_lower {L : ℕ} (z : ℕ → ℤ)
    (A B : Finset ℕ) (hA : A ⊆ Icc 1 L) (hB : B ⊆ Icc 1 L)
    (hneq : ∀ i ∈ A, ∀ j ∈ B, z i ≠ z j) :
    (A.card : ℤ)*((B.card : ℤ)-2) ≤ 
      (((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card : ℤ) := by
  let C := A.sigma (fun i => (B.erase (i-1)).erase (i+1))
  have hmem (x : Edge) (hx : x ∈ C) :
      x.1 ∈ A ∧ x.2 ∈ B ∧ (x.1+2 ≤ x.2 ∨ x.2+2 ≤ x.1) := by
    obtain ⟨hi,hj⟩ := mem_sigma.mp hx
    simp only [mem_erase] at hj
    exact ⟨hi,hj.2.2,by
      have hn : x.1 ≠ x.2 := fun h => hneq x.1 hi x.2 hj.2.2 (congrArg z h)
      omega⟩
  have hcard : C.card ≤ ((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card := by
    apply card_le_card_of_injOn (s := C) (fun x => (min x.1 x.2,max x.1 x.2))
    · intro x hx
      obtain ⟨hi,hj,hd⟩ := hmem x hx
      have h₁ := mem_Icc.mp (hA hi)
      have h₂ := mem_Icc.mp (hB hj)
      have hn := hneq _ hi _ hj
      change (min x.1 x.2,max x.1 x.2) ∈ (comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)
      rcases hd with h | h
      · rw [min_eq_left (by omega),max_eq_right (by omega),mem_filter,mem_comparisonPairs]
        exact ⟨by omega,hn⟩
      · rw [min_eq_right (by omega),max_eq_left (by omega),mem_filter,mem_comparisonPairs]
        exact ⟨by omega,Ne.symm hn⟩
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
      obtain ⟨hi,hj,ha⟩ := hmem ⟨i,j⟩ hi
      obtain ⟨hk,hl,hb⟩ := hmem ⟨k,l⟩ hk
      change (min i j,max i j) = (min k l,max k l) at he
      have heq : (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
        simp only [Prod.mk.injEq] at he
        omega
      rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (hneq _ hi _ hl rfl).elim
  have hC : ((C.card : ℤ)) =
      ∑ i ∈ A, ((((B.erase (i-1)).erase (i+1)).card : ℤ)) := by
    simp [C,card_sigma]
  have h' : (C.card : ℤ) ≤ (((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card : ℤ) := by
    exact_mod_cast hcard
  rw [hC] at h'
  refine le_trans ?_ h'
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun i _ => two_erasures_card B i)

private theorem comparison_mass {L : ℕ} (hL : 6 ≤ L) (z : ℕ → ℤ)
    (hz : BinaryOn L z) (hm : Mixed L z) :
    (L : ℤ)-3 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i-z j| := by
  let A := (Icc 1 L).filter (fun i => z i = 0)
  let B := (Icc 1 L).filter (fun i => z i ≠ 0)
  have hA : A ⊆ Icc 1 L := filter_subset _ _
  have hB : B ⊆ Icc 1 L := filter_subset _ _
  have hn (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ B) : z i ≠ z j := by
    rw [(mem_filter.mp hi).2]
    exact Ne.symm (mem_filter.mp hj).2
  have hcards : A.card+B.card=L := by
    simpa only [A,B,Nat.card_Icc,add_tsub_cancel_right] using
      Finset.card_filter_add_card_filter_not (s := Icc 1 L) (fun i => z i=0)
  obtain ⟨i,hi,j,hj,hneq⟩ := hm
  have hpos : 0 < A.card ∧ 0 < B.card := by
    rcases hz i hi with h₀ | h₁
    · exact ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h₀⟩⟩,
        card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,by omega⟩⟩⟩
    · rcases hz j hj with h₀ | h₁'
      · exact ⟨card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,h₀⟩⟩,
          card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩⟩
      · omega
  have hprod (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (ht : a+b=L) :
      (L : ℤ)-3 ≤ (a : ℤ)*((b : ℤ)-2) := by
    have h := mul_nonneg (show 0 ≤ (a : ℤ)-1 by omega) (show 0 ≤ (b : ℤ)-3 by omega)
    have htt : (a : ℤ)+(b : ℤ) = (L : ℤ) := by exact_mod_cast ht
    nlinarith only [h,htt]
  have h :
      (L : ℤ)-3 ≤ (((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card : ℤ) := by
    by_cases hab : A.card ≤ B.card
    · exact (hprod _ _ hpos.1 hab hcards).trans (comparison_card_lower z A B hA hB hn)
    · exact (hprod _ _ hpos.2 (by omega) (by omega)).trans
        (comparison_card_lower z B A hB hA (fun i hi j hj => (hn j hj i hi).symm))
  rw [← comparisonPairs_sum]
  refine h.trans_eq ?_
  rw [← sum_boole]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hij,hj⟩ := (mem_comparisonPairs L i j).mp hij
  rcases hz i (mem_Icc.mpr (by omega)) with h₀ | h₁ <;>
    rcases hz j (mem_Icc.mpr (by omega)) with h₀' | h₁' <;>
    simp_all

private theorem binary_trim {L : ℕ} {z : ℕ → ℤ} (hz : BinaryOn L z) :
    BinaryOn (L-2) (fun i => z (i+1)) := by
  intro i hi
  exact hz (i+1) (mem_Icc.mpr (by have := mem_Icc.mp hi; omega))

private theorem const_of_unmixed {L : ℕ} {z : ℕ → ℤ}
    (hm : ¬ Mixed (L-2) (fun i => z (i+1))) {i j : ℕ}
    (hi : i ∈ Icc 2 (L-1)) (hj : j ∈ Icc 2 (L-1)) : z i = z j := by
  by_contra hn
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  exact hm ⟨i-1,mem_Icc.mpr (by omega),j-1,mem_Icc.mpr (by omega),
    by simpa only [show i-1+1=i by omega,show j-1+1=j by omega] using hn⟩

private theorem middleLinear_unmixed {L : ℕ} {z R : ℕ → ℤ}
    (hm : ¬ Mixed L z) : middleLinear L z R = 0 := by
  unfold middleLinear
  suffices h : (∑ i ∈ Ico 1 L, (layers L R (i+1)-layers L R i)*(z i-z (i+1))) = 0 by
    rw [h,mul_zero]
  apply sum_eq_zero
  intro i hi
  have h := mem_Ico.mp hi
  have hz : z i = z (i+1) := by
    by_contra hn
    exact hm ⟨i,mem_Icc.mpr (by omega),i+1,mem_Icc.mpr (by omega),hn⟩
  simp [hz]

private theorem detour_spare {L : ℕ} (hL : 6 ≤ L) (z : ℕ → ℤ)
    (hz : BinaryOn L z) (hm : Mixed L z)
    (hc : ¬ Mixed (L-2) (fun i => z (i+1))) :
    ((L : ℤ)-4) * |z 1+z L-z 2-z (L-1)| + 2 ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i-z j| := by
  let D := detourPlus L ∪ detourMinus L
  let E : Finset Edge := {⟨1,L⟩,⟨1,3⟩,⟨L-2,L⟩}
  have hsubset : D ∪ E ⊆ comparisonEdges L := by
    rintro ⟨i,j⟩ he
    simp only [D,E,mem_union,mem_insert,mem_singleton,mem_detourPlus,mem_detourMinus,
      Sigma.mk.injEq,heq_eq_eq,comparisonEdges,mem_sigma,mem_Icc] at he ⊢
    omega
  have hdis : Disjoint D E := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hd he
    simp only [D,E,mem_union,mem_insert,mem_singleton,mem_detourPlus,mem_detourMinus,
      Sigma.mk.injEq,heq_eq_eq] at hd he
    omega
  have hcut : 2 ≤ ∑ e ∈ E, |z e.1-z e.2| := by
    have hleft : z 3 = z 2 := const_of_unmixed hc (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    have hright : z (L-2) = z 2 :=
      const_of_unmixed hc (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    have hends : z 1 ≠ z 2 ∨ z L ≠ z 2 := by
      by_contra! he
      have hsame (i : ℕ) (hi : i ∈ Icc 1 L) : z i=z 2 := by
        have hi' := mem_Icc.mp hi
        rcases (show i=1 ∨ i=L ∨ i ∈ Icc 2 (L-1) by
          simp only [mem_Icc]; omega) with rfl | rfl | h
        · exact he.1
        · exact he.2
        · exact const_of_unmixed hc h (mem_Icc.mpr (by omega))
      obtain ⟨i,hi,j,hj,hn⟩ := hm
      exact hn ((hsame i hi).trans (hsame j hj).symm)
    have h₁ : (⟨1,L⟩ : Edge) ∉ ({⟨1,3⟩,⟨L-2,L⟩} : Finset Edge) := by
      simp only [mem_insert,mem_singleton,Sigma.mk.injEq,heq_eq_eq]
      omega
    have h₂ : (⟨1,3⟩ : Edge) ∉ ({⟨L-2,L⟩} : Finset Edge) := by
      simp only [mem_singleton,Sigma.mk.injEq,heq_eq_eq]
      omega
    dsimp only [E]
    rw [sum_insert h₁,sum_insert h₂,sum_singleton]
    change 2 ≤ |z 1-z L| + (|z 1-z 3| + |z (L-2)-z L|)
    rw [hleft,hright]
    rcases hz 1 (mem_Icc.mpr (by omega)) with h₀ | h₁ <;>
      rcases hz L (mem_Icc.mpr (by omega)) with h₀' | h₁' <;>
      rcases hz 2 (mem_Icc.mpr (by omega)) with h₀'' | h₁'' <;>
      simp_all
  have hdetour := detour_used L hL z
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun e : Edge => |z e.1-z e.2|)
    hsubset (fun _ _ _ => abs_nonneg _)
  rw [sum_union hdis] at hle
  rw [sum_sigma' (Icc 1 L) (fun i => Icc (i+2) L) (fun i j => |z i-z j|)]
  exact (add_le_add hdetour hcut).trans hle

private theorem walk_comparison_linear {r j k : ℕ} {R : ℕ → ℤ}
    (hR : Rows r R) (hj : 2 ≤ j) (hm : j+2*k ≤ r+1) :
    ((k : ℤ)+1)*R (j-2) ≤ ((j : ℤ)+(k : ℤ)-1)*R j := by
  have hr := walk_comparison (m := j+2*k) (j := j) hR hj (by omega) hm (by omega)
  push_cast at hr
  have hn := mul_nonneg (show 0 ≤ (k : ℤ) by omega) (rows_nonneg hR j)
  apply (mul_le_mul_iff_left₀ (show 0 < (j : ℤ)+1 by omega)).mp
  nlinarith only [hr,hn]

private theorem middle_ratio {L : ℕ} {whole : Bool} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : Rows (midSteps L whole) R) :
    8 * R (L-3) ≤ (if whole then 6 else 4) * ((L : ℤ)-4) * R (L-1) := by
  have hb := rows_nonneg hR (L-1)
  have hsub : L-1-2=L-3 := by omega
  have hcast : ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 := by omega
  cases whole
  · have hr := walk_comparison_linear (j := L-1) (k := 2) hR (by omega) (by simp [midSteps])
    rw [hsub,hcast] at hr
    have he := mul_nonneg (show 0 ≤ (L : ℤ)-12 by omega) hb
    change 8 * R (L-3) ≤ 4*((L : ℤ)-4)*R (L-1)
    norm_num at hr
    nlinarith only [hr,he]
  · have hr := walk_comparison_linear (j := L-1) (k := 1) hR (by omega) (by simp [midSteps])
    rw [hsub,hcast] at hr
    have he := mul_nonneg (show 0 ≤ (L : ℤ)-10 by omega) hb
    change 8 * R (L-3) ≤ 6*((L : ℤ)-4)*R (L-1)
    norm_num at hr
    nlinarith only [hr,he]

theorem middle_step (L : ℕ) (whole : Bool) (hL : 14 ≤ L)
    (R : ℕ → ℤ) (hR : Rows (midSteps L whole) R)
    (ih : Middle (L-2) whole R) : Middle L whole R := by
  intro z hz hm
  let c : ℤ := if whole then 6 else 4
  let b := R (L-1)
  let d := R (L-3)
  let δ := z 1+z L-z 2-z (L-1)
  let E := ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i-z j|
  have hc : 4 ≤ c := by cases whole <;> decide
  have hb : 0 ≤ b := rows_nonneg hR _
  have hd : 0 ≤ d := rows_nonneg hR _
  have htrim := pairSum_trim (by omega : 4 ≤ L) R z (rows_nonneg hR) (fun _ _ => c) c
    (fun _ _ _ _ _ => rfl)
  simp only [← Finset.mul_sum] at htrim
  have hlinear := middleLinear_trim (by omega : 4 ≤ L) R z
  change middleLinear L z R = middleLinear (L-2) (fun i => z (i+1)) R + 8*d*δ at hlinear
  change |middleLinear L z R| + 8*b ≤ pairSum L (fun _ _ => c) (layers L R) z
  rw [htrim,hlinear]
  change _ ≤ _ + b*(c*E)
  have hdet : ((L : ℤ)-4)*|δ| ≤ E := detour L (by omega) z
  have hr : 8*d ≤ (c*b)*((L : ℤ)-4) := by
    have := middle_ratio hL hR
    change 8*d ≤ c*((L : ℤ)-4)*b at this
    linarith only [this]
  have hpay {t : ℤ} (ht : 0 ≤ t) (hr : 8*d ≤ c*t*((L : ℤ)-4)) :
      |8*d*δ| ≤ c*t*E := by
    rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ 8*d)]
    calc
      _ ≤ c*t*((L : ℤ)-4)*|δ| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ = c*t*(((L : ℤ)-4)*|δ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdet (mul_nonneg (by omega) ht)
  by_cases hmid : Mixed (L-2) (fun i => z (i+1))
  · have hcore := ih _ (binary_trim hz) hmid
    change |middleLinear (L-2) (fun i => z (i+1)) R| + 8*d ≤ _ at hcore
    have he : |8*d*δ|+8*b ≤ 8*d+b*(c*E) := by
      by_cases hdb : b ≤ d
      · linarith only [hpay hb hr,hdb]
      · have hcut : 2 ≤ E := (show (2 : ℤ) ≤ (L : ℤ)-3 by omega).trans
          (comparison_mass (by omega) z hz hm)
        have hcoef : 8 ≤ c*((L : ℤ)-4) := by
          have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (L : ℤ)-4 by omega)
          omega
        have hpay' := hpay hd (by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right hcoef hd)
        have hmargin : 8*(b-d) ≤ c*(b-d)*E := by
          have hce : 8 ≤ c*E := (show (8 : ℤ) ≤ c*2 by omega).trans
            (mul_le_mul_of_nonneg_left hcut (by omega))
          convert mul_le_mul_of_nonneg_right hce (show 0 ≤ b-d by omega) using 1
          ring
        linarith only [hpay',hmargin]
    linarith only [hcore,he,abs_add_le (middleLinear (L-2) (fun i => z (i+1)) R) (8*d*δ)]
  · have hspare : ((L : ℤ)-4)*|δ|+2 ≤ E := detour_spare (by omega) z hz hm hmid
    have he : |8*d*δ|+8*b ≤ b*(c*E) := by
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ 8*d)]
      have h₁ := mul_le_mul_of_nonneg_right hr (abs_nonneg δ)
      have h₂ := mul_le_mul_of_nonneg_left hspare (mul_nonneg (show 0 ≤ c by omega) hb)
      have h₃ := mul_le_mul_of_nonneg_right hc hb
      linarith only [h₁,h₂,h₃]
    rw [middleLinear_unmixed hmid,zero_add]
    refine he.trans ?_
    have hnonneg :
        0 ≤ pairSum (L-2) (fun _ _ => c) (layers (L-2) R) (fun i => z (i+1)) := by
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (show 0 ≤ c by omega) (le_min (sum_nonneg fun _ _ => rows_nonneg hR _)
          (sum_nonneg fun _ _ => rows_nonneg hR _))) (abs_nonneg _)
    omega

theorem middle_bound (L : ℕ) (whole : Bool) (hL : 12 ≤ L)
    (R : ℕ → ℤ) (hR : Rows (midSteps L whole) R) : Middle L whole R := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases small : L ≤ 13
    · exact middle_base L whole (by omega) R hR
    apply middle_step L whole (by omega) R hR
    apply ih (L-2) (by omega) (by omega)
    exact rows_shorten hR (by cases whole <;> simp [midSteps])

/-- The coefficient sum on the left of (3), multiplied by four.
The last two subtractions account for neighbors outside the interval. -/
def gapLinear (e : Ends) (L : ℕ) (R z : ℕ → ℤ) : ℤ :=
  let v := layers L R
  let b := e.localWeight L
  4 * (∑ i ∈ Icc 1 L, (b i - 4) * R (L+1) * z i) +
  4 * (∑ i ∈ Ico 1 L, ((b i - 2)*v (i+1) - (b (i+1) - 2)*v i) * (z i - z (i+1))) -
  (if e = .whole then 0 else 8 * v L * z L) -
  (if e = .tight ∨ e = .inner then 8 * v 1 * z 1 else 0)

def GapBound (e : Ends) (L : ℕ) (R : ℕ → ℤ) : Prop :=
  ∀ z : ℕ → ℤ, BinaryOn L z →
    |gapLinear e L R z| ≤ 
      (16-e.tau4) * R (L+1) * (∑ i ∈ Icc 1 L, z i) +
      pairSum L e.pair4 (layers L R) z

def gapSteps (e : Ends) (L : ℕ) := max 11 (L-1+e.outsideMin)

/-- For an empty record, the walk starts at zero. This is needed for the first
end estimate and for the two short whole-gap checks. -/
def GapData (e : Ends) (L : ℕ) (R : ℕ → ℤ) : Prop :=
  if e = .whole then 12 ≤ L ∧ R = row (L-1) 0 else Rows (gapSteps e L) R

private theorem gapLinear_linear (e : Ends) (L : ℕ) (z : ℕ → ℤ) :
    ProfileLinear (fun R => gapLinear e L R z) := by
  unfold gapLinear
  dsimp only
  have h1 : ProfileLinear (fun R =>
      4 * ∑ i ∈ Icc 1 L, (e.localWeight L i-4)*R (L+1)*z i) := by
    apply ProfileLinear.scale _ 4
    apply ProfileLinear.sum
    intro i _
    conv => enter [1,R]; rw [mul_comm _ (z i)]
    exact ((ProfileLinear.eval (L+1)).scale _).scale _
  have h2 : ProfileLinear (fun R => 4 * ∑ i ∈ Ico 1 L,
      ((e.localWeight L i-2)*layers L R (i+1) -
        (e.localWeight L (i+1)-2)*layers L R i)*(z i-z (i+1))) := by
    apply ProfileLinear.scale _ 4
    apply ProfileLinear.sum
    intro i _
    conv => enter [1,R]; rw [mul_comm _ (z i-z (i+1))]
    exact (((layerLinear L (i+1)).scale _).sub ((layerLinear L i).scale _)).scale _
  have h0 : ProfileLinear (fun _ => 0) := fun H c P => by simp only [mul_zero, sum_const_zero]
  have h3 : ProfileLinear (fun R => 8 * layers L R L * z L) := by
    conv => enter [1,R]; rw [mul_comm _ (z L)]
    exact ((layerLinear L L).scale 8).scale _
  have h4 : ProfileLinear (fun R => 8 * layers L R 1 * z 1) := by
    conv => enter [1,R]; rw [mul_comm _ (z 1)]
    exact ((layerLinear L 1).scale 8).scale _
  have h3' : ProfileLinear (fun R => if e = .whole then 0 else 8*layers L R L*z L) := by
    by_cases he : e = .whole
    · simp only [he, ite_true]; exact h0
    · simp only [he, ite_false]; exact h3
  have h4' : ProfileLinear (fun R =>
      if e = .tight ∨ e = .inner then 8*layers L R 1*z 1 else 0) := by
    by_cases he : e = .tight ∨ e = .inner
    · simp only [he, ite_true]; exact h4
    · simp only [he, ite_false]; exact h0
  exact ((h1.add h2).sub h3').sub h4'

private theorem gap_right_linear (e : Ends) (L : ℕ) (z : ℕ → ℤ) :
    ProfileLinear (fun R =>
      (16-e.tau4)*R (L+1)*(∑ i ∈ Icc 1 L, z i) + linearPairs L e.pair4 z R) := by
  conv => enter [1,R,1]; rw [mul_comm _ (∑ i ∈ Icc 1 L, z i)]
  exact (((ProfileLinear.eval (L+1)).scale _).scale _).add (linearPairsLinear _ _ _)

private theorem zero_gap (e : Ends) (L : ℕ) (hL : 1 ≤ L) {R : ℕ → ℤ}
    (h : ∀ j ≤ L+1, j%2 = (L+1)%2 → R j = 0) : GapBound e L R := by
  have hl (i : ℕ) : layers L R i = 0 := layers_zero L i fun j hj hp =>
    h j (by omega) (by omega)
  intro z hz
  have hu := h (L+1) le_rfl rfl
  simp only [gapLinear, hu, hl, mul_zero, sub_zero, zero_mul, sum_const_zero, zero_add,
    pairSum, min_self]
  split_ifs <;> simp

private def gapSlope (e : Ends) (L : ℕ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  4 * ((e.localWeight L i-2)*v (i+1) - (e.localWeight L (i+1)-2)*v i)

private def gapRight (e : Ends) (L : ℕ) (v : ℕ → ℤ) : ℤ :=
  if e = .whole then 0 else 8*v L

private def gapLeft (e : Ends) (v : ℕ → ℤ) : ℤ :=
  if e = .tight ∨ e = .inner then 8*v 1 else 0

private def gapCoefficient (e : Ends) (L : ℕ) (v : ℕ → ℤ) (u : ℤ) (i : ℕ) : ℤ :=
  4*(e.localWeight L i-4)*u + adjacentDivergence L (gapSlope e L v) i -
    (if i=L then gapRight e L v else 0) - (if i=1 then gapLeft e v else 0)

private theorem gapLinear_as_sum (e : Ends) {L : ℕ} (hL : 1 ≤ L) (R z : ℕ → ℤ) :
    gapLinear e L R z =
      ∑ i ∈ Icc 1 L, gapCoefficient e L (layers L R) (R (L+1)) i * z i := by
  unfold gapLinear
  simp only [gapCoefficient,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    adjacentDivergence_sum,ite_mul,zero_mul,mul_assoc,Finset.sum_ite_eq',
    mem_Icc.mpr ⟨hL,le_rfl⟩,mem_Icc.mpr ⟨le_rfl,hL⟩,ite_true,gapSlope]
  cases e <;> simp [gapRight,gapLeft,mul_sub,Finset.mul_sum,
    Finset.sum_sub_distrib] <;> ring

private def GapCertificate (e : Ends) (L : ℕ) (R : ℕ → ℤ)
    (D : IntervalTransferData) : Prop :=
  (∀ i ∈ Icc 1 L, D.at i = layers L R i) ∧
  D.terminal = R (L+1) ∧
  (∀ i ∈ Icc 1 L,
    |gapCoefficient e L D.at D.terminal i - divergence L D.send i| ≤ (16-e.tau4)*D.terminal) ∧
  ∀ i ∈ Icc 1 L, ∀ j ∈ Icc (i+2) L, |D.send i j| ≤ e.pair4 i j * min (D.at i) (D.at j)

private instance (e : Ends) (L : ℕ) (R : ℕ → ℤ) (D : IntervalTransferData) :
    Decidable (GapCertificate e L R D) := by
  unfold GapCertificate
  infer_instance

private theorem gap_of_certificate {e : Ends} {L : ℕ} (hL : 1 ≤ L) {R : ℕ → ℤ}
    {D : IntervalTransferData} (hc : GapCertificate e L R D) : GapBound e L R := by
  obtain ⟨hv,ht,hd,hcap⟩ := hc
  intro z hz
  have hlinear :
      gapLinear e L R z = ∑ i ∈ Icc 1 L, gapCoefficient e L D.at D.terminal i * z i := by
    rw [gapLinear_as_sum e hL]
    apply sum_congr rfl
    intro i hi
    have h := mem_Icc.mp hi
    unfold gapCoefficient adjacentDivergence gapSlope gapRight gapLeft
    rw [ht]
    by_cases hlast : i = L
    · subst i
      by_cases hfirst : L = 1
      · subst L
        simp [hv 1 (mem_Icc.mpr ⟨le_rfl,le_rfl⟩)]
      · have hlast' : ¬ L < L := lt_irrefl _
        have hfirst' : 1 < L := by omega
        simp only [hlast', hfirst', hfirst, ite_false, ite_true,hv L hi,
          hv (L-1) (mem_Icc.mpr (by omega)),show L-1+1 = L by omega]
    · have hiL : i < L := by omega
      by_cases hfirst : i = 1
      · subst i
        simp only [hiL, hlast, ite_true, ite_false, lt_irrefl,
          hv 1 hi,hv (1+1) (mem_Icc.mpr (by omega))]
      · have hi1 : 1 < i := by omega
        simp only [hiL,hi1,hlast,hfirst,ite_false,ite_true,
          hv i hi,hv (i+1) (mem_Icc.mpr (by omega)),
          hv (i-1) (mem_Icc.mpr (by omega)),show i-1+1 = i by omega]
  let f := fun i => gapCoefficient e L D.at D.terminal i - divergence L D.send i
  have hbalance : gapLinear e L R z =
      (∑ i ∈ Icc 1 L, f i*z i) + ∑ i ∈ Icc 1 L, divergence L D.send i*z i := by
    rw [hlinear,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold f; ring
  have habs : |∑ i ∈ Icc 1 L, f i*z i| ≤ 
      (16-e.tau4)*R (L+1) * ∑ i ∈ Icc 1 L, z i := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hn : 0 ≤ z i := by rcases hz i hi with h | h <;> simp [h]
    rw [abs_mul,abs_of_nonneg hn,← ht]
    exact mul_le_mul_of_nonneg_right (hd i hi) hn
  have hcomp := divergence_bound L D.send (fun i j => e.pair4 i j * min (D.at i) (D.at j)) z hcap
  have hcomp' :
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, e.pair4 i j * min (D.at i) (D.at j) * |z i-z j|) =
        pairSum L e.pair4 (layers L R) z := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have h := mem_Icc.mp hj
    rw [hv i hi,hv j (mem_Icc.mpr (by omega))]
  rw [hcomp'] at hcomp
  rw [hbalance]
  exact (abs_add_le _ _).trans (add_le_add habs hcomp)

private def gapDataCode : Ends → ℕ
  | .whole => 2 | .one => 3 | .tight => 4 | .inner => 5

private def ValidGapTable (e : Ends) (L : ℕ) : Prop :=
  ∀ h ∈ range (gapSteps e L+L+2), (h+gapSteps e L)%2 = (L+1)%2 →
    (e = .whole → 12 ≤ L ∧ h = 0) →
    GapCertificate e L (fastRow (gapSteps e L) h) (intervalData (gapDataCode e) L h)

private instance (e : Ends) (L : ℕ) : Decidable (ValidGapTable e L) :=
  decidableDforallFinset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem valid_gap_table (e : Ends) {L : ℕ} (hL : 1 ≤ L) (hL' : L ≤ 13) :
    ValidGapTable e L := by
  have h : L=1 ∨ L=2 ∨ L=3 ∨ L=4 ∨ L=5 ∨ L=6 ∨ L=7 ∨ L=8 ∨ L=9 ∨
      L=10 ∨ L=11 ∨ L=12 ∨ L=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases e <;> decide +kernel

theorem gap_finite (e : Ends) (L : ℕ) (hL : 1 ≤ L) (hsmall : L ≤ 13)
    (h : ℕ) (hh : h ≤ gapSteps e L + (L+1)) (hp : (h + gapSteps e L)%2 = (L+1)%2)
    (h0 : e = .whole → 12 ≤ L ∧ h = 0) :
    GapBound e L (row (gapSteps e L) h) := by
  have hc := valid_gap_table e hL hsmall h (mem_range.mpr (by omega)) hp h0
  exact gap_of_certificate (e := e) (D := intervalData (gapDataCode e) L h) hL
    (fastRow_eq (gapSteps e L) h ▸ hc)

theorem gap_base (e : Ends) (L : ℕ) (hL : 1 ≤ L) (hsmall : L ≤ 13)
    (R : ℕ → ℤ) (hR : GapData e L R) : GapBound e L R := by
  by_cases he : e = .whole
  · subst e
    simp only [GapData, ite_true] at hR
    obtain ⟨hL', rfl⟩ := hR
    have hsteps : gapSteps .whole L = L-1 := by
      simp only [gapSteps, Ends.outsideMin, Nat.add_zero]
      exact max_eq_right (by omega)
    rw [← hsteps]
    exact gap_finite .whole L hL hsmall 0 (by omega) (by omega) (by simp [hL'])
  · simp only [GapData, he, ite_false] at hR
    intro z hz
    rw [← linearPairs_eq L e.pair4 z R (rows_nonneg hR)]
    rw [← add_zero |gapLinear e L R z|]
    have h0 : ProfileLinear (fun _ => 0) := fun H c P => by simp only [mul_zero, sum_const_zero]
    apply sum_linear_abs_le hR (gapLinear_linear e L z) h0 (gap_right_linear e L z)
    intro a
    rw [linearPairs_eq L e.pair4 z (row (gapSteps e L) a) (fun _ => Int.natCast_nonneg _), add_zero]
    by_cases hh : a ≤ gapSteps e L + (L+1)
    · by_cases hp : (a + gapSteps e L)%2 = (L+1)%2
      · exact gap_finite e L hL hsmall a hh hp (fun hx => (he hx).elim) z hz
      · exact zero_gap e L hL (fun j hj hpar => by
          unfold row; rw [walk_zero_of_parity _ _ _ (by omega), Nat.cast_zero]) z hz
    · exact zero_gap e L hL (fun j hj _ => by
        unfold row; rw [walk_zero_of_far _ _ _ (by omega), Nat.cast_zero]) z hz

private theorem sum_Icc_split {L : ℕ} (hL : 3 ≤ L) (f : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, f i) = (∑ i ∈ Icc 2 (L-1), f i) + f 1 + f L := by
  have he : Icc 1 L = insert L (insert 1 (Icc 2 (L-1))) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [he,sum_insert (by simp only [mem_insert,mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega)]
  ring

private theorem sum_Ico_split {L : ℕ} (hL : 3 ≤ L) (f : ℕ → ℤ) :
    (∑ i ∈ Ico 1 L, f i) = (∑ i ∈ Ico 2 (L-1), f i) + f 1 + f (L-1) := by
  have he := sum_Ico_succ_top (by omega : 1 ≤ L-1) f
  rw [show L-1+1=L by omega] at he
  rw [he,← sum_Ico_consecutive f (by omega : 1 ≤ 2) (by omega : 2 ≤ L-1)]
  rw [show Ico 1 2={1} by decide,sum_singleton]
  ring

private def Ends.leftFree (e : Ends) : Bool := decide (e = .whole ∨ e = .one)
private def Ends.rightFree (e : Ends) : Bool := decide (e = .whole)

private def freeLabel (free : Bool) (x : ℤ) : ℤ := if free then x else 0

private def endContribution (free : Bool) (b d x y : ℤ) : ℤ :=
  if free then 4*(d-b)*(x-y) else 8*d*(x-y)-8*b*x

private theorem localWeight_inside (e : Ends) {L i : ℕ} (hi : i ∈ Icc 2 (L-1)) :
    e.localWeight L i = 4 := by
  have h := mem_Icc.mp hi
  simp only [Ends.localWeight,show i ≠ 1 by omega,show i ≠ L by omega,false_and,or_self,ite_false]

private theorem gapLinear_trim (e : Ends) {L : ℕ} (hL : 4 ≤ L) (R z : ℕ → ℤ) :
    gapLinear e L R z =
      middleLinear (L-2) (fun i => z (i+1)) R +
      (endContribution e.leftFree (R (L-1)) (R (L-3)) (z 1) (z 2) +
        endContribution e.rightFree (R (L-1)) (R (L-3)) (z L) (z (L-1))) -
      4*R (L+1)*(freeLabel e.leftFree (z 1) + freeLabel e.rightFree (z L)) := by
  let f := fun i => ((e.localWeight L i - 2)*layers L R (i+1) -
    (e.localWeight L (i+1)-2)*layers L R i)*(z i-z (i+1))
  let g := fun i => (e.localWeight L i-4)*R (L+1)*z i
  have hg : ∑ i ∈ Icc 2 (L-1), g i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [g,localWeight_inside e hi]
  have hf : 4*(∑ i ∈ Ico 2 (L-1), f i) = middleLinear (L-2) (fun i => z (i+1)) R := by
    unfold middleLinear
    rw [show 2=1+1 by omega,show L-1=(L-2)+1 by omega,← sum_Ico_add' f 1 (L-2) 1]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    unfold f
    rw [localWeight_inside e (i := i+1) (mem_Icc.mpr (by omega)),
      localWeight_inside e (i := i+1+1) (mem_Icc.mpr (by omega)),
      layers_trim (i := i+1+1) (by omega) (mem_Icc.mpr (by omega)),
      layers_trim (i := i+1) (by omega) (mem_Icc.mpr (by omega))]
    simp
    ring
  unfold gapLinear
  change 4*(∑ i ∈ Icc 1 L, g i) + 4*(∑ i ∈ Ico 1 L, f i) - _ - _ = _
  rw [sum_Icc_split (by omega) g,hg,zero_add,sum_Ico_split (by omega) f]
  simp only [mul_add,hf]
  dsimp only [f,g]
  rw [show L-1+1=L by omega, layers_first L R (by omega), layers_last L R (by omega),
    layers_second (by omega : 3 ≤ L) R,layers_penultimate (by omega : 3 ≤ L) R,
    localWeight_inside e (i := 2) (mem_Icc.mpr (by omega)),
    localWeight_inside e (i := L-1) (mem_Icc.mpr (by omega))]
  cases e <;>
    simp [Ends.leftFree,Ends.rightFree,Ends.localWeight,freeLabel,endContribution,
      show 1 ≠ L by omega,show L ≠ 1 by omega] <;> ring

private theorem gap_rows {e : Ends} {L : ℕ} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : GapData e L R) : Rows (gapSteps e L) R := by
  by_cases he : e = .whole
  · subst e
    obtain ⟨_,rfl⟩ := hR
    rw [show gapSteps .whole L = L-1 by
      simp only [gapSteps,Ends.outsideMin,add_zero]; exact max_eq_right (by omega)]
    exact ⟨1,fun _ => 1,by intro j; simp [row]⟩
  · simpa only [GapData,he,ite_false] using hR

private theorem gap_ratio_whole {L : ℕ} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : GapData .whole L R) :
    R (L-3) = ((L : ℤ)-2)*R (L-1) := by
  obtain ⟨_,rfl⟩ := hR
  have hr := walk_baseline_ratio (L-1) (L-1) (by omega) le_rfl rfl
  rw [show L-1-2=L-3 by omega,show ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 by omega] at hr
  change (walk (L-1) 0 (L-3) : ℤ) = ((L : ℤ)-2)*(walk (L-1) 0 (L-1) : ℤ)
  apply (mul_right_inj' (show (2*(L : ℤ)) ≠ 0 by omega)).mp
  linarith only [hr]

private theorem gap_ratio_one {L : ℕ} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : Rows (gapSteps .one L) R) :
    2*R (L-3) ≤ ((L : ℤ)-1)*R (L-1) := by
  have hr := walk_comparison_linear (k := 1) (j := L-1) hR (by omega)
    (by simp [gapSteps,Ends.outsideMin])
  rw [show L-1-2=L-3 by omega,show ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 by omega] at hr
  norm_num at hr
  convert hr using 1

private theorem gap_ratio_bordered {e : Ends} {L : ℕ} {R : ℕ → ℤ}
    (he : e = .tight ∨ e = .inner) (hL : 14 ≤ L) (hR : Rows (gapSteps e L) R) :
    3*R (L-3) ≤ (L : ℤ)*R (L-1) := by
  have hr := walk_comparison_linear (k := 2) (j := L-1) hR (by omega)
    (by rcases he with rfl | rfl <;> simp [gapSteps,Ends.outsideMin])
  rw [show L-1-2=L-3 by omega,show ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 by omega] at hr
  norm_num at hr
  convert hr using 1
  ring

private theorem abs_end_free {b d x y : ℤ} (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    |endContribution true b d x y| ≤ 4*|d-b| := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [endContribution,abs_mul,abs_nonneg]

private theorem abs_end_bordered {b d x y : ℤ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    |endContribution false b d x y| ≤ 8*max b d := by
  have h₁ := le_max_left b d
  have h₂ := le_max_right b d
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [endContribution,abs_le] <;> omega

private theorem min_pair4 (e : Ends) (i j : ℕ) :
    e.pair4 1 3 ≤ e.pair4 i j := by
  cases e <;> simp [Ends.pair4]
  split_ifs <;> decide

private theorem pair4_nonneg (e : Ends) (i j : ℕ) : 0 ≤ e.pair4 i j := by
  have h : 0 ≤ e.pair4 1 3 := by cases e <;> decide
  exact h.trans (min_pair4 e i j)

private theorem gap_mixed_ends (e : Ends) {L : ℕ} (hL : 14 ≤ L)
    {R : ℕ → ℤ} (hR : GapData e L R) (x y X Y : ℤ)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) (hX : X=0 ∨ X=1) (hY : Y=0 ∨ Y=1) :
    |endContribution e.leftFree (R (L-1)) (R (L-3)) x y +
        endContribution e.rightFree (R (L-1)) (R (L-3)) X Y| ≤ 
      8*R (L-3) + R (L-1)*(e.pair4 1 3*((L : ℤ)-3)) := by
  let b := R (L-1)
  let d := R (L-3)
  have hrow := gap_rows hL hR
  have hb : 0 ≤ b := rows_nonneg hrow _
  have hd : 0 ≤ d := rows_nonneg hrow _
  have hfree₁ := abs_end_free (b := b) (d := d) hx hy
  have hfree₂ := abs_end_free (b := b) (d := d) hX hY
  have hborder₁ := abs_end_bordered hb hd hx hy
  have hborder₂ := abs_end_bordered hb hd hX hY
  have hA := mul_nonneg (show 0 ≤ (L : ℤ)-7 by omega) hb
  have hB := mul_nonneg (show 0 ≤ (L : ℤ)-9 by omega) hb
  have hc : 4*(|d-b|+|d-b|) ≤ 8*d + b*(6*((L : ℤ)-3)) := by
    by_cases h : b ≤ d
    · rw [abs_of_nonneg (show 0 ≤ d-b by omega)]
      nlinarith only [hb,hA]
    · rw [abs_of_neg (show d-b < 0 by omega)]
      nlinarith only [hd,hA,hb]
  have ho (hr : 2*d ≤ ((L : ℤ)-1)*b) :
      4*|d-b|+8*max b d ≤ 8*d+b*(3*((L : ℤ)-3)) := by
    by_cases h : b ≤ d
    · rw [max_eq_right h,abs_of_nonneg (show 0 ≤ d-b by omega)]
      nlinarith only [hr,hA,hb]
    · rw [max_eq_left (by omega : d ≤ b),abs_of_neg (show d-b < 0 by omega)]
      nlinarith only [hd,hA,hb]
  have ht (hr : 3*d ≤ (L : ℤ)*b) :
      8*max b d+8*max b d ≤ 8*d+b*(4*((L : ℤ)-3)) := by
    by_cases h : b ≤ d
    · rw [max_eq_right h]
      nlinarith only [hr,hB]
    · rw [max_eq_left (by omega : d ≤ b)]
      nlinarith only [hd,hA]
  cases e
  · change |endContribution true b d x y + endContribution true b d X Y| ≤ 8*d+b*(6*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hfree₁ hfree₂).trans (by linarith only [hc]))
  · change |endContribution true b d x y + endContribution false b d X Y| ≤ 8*d+b*(3*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hfree₁ hborder₂).trans (ho (gap_ratio_one hL hrow)))
  · change |endContribution false b d x y + endContribution false b d X Y| ≤ 8*d+b*(4*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hborder₁ hborder₂).trans
      (ht (gap_ratio_bordered (Or.inl rfl) hL hrow)))
  · change |endContribution false b d x y + endContribution false b d X Y| ≤ 8*d+b*(4*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hborder₁ hborder₂).trans
      (ht (gap_ratio_bordered (Or.inr rfl) hL hrow)))

private def endSlope (free : Bool) : ℤ := if free then 4 else 8

private theorem endContribution_difference (free : Bool) (b d x y : ℤ) :
    |endContribution free b d x y - endContribution free b d y y| =
      endSlope free * |d-b| * |x-y| := by
  have he : endContribution free b d x y - endContribution free b d y y =
      endSlope free * (d-b) * (x-y) := by
    cases free
    · simp [endContribution,endSlope]
      ring
    · simp [endContribution,endSlope]
  rw [he,abs_mul,abs_mul,abs_of_nonneg]
  cases free <;> decide

private theorem gap_end_slopes (e : Ends) {L : ℕ} (hL : 14 ≤ L)
    {R : ℕ → ℤ} (hR : GapData e L R) :
    endSlope e.leftFree * |R (L-3)-R (L-1)| ≤ R (L-1)*(e.pair4 1 3*((L : ℤ)-3)) ∧
    endSlope e.rightFree * |R (L-3)-R (L-1)| ≤ R (L-1)*(e.pair4 2 L*((L : ℤ)-3)) := by
  let b := R (L-1)
  let d := R (L-3)
  have hrow := gap_rows hL hR
  have hb : 0 ≤ b := rows_nonneg hrow _
  have hd : 0 ≤ d := rows_nonneg hrow _
  have hA := mul_nonneg (show 0 ≤ (L : ℤ)-5 by omega) hb
  have hB := mul_nonneg (show 0 ≤ (L : ℤ)-3 by omega) hb
  have hc (hr : d = ((L : ℤ)-2)*b) : 4*|d-b| ≤ b*(6*((L : ℤ)-3)) := by
    have hd' : 0 ≤ d-b := by linarith only [hr,hB]
    rw [abs_of_nonneg hd']
    nlinarith only [hr,hB]
  have ho (hr : 2*d ≤ ((L : ℤ)-1)*b) : 2*|d-b| ≤ ((L : ℤ)-3)*b := by
    by_cases h : b ≤ d
    · rw [abs_of_nonneg (show 0 ≤ d-b by omega)]
      linarith only [hr]
    · rw [abs_of_neg (show d-b < 0 by omega)]
      linarith only [hd,hA]
  have ht (hr : 3*d ≤ (L : ℤ)*b) : 2*|d-b| ≤ ((L : ℤ)-3)*b := by
    apply ho
    nlinarith only [hr,hB]
  cases e
  · change 4*|d-b| ≤ b*(6*((L : ℤ)-3)) ∧ 4*|d-b| ≤ b*(6*((L : ℤ)-3))
    exact ⟨hc (gap_ratio_whole hL hR),hc (gap_ratio_whole hL hR)⟩
  · have he := ho (gap_ratio_one hL hrow)
    have hc' : Ends.one.pair4 2 L = 4 := by simp [Ends.pair4,show L≠1 by omega]
    rw [hc']
    change 4*|d-b| ≤ b*(3*((L : ℤ)-3)) ∧ 8*|d-b| ≤ b*(4*((L : ℤ)-3))
    constructor <;> nlinarith only [he,hB]
  · have he := ht (gap_ratio_bordered (Or.inl rfl) hL hrow)
    change 8*|d-b| ≤ b*(4*((L : ℤ)-3)) ∧ 8*|d-b| ≤ b*(4*((L : ℤ)-3))
    constructor <;> nlinarith only [he]
  · have he := ht (gap_ratio_bordered (Or.inr rfl) hL hrow)
    change 8*|d-b| ≤ b*(4*((L : ℤ)-3)) ∧ 8*|d-b| ≤ b*(4*((L : ℤ)-3))
    constructor <;> nlinarith only [he]

private theorem gap_constant_ends (e : Ends) {L : ℕ} (hL : 14 ≤ L)
    {R : ℕ → ℤ} (hR : Rows (gapSteps e L) R) (x : ℤ) (hx : x=0 ∨ x=1) :
    |endContribution e.leftFree (R (L-1)) (R (L-3)) x x +
      endContribution e.rightFree (R (L-1)) (R (L-3)) x x| ≤ 
        (16-e.tau4)*R (L+1)*(((L : ℤ)-2)*x) := by
  rcases hx with rfl | rfl
  · simp [endContribution]
  let b := R (L-1)
  let u := R (L+1)
  have hb : 0 ≤ b := rows_nonneg hR _
  have hu : 0 ≤ u := rows_nonneg hR _
  have hcompare (k : ℕ) (hk : L+1+2*k ≤ gapSteps e L+1) :
      ((k : ℤ)+1)*b ≤ ((L : ℤ)+(k : ℤ))*u := by
    have h := walk_comparison_linear (k := k) (j := L+1) hR (by omega) hk
    rw [show L+1-2=L-1 by omega] at h
    change ((k : ℤ)+1)*b ≤ _ at h
    push_cast at h
    convert h using 1
    · congr 1; ring
  cases e
  · simp [endContribution, Ends.leftFree, Ends.rightFree, Ends.tau4]
    exact mul_nonneg (mul_nonneg (by decide) hu) (by omega)
  · have h := hcompare 0 (by simp [gapSteps,Ends.outsideMin]; omega)
    have h' := mul_nonneg (show 0 ≤ (L : ℤ)-10 by omega) hu
    simp [endContribution,Ends.leftFree,Ends.rightFree,Ends.tau4,abs_mul,abs_of_nonneg (show 0 ≤ R (L-1) from hb)]
    norm_num at h
    nlinarith only [h,h']
  · have h := hcompare 1 (by simp [gapSteps,Ends.outsideMin]; omega)
    have h' := mul_nonneg (show 0 ≤ (L : ℤ)-14 by omega) hu
    simp [endContribution,Ends.leftFree,Ends.rightFree,Ends.tau4]
    rw [show -(8 * b) + -(8*b)=-(16*b) by ring,abs_neg,abs_of_nonneg (by omega : 0 ≤ 16*b)]
    norm_num at h
    nlinarith only [h,h']
  · have h := hcompare 2 (by simp [gapSteps,Ends.outsideMin]; omega)
    have h' := mul_nonneg (show 0 ≤ (L : ℤ)-10 by omega) hu
    simp [endContribution,Ends.leftFree,Ends.rightFree,Ends.tau4]
    rw [show -(8 * b) + -(8*b)=-(16*b) by ring,abs_neg,abs_of_nonneg (by omega : 0 ≤ 16*b)]
    norm_num at h
    nlinarith only [h,h']

private theorem gap_spare_pairs (e : Ends) {L : ℕ} (hL : 4 ≤ L) (z : ℕ → ℤ)
    (hm : ¬ Mixed (L-2) (fun i => z (i+1))) :
    e.pair4 1 3*((L : ℤ)-3)*|z 1-z 2| +
      e.pair4 2 L*((L : ℤ)-3)*|z L-z 2| ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, e.pair4 i j*|z i-z j| := by
  let A := (Icc 3 (L-1)).image (fun j => (⟨1,j⟩ : Edge))
  let B := (Icc 2 (L-2)).image (fun i => (⟨i,L⟩ : Edge))
  let w := fun p : Edge => e.pair4 p.1 p.2*|z p.1-z p.2|
  have hsub : A ∪ B ⊆ comparisonEdges L := by
    rintro ⟨i,j⟩ hp
    simp only [A,B,mem_union,mem_image,Sigma.mk.injEq,heq_eq_eq,mem_Icc,comparisonEdges,mem_sigma] at hp ⊢
    rcases hp with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ <;> omega
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ ha hb
    simp only [A,B,mem_image,Sigma.mk.injEq,heq_eq_eq,mem_Icc] at ha hb
    obtain ⟨k, hk, _, _⟩ := ha
    obtain ⟨l, hl, _, _⟩ := hb
    omega
  have hleft : (∑ p ∈ A, w p) = e.pair4 1 3*((L : ℤ)-3)*|z 1-z 2| := by
    dsimp only [A]
    rw [sum_image (show Function.Injective (fun j => (⟨1,j⟩ : Edge)) from
      fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp he).2).injOn]
    calc
      _ = ∑ _ ∈ Icc 3 (L-1), e.pair4 1 3 * |z 1-z 2| := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_Icc.mp hj
        have h := const_of_unmixed hm (i := j) (j := 2) (mem_Icc.mpr (by omega))
          (mem_Icc.mpr (by omega))
        dsimp [w]
        rw [h]
        cases e <;> simp [Ends.pair4]
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,show L-1+1-3=L-3 by omega]
        rw [Nat.cast_sub (by omega : 3 ≤ L)]
        ring
  have hright : (∑ p ∈ B, w p) = e.pair4 2 L*((L : ℤ)-3)*|z L-z 2| := by
    dsimp only [B]
    rw [sum_image (show Function.Injective (fun i => (⟨i,L⟩ : Edge)) from
      fun _ _ he => congrArg Sigma.fst he).injOn]
    calc
      _ = ∑ _ ∈ Icc 2 (L-2), e.pair4 2 L * |z L-z 2| := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_Icc.mp hi
        have h := const_of_unmixed hm (i := i) (j := 2) (mem_Icc.mpr (by omega))
          (mem_Icc.mpr (by omega))
        dsimp [w]
        rw [h,abs_sub_comm]
        cases e <;> simp [Ends.pair4,show i ≠ 1 by omega]
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,show L-2+1-2=L-3 by omega]
        rw [Nat.cast_sub (by omega : 3 ≤ L)]
        ring
  have h := sum_le_sum_of_subset_of_nonneg (f := w) hsub
    (fun p _ _ => mul_nonneg (pair4_nonneg e p.1 p.2) (abs_nonneg _))
  rw [sum_union hd,hleft,hright,comparisonEdges] at h
  dsimp only [w] at h
  rw [sum_sigma' (Icc 1 L) (fun i => Icc (i+2) L) (fun i j => e.pair4 i j*|z i-z j|)]
  exact h

private theorem gap_free_budget (e : Ends) {L : ℕ} (hL : 4 ≤ L) (z : ℕ → ℤ) (u : ℤ)
    (hu : 0 ≤ u) (hz : BinaryOn L z) :
    |4*u*(freeLabel e.leftFree (z 1)+freeLabel e.rightFree (z L))| +
        (16-e.tau4)*u*(∑ i ∈ Icc 2 (L-1), z i) ≤ 
      (16-e.tau4)*u*∑ i ∈ Icc 1 L, z i := by
  have h₁ : 0 ≤ z 1 := by rcases hz 1 (mem_Icc.mpr (by omega)) with h | h <;> simp [h]
  have h₂ : 0 ≤ z L := by rcases hz L (mem_Icc.mpr (by omega)) with h | h <;> simp [h]
  have hfree (free : Bool) (x : ℤ) (hx : 0 ≤ x) :
      0 ≤ freeLabel free x ∧ freeLabel free x ≤ x := by cases free <;> simp [freeLabel,hx]
  obtain ⟨hl,hL'⟩ := hfree e.leftFree _ h₁
  obtain ⟨hr,hR'⟩ := hfree e.rightFree _ h₂
  have hc : 4 ≤ 16-e.tau4 := by cases e <;> decide
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ 4*u by omega) (add_nonneg hl hr)),
    sum_Icc_split (by omega)]
  have h := mul_le_mul_of_nonneg_left (add_le_add hL' hR') (show 0 ≤ 4*u by omega)
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hu) (add_nonneg h₁ h₂)
  linarith only [h,h']

set_option maxHeartbeats 1200000 in
theorem outer_ends (e : Ends) (L : ℕ) (hL : 14 ≤ L)
    (R : ℕ → ℤ) (hR : GapData e L R)
    (hm : Middle (L-2) (decide (e = .whole)) R) : GapBound e L R := by
  intro z hz
  let b := R (L-1)
  let d := R (L-3)
  let u := R (L+1)
  let c : ℤ := if decide (e = .whole) then 6 else 4
  let I := middleLinear (L-2) (fun i => z (i+1)) R
  let P := pairSum (L-2) (fun _ _ => c) (layers (L-2) R) (fun i => z (i+1))
  let Z := endContribution e.leftFree b d (z 1) (z 2) +
    endContribution e.rightFree b d (z L) (z (L-1))
  let W := ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, e.pair4 i j*|z i-z j|
  let C := (16-e.tau4)*u
  let F := 4*u*(freeLabel e.leftFree (z 1)+freeLabel e.rightFree (z L))
  have hrow := gap_rows hL hR
  have hb : 0 ≤ b := rows_nonneg hrow _
  have hu : 0 ≤ u := rows_nonneg hrow _
  have htrim := pairSum_trim (by omega : 4 ≤ L) R z (rows_nonneg hrow) e.pair4 c
    (by intro i j hi hij hj; cases e <;> simp [c,Ends.pair4,show i ≠ 1 by omega,show j ≠ 1 by omega])
  rw [gapLinear_trim e (by omega),htrim]
  change |I + Z - F| ≤ C*(∑ i ∈ Icc 1 L, z i) + (P+b*W)
  have hallow : |F|+C*(∑ i ∈ Icc 2 (L-1), z i) ≤ C*(∑ i ∈ Icc 1 L, z i) :=
    gap_free_budget e (by omega) z u hu hz
  have htriangle : |I+Z-F| ≤ |I|+|Z|+|F| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  suffices hcore : |I|+|Z| ≤ P+b*W+C*(∑ i ∈ Icc 2 (L-1), z i) by
    linarith only [hcore,hallow,htriangle]
  have h₁ := hz 1 (mem_Icc.mpr (by omega))
  have h₂ := hz 2 (mem_Icc.mpr (by omega))
  have h₃ := hz L (mem_Icc.mpr (by omega))
  have h₄ := hz (L-1) (mem_Icc.mpr (by omega))
  by_cases hmid : Mixed (L-2) (fun i => z (i+1))
  · have hI : |I|+8*d ≤ P := hm _ (binary_trim hz) hmid
    have hZ : |Z| ≤ 8*d+b*(e.pair4 1 3*((L : ℤ)-3)) :=
      gap_mixed_ends e hL hR _ _ _ _ h₁ h₂ h₃ h₄
    have hcut := comparison_mass (by omega : 6 ≤ L) z hz
    have hMW : e.pair4 1 3*((L : ℤ)-3) ≤ W := by
      refine (mul_le_mul_of_nonneg_left (hcut ?_) (pair4_nonneg e 1 3)).trans ?_
      · obtain ⟨i,hi,j,hj,hn⟩ := hmid
        exact ⟨i+1,mem_Icc.mpr (by have := mem_Icc.mp hi; omega),
          j+1,mem_Icc.mpr (by have := mem_Icc.mp hj; omega),hn⟩
      · dsimp only [W]
        simp only [Finset.mul_sum]
        exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (min_pair4 e i j) (abs_nonneg _)
    have hBW := mul_le_mul_of_nonneg_left hMW hb
    have hn : 0 ≤ C*(∑ i ∈ Icc 2 (L-1), z i) := by
      refine mul_nonneg (mul_nonneg ?_ hu) (sum_nonneg ?_)
      · cases e <;> decide
      · intro i hi
        rcases hz i (mem_Icc.mpr (by have := mem_Icc.mp hi; omega)) with he | he <;> simp [he]
    linarith only [hI,hZ,hBW,hn]
  · have hI : I=0 := middleLinear_unmixed hmid
    have hsame (i : ℕ) (hi : i ∈ Icc 2 (L-1)) : z i = z 2 :=
      const_of_unmixed hmid hi (mem_Icc.mpr (by omega))
    have hmidSum : ∑ i ∈ Icc 2 (L-1), z i = ((L : ℤ)-2)*z 2 := by
      calc
        _ = ∑ _ ∈ Icc 2 (L-1), z 2 := sum_congr rfl hsame
        _ = _ := by
          simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,show L-1+1-2=L-2 by omega]
          rw [Nat.cast_sub (by omega : 2 ≤ L),Nat.cast_ofNat]
    let Z₀ := endContribution e.leftFree b d (z 2) (z 2) +
      endContribution e.rightFree b d (z 2) (z 2)
    have hZ₀ : |Z₀| ≤ C*(∑ i ∈ Icc 2 (L-1), z i) := by
      rw [hmidSum]
      exact gap_constant_ends e hL hrow _ h₂
    have hZdiff : |Z-Z₀| ≤ b*W := by
      obtain ⟨hleft,hright⟩ := gap_end_slopes e hL hR
      have hsplit : Z-Z₀ =
          (endContribution e.leftFree b d (z 1) (z 2) -
            endContribution e.leftFree b d (z 2) (z 2)) +
          (endContribution e.rightFree b d (z L) (z 2) -
            endContribution e.rightFree b d (z 2) (z 2)) := by
        dsimp only [Z,Z₀]
        rw [hsame (L-1) (mem_Icc.mpr (by omega))]
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [endContribution_difference,endContribution_difference]
      refine (add_le_add (mul_le_mul_of_nonneg_right hleft (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hright (abs_nonneg _))).trans ?_
      have h : _ ≤ b*W := mul_le_mul_of_nonneg_left (gap_spare_pairs e (by omega) z hmid) hb
      linarith only [h]
    have hP : 0 ≤ P := by
      have hc : 0 ≤ c := by cases e <;> decide
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (show 0 ≤ c from hc) (le_min (sum_nonneg fun _ _ => rows_nonneg hrow _)
          (sum_nonneg fun _ _ => rows_nonneg hrow _))) (abs_nonneg _)
    have hZ : |Z| ≤ |Z-Z₀|+|Z₀| := by
      convert abs_add_le (Z-Z₀) Z₀ using 1
      congr 1
      ring
    rw [hI,abs_zero,zero_add]
    linarith only [hZ,hZdiff,hZ₀,hP]

theorem gap_bound (e : Ends) (L : ℕ) (hL : 1 ≤ L)
    (R : ℕ → ℤ) (hR : GapData e L R) : GapBound e L R := by
  by_cases small : L ≤ 13
  · exact gap_base e L hL small R hR
  apply outer_ends e L (by omega) R hR
  apply middle_bound _ _ (by omega)
  apply rows_shorten (gap_rows (by omega) hR)
  cases e <;> simp [gapSteps,Ends.outsideMin,midSteps] <;> omega

def shape (s a L : ℕ) : Ends :=
  if L+1 = s then .whole else if a = 0 ∨ a+L+1 = s then .one
  else if s = L+5 then .tight else .inner

def localPos (s a L i : ℕ) :=
  if a ≠ 0 ∧ a+L+1 = s then a+(L+1-i) else a+i

private theorem gap_profile_data (hs : 13 ≤ s) {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) {R : ℕ → ℤ} (hR : Rows (s-2) R)
    (hrow : S=∅ → ∀ j, R j = (walk (s-2) 0 j : ℤ)) :
    GapData (shape s a L) L R := by
  by_cases hw : L+1=s
  · simp only [shape,hw,ite_true,GapData]
    refine ⟨by omega,?_⟩
    funext j
    rw [hrow ((gap_empty_record hS g).mpr hw)]
    simp [row,show s-2=L-1 by omega]
  have hr (e : Ends) (he : e ≠ .whole) (hd : L+1+e.outsideMin ≤ s) : GapData e L R := by
    simp only [GapData,he,ite_false]
    apply rows_shorten hR
    exact max_le (by omega) (by have := g.1; omega)
  by_cases hleft : a=0
  · have hright := gap_right_border hS g (by omega)
    simp only [shape,hw,ite_false,hleft,true_or,ite_true]
    exact hr .one (by decide) (by have := hright.2.1; simp [Ends.outsideMin]; omega)
  by_cases hright : a+L+1=s
  · have hl := gap_left_border hS g hleft
    simp only [shape,hw,ite_false,hright,or_true,ite_true]
    exact hr .one (by decide) (by have := hl.2.1; simp [Ends.outsideMin]; omega)
  have hmin : L+5 ≤ s := by
    have := (gap_left_border hS g hleft).2.1
    have := (gap_right_border hS g hright).2.1
    omega
  simp only [shape,hw,hleft,hright,false_or,ite_false]
  split_ifs with he
  · exact hr .tight (by decide) (by simp [Ends.outsideMin]; omega)
  · exact hr .inner (by decide) (by simp [Ends.outsideMin]; omega)

private theorem localPos_mem {S : Record} {a L i : ℕ} (g : IsGap s S a L)
    (hi : i ∈ Icc 1 L) : localPos s a L i ∈ positions s := by
  have hi' := mem_Icc.mp hi
  have hr := g.2.1
  rw [mem_positions,localPos]
  split_ifs <;> omega

private theorem layers_symm {L i : ℕ} (hi : i ≤ L+1) (R : ℕ → ℤ) :
    layers L R (L+1-i) = layers L R i := by
  rw [layers,layers,show L+1-(L+1-i)=i by omega,min_comm]

private theorem localPos_layers {a L i : ℕ} {S : Record} {R : ℕ → ℤ}
    (hv : ∀ k ∈ Icc 1 L, V s S (a+k) = layers L R k) (hi : i ∈ Icc 1 L) :
    V s S (localPos s a L i) = layers L R i := by
  have hi' := mem_Icc.mp hi
  rw [localPos]
  split_ifs
  · rw [hv _ (mem_Icc.mpr (by omega)),layers_symm (by omega)]
  · exact hv i hi

private theorem localPos_weight {a L i : ℕ} (hu : a+L+1 ≤ s) (hi : i ∈ Icc 1 L) :
    p s (localPos s a L i) = (shape s a L).localWeight L i := by
  have hi' := mem_Icc.mp hi
  by_cases ha : a=0 <;> by_cases hr : a+L+1=s
  · subst a
    have hw : s=L+1 := by omega
    subst s
    simp [shape,localPos,p,Ends.localWeight]
  · subst a
    have hw : L+1≠s := by omega
    simp [shape,localPos,hw,p,Ends.localWeight,show i+1≠s by omega]
  · have hw : L+1≠s := by omega
    have h₁ : a+(L+1-i)≠1 := by omega
    have h₂ : a+(L+1-i)+1=s ↔ i=1 := by omega
    simp [shape,localPos,ha,hr,hw,p,Ends.localWeight,h₁,h₂]
  · have hw : L+1≠s := by omega
    have h₁ : a+i≠1 := by omega
    have h₂ : a+i+1≠s := by omega
    simp [shape,localPos,ha,hr,hw,p,Ends.localWeight,h₁,h₂]
    split_ifs <;> simp

private theorem localPos_end_left {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) :
    if (shape s a L).leftFree then localPos s a L 0 ∉ positions s else
      localPos s a L 0 ∈ positions s ∧ p s (localPos s a L 0)=4 ∧ V s S (localPos s a L 0)=0 := by
  by_cases ha : a=0
  · have he : (shape s a L).leftFree = true := by
      unfold shape; split_ifs <;> simp_all [Ends.leftFree]
    rw [he,ite_eq_left rfl]
    simp [localPos,ha,mem_positions]
  · by_cases hr : a+L+1=s
    · have hw : L+1≠s := by omega
      have hpos : localPos s a L 0 = s := by simp [localPos,ha,hr]; omega
      simp [shape,hw,hr,Ends.leftFree,hpos,mem_positions]
    · have hw : L+1≠s := by have := g.2.1; omega
      have he : (shape s a L).leftFree = false := by simp [shape,hw,ha,hr]; split_ifs <;> decide
      simpa [localPos,hr,he] using (gap_left_border hS g ha).2.2

private theorem localPos_end_right {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) :
    if (shape s a L).rightFree then localPos s a L (L+1) ∉ positions s else
      localPos s a L (L+1) ∈ positions s ∧ p s (localPos s a L (L+1))=4 ∧
        V s S (localPos s a L (L+1))=0 := by
  by_cases hw : L+1=s
  · have ha : a=0 := by have := g.2.1; omega
    simp [shape,hw,localPos,ha,Ends.rightFree,mem_positions]
  have he : (shape s a L).rightFree = false := by
    unfold shape; split_ifs <;> simp_all [Ends.rightFree]
  by_cases ha : a≠0 ∧ a+L+1=s
  · simpa [localPos,ha,he] using (gap_left_border hS g ha.1).2.2
  · have hn : a+L+1≠s := by omega
    have hj : localPos s a L (L+1) = a+L+1 := by
      rw [localPos,ite_eq_right ha]
      omega
    simpa only [he,Bool.false_eq_true,ite_false,hj] using (gap_right_border hS g hn).2.2

private theorem localPos_inj {a L i k : ℕ} (hi : i ≤ L+1) (hk : k ≤ L+1)
    (h : localPos s a L i = localPos s a L k) : i=k := by
  simp only [localPos] at h
  split_ifs at h <;> omega

private theorem localPos_near {a L i : ℕ} (hi : i ∈ Icc 1 L) :
    Adj (localPos s a L i) (localPos s a L (i-1)) ∧
      Adj (localPos s a L i) (localPos s a L (i+1)) := by
  have hi' := mem_Icc.mp hi
  simp only [localPos,Adj]
  split_ifs <;> omega

private theorem localPos_neighbors {a L i : ℕ} (hi : i ∈ Icc 1 L) :
    (positions s).filter (Adj (localPos s a L i)) =
      ({localPos s a L (i-1),localPos s a L (i+1)} : Record).filter (· ∈ positions s) := by
  ext k
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hk,ha⟩
    refine ⟨?_,hk⟩
    have hi' := mem_Icc.mp hi
    simp only [localPos,Adj] at ha ⊢
    split_ifs at ha ⊢ <;> omega
  · rintro ⟨rfl | rfl,hk⟩
    · exact ⟨hk,(localPos_near (s := s) (a := a) hi).1⟩
    · exact ⟨hk,(localPos_near (s := s) (a := a) hi).2⟩

private theorem gap_left_as_free (e : Ends) (v : ℕ → ℤ) :
    gapLeft e v = if e.leftFree then 0 else 8*v 1 := by
  cases e <;> simp [gapLeft,Ends.leftFree]

private theorem gap_right_as_free (e : Ends) (L : ℕ) (v : ℕ → ℤ) :
    gapRight e L v = if e.rightFree then 0 else 8*v L := by
  cases e <;> simp [gapRight,Ends.rightFree]

set_option maxHeartbeats 1000000 in
private theorem localPos_coefficient {S : Record} {a L : ℕ} (hS : S ∈ records s)
    (g : IsGap s S a L) (R : ℕ → ℤ) (hu : u s S = R (L+1))
    (hv : ∀ k ∈ Icc 1 L, V s S (a+k) = layers L R k)
    {i : ℕ} (hi : i ∈ Icc 1 L) :
    4*(X s S (localPos s a L i)-4*u s S) =
      gapCoefficient (shape s a L) L (layers L R) (R (L+1)) i := by
  let e := shape s a L
  let j := localPos s a L
  let v := layers L R
  let f := fun k => (p s (j i)-2)*V s S k-(p s k-2)*V s S (j i)
  have hi' := mem_Icc.mp hi
  have hV (k : ℕ) (hk : k ∈ Icc 1 L) : V s S (j k) = v k := localPos_layers hv hk
  have hp (k : ℕ) (hk : k ∈ Icc 1 L) : p s (j k) = e.localWeight L k :=
    localPos_weight g.2.1 hk
  have hn : j (i-1) ≠ j (i+1) := by
    intro h
    have := localPos_inj (by omega) (by omega) h
    omega
  have hl :
      4*(if j (i-1) ∈ positions s then f (j (i-1)) else 0) =
        -(if 1 < i then gapSlope e L v (i-1) else 0) - (if i=1 then gapLeft e v else 0) := by
    by_cases h : 1 < i
    · have him : i-1 ∈ Icc 1 L := mem_Icc.mpr (by omega)
      rw [ite_eq_left (localPos_mem g him),ite_eq_left h,ite_eq_right (by omega : i≠1),sub_zero]
      dsimp only [f,gapSlope]
      rw [hp i hi,hp _ him,hV i hi,hV _ him,show i-1+1=i by omega]
      ring
    · have he : i=1 := by omega
      subst i
      have hb : if e.leftFree then j 0 ∉ positions s
        else j 0 ∈ positions s ∧ p s (j 0)=4 ∧ V s S (j 0)=0 := localPos_end_left hS g
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,gap_left_as_free]
      by_cases hf : e.leftFree
      · rw [ite_eq_left hf] at hb
        simp only [Nat.sub_self,ite_eq_right hb,ite_eq_left hf,mul_zero,neg_zero,sub_zero]
      · rw [ite_eq_right hf] at hb
        simp only [Nat.sub_self,ite_eq_left hb.1,ite_eq_right hf,neg_zero,zero_sub]
        dsimp only [f]
        rw [hb.2.1,hb.2.2,hV 1 hi]
        ring
  have hr :
      4*(if j (i+1) ∈ positions s then f (j (i+1)) else 0) =
        (if i < L then gapSlope e L v i else 0) - (if i=L then gapRight e L v else 0) := by
    by_cases h : i < L
    · have hip : i+1 ∈ Icc 1 L := mem_Icc.mpr (by omega)
      rw [ite_eq_left (localPos_mem g hip),ite_eq_left h,ite_eq_right (by omega : i≠L)]
      dsimp only [f,gapSlope]
      rw [hp i hi,hp _ hip,hV i hi,hV _ hip]
      ring
    · have he : i=L := by omega
      subst i
      have hb : if e.rightFree then j (L+1) ∉ positions s else
        j (L+1) ∈ positions s ∧ p s (j (L+1))=4 ∧ V s S (j (L+1))=0 := localPos_end_right hS g
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,gap_right_as_free]
      by_cases hf : e.rightFree
      · rw [ite_eq_left hf] at hb
        simp only [ite_eq_right hb,ite_eq_left hf,mul_zero,sub_zero]
      · rw [ite_eq_right hf] at hb
        simp only [ite_eq_left hb.1,ite_eq_right hf,zero_sub]
        dsimp only [f]
        rw [hb.2.1,hb.2.2,hV L hi]
        ring
  have hs :
      (∑ k ∈ (positions s).filter (Adj (j i)), f k) =
        (if j (i-1) ∈ positions s then f (j (i-1)) else 0) +
        (if j (i+1) ∈ positions s then f (j (i+1)) else 0) := by
    rw [localPos_neighbors (s := s) (a := a) hi,sum_filter,
      sum_insert (by simpa only [mem_singleton] using hn),sum_singleton]
  unfold X
  change 4*(p s (j i)*u s S+(∑ k ∈ (positions s).filter (Adj (j i)), f k)-4*u s S) =
    gapCoefficient e L v (R (L+1)) i
  rw [hp i hi,hu,hs]
  unfold gapCoefficient adjacentDivergence
  linarith only [hl,hr]

/-- Lemma 4.2 in the original coordinates, reflecting when necessary. -/
def LocalBound (s : ℕ) : Prop :=
  ∀ S ∈ records s, ∀ a L, IsGap s S a L →
    ∀ z : ℕ → ℤ, BinaryOn L z →
      let e := shape s a L
      let j := localPos s a L
      |4 * ∑ i ∈ Icc 1 L, (X s S (j i) - 4*u s S) * z i| ≤ 
        (16-e.tau4)*u s S*(∑ i ∈ Icc 1 L, z i) + pairSum L e.pair4 (V s S ∘ j) z

theorem local_bound_of_profiles (hs : 13 ≤ s) (hprofiles : GapProfiles s)
    (hg : ∀ e L, 1 ≤ L → ∀ R, GapData e L R → GapBound e L R) :
    LocalBound s := by
  intro S hS a L g z hz
  obtain ⟨R,hR,hrow,hu,hv⟩ := hprofiles S hS a L g
  have hg' := hg _ L g.1 R (gap_profile_data hs hS g hR hrow) z hz
  have hlinear :
      4*(∑ i ∈ Icc 1 L, (X s S (localPos s a L i)-4*u s S)*z i) =
        gapLinear (shape s a L) L R z := by
    rw [gapLinear_as_sum _ g.1,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← localPos_coefficient hS g R hu hv hi]
    ring
  have hp : pairSum L (shape s a L).pair4 (V s S ∘ localPos s a L) z =
      pairSum L (shape s a L).pair4 (layers L R) z := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hj' : j ∈ Icc 1 L := by
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      obtain ⟨_,_⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr (by omega)
    rw [Function.comp_apply,Function.comp_apply,localPos_layers hv hi,localPos_layers hv hj']
  dsimp only
  rw [hlinear,hp,hu]
  exact hg'

theorem local_bound (hs : 13 ≤ s)
    (hg : ∀ e L, 1 ≤ L → ∀ R, GapData e L R → GapBound e L R) :
    LocalBound s :=
  local_bound_of_profiles hs (fun _ hS _ _ g => gap_profile (by omega) hS g) hg

private theorem gap_of_move {S : Record} {i : ℕ} (hS : S ∈ records s)
    (hm : i ∈ moves s S) : ∃ a L, IsGap s S a L ∧ i ∈ Icc (a+1) (a+L) := by
  obtain ⟨hi,hi₁,hi₂⟩ := (moves_iff_unused hS).mp hm
  have hip := mem_positions.mp hi
  let left := insert 0 ((used S).filter (· < i))
  let right := insert (s+1) ((used S).filter (i+1 < ·))
  have hleft : left.Nonempty := ⟨0,mem_insert_self _ _⟩
  have hright : right.Nonempty := ⟨s+1,mem_insert_self _ _⟩
  let a := left.max' hleft
  let b := right.min' hright
  have ha : a=0 ∨ a ∈ used S ∧ a < i := by
    simpa only [left,mem_insert,mem_filter] using max'_mem left hleft
  have hb : b=s+1 ∨ b ∈ used S ∧ i+1 < b := by
    simpa only [right,mem_insert,mem_filter] using min'_mem right hright
  have hb' : b ≤ s+1 := min'_le right (s+1) (mem_insert_self _ _)
  have hal : a < i := by omega
  have hbr : i+1 < b := by omega
  let L := b-a-2
  have hab : a+L+2=b := by dsimp [L]; omega
  refine ⟨a,L,⟨by omega,by omega,?_,?_,?_⟩, mem_Icc.mpr (by omega)⟩
  · intro k hk hku
    have hk' := mem_Icc.mp hk
    by_cases h : k < i
    · have hka : k ≤ a := le_max' left k (mem_insert_of_mem (mem_filter.mpr ⟨hku,h⟩))
      omega
    by_cases h' : i+1 < k
    · have hkb : b ≤ k := min'_le right k (mem_insert_of_mem (mem_filter.mpr ⟨hku,h'⟩))
      omega
    rcases (show k=i ∨ k=i+1 by omega) with rfl | rfl
    · exact hi₁ hku
    · exact hi₂ hku
  · exact ha.imp_right And.left
  · rcases hb with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (hab.symm ▸ h.1)

private theorem gap_unique_of_move {S : Record} {i a L b K : ℕ}
    (g : IsGap s S a L) (h : IsGap s S b K)
    (hi : i ∈ Icc (a+1) (a+L)) (hj : i ∈ Icc (b+1) (b+K)) :
    a=b ∧ L=K := by
  obtain ⟨_,_,hf,hl,hr⟩ := g
  obtain ⟨_,_,hf',hl',hr'⟩ := h
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have ha : a=b := by
    by_contra hab
    rcases (show a < b ∨ b < a by omega) with h₁ | h₁
    · exact hf b (mem_Icc.mpr (by omega)) (hl'.resolve_left (by omega))
    · exact hf' a (mem_Icc.mpr (by omega)) (hl.resolve_left (by omega))
  subst b
  refine ⟨rfl,?_⟩
  by_contra he
  rcases (show L < K ∨ K < L by omega) with h₁ | h₁
  · exact hf' (a+L+2) (mem_Icc.mpr (by omega)) (hr.resolve_left (by omega))
  · exact hf (a+K+2) (mem_Icc.mpr (by omega)) (hr'.resolve_left (by omega))

private theorem localPos_mem_interval {a L i : ℕ} (hi : i ∈ Icc 1 L) :
    localPos s a L i ∈ Icc (a+1) (a+L) := by
  have hi' := mem_Icc.mp hi
  rw [localPos]
  split_ifs <;> exact mem_Icc.mpr (by omega)

private theorem localPos_surj {a L k : ℕ} (hk : k ∈ Icc (a+1) (a+L)) :
    ∃ i ∈ Icc 1 L, localPos s a L i=k := by
  have hk' := mem_Icc.mp hk
  by_cases h : a≠0 ∧ a+L+1=s
  · exact ⟨L+1-(k-a),mem_Icc.mpr (by omega),by rw [localPos,ite_eq_left h]; omega⟩
  · exact ⟨k-a,mem_Icc.mpr (by omega),by rw [localPos,ite_eq_right h]; omega⟩

private def gaps (s : ℕ) (S : Record) : Finset (ℕ × ℕ) :=
  ((range s) ×ˢ (range s)).filter (fun aL => IsGap s S aL.1 aL.2)

private theorem mem_gaps {S : Record} {a L : ℕ} :
    (a,L) ∈ gaps s S ↔ IsGap s S a L := by
  simp only [gaps,mem_filter,mem_product,mem_range]
  constructor
  · exact And.right
  · intro h
    have := h.2.1
    exact ⟨⟨by omega,by omega⟩,h⟩

private theorem sum_by_gap {S : Record} (hS : S ∈ records s) (f : ℕ → ℤ) :
    (∑ g ∈ gaps s S, ∑ i ∈ Icc 1 g.2, f (localPos s g.1 g.2 i)) =
      ∑ i ∈ moves s S, f i := by
  rw [sum_sigma' (gaps s S) (fun g => Icc 1 g.2)
    (fun g i => f (localPos s g.1 g.2 i))]
  apply sum_bij (fun g _ => localPos s g.1.1 g.1.2 g.2)
  · rintro ⟨⟨a,L⟩,i⟩ hi
    obtain ⟨hg,hi⟩ := mem_sigma.mp hi
    exact gap_move hS (mem_gaps.mp hg) (localPos_mem_interval hi)
  · rintro ⟨⟨a,L⟩,i⟩ hi ⟨⟨b,K⟩,j⟩ hj he
    obtain ⟨hg,hiLoc⟩ := mem_sigma.mp hi
    obtain ⟨hh,hjLoc⟩ := mem_sigma.mp hj
    change i ∈ Icc 1 L at hiLoc
    change j ∈ Icc 1 K at hjLoc
    change localPos s a L i=localPos s b K j at he
    have hb := localPos_mem_interval (s := s) (a := b) hjLoc
    rw [← he] at hb
    obtain ⟨rfl,rfl⟩ := gap_unique_of_move (mem_gaps.mp hg) (mem_gaps.mp hh)
      (localPos_mem_interval hiLoc) hb
    have hi' := mem_Icc.mp hiLoc
    have hj' := mem_Icc.mp hjLoc
    obtain rfl := localPos_inj (by omega) (by omega) he
    rfl
  · intro k hk
    obtain ⟨a,L,hg,hk'⟩ := gap_of_move hS hk
    obtain ⟨i,hi,he⟩ := localPos_surj (s := s) hk'
    exact ⟨⟨(a,L),i⟩,mem_sigma.mpr ⟨mem_gaps.mpr hg,hi⟩,he⟩
  · exact fun _ _ => rfl

private theorem used_insert (S : Record) (i : ℕ) :
    used (insert i S) = insert i (insert (i+1) (used S)) := by
  ext k
  simp [used,or_left_comm]

private theorem gap_after_insert_right {S : Record} {a L x y : ℕ}
    (g : IsGap s S a L) (hx : x ∈ Icc (a+1) (a+L)) (hy : y ∈ Icc (a+1) (a+L))
    (hxy : x+2 ≤ y) :
    IsGap s (insert x S) (x+1) (a+L-x-1) ∧
      y ∈ Icc (x+2) (x+1+(a+L-x-1)) := by
  obtain ⟨hL,hr,hf,_,hb⟩ := g
  have h₁ := mem_Icc.mp hx
  have h₂ := mem_Icc.mp hy
  have hend : x+1+(a+L-x-1)=a+L := by omega
  refine ⟨⟨by omega,by omega,?_,?_,?_⟩,mem_Icc.mpr (by omega)⟩
  · intro k hk
    have hk' := mem_Icc.mp hk
    rw [used_insert]
    simp only [mem_insert,not_or]
    exact ⟨by omega,by omega,hf k (mem_Icc.mpr (by omega))⟩
  · exact Or.inr (succ_mem_used (mem_insert_self _ _))
  · rw [hend]
    exact hb.imp_right (fun h => by rw [used_insert]; exact mem_insert_of_mem (mem_insert_of_mem h))

private theorem gap_after_insert_left {S : Record} {a L x y : ℕ}
    (g : IsGap s S a L) (hx : x ∈ Icc (a+1) (a+L)) (hy : y ∈ Icc (a+1) (a+L))
    (hxy : y+2 ≤ x) :
    IsGap s (insert x S) a (x-a-2) ∧ y ∈ Icc (a+1) (a+(x-a-2)) := by
  obtain ⟨hL,hr,hf,hl,_⟩ := g
  have h₁ := mem_Icc.mp hx
  have h₂ := mem_Icc.mp hy
  have hend : a+(x-a-2)+2=x := by omega
  refine ⟨⟨by omega,by omega,?_,?_,?_⟩,mem_Icc.mpr (by omega)⟩
  · intro k hk
    have hk' := mem_Icc.mp hk
    rw [used_insert]
    simp only [mem_insert,not_or]
    exact ⟨by omega,by omega,hf k (mem_Icc.mpr (by omega))⟩
  · exact hl.imp_right (fun h => by rw [used_insert]; exact mem_insert_of_mem (mem_insert_of_mem h))
  · rw [hend]
    exact Or.inr (mem_used_of_mem (mem_insert_self _ _))

private def gapBorders (s a L : ℕ) : Record :=
  (if a=0 then ∅ else {a-1}) ∪ (if a+L+1=s then ∅ else {a+L+2})

private def borderCapacity4 : Ends → ℤ
  | .tight => 3
  | .inner => 4
  | _ => 6

private theorem pair4_le_six (e : Ends) (i j : ℕ) : e.pair4 i j ≤ 6 := by
  cases e <;> simp [Ends.pair4]
  split_ifs <;> decide

private theorem pair4_le_four {e : Ends} (he : e ≠ .whole) (i j : ℕ) :
    e.pair4 i j ≤ 4 := by
  cases e <;> simp_all [Ends.pair4]
  split_ifs <;> decide

private theorem gap_borders_capacity {a L : ℕ} (ha : a+L+1 ≤ s) :
    (∑ _ ∈ gapBorders s a L, borderCapacity4 (shape s a L)) ≤ (shape s a L).tau4 := by
  by_cases hl : a=0 <;> by_cases hr : a+L+1=s
  · have hw : L+1=s := by omega
    simp [gapBorders,shape,hw,hl,Ends.tau4]
  · have hw : L+1≠s := by omega
    simp [gapBorders,shape,hw,hl,Ends.tau4,borderCapacity4]
  · have hw : L+1≠s := by omega
    simp [gapBorders,shape,hw,hl,hr,Ends.tau4,borderCapacity4]
  · have hw : L+1≠s := by omega
    have hd : a+L+2 ≠ a-1 := by omega
    have hcard : ({a-1,a+L+2} : Record).card=2 := by
      rw [card_insert_of_notMem (by simp [Ne.symm hd]),card_singleton]
    simp [gapBorders,shape,hw,hl,hr,hcard,Ends.tau4,borderCapacity4]
    split_ifs <;> decide

private theorem localPos_gap_distance {a L i j : ℕ} (hi : i ∈ Icc 1 L) (hj : j ∈ Icc 1 L)
    (hsep : i+2 ≤ j ∨ j+2 ≤ i) :
    localPos s a L i+2 ≤ localPos s a L j ∨ localPos s a L j+2 ≤ localPos s a L i := by
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  simp only [localPos]
  split_ifs <;> omega

private def gapAfter (a L x y : ℕ) : ℕ × ℕ :=
  if x < y then (x+1,a+L-x-1) else (a,x-a-2)

private theorem gap_after_data {S : Record} {a L x y : ℕ}
    (g : IsGap s S a L) (hx : x ∈ Icc (a+1) (a+L)) (hy : y ∈ Icc (a+1) (a+L))
    (hxy : x+2 ≤ y ∨ y+2 ≤ x) :
    let G := gapAfter a L x y
    IsGap s (insert x S) G.1 G.2 ∧ y ∈ Icc (G.1+1) (G.1+G.2) ∧ x ∈ gapBorders s G.1 G.2 := by
  dsimp only [gapAfter]
  rcases hxy with hxy | hxy
  · rw [ite_eq_left (by omega : x < y)]
    obtain ⟨hg,hy'⟩ := gap_after_insert_right g hx hy hxy
    refine ⟨hg,hy',mem_union_left _ ?_⟩
    simp
  · rw [ite_eq_right (by omega : ¬ x < y)]
    obtain ⟨hg,hy'⟩ := gap_after_insert_left g hx hy hxy
    have hx' := mem_Icc.mp hx
    have hy'₀ := mem_Icc.mp hy
    have hs := g.2.1
    have hb : a+(x-a-2)+2=x := by omega
    have he : a+(x-a-2)+1≠s := by omega
    refine ⟨hg,hy',mem_union_right _ ?_⟩
    simp [he,hb]

private theorem gap_after_capacity {S : Record} {a L i j : ℕ} (hS : S ∈ records s)
    (g : IsGap s S a L) (hi : i ∈ Icc 1 L) (hj : j ∈ Icc 1 L)
    (hsep : i+2 ≤ j ∨ j+2 ≤ i) :
    let G := gapAfter a L (localPos s a L i) (localPos s a L j)
    (shape s a L).pair4 i j ≤ borderCapacity4 (shape s G.1 G.2) := by
  let x := localPos s a L i
  let y := localPos s a L j
  have hx : x ∈ Icc (a+1) (a+L) := localPos_mem_interval hi
  have hy : y ∈ Icc (a+1) (a+L) := localPos_mem_interval hj
  have hxy := localPos_gap_distance (s := s) (a := a) hi hj hsep
  have hT := move_record hS (gap_move hS g hx)
  have hx' := mem_Icc.mp hx
  have hy' := mem_Icc.mp hy
  have hi' := mem_Icc.mp hi
  have hs := g.2.1
  change (shape s a L).pair4 i j ≤ 
    borderCapacity4 (shape s (gapAfter a L x y).1 (gapAfter a L x y).2)
  rcases hxy with hxy | hxy
  · let K := a+L-x-1
    have hg : IsGap s (insert x S) (x+1) K := (gap_after_insert_right g hx hy hxy).1
    have he : x+1+K=a+L := by dsimp [K]; omega
    have hshape : shape s (x+1) K =
        if a+L+1=s then .one else if s=K+5 then .tight else .inner := by
      have hnot : K+1≠s := by omega
      simp [shape,hnot,he]
    rw [gapAfter,ite_eq_left (by omega : x < y),hshape]
    split_ifs with hfree ht
    · exact pair4_le_six _ _ _
    · have hr := (gap_right_border hT hg (by omega)).2.1
      have hx₀ : x=1 := by omega
      have ha : a=0 := by omega
      have hlocal : i=1 := by simpa [x,localPos,ha] using hx₀
      have hbefore : shape s a L = .one := by
        have hw : L+1≠s := by omega
        simp [shape,hw,ha]
      rw [hbefore,hlocal]
      simp [Ends.pair4,borderCapacity4]
    · apply pair4_le_four
      have hw : L+1≠s := by omega
      simp [shape,hw]
      split_ifs <;> decide
  · let K := x-a-2
    have hg : IsGap s (insert x S) a K := (gap_after_insert_left g hx hy hxy).1
    have he : a+K+2=x := by dsimp [K]; omega
    have hshape : shape s a K = if a=0 then .one else if s=K+5 then .tight else .inner := by
      have hnot : K+1≠s := by omega
      have hright : a+K+1≠s := by omega
      simp [shape,hnot,hright]
    rw [gapAfter,ite_eq_right (by omega : ¬ x < y),hshape]
    split_ifs with hfree ht
    · exact pair4_le_six _ _ _
    · have hl := (gap_left_border hT hg hfree).2.1
      have hx₀ : x+1=s := by omega
      have ha : a+L+1=s := by omega
      have hlocal : i=1 := by
        have he' : x=a+(L+1-i) := by simp [x,localPos,hfree,ha]
        omega
      have hbefore : shape s a L = .one := by
        have hw : L+1≠s := by omega
        simp [shape,hw,ha]
      rw [hbefore,hlocal]
      simp [Ends.pair4,borderCapacity4]
    · apply pair4_le_four
      have hw : L+1≠s := by omega
      simp [shape,hw,hfree]
      split_ifs <;> decide

private def directedPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 L ×ˢ Icc 1 L).filter (fun ij => ij.1+2 ≤ ij.2 ∨ ij.2+2 ≤ ij.1)

private theorem mem_directedPairs {L i j : ℕ} :
    (i,j) ∈ directedPairs L ↔ i ∈ Icc 1 L ∧ j ∈ Icc 1 L ∧ (i+2 ≤ j ∨ j+2 ≤ i) := by
  simp only [directedPairs,mem_filter,mem_product,and_assoc]

private theorem directedPairs_sum (L : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ ij ∈ directedPairs L, f ij.1 ij.2) =
      ∑ ij ∈ comparisonPairs L, (f ij.1 ij.2 + f ij.2 ij.1) := by
  have h : directedPairs L = comparisonPairs L ∪ (comparisonPairs L).image Prod.swap := by
    ext ⟨i,j⟩
    simp only [mem_directedPairs,mem_Icc,mem_union,mem_comparisonPairs,mem_image]
    constructor
    · rintro ⟨hi,hj,h | h⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨(j,i), (mem_comparisonPairs L j i).mpr (by omega),rfl⟩
    · rintro (h | ⟨⟨a,b⟩,h,he⟩)
      · omega
      · change (b,a)=(i,j) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        have := (mem_comparisonPairs L a b).mp h
        omega
  have hd : Disjoint (comparisonPairs L) ((comparisonPairs L).image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hj
    change (b,a)=(i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h₁ := (mem_comparisonPairs L a b).mp hab
    have h₂ := (mem_comparisonPairs L b a).mp hi
    omega
  rw [h,sum_union hd,sum_image Prod.swap_injective.injOn,sum_add_distrib]
  rfl

private abbrev ChargeEntry := Σ _ : Record, Σ _ : ℕ×ℕ, ℕ×ℕ

private def chargeSources (s : ℕ) : Finset ChargeEntry :=
  (records s).sigma fun S => (gaps s S).sigma (fun g => directedPairs g.2)

private def chargeTargets (s : ℕ) : Finset ChargeEntry :=
  (records s).sigma fun T =>
    (gaps s T).sigma (fun g => Icc (g.1+1) (g.1+g.2) ×ˢ gapBorders s g.1 g.2)

private def chargeMap (s : ℕ) (q : ChargeEntry) : ChargeEntry :=
  let a := q.2.1.1
  let L := q.2.1.2
  let x := localPos s a L q.2.2.1
  let y := localPos s a L q.2.2.2
  ⟨insert x q.1,gapAfter a L x y,(y,x)⟩

private theorem chargeMap_mem {q : ChargeEntry} (hq : q ∈ chargeSources s) :
    chargeMap s q ∈ chargeTargets s := by
  rcases q with ⟨S,⟨a,L⟩,i,j⟩
  obtain ⟨hS,hq'⟩ := mem_sigma.mp hq
  obtain ⟨hg,hij⟩ := mem_sigma.mp hq'
  obtain ⟨hi,hj,hsep⟩ := mem_directedPairs.mp hij
  have g := mem_gaps.mp hg
  have hx := localPos_mem_interval (s := s) (a := a) hi
  have hy := localPos_mem_interval (s := s) (a := a) hj
  have hxy := localPos_gap_distance (s := s) (a := a) hi hj hsep
  obtain ⟨hT,hy',hx'⟩ := gap_after_data g hx hy hxy
  exact mem_sigma.mpr ⟨move_record hS (gap_move hS g hx),
    mem_sigma.mpr ⟨mem_gaps.mpr hT,mem_product.mpr ⟨hy',hx'⟩⟩⟩

private theorem chargeMap_injOn : Set.InjOn (chargeMap s) ↑(chargeSources s) := by
  rintro ⟨S,⟨a,L⟩,i,j⟩ h₁ ⟨T,⟨b,K⟩,k,l⟩ h₂ he
  let x := localPos s a L i
  let y := localPos s a L j
  let x' := localPos s b K k
  let y' := localPos s b K l
  obtain ⟨hS,h₁'⟩ := mem_sigma.mp (mem_coe.mp h₁)
  obtain ⟨hT,h₂'⟩ := mem_sigma.mp (mem_coe.mp h₂)
  obtain ⟨hg,hij⟩ := mem_sigma.mp h₁'
  obtain ⟨hh,hkl⟩ := mem_sigma.mp h₂'
  obtain ⟨hi,hj,_⟩ := mem_directedPairs.mp hij
  obtain ⟨hk,hl,_⟩ := mem_directedPairs.mp hkl
  change i ∈ Icc 1 L at hi
  change j ∈ Icc 1 L at hj
  change k ∈ Icc 1 K at hk
  change l ∈ Icc 1 K at hl
  have hx : x ∈ Icc (a+1) (a+L) := localPos_mem_interval hi
  have hx' : x' ∈ Icc (b+1) (b+K) := localPos_mem_interval hk
  have hx₀ : x = x' := congrArg (fun q : ChargeEntry => q.2.2.2) he
  have hy₀ : y = y' := congrArg (fun q : ChargeEntry => q.2.2.1) he
  have hST : insert x S = insert x' T := congrArg Sigma.fst he
  have hSn : x ∉ S := (mem_filter.mp (gap_move hS (mem_gaps.mp hg) hx)).2.1
  have hTn : x' ∉ T := (mem_filter.mp (gap_move hT (mem_gaps.mp hh) hx')).2.1
  have hST' : S=T := by
    have h := congrArg (fun A : Record => A.erase x) hST
    rwa [← hx₀,erase_insert hSn,erase_insert (hx₀.symm ▸ hTn)] at h
  subst T
  rw [← hx₀] at hx'
  obtain ⟨rfl,rfl⟩ := gap_unique_of_move (mem_gaps.mp hg) (mem_gaps.mp hh) hx hx'
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have hk' := mem_Icc.mp hk
  have hl' := mem_Icc.mp hl
  have hik : i=k := localPos_inj (by omega) (by omega) hx₀
  have hjl : j=l := localPos_inj (by omega) (by omega) hy₀
  subst k l
  rfl

private def chargeSourceCost (s : ℕ) (h : Record → ℤ) (q : ChargeEntry) : ℤ :=
  let a := q.2.1.1
  let L := q.2.1.2
  let x := localPos s a L q.2.2.1
  let y := localPos s a L q.2.2.2
  let T := insert x q.1
  (shape s a L).pair4 q.2.2.1 q.2.2.2 * u s T * |edgeDifference h T y|

private def chargeTargetCost (s : ℕ) (h : Record → ℤ) (q : ChargeEntry) : ℤ :=
  borderCapacity4 (shape s q.2.1.1 q.2.1.2) * u s q.1 * |edgeDifference h q.1 q.2.2.1|

private theorem chargeCost_le {q : ChargeEntry} (hq : q ∈ chargeSources s) (h : Record → ℤ) :
    chargeSourceCost s h q ≤ chargeTargetCost s h (chargeMap s q) := by
  rcases q with ⟨S,⟨a,L⟩,i,j⟩
  obtain ⟨hS,hq'⟩ := mem_sigma.mp hq
  obtain ⟨hg,hij⟩ := mem_sigma.mp hq'
  obtain ⟨hi,hj,hsep⟩ := mem_directedPairs.mp hij
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gap_after_capacity hS (mem_gaps.mp hg) hi hj hsep)
      (Int.natCast_nonneg _)) (abs_nonneg _)

private theorem chargeSum_le (s : ℕ) (h : Record → ℤ) :
    (∑ q ∈ chargeSources s, chargeSourceCost s h q) ≤ 
      ∑ q ∈ chargeTargets s, chargeTargetCost s h q := by
  apply (sum_le_sum (fun _ hq => chargeCost_le hq h)).trans
  rw [← sum_image chargeMap_injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact chargeMap_mem ha
  · intro q _ _
    have h : 0 ≤ borderCapacity4 (shape s q.2.1.1 q.2.1.2) := by
      cases shape s q.2.1.1 q.2.1.2 <;> decide
    exact mul_nonneg (mul_nonneg h (Int.natCast_nonneg _)) (abs_nonneg _)

private theorem pair4_symm (e : Ends) (i j : ℕ) : e.pair4 i j=e.pair4 j i := by
  cases e <;> simp [Ends.pair4,or_comm]

private theorem V_localPos {S : Record} {a L i : ℕ} (hS : S ∈ records s)
    (g : IsGap s S a L) (hi : i ∈ Icc 1 L) :
    V s S (localPos s a L i) = u s (insert (localPos s a L i) S) :=
  ite_eq_left (gap_move hS g (localPos_mem_interval hi))

private theorem comparison_cost_le {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) (h : Record → ℤ) :
    pairSum L (shape s a L).pair4 (V s S ∘ localPos s a L)
        (fun i => |edgeDifference h S (localPos s a L i)|) ≤ 
      ∑ ij ∈ directedPairs L, chargeSourceCost s h ⟨S,(a,L),ij⟩ := by
  let e := shape s a L
  let j := localPos s a L
  let z := fun i => |edgeDifference h S (j i)|
  rw [directedPairs_sum L (fun i k => chargeSourceCost s h ⟨S,(a,L),(i,k)⟩)]
  change (∑ i ∈ Icc 1 L, ∑ k ∈ Icc (i+2) L,
    e.pair4 i k*min (V s S (j i)) (V s S (j k))*|z i-z k|) ≤ _
  rw [← comparisonPairs_sum L (fun i k => e.pair4 i k*min (V s S (j i)) (V s S (j k))*|z i-z k|)]
  apply sum_le_sum
  rintro ⟨i,k⟩ hik
  obtain ⟨hi,hik,hk⟩ := (mem_comparisonPairs L i k).mp hik
  have hi' : i ∈ Icc 1 L := mem_Icc.mpr (by omega)
  have hk' : k ∈ Icc 1 L := mem_Icc.mpr (by omega)
  let A := insert (j i) S
  let B := insert (j k) S
  let C := insert (j k) A
  have hc : insert (j i) B = C := by dsimp [B,C,A]; rw [insert_comm]
  have hz : |z i-z k| ≤ |h A-h C| + |h B-h C| := by
    have he : edgeDifference h S (j i)-edgeDifference h S (j k) = h B-h A := by
      dsimp [edgeDifference,A,B]; ring
    have hr := abs_abs_sub_abs_le_abs_sub (edgeDifference h S (j i)) (edgeDifference h S (j k))
    rw [he,abs_sub_comm (h B) (h A)] at hr
    exact hr.trans ((show |h A-h B| = |(h A-h C)-(h B-h C)| by congr 1; ring).le.trans (abs_sub _ _))
  change e.pair4 i k*min (V s S (j i)) (V s S (j k))*|z i-z k| ≤ _
  rw [V_localPos hS g hi',V_localPos hS g hk']
  change e.pair4 i k*min (u s A) (u s B)*|z i-z k| ≤ 
    e.pair4 i k*u s A*|h A-h C| + e.pair4 k i*u s B*|h B-h (insert (j i) B)|
  rw [hc,pair4_symm e k i]
  refine (mul_le_mul_of_nonneg_left hz (mul_nonneg (pair4_nonneg e i k)
    (le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)))).trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (pair4_nonneg e i k))
      (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (pair4_nonneg e i k))
      (abs_nonneg _))

private theorem sum_localPos {a L : ℕ} (f : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, f (localPos s a L i)) = ∑ k ∈ Icc (a+1) (a+L), f k := by
  apply sum_bij (fun i _ => localPos s a L i)
  · exact fun i hi => localPos_mem_interval hi
  · intro i hi j hj he
    exact localPos_inj (by have := mem_Icc.mp hi; omega) (by have := mem_Icc.mp hj; omega) he
  · intro k hk
    obtain ⟨i,hi,he⟩ := localPos_surj (s := s) hk
    exact ⟨i,hi,he⟩
  · exact fun _ _ => rfl

private theorem gap_comparison_total (s : ℕ) (h : Record → ℤ) :
    (∑ S ∈ records s, ∑ g ∈ gaps s S,
      pairSum g.2 (shape s g.1 g.2).pair4 (V s S ∘ localPos s g.1 g.2)
        (fun i => |edgeDifference h S (localPos s g.1 g.2 i)|)) ≤ 
      ∑ S ∈ records s, ∑ g ∈ gaps s S, (shape s g.1 g.2).tau4 * u s S *
        (∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|) := by
  calc
    _ ≤ ∑ q ∈ chargeSources s, chargeSourceCost s h q := by
      rw [chargeSources,Finset.sum_sigma]
      apply sum_le_sum
      intro S hS
      rw [Finset.sum_sigma]
      apply sum_le_sum
      rintro ⟨a,L⟩ hg
      exact comparison_cost_le hS (mem_gaps.mp hg) h
    _ ≤ ∑ q ∈ chargeTargets s, chargeTargetCost s h q := chargeSum_le s h
    _ ≤ _ := by
      rw [chargeTargets,Finset.sum_sigma]
      apply sum_le_sum
      intro S hS
      rw [Finset.sum_sigma]
      apply sum_le_sum
      rintro ⟨a,L⟩ hg
      simp only [sum_product, chargeTargetCost]
      rw [sum_localPos (s := s) (a := a) (L := L) (fun k => |edgeDifference h S k|),Finset.mul_sum]
      apply sum_le_sum
      intro k hk
      have hn : 0 ≤ u s S * |edgeDifference h S k| :=
        mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _)
      have hc := mul_le_mul_of_nonneg_right
        (gap_borders_capacity (s := s) (mem_gaps.mp hg).2.1) hn
      simp only [Finset.sum_mul,mul_assoc] at hc ⊢
      exact hc

private theorem gap_signed_bound {S : Record} {a L : ℕ}
    (hS : S ∈ records s) (g : IsGap s S a L) (hl : LocalBound s)
    (h : Record → ℤ) (hb : ∀ T, h T=0 ∨ h T=1) :
    4*(∑ i ∈ Icc 1 L, X s S (localPos s a L i)*edgeDifference h S (localPos s a L i)) +
      (shape s a L).tau4 * u s S * (∑ i ∈ Icc 1 L, |edgeDifference h S (localPos s a L i)|) ≤ 
      32*h S*u s S*(∑ i ∈ Icc 1 L, |edgeDifference h S (localPos s a L i)|) +
      pairSum L (shape s a L).pair4 (V s S ∘ localPos s a L)
        (fun i => |edgeDifference h S (localPos s a L i)|) := by
  let j := localPos s a L
  let z := fun i => |edgeDifference h S (j i)|
  let e := shape s a L
  let A := 4*(∑ i ∈ Icc 1 L, (X s S (j i)-4*u s S)*z i)
  let E := ∑ i ∈ Icc 1 L, z i
  let ε := 2*h S-1
  have hz : BinaryOn L z := by
    intro i _
    rcases hb S with hs | hs <;> rcases hb (insert (j i) S) with ha | ha <;>
      simp [z,edgeDifference,hs,ha]
  have hA : |A| ≤ (16-e.tau4)*u s S*E + pairSum L e.pair4 (V s S ∘ j) z := hl S hS a L g z hz
  have hd (i : ℕ) : edgeDifference h S (j i)=ε*z i := by
    rcases hb S with hs | hs <;> rcases hb (insert (j i) S) with ha | ha <;>
      simp [z,ε,edgeDifference,hs,ha]
  have hsum : 4*(∑ i ∈ Icc 1 L, X s S (j i)*edgeDifference h S (j i)) =
      ε*A+16*ε*u s S*E := by
    dsimp only [A,E]
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hd i]
    ring
  have he : ε*A ≤ |A| := by
    rcases hb S with hs | hs <;> simp [ε,hs,le_abs_self,neg_le_abs]
  rw [hsum]
  change ε*A+16*ε*u s S*E+e.tau4*u s S*E ≤ 32*h S*u s S*E+_
  dsimp only [ε] at *
  linarith only [he,hA]

/-- Sum the local estimates with labels |1_M(S)-1_M(S+i)|. The intermediate
record S+i+j charges each border at most once. -/
theorem charge_borders (hs : 13 ≤ s) (hl : LocalBound s)
    (M : Finset Record) (hM : M ⊆ records s) :
    (∑ S ∈ M, excess s S) ≤ 8 * ∑ S ∈ M, ∑ _i ∈ exits s M S, u s S := by
  let h : Record → ℤ := fun S => if S ∈ M then 1 else 0
  have hb (S : Record) : h S=0 ∨ h S=1 := by
    by_cases he : S ∈ M <;> simp [h,he]
  have hweight (S : Record) :
      h S*(∑ i ∈ moves s S, |edgeDifference h S i|) =
        if S ∈ M then ((exits s M S).card : ℤ) else 0 := by
    by_cases hs : S ∈ M
    · rw [show h S=1 by simp [h,hs],one_mul,ite_eq_left hs]
      rw [exits,← Finset.sum_boole (fun i => insert i S ∉ M) (moves s S)]
      apply sum_congr rfl
      intro i hi
      by_cases he : insert i S ∈ M <;> simp [edgeDifference,h,hs,he]
    · simp [h,hs]
  let A := ∑ S ∈ records s, ∑ g ∈ gaps s S, ∑ i ∈ Icc 1 g.2,
    X s S (localPos s g.1 g.2 i) * edgeDifference h S (localPos s g.1 g.2 i)
  let B := ∑ S ∈ records s, ∑ g ∈ gaps s S, (shape s g.1 g.2).tau4*u s S*
    (∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|)
  let P := ∑ S ∈ records s, ∑ g ∈ gaps s S, pairSum g.2 (shape s g.1 g.2).pair4
    (V s S ∘ localPos s g.1 g.2) (fun i => |edgeDifference h S (localPos s g.1 g.2 i)|)
  let D := ∑ S ∈ records s, ∑ g ∈ gaps s S, 32*h S*u s S*
    (∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|)
  have hbudget : 4*A+B ≤ D+P := by
    dsimp only [A,B,D,P]
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    apply sum_le_sum
    intro g hg
    simpa only [Finset.mul_sum,← sum_add_distrib] using gap_signed_bound hS (mem_gaps.mp hg) hl h hb
  have hp : P ≤ B := gap_comparison_total s h
  have hA : A = ∑ S ∈ M, excess s S := by
    dsimp only [A]
    have hcan := cancellation (s := s) (by omega) h
    change (∑ S ∈ records s, excess s S*h S) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, X s S i*edgeDifference h S i at hcan
    have he :
        (∑ S ∈ records s, ∑ g ∈ gaps s S, ∑ i ∈ Icc 1 g.2,
          X s S (localPos s g.1 g.2 i)*edgeDifference h S (localPos s g.1 g.2 i)) =
          ∑ S ∈ records s, ∑ i ∈ moves s S, X s S i*edgeDifference h S i :=
      sum_congr rfl fun S hS => sum_by_gap hS (fun i => X s S i*edgeDifference h S i)
    rw [he,← hcan]
    simp only [h,mul_ite,mul_one,mul_zero,← sum_filter]
    congr 1
    ext S
    exact ⟨fun hs => (mem_filter.mp hs).2,fun hs => mem_filter.mpr ⟨hM hs,hs⟩⟩
  have hD : D=32*(∑ S ∈ M, ∑ _i ∈ exits s M S, u s S) := by
    dsimp only [D]
    rw [Finset.mul_sum]
    have he :
        (∑ S ∈ records s, ∑ g ∈ gaps s S, 32*h S*u s S*
          ∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|) =
          ∑ S ∈ records s, if S ∈ M then 32*(∑ _i ∈ exits s M S, u s S) else 0 := by
      apply sum_congr rfl
      intro S hS
      rw [← Finset.mul_sum,sum_by_gap hS (fun i => |edgeDifference h S i|)]
      have hw := hweight S
      by_cases hs : S ∈ M
      · rw [ite_eq_left hs] at hw ⊢
        simp only [sum_const,nsmul_eq_mul]
        nlinarith only [congrArg (fun a : ℤ => 32*u s S*a) hw]
      · simp [h,hs]
    rw [he,← sum_filter]
    congr 1
    ext S
    exact ⟨fun hs => (mem_filter.mp hs).2,fun hs => mem_filter.mpr ⟨hM hs,hs⟩⟩
  rw [hA,hD] at hbudget
  omega

theorem path_long_of_profiles (hs : 13 ≤ s) (hgap : GapProfiles s)
    (hexpansion : ∀ S ∈ records s, ExpansionProfile s S) : PathBound s := by
  intro M hM
  have h := charge_borders hs (local_bound_of_profiles hs hgap gap_bound) M hM
  have hw : 3 * (∑ S ∈ M, ∑ _i ∈ exits s M S, u s S) ≤ 
      ∑ S ∈ M, ∑ _i ∈ exits s M S, w s S := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => expansion_factor_of_profile hs (hexpansion S (hM hS))
  rw [ite_eq_right (by omega : ¬ s ≤ 12)]
  omega

theorem path_long (hs : 13 ≤ s) : PathBound s :=
  path_long_of_profiles hs (fun _ hS _ _ g => gap_profile (by omega) hS g)
    (fun _ hS => expansion_profile hs hS)

/-- A certificate for the first loop of verify.py, unscaled. -/
def Transfers (s : ℕ) (x : Record → ℕ → ℤ) : Prop :=
  (∀ S ∈ records s, ∀ i ∈ moves s S, 0 ≤ x S i ∧ x S i ≤ 2*w s S) ∧
  ∀ S ∈ records s, (∑ i ∈ moves s S, x S i) - (∑ i ∈ S, x (S.erase i) i) = excess s S

private def recordKey (S : Record) : ℕ := ∑ i ∈ S, 2^(i-1)

private def candidateU (s : ℕ) (S : Record) : ℤ :=
  ((shortData s).lookup (recordKey S)).1
private def candidateW (s : ℕ) (S : Record) : ℤ :=
  ((shortData s).lookup (recordKey S)).2.1
private def candidateX (s : ℕ) (S : Record) (i : ℕ) : ℤ :=
  (((shortData s).lookup (recordKey S)).2.2)[i-1]?.getD 0

private def fastCatalan : ℕ → ℕ
  | 0 => 1
  | k+1 => ((4*k+2)*fastCatalan k)/(k+2)

private theorem fastCatalan_eq (k : ℕ) : fastCatalan k = catalan k := by
  induction k with
  | zero => exact catalan_zero.symm
  | succ k ih =>
    rw [fastCatalan, ih, ← catalan_recurrence]
    simp

private def ValidShortData (s : ℕ) : Prop :=
  ∀ S ∈ records s,
    (∑ T ∈ (records s).filter (S ⊆ ·), candidateU s T) = (fastCatalan (s-1-S.card) : ℤ) ∧
    (∑ T ∈ (records s).filter (S ⊆ ·), candidateW s T) = (fastCatalan (s-S.card) : ℤ) ∧
    (∀ i ∈ moves s S, 0 ≤ candidateX s S i ∧ candidateX s S i ≤ 2*candidateW s S) ∧
    (∑ i ∈ moves s S, candidateX s S i) - (∑ i ∈ S, candidateX s (S.erase i) i) =
      total s * candidateU s S - mass s S * candidateW s S

private instance (s : ℕ) : Decidable (ValidShortData s) := decidableDforallFinset

-- The table is only a source of candidate numbers. This check uses Lean reduction.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem validShortData (hs : 3 ≤ s) (ht : s ≤ 12) : ValidShortData s := by
  have h : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem short_certificates (hs : 3 ≤ s) (ht : s ≤ 12) :
    ∃ x : Record → ℕ → ℤ, Transfers s x := by
  have h := validShortData hs ht
  have hu : ∀ S ∈ records s, candidateU s S = u s S :=
    exact_of_upper fun D hD => by
      rw [(h D hD).1, fastCatalan_eq, (prescribed hs hD).1]
  have hw : ∀ S ∈ records s, candidateW s S = w s S :=
    exact_of_upper fun D hD => by
      rw [(h D hD).2.1, fastCatalan_eq, (prescribed hs hD).2]
  refine ⟨candidateX s, fun S hS i hi => ?_, fun S hS => ?_⟩
  · simpa only [hw S hS] using (h S hS).2.2.1 i hi
  · simpa only [hu S hS, hw S hS, excess] using (h S hS).2.2.2

private def label (M : Finset Record) (S : Record) : ℤ := if S ∈ M then 1 else 0

private theorem sum_label {M C : Finset Record} (hM : M ⊆ C) (f : Record → ℤ) :
    (∑ S ∈ C, f S * label M S) = ∑ S ∈ M, f S := by
  simp only [label, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext S
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hM h, h⟩⟩

private theorem transfer_boundary {s : ℕ} {M : Finset Record} (hM : M ⊆ records s)
    (x : Record → ℕ → ℤ) :
    (∑ S ∈ M, ((∑ i ∈ moves s S, x S i) - (∑ i ∈ S, x (S.erase i) i))) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, x S i * (label M S - label M (insert i S)) := by
  rw [← sum_label hM]
  simp only [sub_mul, mul_sub, sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [sum_insert_as_erase]
  exact sum_congr rfl fun S _ => sum_congr rfl fun i hi => by rw [insert_erase hi]

theorem short_cut (_hs : 3 ≤ s) (ht : s ≤ 12)
    (hx : ∃ x : Record → ℕ → ℤ, Transfers s x) : PathBound s := by
  obtain ⟨x, hcap, hnet⟩ := hx
  intro M hM
  rw [ite_eq_left ht]
  have h := calc
    (∑ S ∈ M, excess s S) =
        ∑ S ∈ records s, ∑ i ∈ moves s S, x S i * (label M S - label M (insert i S)) := by
      rw [← transfer_boundary hM]
      exact sum_congr rfl fun S hS => (hnet S (hM hS)).symm
    _ ≤ ∑ S ∈ records s, ∑ i ∈ moves s S,
        (if S ∈ M then label M S - label M (insert i S) else 0) * (2*w s S) := by
      apply sum_le_sum
      intro S hS
      apply sum_le_sum
      intro i hi
      obtain ⟨h0, h1⟩ := hcap S hS i hi
      by_cases hS' : S ∈ M <;> by_cases hi' : insert i S ∈ M <;>
        simp [label, hS', hi'] <;> omega
    _ = 2 * ∑ S ∈ M, ∑ _i ∈ exits s M S, w s S := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ S ∈ records s, (∑ _i ∈ exits s M S, 2*w s S) * label M S := by
          apply sum_congr rfl
          intro S hS
          by_cases hS' : S ∈ M
          · simp only [hS', ite_true, label, mul_one, exits, sum_filter]
            apply sum_congr rfl
            intro i _
            by_cases hi : insert i S ∈ M <;> simp [hi]
          · simp [hS', label]
        _ = _ := by simp only [sum_label hM, Finset.mul_sum]
  omega

/-- The cut inequality for a short arc of three through twelve sides. -/
theorem path_short (hs : 3 ≤ s) (ht : s ≤ 12) : PathBound s :=
  short_cut hs ht (short_certificates hs ht)

theorem path_bound_of_profiles (hs : 3 ≤ s) (hgap : 13 ≤ s → GapProfiles s)
    (hexpansion : 13 ≤ s → ∀ S ∈ records s, ExpansionProfile s S) : PathBound s := by
  by_cases ht : s ≤ 12
  · exact path_short hs ht
  have hl : 13 ≤ s := by omega
  exact path_long_of_profiles hl (hgap hl) (hexpansion hl)

theorem path_bound (hs : 3 ≤ s) : PathBound s := by
  by_cases ht : s ≤ 12
  · exact path_short hs ht
  exact path_long (by omega)

/-! ## §2. Remove the shortest allowed non-ear -/

def span (f : Chord n) : ℕ := min (f.hi.val - f.lo.val) (n + f.lo.val - f.hi.val)

theorem span_eq_two (f : Chord n) : span f = 2 ↔ IsEar f := by
  have h1 := f.lo_add_pair_le
  have h2 := f.hi_add_succ_lt
  unfold span IsEar
  omega

private theorem shift_span (k : ℕ) (f : Chord n) : span (shiftChord k f) = span f := by
  induction k with
  | zero => rw [shiftChord_base]
  | succ k ih =>
    rw [← shiftChord_add 1 k f, ← ih]
    have hlt := (shiftChord k f).hi.isLt
    have h1 := (shiftChord k f).lo_add_pair_le
    rcases shiftChord_succ_vals (shiftChord k f) with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · unfold span
      rw [hb,hc]
      omega
    · unfold span
      rw [hb,hc]
      omega

theorem rotate_span (k : ℕ) (f : Chord n) : span (rotateChord n k f) = span f :=
  shift_span k f

def Maximum (E : Finset (Chord n)) (F : Family n) : Prop :=
  MeetsOn E F ∧ ∀ G : Family n, MeetsOn E G → G.card ≤ F.card

theorem largest_exists (E : Finset (Chord n)) : ∃ F, Maximum E F := by
  let fs := univ.filter (fun F : Family n => MeetsOn E F)
  have h : fs.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro A ha
    exact (Finset.notMem_empty A ha).elim
  obtain ⟨F, hF, hmax⟩ := fs.exists_max_image Finset.card h
  exact ⟨F, (mem_filter.mp hF).2, fun G hG => hmax G (mem_filter.mpr ⟨mem_univ _, hG⟩)⟩

/-- In a tie choose the increasing arc from lo to hi. -/
def start (f : Chord n) : Fin n :=
  if f.hi.val - f.lo.val ≤ n + f.lo.val - f.hi.val then f.lo else f.hi

def offset (f : Chord n) (v : Fin n) : ℕ := (v.val + n - (start f).val) % n
def shortInterior (f : Chord n) (v : Fin n) : Prop :=
  0 < offset f v ∧ offset f v < span f

def exterior (f : Chord n) (T : Triangulation n) : Finset (Chord n) :=
  T.val.filter fun d => d ≠ f ∧ ¬ shortInterior f d.lo ∧ ¬ shortInterior f d.hi

def recOf (f : Chord n) (T : Triangulation n) := tips (span f) (start f) T

def Shortest (E : Finset (Chord n)) (f : Chord n) : Prop :=
  f ∈ E ∧ ¬ IsEar f ∧ ∀ d ∈ E, ¬ IsEar d → span f ≤ span d

/-- Relabel the initial vertex of the short arc as zero. -/
def arcRotation (f : Chord n) : ℕ := n-(start f).val

theorem arcRotation_vertex (f : Chord n) (v : Fin n) :
    (rotateVertex n (arcRotation f) v).val = offset f v := by
  rw [rotateVertex_apply, cyclicShift_val, arcRotation, offset,
    show v.val + (n-(start f).val) = v.val+n-(start f).val by
      have h := (start f).isLt
      omega]

private theorem rotate_ordered_ends (k : ℕ) (d : Chord n) :
    ((rotateChord n k d).lo = rotateVertex n k d.lo ∧
      (rotateChord n k d).hi = rotateVertex n k d.hi) ∨
    ((rotateChord n k d).lo = rotateVertex n k d.hi ∧
      (rotateChord n k d).hi = rotateVertex n k d.lo) := by
  have hends : ({(rotateChord n k d).lo, (rotateChord n k d).hi} : Finset (Fin n)) =
      {rotateVertex n k d.lo, rotateVertex n k d.hi} := shiftChord_endpoints _ _
  have hlo : (rotateChord n k d).lo ∈ ({rotateVertex n k d.lo, rotateVertex n k d.hi} : Finset (Fin n)) :=
    hends ▸ mem_insert_self _ _
  have hhi : (rotateChord n k d).hi ∈ ({rotateVertex n k d.lo, rotateVertex n k d.hi} : Finset (Fin n)) :=
    hends ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at hlo hhi
  rcases hlo with hlo | hlo <;> rcases hhi with hhi | hhi
  · exact (chord_lo_ne_hi _ (hlo.trans hhi.symm)).elim
  · exact Or.inl ⟨hlo, hhi⟩
  · exact Or.inr ⟨hlo, hhi⟩
  · exact (chord_lo_ne_hi _ (hlo.trans hhi.symm)).elim

theorem arcRotation_ends (f d : Chord n) :
    ((rotateChord n (arcRotation f) d).lo.val = offset f d.lo ∧
      (rotateChord n (arcRotation f) d).hi.val = offset f d.hi) ∨
    ((rotateChord n (arcRotation f) d).lo.val = offset f d.hi ∧
      (rotateChord n (arcRotation f) d).hi.val = offset f d.lo) := by
  rcases rotate_ordered_ends (arcRotation f) d with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left
    rw [ha, hb, arcRotation_vertex, arcRotation_vertex]
    exact ⟨rfl, rfl⟩
  · right
    rw [ha, hb, arcRotation_vertex, arcRotation_vertex]
    exact ⟨rfl, rfl⟩

private theorem offset_cut_ends (f : Chord n) :
    (offset f f.lo = 0 ∧ offset f f.hi = span f) ∨
    (offset f f.hi = 0 ∧ offset f f.lo = span f) := by
  have hlo := f.lo.isLt
  have hhi := f.hi.isLt
  have hlt := f.lo_add_pair_le
  by_cases he : f.hi.val - f.lo.val ≤ n + f.lo.val - f.hi.val
  · left
    simp only [offset, start, ite_eq_left he, span, min_eq_left he]
    rw [show f.lo.val + n - f.lo.val = n by omega, Nat.mod_self,
      show f.hi.val + n - f.lo.val = n + (f.hi.val - f.lo.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,rfl⟩
  · right
    simp only [offset, start, ite_eq_right he, span, min_eq_right (show n + f.lo.val-f.hi.val ≤ 
      f.hi.val-f.lo.val by omega)]
    rw [show f.hi.val + n - f.hi.val = n by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega : f.lo.val+n-f.hi.val < n)]
    exact ⟨rfl, by omega⟩

theorem arcRotation_cut (f : Chord n) :
    (rotateChord n (arcRotation f) f).lo.val = 0 ∧
      (rotateChord n (arcRotation f) f).hi.val = span f := by
  have h := (rotateChord n (arcRotation f) f).lo_add_pair_le
  rcases arcRotation_ends f f with he | he <;> rcases offset_cut_ends f with hs | hs <;> omega

theorem cross_iff_opposite (f d : Chord n) :
    ChordsCross d f ↔
      (shortInterior f d.lo ∧ span f < offset f d.hi) ∨
      (shortInterior f d.hi ∧ span f < offset f d.lo) := by
  rw [← chordsCross_rotateChord_iff n (arcRotation f)]
  have ⟨ha,hb⟩ := arcRotation_cut f
  have h := (rotateChord n (arcRotation f) d).lo_add_pair_le
  unfold ChordsCross shortInterior
  rw [ha, hb]
  rcases arcRotation_ends f d with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;> omega

private theorem span_double_le (f : Chord n) : span f + span f ≤ n := by
  have h := f.lo_add_pair_le
  have hl := min_le_left (f.hi.val - f.lo.val) (n + f.lo.val - f.hi.val)
  have hr := min_le_right (f.hi.val - f.lo.val) (n + f.lo.val - f.hi.val)
  have hn := f.hi.isLt
  unfold span
  omega

private theorem ends_on_short_side {f d : Chord n} (hnc : ¬ ChordsCross d f)
    (hint : shortInterior f d.lo ∨ shortInterior f d.hi) :
    offset f d.lo ≤ span f ∧ offset f d.hi ≤ span f := by
  rw [cross_iff_opposite] at hnc
  unfold shortInterior at *
  omega

private theorem not_cross_by_side {f d c : Chord n}
    (hdlo : offset f d.lo ≤ span f) (hdhi : offset f d.hi ≤ span f)
    (hclo : ¬ shortInterior f c.lo) (hchi : ¬ shortInterior f c.hi) :
    ¬ ChordsCross c d := by
  rw [← chordsCross_rotateChord_iff n (arcRotation f)]
  unfold shortInterior at hclo hchi
  unfold ChordsCross
  rcases arcRotation_ends f d with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases arcRotation_ends f c with ⟨hc,he⟩ | ⟨hc,he⟩ <;>
    rw [ha,hb,hc,he] <;> omega

private theorem ear_mem_record {f : Chord n} (hn : 4 ≤ n) {T : Triangulation n} {i : ℕ}
    (hi : i ∈ positions (span f)) (hd : earChord n hn (cyclicShift i (start f)) ∈ T.val) :
    i ∈ recOf f T :=
  mem_filter.mpr ⟨hi,hn,hd⟩

private theorem short_side_ear (hn : 4 ≤ n) {E : Finset (Chord n)} {f d : Chord n}
    (hf : Shortest E f) (hd : d ∈ E) (hnc : ¬ ChordsCross d f)
    (hint : shortInterior f d.lo ∨ shortInterior f d.hi) :
    ∃ i ∈ positions (span f), earChord n hn (cyclicShift i (start f)) = d := by
  let e := rotateChord n (arcRotation f) d
  have hb := ends_on_short_side hnc hint
  have hshort : e.hi.val ≤ span f ∧ e.hi.val - e.lo.val < span f := by
    unfold shortInterior at hint
    rcases arcRotation_ends f d with h | h <;> dsimp only [e] <;> omega
  have hsp := rotate_span (arcRotation f) d
  change span e = span d at hsp
  have hfge : 3 ≤ span f := by
    have ha := f.lo_add_pair_le
    have hb := f.hi_add_succ_lt
    have hnone := hf.2.1
    unfold IsEar at hnone
    unfold span
    omega
  have hdear : IsEar d := by
    by_contra h
    have hle := hf.2.2 d hd h
    rw [← hsp] at hle
    exact (not_lt_of_ge hle) ((min_le_left _ _).trans_lt hshort.2)
  have he : span e = 2 := hsp.trans ((span_eq_two d).mpr hdear)
  have hlen := span_double_le f
  have hlen' : e.hi.val = e.lo.val+2 := by
    unfold span at he
    omega
  refine ⟨e.lo.val+1, mem_positions.mpr ⟨by omega, by omega⟩, ?_⟩
  apply (rotateChord n (arcRotation f)).injective
  rw [rotateChord_earChord]
  change earChord n hn (rotateVertex n (arcRotation f) (cyclicShift (e.lo.val+1) (start f))) = e
  have ha := (start f).isLt
  have hn' := e.hi.isLt
  have hv : (rotateVertex n (arcRotation f) (cyclicShift (e.lo.val+1) (start f))).val =
      e.lo.val+1 := by
    simp only [rotateVertex_apply, cyclicShift_val, Nat.mod_add_mod, arcRotation]
    rw [show (start f).val+(e.lo.val+1)+(n-(start f).val) = n+(e.lo.val+1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hlo, hhi⟩ := earChord_interior_vals hn
    (rotateVertex n (arcRotation f) (cyclicShift (e.lo.val+1) (start f))) (by omega) (by omega)
  exact Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Any exterior chord compatible with a fixed exterior filling is already in that filling. -/
private theorem exterior_chord_determined (hn : 3 ≤ n) {f : Chord n} {A B : Triangulation n}
    (hW : exterior f A ⊆ B.val) {d : Chord n} (hd : d ∈ B.val) (_hdn : d ≠ f)
    (hl : ¬ shortInterior f d.lo) (hr : ¬ shortInterior f d.hi) (hf : f ∈ A.val) :
    d ∈ A.val := by
  apply triangulation_maximal hn
  intro c hc hcross
  by_cases he : c = f
  · subst c
    rcases (cross_iff_opposite f d).mp hcross with h | h
    · exact hl h.1
    · exact hr h.1
  by_cases hi : shortInterior f c.lo ∨ shortInterior f c.hi
  · have hh := ends_on_short_side (A.property.2 c hc f hf) hi
    exact not_cross_by_side hh.1 hh.2 hl hr hcross
  · apply B.property.2 d hd _ _ hcross
    exact hW (mem_filter.mpr ⟨hc,he,fun h => hi (Or.inl h),fun h => hi (Or.inr h)⟩)

private theorem exterior_eq_of_contains (hn : 3 ≤ n) {f : Chord n} {A B : Triangulation n}
    (hW : exterior f A ⊆ B.val) (hf : f ∈ A.val) :
    exterior f B = exterior f A := by
  apply Subset.antisymm
  · intro d hd
    obtain ⟨hd,hne,hl,hr⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨exterior_chord_determined hn hW hd hne hl hr hf,hne,hl,hr⟩
  · intro d hd
    exact mem_filter.mpr ⟨hW hd,(mem_filter.mp hd).2⟩

/-! ### Replacing the triangulation in a subpolygon -/

private def embedChord {m n : ℕ} (e : Fin m ↪o Fin n) : Chord m ↪ Chord n where
  toFun d :=
    { lo := e d.lo
      hi := e d.hi
      lo_add_pair_le := by
        let a : Fin m := ⟨d.lo.val+1, by have := d.lo_add_pair_le; have := d.hi.isLt; omega⟩
        have h₁ : (e d.lo).val < (e a).val := e.strictMono (show d.lo.val < a.val by simp [a])
        have h₂ : (e a).val < (e d.hi).val :=
          e.strictMono (show a.val < d.hi.val by have := d.lo_add_pair_le; dsimp [a]; omega)
        omega
      hi_add_succ_lt := by
        have hh := (e d.hi).isLt
        by_cases hl : (e d.lo).val = 0
        swap
        · omega
        have h0 : d.lo.val = 0 := by
          by_contra h
          have hpos : 0 < d.lo.val := by omega
          have hlt : (e ⟨0,by have := d.lo.isLt; omega⟩).val < (e d.lo).val :=
            e.strictMono (show (⟨0,by have := d.lo.isLt; omega⟩ : Fin m) < d.lo from hpos)
          omega
        let b : Fin m := ⟨d.hi.val+1, by have := d.hi_add_succ_lt; omega⟩
        have hlt : (e d.hi).val < (e b).val := e.strictMono (show d.hi.val < b.val by simp [b])
        have hb := (e b).isLt
        omega }
  inj' := by
    intro a b h
    exact Chord.ext (e.injective (congrArg Chord.lo h)) (e.injective (congrArg Chord.hi h))

private theorem embed_cross {m n : ℕ} (e : Fin m ↪o Fin n) (a b : Chord m) :
    ChordsCross (embedChord e a) (embedChord e b) ↔ ChordsCross a b := by
  change ((_ < _ ∧ _ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _ ∧ _ < _)) ↔ _
  unfold ChordsCross
  change ((e a.lo < e b.lo ∧ e b.lo < e a.hi ∧ e a.hi < e b.hi) ∨
    (e b.lo < e a.lo ∧ e a.lo < e b.hi ∧ e b.hi < e a.hi)) ↔ _
  simp only [OrderEmbedding.lt_iff_lt, Fin.lt_def]

private def interiorChords {m n : ℕ} (P : Chord m ↪ Chord n) : Finset (Chord n) :=
  univ.map P

private def restrictChords {m n : ℕ} (P : Chord m ↪ Chord n) (T : Finset (Chord n)) :
    Finset (Chord m) := univ.filter (fun c => P c ∈ T)

private theorem restrictChords_map {m n : ℕ} (P : Chord m ↪ Chord n) (T : Finset (Chord n)) :
    (restrictChords P T).map P = T ∩ interiorChords P := by
  ext c
  simp only [interiorChords, restrictChords, mem_map, mem_filter, mem_univ, true_and, mem_inter]
  exact ⟨fun ⟨a,ha,he⟩ => ⟨he ▸ ha, a, he⟩,
    fun ⟨hc,a,he⟩ => ⟨a,he.symm ▸ hc,he⟩⟩

private theorem triangulation_nonempty {m : ℕ} (hm : 2 ≤ m) : Nonempty (Triangulation m) := by
  apply Fintype.card_pos_iff.mp
  rw [card_triangulation_eq m hm, polyTriangCount]
  exact catalan_pos _

/-- Fix the chords outside an embedded subpolygon and vary its triangulation. -/
private theorem filling_equiv {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (P : Chord m ↪ Chord n) (hcross : ∀ c d, ChordsCross (P c) (P d) ↔ ChordsCross c d)
    (A : Triangulation n) {W : Finset (Chord n)} (hW : W = A.val \ interiorChords P)
    (hcompatible : ∀ c ∉ interiorChords P,
      (∀ d ∈ W, ¬ ChordsCross c d) → ∀ d, ¬ ChordsCross c (P d)) :
    ∃ E : Triangulation m ≃ {T : Triangulation n // W ⊆ T.val},
      ∀ T, (E T).val.val = W ∪ T.val.map P := by
  have hsub : W ⊆ A.val := hW ▸ sdiff_subset
  have hdis (C : Finset (Chord m)) : Disjoint W (C.map P) := by
    apply disjoint_left.mpr
    intro d hd hc
    exact (mem_sdiff.mp (hW ▸ hd)).2 (map_subset_map.mpr (subset_univ C) hc)
  have hnc (T : Triangulation n) (c : Chord m) (hc : c ∈ restrictChords P T.val)
      (d : Chord m) (hd : d ∈ restrictChords P T.val) : ¬ ChordsCross c d :=
    fun h => T.property.2 _ (mem_filter.mp hc).2 _ (mem_filter.mp hd).2 ((hcross _ _).mpr h)
  have hjoin (T : Triangulation m) : ∀ c ∈ W ∪ T.val.map P, ∀ d ∈ W ∪ T.val.map P,
      ¬ ChordsCross c d := by
    have hsep (c : Chord n) (hc : c ∈ W) (d : Chord m) : ¬ ChordsCross c (P d) :=
      hcompatible c (mem_sdiff.mp (hW ▸ hc)).2 (fun a ha => A.property.2 c (hsub hc) a (hsub ha)) d
    intro c hc d hd
    rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hd with hd | hd
    · exact A.property.2 c (hsub hc) d (hsub hd)
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp hd
      exact hsep c hc d
    · obtain ⟨c,hc,rfl⟩ := mem_map.mp hc
      exact fun h => hsep d hd c (chordsCross_symm h)
    · obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
      exact fun h => T.property.2 c' hc' d' hd' ((hcross _ _).mp h)
  have hwcard : W.card = n-m := by
    have hAp : A.val = W ∪ (restrictChords P A.val).map P := by
      rw [hW, restrictChords_map]
      ext d
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    have hAcard := A.property.1
    have ha := card_noncrossing_le m hm _ (hnc A)
    obtain ⟨T⟩ := triangulation_nonempty (by omega : 2 ≤ m)
    have hb := card_noncrossing_le n (by omega) _ (hjoin T)
    rw [hAp,card_union_of_disjoint (hdis _),card_map] at hAcard
    rw [card_union_of_disjoint (hdis _),card_map,T.property.1] at hb
    omega
  have hsplit (T : Triangulation n) (hTW : W ⊆ T.val) :
      T.val = W ∪ (restrictChords P T.val).map P := by
    rw [restrictChords_map]
    ext d
    simp only [mem_union, mem_inter]
    constructor
    · intro hd
      by_cases hI : d ∈ interiorChords P
      · exact Or.inr ⟨hd,hI⟩
      · left
        have hcomp (c : Chord n) (hc : c ∈ W) : ¬ ChordsCross d c :=
          T.property.2 d hd c (hTW hc)
        have hdA : d ∈ A.val := triangulation_maximal (by omega) A d (fun c hc => by
          by_cases hi : c ∈ interiorChords P
          · obtain ⟨a,_,rfl⟩ := mem_map.mp hi
            exact hcompatible d hI hcomp a
          · exact hcomp c (hW.symm ▸ mem_sdiff.mpr ⟨hc,hi⟩))
        exact hW.symm ▸ mem_sdiff.mpr ⟨hdA,hI⟩
    · rintro (hd | ⟨hd,_⟩)
      · exact hTW hd
      · exact hd
  let addFill : Triangulation m → {T : Triangulation n // W ⊆ T.val} := fun T =>
    ⟨⟨W ∪ T.val.map P, by
      rw [card_union_of_disjoint (hdis _),card_map, T.property.1, hwcard]; omega,
      hjoin T⟩, subset_union_left⟩
  let removeFill : {T : Triangulation n // W ⊆ T.val} → Triangulation m := fun T =>
    ⟨restrictChords P T.val.val, by
      have he := T.val.property.1
      rw [hsplit T.val T.property,card_union_of_disjoint (hdis _),card_map,hwcard] at he
      omega, hnc T.val⟩
  refine ⟨⟨addFill,removeFill,?_ ,?_⟩, fun _ => rfl⟩
  · intro T
    apply Triangulation.ext
    ext c
    change c ∈ restrictChords P (W ∪ T.val.map P) ↔ c ∈ T.val
    have hc : P c ∉ W := fun h => (mem_sdiff.mp (hW ▸ h)).2
      (mem_map.mpr ⟨c,mem_univ _,rfl⟩)
    simp only [restrictChords, mem_filter, mem_univ, true_and, mem_union, hc, false_or,
      mem_map, P.injective.eq_iff, exists_eq_right]
  · intro T
    apply Subtype.ext
    apply Triangulation.ext
    exact (hsplit T.val T.property).symm

/-- Embed an initial interval of vertices, with its final vertex placed at a. -/
private def arcEmbedding {m n a : ℕ} (hm : m-1 ≤ a) (ha : a < n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => ⟨if i.val+1 = m then a else i.val, by
    have hi := i.isLt
    split_ifs <;> omega⟩) (by
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      change i.val < j.val at hij
      change (if i.val+1 = m then a else i.val) < (if j.val+1 = m then a else j.val)
      split_ifs <;> omega)

private theorem arcEmbedding_val {m n a : ℕ} (hm : m-1 ≤ a) (ha : a < n) (i : Fin m) :
    (arcEmbedding hm ha i).val = if i.val+1 = m then a else i.val := rfl

private theorem mem_arcChords {m n a : ℕ} (hm : m-1 ≤ a) (ha : a < n) (d : Chord n) :
    d ∈ interiorChords (embedChord (arcEmbedding hm ha)) ↔
      d.hi.val+1 < m ∨ (d.hi.val = a ∧ 0 < d.lo.val ∧ d.lo.val+2 < m) := by
  constructor
  · intro hd
    obtain ⟨c,_,rfl⟩ := mem_map.mp hd
    change (arcEmbedding hm ha c.hi).val+1 < m ∨
      ((arcEmbedding hm ha c.hi).val = a ∧ 0 < (arcEmbedding hm ha c.lo).val ∧
        (arcEmbedding hm ha c.lo).val+2 < m)
    have hc := c.lo_add_pair_le
    have hc' := c.hi_add_succ_lt
    have hhi := c.hi.isLt
    rw [arcEmbedding_val,arcEmbedding_val]
    split_ifs <;> omega
  · intro hd
    have hlo := d.lo_add_pair_le
    rcases hd with h | ⟨hh,hl,h⟩
    · let c : Chord m := ⟨⟨d.lo.val,by omega⟩,⟨d.hi.val,by omega⟩,hlo,by dsimp; omega⟩
      apply mem_map.mpr
      refine ⟨c,mem_univ _,Chord.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change (arcEmbedding hm ha c.lo).val = _
        simp [c,arcEmbedding_val,show d.lo.val+1 ≠ m by omega]
      · change (arcEmbedding hm ha c.hi).val = _
        simp [c,arcEmbedding_val,show d.hi.val+1 ≠ m by omega]
    · let c : Chord m := ⟨⟨d.lo.val,by omega⟩,⟨m-1,by omega⟩,by dsimp; omega,by dsimp; omega⟩
      apply mem_map.mpr
      refine ⟨c,mem_univ _,Chord.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change (arcEmbedding hm ha c.lo).val = _
        simp [c,arcEmbedding_val,show d.lo.val+1 ≠ m by omega]
      · change (arcEmbedding hm ha c.hi).val = _
        simp [c,arcEmbedding_val,hh,show m-1+1 = m by omega]

private def cutExterior {n : ℕ} (f : Chord n) (T : Triangulation n) : Finset (Chord n) :=
  T.val.filter fun d => d ≠ f ∧ (d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) ∧ f.hi.val ≤ d.hi.val

private theorem cut_chord_eq {f d : Chord n} (h0 : f.lo.val = 0) :
    d = f ↔ d.lo.val = 0 ∧ d.hi = f.hi := by
  constructor
  · rintro rfl
    exact ⟨h0,rfl⟩
  · rintro ⟨hl,hh⟩
    exact Chord.ext (Fin.ext (hl.trans h0.symm)) hh

private theorem cut_inside_complement {f : Chord n} (h0 : f.lo.val = 0)
    {T : Triangulation n} (hf : f ∈ T.val) :
    insert f (cutExterior f T) =
      T.val \ interiorChords (embedChord (arcEmbedding (m := f.hi.val+1)
        (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)) := by
  ext d
  have hd0 := d.lo_add_pair_le
  rw [mem_sdiff,mem_arcChords]
  simp only [cutExterior,mem_insert,mem_filter]
  constructor
  · rintro (h | ⟨hT,hne,hl,hh⟩)
    · subst d
      exact ⟨hf,by omega⟩
    · exact ⟨hT,by omega⟩
  · rintro ⟨hd,hn⟩
    have hnc := T.property.2 d hd f hf
    unfold ChordsCross at hnc
    rw [h0] at hnc
    by_cases he : d = f
    · subst d
      exact Or.inl rfl
    · have he' : ¬ (d.lo.val = 0 ∧ d.hi.val = f.hi.val) :=
        fun h => he (Chord.ext (Fin.ext (h.1.trans h0.symm)) (Fin.ext h.2))
      exact Or.inr ⟨hd,he,by omega,by omega⟩

private theorem inside_fill_equiv {f : Chord n} (h0 : f.lo.val = 0)
    {T : Triangulation n} (hf : f ∈ T.val) :
    ∃ E : Triangulation (f.hi.val+1) ≃ {U : Triangulation n // insert f (cutExterior f T) ⊆ U.val},
      ∀ U, (E U).val.val = insert f (cutExterior f T) ∪
        U.val.map (embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)) := by
  have hgap := f.lo_add_pair_le
  have hn := f.hi.isLt
  apply filling_equiv (by omega) (by omega) _ (embed_cross _) T (cut_inside_complement h0 hf)
  intro c hc hnc d
  have hc1 := c.lo_add_pair_le
  have hncf := hnc f (mem_insert_self _ _)
  rw [mem_arcChords] at hc
  have hs : (c.lo.val = 0 ∨ f.hi.val ≤ c.lo.val) ∧ f.hi.val ≤ c.hi.val := by
    unfold ChordsCross at hncf
    rw [h0] at hncf
    omega
  have hd : embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d ∈
      interiorChords (embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)) :=
    mem_map.mpr ⟨d,mem_univ _,rfl⟩
  rw [mem_arcChords] at hd
  unfold ChordsCross
  have hld := (embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d).lo_add_pair_le
  omega

/-- The third vertex of the exterior triangle is determined by the first chord
from vertex zero strictly beyond the cut. -/
private theorem outside_apex {f : Chord n} (h0 : f.lo.val = 0) {T : Triangulation n}
    (hf : f ∈ T.val) :
    ∃ a : ℕ, f.hi.val < a ∧ a < n ∧
      (a+1 < n → ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a) ∧
      (f.hi.val+1 < a → ∃ c ∈ cutExterior f T, c.lo = f.hi ∧ c.hi.val = a) := by
  let candidates := insert (n-1) ((T.val.filter fun d => d.lo.val = 0 ∧ f.hi.val < d.hi.val).image
    (fun d => d.hi.val))
  let a := candidates.min' ⟨n-1,mem_insert_self _ _⟩
  have ha : a ∈ candidates := min'_mem _ _
  have hfar : f.hi.val < a ∧ a < n := by
    rcases mem_insert.mp ha with he | h
    · have hhi := f.hi_add_succ_lt
      omega
    · obtain ⟨d,hd,he⟩ := mem_image.mp h
      exact ⟨he ▸ (mem_filter.mp hd).2.2,he ▸ d.hi.isLt⟩
  have hzero (h : a+1 < n) : ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a := by
    rcases mem_insert.mp ha with he | he
    · omega
    · obtain ⟨c,hc,hce⟩ := mem_image.mp he
      obtain ⟨hc,hcl,hch⟩ := mem_filter.mp hc
      exact ⟨c,mem_filter.mpr ⟨hc,fun h => (ne_of_gt hch) (congrArg (fun d => d.hi.val) h),Or.inl hcl,hch.le⟩,hcl,hce⟩
  refine ⟨a,hfar.1,hfar.2,hzero,?_⟩
  intro h
  have hge : 2 ≤ f.hi.val := by have := f.lo_add_pair_le; omega
  let d : Chord n := ⟨f.hi,⟨a,hfar.2⟩,by dsimp; omega,by dsimp; omega⟩
  have hd : d ∈ T.val := by
    apply triangulation_maximal (by have := f.hi_add_succ_lt; omega)
    intro c hc hcross
    unfold ChordsCross at hcross
    dsimp [d] at hcross
    rcases hcross with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · obtain ⟨b,hb,hbl,hbh⟩ := hzero (by have := c.hi.isLt; omega)
      have hcb := T.property.2 c (hc) b (mem_filter.mp hb).1
      unfold ChordsCross at hcb
      exact hcb (Or.inr ⟨by omega,by omega,by omega⟩)
    · by_cases hl : c.lo.val = 0
      · have hc' : c.hi.val ∈ candidates := mem_insert_of_mem
          (mem_image_of_mem _ (mem_filter.mpr ⟨hc,hl,h2⟩))
        exact (not_lt_of_ge (min'_le _ _ hc')) h3
      · have hf' := T.property.2 f hf c hc
        unfold ChordsCross at hf'
        exact hf' (Or.inl ⟨by omega,h1,h2⟩)
  have hne : d ≠ f := fun he => by
    have h := congrArg (fun c : Chord n => c.hi.val) he
    dsimp [d] at h
    omega
  exact ⟨d,mem_filter.mpr ⟨hd,hne,Or.inr le_rfl,hfar.1.le⟩,rfl,rfl⟩

private theorem exterior_apex_constraints {f : Chord n} {T : Triangulation n} {a : ℕ}
    (hz : a+1 < n → ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a)
    (hs : f.hi.val+1 < a → ∃ c ∈ cutExterior f T, c.lo = f.hi ∧ c.hi.val = a)
    {d : Chord n} (hd : ∀ c ∈ cutExterior f T, ¬ ChordsCross d c) :
    ¬ (0 < d.lo.val ∧ d.lo.val < a ∧ a < d.hi.val) ∧
    ¬ (d.lo.val < f.hi.val ∧ f.hi.val < d.hi.val ∧ d.hi.val < a) := by
  constructor
  · rintro ⟨hl,hm,hh⟩
    obtain ⟨c,hc,hcl,hch⟩ := hz (by have := d.hi.isLt; omega)
    exact hd c hc (Or.inr ⟨by omega,by omega,by omega⟩)
  · rintro ⟨hl,hm,hh⟩
    obtain ⟨c,hc,hcl,hch⟩ := hs (by omega)
    exact hd c hc (Or.inl ⟨by simpa only [hcl] using hl,by simpa only [hcl] using hm,by omega⟩)

private theorem enlarged_fill_equiv {f : Chord n} (h0 : f.lo.val = 0) {T : Triangulation n}
    (hf : f ∈ T.val) {a : ℕ} (ha : f.hi.val < a) (han : a < n)
    (hz : a+1 < n → ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a)
    (hs : f.hi.val+1 < a → ∃ c ∈ cutExterior f T, c.lo = f.hi ∧ c.hi.val = a) :
    ∃ E : Triangulation (f.hi.val+2) ≃ {U : Triangulation n // cutExterior f T ⊆ U.val},
      ∀ U, (E U).val.val = cutExterior f T ∪
        U.val.map (embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han)) := by
  have hgap := f.lo_add_pair_le
  apply filling_equiv (by omega) (by omega) _ (embed_cross _) T
  · ext d
    rw [mem_sdiff,mem_arcChords]
    simp only [cutExterior,mem_filter,ne_eq]
    have he : d = f ↔ d.lo.val = 0 ∧ d.hi.val = f.hi.val :=
      (cut_chord_eq h0).trans (by simp [Fin.ext_iff])
    rw [he]
    have hdl := d.lo_add_pair_le
    constructor
    · rintro ⟨hd,hne,hl,hh⟩
      exact ⟨hd,by omega⟩
    · rintro ⟨ht,hn⟩
      have hncf := T.property.2 d ht f hf
      unfold ChordsCross at hncf
      rw [h0] at hncf
      exact ⟨ht,by omega,by omega,by omega⟩
  · intro c hc hnc d
    rw [mem_arcChords] at hc
    obtain ⟨h1,h2⟩ := exterior_apex_constraints hz hs hnc
    have hdc : embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han) d ∈
        interiorChords (embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han)) :=
      mem_map.mpr ⟨d,mem_univ _,rfl⟩
    rw [mem_arcChords] at hdc
    have hdl := (embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han) d).lo_add_pair_le
    have hcl := c.lo_add_pair_le
    unfold ChordsCross
    omega

private def origin {n : ℕ} (hn : 0 < n) : Fin n := ⟨0,hn⟩

private theorem tips_rotation {n : ℕ} (hn : 4 ≤ n) (f : Chord n) (T : Triangulation n) :
    tips (span f) (origin (by omega)) (rotateTriangulation n (arcRotation f) T) = recOf f T := by
  ext i
  have hR : rotateVertex n (arcRotation f) (cyclicShift i (start f)) =
      cyclicShift i (origin (by omega)) := by
    apply Fin.ext
    simp only [rotateVertex_apply,cyclicShift_val,origin,Nat.mod_add_mod,arcRotation]
    have h := (start f).isLt
    rw [show (start f).val+i+(n-(start f).val) = n+i by omega,Nat.add_mod_left,Nat.zero_add]
  have hm : earChord n hn (cyclicShift i (origin (by omega))) ∈
      (rotateTriangulation n (arcRotation f) T).val ↔
      earChord n hn (cyclicShift i (start f)) ∈ T.val := by
    rw [← hR,← rotateChord_earChord]
    exact mem_rotateTriangulation_iff _ _ _ _
  simp only [recOf,tips,mem_filter]
  exact ⟨fun ⟨hi,_,he⟩ => ⟨hi,hn,hm.mp he⟩,fun ⟨hi,_,he⟩ => ⟨hi,hn,hm.mpr he⟩⟩

private theorem cutExterior_rotation (f : Chord n) (T : Triangulation n) :
    (exterior f T).map (rotateChord n (arcRotation f)).toEmbedding =
      cutExterior (rotateChord n (arcRotation f) f) (rotateTriangulation n (arcRotation f) T) := by
  ext d'
  obtain ⟨d,rfl⟩ := (rotateChord n (arcRotation f)).surjective d'
  have hr := arcRotation_ends f d
  have hf := (arcRotation_cut f).2
  have hd := (rotateChord n (arcRotation f) d).lo_add_pair_le
  have hm : rotateChord n (arcRotation f) d ∈ (rotateTriangulation n (arcRotation f) T).val ↔
    d ∈ T.val := mem_rotateTriangulation_iff _ _ _ _
  have hmem : rotateChord n (arcRotation f) d ∈
      (exterior f T).map (rotateChord n (arcRotation f)).toEmbedding ↔ d ∈ exterior f T := by
    simp only [mem_map,Equiv.coe_toEmbedding,(rotateChord n (arcRotation f)).injective.eq_iff,
      exists_eq_right]
  rw [hmem]
  unfold exterior cutExterior
  simp only [mem_filter,hm,hf,ne_eq,(rotateChord n (arcRotation f)).injective.eq_iff]
  have hnon (v : Fin n) : ¬ shortInterior f v ↔ offset f v = 0 ∨ span f ≤ offset f v := by
    unfold shortInterior
    omega
  have hpos : 0 < (rotateChord n (arcRotation f) d).hi.val := by omega
  have nozero : (↑((rotateChord n (arcRotation f)) d).hi : ℕ) ≠ 0 := by omega
  have hiff : (((rotateChord n (arcRotation f)) d).hi.val = 0 ∨
        span f ≤ ((rotateChord n (arcRotation f)) d).hi.val) ↔
      span f ≤ ((rotateChord n (arcRotation f)) d).hi.val := or_iff_right nozero
  rw [hnon,hnon,← hiff]
  rcases hr with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂]
    exact ⟨fun ⟨ht,hn,hl,hh⟩ => ⟨ht,hn,hh,hl⟩,
      fun ⟨ht,hn,hl,hh⟩ => ⟨ht,hn,hh,hl⟩⟩

private theorem card_filter_transport {α β : Type*} [Fintype α] [Fintype β]
    (E : α ≃ β) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hE : ∀ a, P a ↔ Q (E a)) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply card_bij (fun a _ => E a)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(hE a).mp (mem_filter.mp ha).2⟩
  · intro a ha b hb he
    exact E.injective he
  · intro b hb
    refine ⟨E.symm b,mem_filter.mpr ⟨mem_univ _,(hE _).mpr ?_⟩,E.apply_symm_apply b⟩
    rw [Equiv.apply_symm_apply]
    exact (mem_filter.mp hb).2

private theorem count_embedded_fillings {r n a : ℕ} (hm : 4 ≤ r+1) (hn : 4 ≤ n)
    (ha : r ≤ a) (han : a < n) (hs : s ≤ r) (hfix : s = r → a = r)
    (W : Finset (Chord n)) (S : Record)
    (E : Triangulation (r+1) ≃ {T : Triangulation n // W ⊆ T.val})
    (hE : ∀ U, (E U).val.val = W ∪ U.val.map
      (embedChord (arcEmbedding (by simpa using ha : (r+1)-1 ≤ a) han)))
    (hdis : Disjoint W (interiorChords (embedChord
      (arcEmbedding (by simpa using ha : (r+1)-1 ≤ a) han)))) :
    (univ.filter fun U : Triangulation n => W ⊆ U.val ∧ tips s (origin (by omega)) U = S).card =
      countAt s r S := by
  let e : Fin (r+1) ↪o Fin n := arcEmbedding (by simpa using ha : (r+1)-1 ≤ a) han
  have he : ∀ i ∈ positions s,
      embedChord e (earChord (r+1) hm (cyclicShift i 0)) =
        earChord n hn (cyclicShift i (origin (by omega))) := by
    intro i hi
    have hp := mem_positions.mp hi
    obtain ⟨hlo,hhi⟩ := offset_ear_vals hm hp.1 (by omega : i+1 < r+1)
    change (earChord (r+1) hm (cyclicShift i (0 : Fin (r+1)))).lo.val = i-1 at hlo
    change (earChord (r+1) hm (cyclicShift i (0 : Fin (r+1)))).hi.val = i+1 at hhi
    obtain ⟨hlo',hhi'⟩ := offset_ear_vals hn hp.1 (by omega : i+1 < n)
    have hfix' (j : Fin (r+1)) (hj : j.val ≤ s) : (e j).val = j.val := by
      simp only [e,arcEmbedding_val]
      split_ifs with h
      · have heq : s = r := by omega
        have := hfix heq
        omega
      · rfl
    apply Chord.ext <;> apply Fin.ext
    · change (e (earChord (r+1) hm (cyclicShift i 0)).lo).val = _
      rw [hfix' _ (hlo.symm ▸ (show i-1 ≤ s by omega))]
      exact hlo.trans hlo'.symm
    · change (e (earChord (r+1) hm (cyclicShift i 0)).hi).val = _
      rw [hfix' _ (hhi.symm ▸ (show i+1 ≤ s by omega))]
      exact hhi.trans hhi'.symm
  have ht (U : Triangulation (r+1)) : tips s (origin (by omega)) (E U).val = tips s 0 U := by
    ext i
    simp only [tips,mem_filter]
    constructor
    · rintro ⟨hi,_,hch⟩
      refine ⟨hi,hm,?_⟩
      rw [← he i hi, hE U] at hch
      rcases mem_union.mp hch with hw | hu
      · exact (disjoint_left.mp hdis hw (mem_map.mpr ⟨_,mem_univ _,rfl⟩)).elim
      · obtain ⟨c,hc,hce⟩ := mem_map.mp hu
        rwa [← (embedChord e).injective hce]
    · rintro ⟨hi,_,hch⟩
      refine ⟨hi,hn,?_⟩
      rw [← he i hi, hE U]
      exact mem_union_right _ (mem_map.mpr ⟨_,hch,rfl⟩)
  unfold countAt
  symm
  apply card_bij (fun U _ => (E U).val)
  · intro U hu
    exact mem_filter.mpr ⟨mem_univ _,(E U).property,(ht U).trans (mem_filter.mp hu).2⟩
  · intro U hu V hv heq
    exact E.injective (Subtype.ext heq)
  · intro T htT
    obtain ⟨hW,hS⟩ := (mem_filter.mp htT).2
    let U := E.symm ⟨T,hW⟩
    have hU : (E U).val = T := congrArg Subtype.val (E.apply_symm_apply _)
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,(ht U).symm.trans (hU ▸ hS)⟩,hU⟩

private theorem cut_counts {f : Chord n} (h0 : f.lo.val = 0) (hn : 4 ≤ n)
    (hs : 3 ≤ f.hi.val) {T : Triangulation n} (hf : f ∈ T.val) (S : Record) :
    ((univ.filter fun U : Triangulation n => insert f (cutExterior f T) ⊆ U.val ∧
        tips f.hi.val (origin (by omega)) U = S).card : ℤ) = u f.hi.val S ∧
    ((univ.filter fun U : Triangulation n => cutExterior f T ⊆ U.val ∧
        tips f.hi.val (origin (by omega)) U = S).card : ℤ) = w f.hi.val S := by
  have hdis {m : ℕ} {P : Chord m ↪ Chord n}
      (hW : insert f (cutExterior f T) = T.val \ interiorChords P) :
      Disjoint (cutExterior f T) (interiorChords P) := by
    apply disjoint_left.mpr
    intro c hc hh
    exact (mem_sdiff.mp (hW ▸ mem_insert_of_mem hc)).2 hh
  constructor
  · obtain ⟨E,hE⟩ := inside_fill_equiv h0 hf
    unfold u
    congr 1
    exact count_embedded_fillings (by omega) hn le_rfl f.hi.isLt le_rfl (fun _ => rfl) _ _ E hE
      (cut_inside_complement h0 hf ▸ sdiff_disjoint)
  · obtain ⟨a,ha,han,hz,hh⟩ := outside_apex h0 hf
    obtain ⟨E,hE⟩ := enlarged_fill_equiv h0 hf ha han hz hh
    unfold w
    congr 1
    have hcomp : cutExterior f T = T.val \ interiorChords
        (embedChord (arcEmbedding (by omega : ((f.hi.val+1)+1)-1 ≤ a) han)) := by
      ext d
      rw [mem_sdiff,mem_arcChords]
      simp only [cutExterior,mem_filter]
      have hdl := d.lo_add_pair_le
      have he : d = f ↔ d.lo.val = 0 ∧ d.hi.val = f.hi.val :=
        (cut_chord_eq h0).trans (by simp [Fin.ext_iff])
      simp only [ne_eq,he]
      constructor
      · rintro ⟨ht,hne,hl,hh⟩
        exact ⟨ht,by omega⟩
      · rintro ⟨ht,hn'⟩
        have hnc := T.property.2 d ht f hf
        unfold ChordsCross at hnc
        rw [h0] at hnc
        exact ⟨ht,by omega,by omega,by omega⟩
    exact count_embedded_fillings (by omega) hn (by omega) han (by omega) (by omega) _ _ E hE
      (hcomp ▸ sdiff_disjoint)

/-- The vertices of the second side become an initial interval when the ending
vertex of the cut is relabelled zero. -/
private theorem turn_vertex {s : ℕ} (hs : s < n) (v : Fin n) :
    (rotateVertex n (n-s) v).val = if s ≤ v.val then v.val-s else v.val+(n-s) := by
  rw [rotateVertex_apply,cyclicShift_val]
  split_ifs with h
  · rw [show v.val+(n-s) = n+(v.val-s) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by have := v.isLt; omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem turn_cut {f : Chord n} (h0 : f.lo.val = 0) :
    (rotateChord n (n-f.hi.val) f).lo.val = 0 ∧
      (rotateChord n (n-f.hi.val) f).hi.val = n-f.hi.val := by
  have h₀ : (rotateVertex n (n-f.hi.val) f.lo).val = n-f.hi.val := by
    have hi := f.lo_add_pair_le
    rw [turn_vertex f.hi.isLt,ite_eq_right (by omega),h0,Nat.zero_add]
  have h₁ : (rotateVertex n (n-f.hi.val) f.hi).val = 0 := by
    rw [turn_vertex f.hi.isLt,ite_eq_left le_rfl,Nat.sub_self]
  have h := (rotateChord n (n-f.hi.val) f).lo_add_pair_le
  rcases rotate_ordered_ends (n-f.hi.val) f with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb,h₀,h₁] at h
    omega
  · rw [ha,hb,h₀,h₁]
    exact ⟨rfl,rfl⟩

private theorem turn_exterior {f d : Chord n} (h0 : f.lo.val = 0) (hne : d ≠ f)
    (hlo : d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) (hhi : f.hi.val ≤ d.hi.val) :
    let g := rotateChord n (n-f.hi.val) f
    rotateChord n (n-f.hi.val) d ∈ interiorChords
      (embedChord (arcEmbedding (m := g.hi.val+1)
        (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt)) := by
  dsimp only
  rw [mem_arcChords]
  have hf := (turn_cut h0).2
  rw [hf]
  have hgap := d.lo_add_pair_le
  have hbound := d.hi_add_succ_lt
  have hF := f.lo_add_pair_le
  have hnd : ¬ (d.lo.val = 0 ∧ d.hi.val = f.hi.val) := fun h =>
    hne ((cut_chord_eq h0).mpr ⟨h.1,Fin.ext h.2⟩)
  have hrot := (rotateChord n (n-f.hi.val) d).lo_add_pair_le
  rcases rotate_ordered_ends (n-f.hi.val) d with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rw [ha,hb,turn_vertex f.hi.isLt,turn_vertex f.hi.isLt] at hrot ⊢ <;>
    split_ifs at hrot ⊢ <;> omega

private theorem outside_of_inside_range {f d : Chord n} (h0 : f.lo.val = 0)
    (hcross : ¬ ChordsCross d f)
    (hd : d ∉ interiorChords (embedChord (arcEmbedding (m := f.hi.val+1)
      (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt))) :
    (d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) ∧ f.hi.val ≤ d.hi.val := by
  rw [mem_arcChords] at hd
  unfold ChordsCross at hcross
  have := d.lo_add_pair_le
  omega

private theorem inside_restriction {f : Chord n} (h0 : f.lo.val = 0) {T : Triangulation n}
    (hf : f ∈ T.val) :
    ∃ U : Triangulation (f.hi.val+1), ∀ d,
      d ∈ U.val ↔ embedChord (arcEmbedding (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d ∈ T.val := by
  obtain ⟨E,hE⟩ := inside_fill_equiv h0 hf
  let U := E.symm ⟨T,insert_subset_iff.mpr ⟨hf,filter_subset _ _⟩⟩
  have hT : (E U).val = T := congrArg Subtype.val (E.apply_symm_apply _)
  refine ⟨U,fun d => ?_⟩
  have he := hE U
  rw [hT] at he
  have hnc : embedChord (arcEmbedding (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d ∉
      insert f (cutExterior f T) := by
    rw [cut_inside_complement h0 hf]
    intro hd
    exact (mem_sdiff.mp hd).2 (mem_map.mpr ⟨d,mem_univ _,rfl⟩)
  rw [he,mem_union,or_iff_right hnc,mem_map]
  constructor
  · intro hd
    exact ⟨d,hd,rfl⟩
  · rintro ⟨c,hc,heq⟩
    exact (Function.Embedding.injective _ heq) ▸ hc

private theorem card_cut_star_le {f : Chord n} (h₀ : f.lo.val = 0) :
    (earStar n f).card ≤ catalan (f.hi.val-1) * catalan (n - f.hi.val - 1) := by
  let g := rotateChord n (n-f.hi.val) f
  let φ := rotateTriangulation n (n-f.hi.val)
  have ⟨hg,hg'⟩ := turn_cut h₀
  change g.lo.val = 0 at hg
  change g.hi.val = n-f.hi.val at hg'
  let A := {T : Triangulation n // f ∈ T.val}
  let left : A → Triangulation (f.hi.val+1) := fun T =>
    Classical.choose (inside_restriction h₀ T.property)
  let right : A → Triangulation (g.hi.val+1) := fun T =>
    Classical.choose (inside_restriction hg ((mem_rotateTriangulation_iff _ _ _ _).mpr T.property))
  let P := embedChord (arcEmbedding (m := f.hi.val+1)
    (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)
  let Q := embedChord (arcEmbedding (m := g.hi.val+1)
    (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt)
  have hL (T : A) (d : Chord (f.hi.val+1)) : d ∈ (left T).val ↔ P d ∈ T.val.val :=
    Classical.choose_spec (inside_restriction h₀ T.property) d
  have hR (T : A) (d : Chord (g.hi.val+1)) : d ∈ (right T).val ↔ Q d ∈ (φ T.val).val :=
    Classical.choose_spec (inside_restriction hg
      ((mem_rotateTriangulation_iff _ _ _ _).mpr T.property)) d
  have hinj : Function.Injective (fun T : A => (left T, right T)) := by
    intro T U h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hsub {T U : A} (hl : left T = left U) (hr : right T = right U) :
        T.val.val ⊆ U.val.val := by
      intro d hd
      by_cases hdf : d = f
      · subst d
        exact U.property
      by_cases hP : d ∈ interiorChords P
      · obtain ⟨c,_,rfl⟩ := mem_map.mp hP
        exact (hL U c).mp (hl ▸ (hL T c).mpr hd)
      have ht := outside_of_inside_range h₀ (T.val.property.2 d hd f T.property) hP
      have hQ : rotateChord n (n-f.hi.val) d ∈ interiorChords Q := turn_exterior h₀ hdf ht.1 ht.2
      obtain ⟨c,_,he⟩ := mem_map.mp hQ
      apply (mem_rotateTriangulation_iff _ _ _ _).mp
      rw [← he]
      exact (hR U c).mp (hr ▸ (hR T c).mpr
        (he.symm ▸ (mem_rotateTriangulation_iff _ _ _ _).mpr hd))
    exact Subtype.ext (Triangulation.ext (Subset.antisymm (hsub h₁ h₂) (hsub h₁.symm h₂.symm)))
  have hb := Fintype.card_le_of_injective _ hinj
  change Fintype.card A ≤ Fintype.card (Triangulation (f.hi.val+1) × Triangulation (g.hi.val+1)) at hb
  rw [Fintype.card_prod,card_triangulation_eq _ (by have := f.lo_add_pair_le; omega),
    card_triangulation_eq _ (by have := g.lo_add_pair_le; omega),polyTriangCount,polyTriangCount] at hb
  unfold A at hb
  rw [Fintype.card_subtype] at hb
  simpa only [earStar,mem_triangulation_iff,hg',show f.hi.val+1-2 = f.hi.val-1 by omega,
    show n-f.hi.val+1-2 = n-f.hi.val-1 by omega] using hb

private theorem catalan_transfer_lt {a b : ℕ} (h : a < b) :
    catalan (a+1)*catalan b < catalan a*catalan (b+1) := by
  have hc : (4*a+2)*(b+2) < (a+2)*(4*b+2) := by nlinarith
  have hU := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos (catalan_pos a) (catalan_pos b))
  apply Nat.lt_of_mul_lt_mul_left (a := (a+2)*(b+2))
  calc
    _ = ((a+2)*catalan (a+1))*((b+2)*catalan b) := by ring
    _ = ((4*a+2)*(b+2))*(catalan a*catalan b) := by rw [catalan_recurrence a]; ring
    _ < ((a+2)*(4*b+2))*(catalan a*catalan b) := hU
    _ = ((a+2)*catalan a)*((b+2)*catalan (b+1)) := by rw [catalan_recurrence b]; ring
    _ = _ := by ring

private theorem catalan_product_le {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    catalan a*catalan b ≤ catalan (a+b-1) := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    by_cases h0 : a = 0
    · subst a
      simpa only [Nat.zero_add,catalan_one,one_mul] using
        (show catalan b ≤ catalan (1+b-1) by rw [show 1+b-1 = b by omega])
    have ht := (catalan_transfer_lt (a := a) (b := b) (by omega)).le
    have hi := ih (b := b+1) (by omega) (by omega)
    rw [show a+(b+1)-1 = a+1+b-1 by omega] at hi
    exact ht.trans hi

theorem nonEar_star_lt (hn : 4 ≤ n) {f : Chord n} (hf : ¬ IsEar f) :
    (earStar n f).card < catalan (n-3) := by
  let f' := rotateChord n (arcRotation f) f
  have h' (T : Triangulation n) : f ∈ T ↔ f' ∈ rotateTriangulation n (arcRotation f) T :=
    (mem_rotateTriangulation_iff _ _ _ _).symm
  have hc : (earStar n f).card = (earStar n f').card := card_filter_transport _ _ _ h'
  have ⟨hl,hh⟩ := arcRotation_cut f
  have ht := card_cut_star_le hl
  change (earStar n f').card ≤ catalan (f'.hi.val-1)*catalan (n-f'.hi.val-1) at ht
  have hspan : 3 ≤ span f := by
    have h1 := f.lo_add_pair_le
    have h2 := f.hi_add_succ_lt
    unfold IsEar at hf
    unfold span
    omega
  have hd := span_double_le f
  change f'.hi.val = span f at hh
  rw [hh] at ht
  rw [hc]
  refine lt_of_le_of_lt ht ?_
  obtain ⟨a,ha⟩ : ∃ a : ℕ, span f - 1 = a+1 := ⟨span f-2,by omega⟩
  rw [ha]
  refine lt_of_lt_of_le (catalan_transfer_lt (by omega)) ?_
  have hp := catalan_product_le (a := a) (b := n-span f-1+1) (by omega) (by omega)
  rwa [show a+(n-span f-1+1)-1 = n-3 by omega] at hp


private def shortChordEmbedding (f : Chord n) : Chord (f.hi.val+1) ↪ Chord n :=
  embedChord (arcEmbedding (by simp) f.hi.isLt)

private def turnChord (f : Chord n) : Chord n ≃ Chord n := rotateChord n (n-f.hi.val)

private def turnedCut (f : Chord n) : Chord n := turnChord f f

set_option maxHeartbeats 1200000 in
private theorem join_at_cut {f : Chord n} (h0 : f.lo.val = 0)
    (L : Triangulation (f.hi.val+1)) (R : Triangulation ((turnedCut f).hi.val+1)) :
    ∃ T : Triangulation n, T.val =
      insert f (L.val.map (shortChordEmbedding f) ∪
        (R.val.map (shortChordEmbedding (turnedCut f))).map (turnChord f).symm.toEmbedding) := by
  let τ := turnChord f
  let g := turnedCut f
  let P := shortChordEmbedding f
  let Q := shortChordEmbedding g
  have hg : g.lo.val = 0 := (turn_cut h0).1
  have hg' : g.hi.val = n-f.hi.val := (turn_cut h0).2
  have hs := f.lo_add_pair_le
  have hwrap := f.hi_add_succ_lt
  let C₁ := L.val.map P
  let C₂ := (R.val.map Q).map τ.symm.toEmbedding
  have hleft (d : Chord n) (hd : d ∈ C₁) : d.hi.val ≤ f.hi.val := by
    have h := mem_arcChords (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt d
    exact by
      have ht := h.mp (map_subset_map.mpr (subset_univ _) hd)
      omega
  have hright (d : Chord n) (hd : d ∈ C₂) :
      (d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) ∧ f.hi.val ≤ d.hi.val := by
    obtain ⟨d',hd',he⟩ := mem_map.mp hd
    change τ.symm d' = d at he
    have he' : τ d = d' := by rw [← he,Equiv.apply_symm_apply]
    have h := (mem_arcChords (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt d').mp
      (map_subset_map.mpr (subset_univ _) hd')
    have hbound : (τ d).hi.val ≤ n-f.hi.val := by rw [he']; omega
    have hgap := (τ d).lo_add_pair_le
    have hlo' : (τ d).lo.val ≤ n-f.hi.val := by omega
    have hdgap := d.lo_add_pair_le
    have hh (v : Fin n) (h : (rotateVertex n (n-f.hi.val) v).val ≤ n-f.hi.val) :
        v.val = 0 ∨ f.hi.val ≤ v.val := by
      rw [turn_vertex f.hi.isLt] at h
      split_ifs at h <;> omega
    rcases rotate_ordered_ends (n-f.hi.val) d with h | h
    · have hl := hh d.lo (h.1 ▸ hlo')
      have hh' := hh d.hi (h.2 ▸ hbound)
      exact ⟨hl,by omega⟩
    · have hl := hh d.lo (h.2 ▸ hbound)
      have hh' := hh d.hi (h.1 ▸ hlo')
      exact ⟨hl,by omega⟩
  have hfL : f ∉ C₁ := by
    intro hf'
    have h := (mem_arcChords (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt f).mp
      (map_subset_map.mpr (subset_univ _) hf')
    omega
  have hfR : f ∉ C₂ := by
    intro h
    obtain ⟨d,hd,he⟩ := mem_map.mp h
    have he' : g = d := by
      change τ.symm d = f at he
      change τ f = d
      rw [← he,Equiv.apply_symm_apply]
    subst d
    have h := (mem_arcChords (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt g).mp
      (map_subset_map.mpr (subset_univ _) hd)
    omega
  have hdis : Disjoint C₁ C₂ := by
    apply disjoint_left.mpr
    intro d hd hd'
    have hl := hleft d hd
    have hr := hright d hd'
    have hgap := d.lo_add_pair_le
    have he : d = f := (cut_chord_eq h0).mpr ⟨by omega,Fin.ext (by omega)⟩
    exact hfL (he ▸ hd)
  have hncL : ∀ c ∈ C₁, ∀ d ∈ C₁, ¬ ChordsCross c d := by
    intro c hc d hd hcd
    obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
    obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
    exact L.property.2 c' hc' d' hd' ((embed_cross _ _ _).mp hcd)
  have hncR : ∀ c ∈ C₂, ∀ d ∈ C₂, ¬ ChordsCross c d := by
    intro c hc d hd hcd
    obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
    obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hc'
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hd'
    have hcd' := (chordsCross_rotateChord_iff n (n-f.hi.val) _ _).mpr hcd
    change ChordsCross (τ (τ.symm (Q a))) (τ (τ.symm (Q b))) at hcd'
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hcd'
    exact R.property.2 a ha b hb ((embed_cross
      (arcEmbedding (m := g.hi.val+1) (by simp) g.hi.isLt) a b).mp hcd')
  have hncLR (c : Chord n) (hc : c ∈ C₁) (d : Chord n) (hd : d ∈ C₂) :
      ¬ ChordsCross c d := by
    have hl := hleft c hc
    have hr := hright d hd
    unfold ChordsCross
    omega
  have hncF : ∀ c ∈ C₁ ∪ C₂, ¬ ChordsCross c f := by
    intro c hc
    rcases mem_union.mp hc with hl | hr
    · have hc := hleft c hl
      unfold ChordsCross
      omega
    · have hc := hright c hr
      unfold ChordsCross
      omega
  let T : Triangulation n := ⟨insert f (C₁ ∪ C₂), by
    rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim hfL hfR),card_union_of_disjoint hdis]
    simp only [C₁,C₂,card_map,L.property.1,R.property.1]
    change (f.hi.val+1-3) + (g.hi.val+1-3) + 1 = n-3
    rw [hg']
    omega, by
      intro c hc d hd hcd
      rcases mem_insert.mp hc with he | hc <;> rcases mem_insert.mp hd with he' | hd
      · subst c
        subst d
        exact chordsCross_irrefl f hcd
      · subst c
        exact hncF d hd (chordsCross_symm hcd)
      · subst d
        exact hncF c hc hcd
      · rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hd with hd | hd
        · exact hncL c hc d hd hcd
        · exact hncLR c hc d hd hcd
        · exact hncLR d hd c hc (chordsCross_symm hcd)
        · exact hncR c hc d hd hcd⟩
  exact ⟨T,rfl⟩

set_option maxHeartbeats 1400000 in
/-- Completion of a noncrossing set follows by cutting at any of its chords. -/
private theorem extend_noncrossing :
    ∀ n, 3 ≤ n → ∀ C : Finset (Chord n), (∀ c ∈ C, ∀ d ∈ C, ¬ ChordsCross c d) →
      ∃ T : Triangulation n, C ⊆ T.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn C hC
    by_cases hne : C.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hne
      obtain ⟨T⟩ := triangulation_nonempty (by omega : 2 ≤ n)
      exact ⟨T,hne ▸ empty_subset _⟩
    obtain ⟨o,ho⟩ := hne
    let ρ := rotateChord n (arcRotation o)
    let f := ρ o
    let A := C.map ρ.toEmbedding
    have hf : f ∈ A := mem_map.mpr ⟨o,ho,rfl⟩
    have hA : ∀ c ∈ A, ∀ d ∈ A, ¬ ChordsCross c d := by
      intro c hc d hd hcd
      obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
      exact hC c' hc' d' hd' ((chordsCross_rotateChord_iff _ _ _ _).mp hcd)
    have h0 : f.lo.val = 0 := (arcRotation_cut o).1
    let τ := rotateChord n (n-f.hi.val)
    let g := τ f
    have hg : g.lo.val = 0 := (turn_cut h0).1
    have hg' : g.hi.val = n-f.hi.val := (turn_cut h0).2
    have hs := f.lo_add_pair_le
    have hwrap := f.hi_add_succ_lt
    let e : Fin (f.hi.val+1) ↪o Fin n := arcEmbedding (by simp) f.hi.isLt
    let e' : Fin (g.hi.val+1) ↪o Fin n := arcEmbedding (by simp) g.hi.isLt
    let P := embedChord e
    let Q := embedChord e'
    let B := A.map τ.toEmbedding
    have hB : ∀ c ∈ B, ∀ d ∈ B, ¬ ChordsCross c d := by
      intro c hc d hd hcd
      obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
      exact hA c' hc' d' hd' ((chordsCross_rotateChord_iff _ _ _ _).mp hcd)
    obtain ⟨L,hL⟩ := ih (f.hi.val+1) (by omega) (by omega) (restrictChords P A)
      (fun c hc d hd hcd => hA (P c) (mem_filter.mp hc).2 (P d) (mem_filter.mp hd).2
        ((embed_cross e c d).mpr hcd))
    obtain ⟨R,hR⟩ := ih (g.hi.val+1) (by omega) (by omega) (restrictChords Q B)
      (fun c hc d hd hcd => hB (Q c) (mem_filter.mp hc).2 (Q d) (mem_filter.mp hd).2
        ((embed_cross e' c d).mpr hcd))
    obtain ⟨T,hT⟩ := join_at_cut h0 L R
    change T.val = insert f (L.val.map P ∪ (R.val.map Q).map τ.symm.toEmbedding) at hT
    have hAT : A ⊆ T.val := by
      intro d hd
      rw [hT]
      by_cases he : d = f
      · exact he.symm ▸ mem_insert_self _ _
      by_cases hP : d ∈ interiorChords P
      · obtain ⟨c,_,hc⟩ := mem_map.mp hP
        have hmem : c ∈ restrictChords P A := mem_filter.mpr ⟨mem_univ _,hc.symm ▸ hd⟩
        exact mem_insert_of_mem (mem_union_left _ (mem_map.mpr ⟨c,hL hmem,hc⟩))
      have h := outside_of_inside_range h0 (hA d hd f hf) hP
      have hQ : τ d ∈ interiorChords Q := turn_exterior h0 he h.1 h.2
      obtain ⟨c,_,hc⟩ := mem_map.mp hQ
      have hdB : τ d ∈ B := mem_map.mpr ⟨d,hd,rfl⟩
      have hmem : c ∈ restrictChords Q B := mem_filter.mpr ⟨mem_univ _,hc.symm ▸ hdB⟩
      have hMap : τ d ∈ R.val.map Q := mem_map.mpr ⟨c,hR hmem,hc⟩
      have hBack : d ∈ (R.val.map Q).map τ.symm.toEmbedding :=
        mem_map.mpr ⟨τ d,hMap,τ.symm_apply_apply d⟩
      exact mem_insert_of_mem (mem_union_right _ hBack)
    let Φ := rotateTriangulation n (arcRotation o)
    refine ⟨Φ.symm T,?_⟩
    intro d hd
    have hrot : ρ d ∈ (Φ (Φ.symm T)).val := by
      rw [Equiv.apply_symm_apply]
      exact hAT (mem_map.mpr ⟨d,hd,rfl⟩)
    exact (mem_rotateTriangulation_iff n (arcRotation o) d (Φ.symm T)).mp hrot


/-- A chord crosses an ear exactly when it uses the vertex cut off by that ear. -/
private theorem crosses_ear_at_tip (hn : 4 ≤ n) (d : Chord n) (v : Fin n) :
    ChordsCross d (earChord n hn v) ↔ d.lo = v ∨ d.hi = v := by
  let k := n-v.val+1
  have hval : (rotateVertex n k v).val = 1 := by
    rw [rotateVertex_apply,cyclicShift_val]
    rw [show v.val+k = n+1 by dsimp [k]; have := v.isLt; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hl,hh⟩ := earChord_interior_vals hn (rotateVertex n k v) (by omega) (by omega)
  rw [← chordsCross_rotateChord_iff n k, rotateChord_earChord]
  let c := rotateChord n k d
  have hgap := c.lo_add_pair_le
  change ChordsCross c (earChord n hn (rotateVertex n k v)) ↔ _
  unfold ChordsCross
  rw [hl,hh,hval]
  have hi : d.lo = v ↔ (rotateVertex n k d.lo).val = (rotateVertex n k v).val := by
    rw [← Fin.ext_iff,(rotateVertex n k).injective.eq_iff]
  have hi' : d.hi = v ↔ (rotateVertex n k d.hi).val = (rotateVertex n k v).val := by
    rw [← Fin.ext_iff,(rotateVertex n k).injective.eq_iff]
  rw [hi,hi',hval]
  have he := rotate_ordered_ends k d
  change (c.lo = rotateVertex n k d.lo ∧ c.hi = rotateVertex n k d.hi) ∨
    (c.lo = rotateVertex n k d.hi ∧ c.hi = rotateVertex n k d.lo) at he
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [← ha,← hb] <;> omega

private def CrossTriangle (s n a b : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < s ∧ s < y ∧ y < n ∧ s < z ∧ z < n ∧ y ≠ z ∧
    x ≠ a ∧ y ≠ a ∧ z ≠ a ∧ (x = b ∨ y = b ∨ z = b)

private theorem choose_cross_triangle {s n a b : ℕ} (hs : 3 ≤ s) (hsn : s+s ≤ n)
    (ha : 0 < a ∧ a < n ∧ a ≠ s) (hb : 0 < b ∧ b < n ∧ b ≠ s)
    (hne : a ≠ b) (hna : ¬ Adj a b) :
    CrossTriangle s n a b ∨ CrossTriangle s n b a := by
  have choose (a b : ℕ) (hb : 0 < b ∧ b < n ∧ b ≠ s)
      (hne : a ≠ b) (h : s+3 < n ∨ a ≤ s) : CrossTriangle s n a b := by
    have hx : ∃ x : ℕ, 0 < x ∧ x < s ∧ x ≠ a ∧ (b < s → x=b) := by
      by_cases hb' : b < s
      · exact ⟨b,hb.1,hb',hne.symm,fun _ => rfl⟩
      · by_cases h1 : a = 1
        · exact ⟨2,by omega,by omega,by omega,by omega⟩
        · exact ⟨1,by omega,by omega,Ne.symm h1,by omega⟩
    have hy : ∃ y : ℕ, s < y ∧ y < n ∧ y ≠ a ∧ (s < b → y=b) := by
      by_cases hb' : s < b
      · exact ⟨b,hb',hb.2.1,hne.symm,fun _ => rfl⟩
      · by_cases h1 : a = s+1
        · exact ⟨s+2,by omega,by omega,by omega,by omega⟩
        · exact ⟨s+1,by omega,by omega,Ne.symm h1,by omega⟩
    obtain ⟨x,hxl,hxr,hxa,hxb⟩ := hx
    obtain ⟨y,hyl,hyr,hya,hyb⟩ := hy
    have hz : ∃ z : ℕ, s < z ∧ z < n ∧ z ≠ a ∧ y ≠ z := by
      by_cases h1 : a ≠ s+1 ∧ y ≠ s+1
      · exact ⟨s+1,by omega,by omega,h1.1.symm,h1.2⟩
      by_cases h2 : a ≠ s+2 ∧ y ≠ s+2
      · exact ⟨s+2,by omega,by omega,h2.1.symm,h2.2⟩
      exact ⟨s+3,by omega,by omega,by omega,by omega⟩
    obtain ⟨z,hzl,hzr,hza,hyz⟩ := hz
    exact ⟨x,y,z,hxl,hxr,hyl,hyr,hzl,hzr,hyz,hxa,hya,hza,
      if hb' : b < s then Or.inl (hxb hb') else Or.inr (Or.inl (hyb (by omega)))⟩
  by_cases h : s+3 < n ∨ a ≤ s
  · exact Or.inl (choose a b hb hne h)
  unfold Adj at hna
  exact Or.inr (choose b a ha hne.symm (Or.inr (by omega)))

private theorem extend_cross_triangle {f : Chord n} (h0 : f.lo.val = 0) (hn : 4 ≤ n)
    {a b : Fin n} (h : CrossTriangle f.hi.val n a.val b.val) :
    ∃ T : Triangulation n, ∃ c ∈ T.val, ∃ d ∈ T.val,
      ChordsCross c f ∧ ChordsCross d f ∧ c.hi ≠ d.hi ∧
      earChord n hn a ∈ T.val ∧ earChord n hn b ∉ T.val := by
  obtain ⟨x,y,z,hx,hxs,hy,hyn,hz,hzn,hyz,hxa,hya,hza,hb⟩ := h
  let c : Chord n := ⟨⟨x,by omega⟩,⟨y,hyn⟩,by dsimp; omega,by dsimp; omega⟩
  let d : Chord n := ⟨⟨x,by omega⟩,⟨z,hzn⟩,by dsimp; omega,by dsimp; omega⟩
  have hca : ¬ ChordsCross c (earChord n hn a) := by
    rw [crosses_ear_at_tip hn,Fin.ext_iff,Fin.ext_iff]
    exact fun h => h.elim hxa hya
  have hda : ¬ ChordsCross d (earChord n hn a) := by
    rw [crosses_ear_at_tip hn,Fin.ext_iff,Fin.ext_iff]
    exact fun h => h.elim hxa hza
  have hcd : ¬ ChordsCross c d := by unfold ChordsCross; dsimp [c,d]; omega
  have hC : ∀ p ∈ ({c,d,earChord n hn a} : Finset (Chord n)),
      ∀ q ∈ ({c,d,earChord n hn a} : Finset (Chord n)), ¬ ChordsCross p q := by
    intro p hp q hq
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first | exact chordsCross_irrefl _ | exact hca | exact hda | exact hcd |
      exact fun h => hca (chordsCross_symm h) | exact fun h => hda (chordsCross_symm h) |
      exact fun h => hcd (chordsCross_symm h)
  obtain ⟨T,hT⟩ := extend_noncrossing n (by omega) _ hC
  have hcT := hT (mem_insert_self c _)
  have hdT := hT (mem_insert_of_mem (mem_insert_self d _))
  refine ⟨T,c,hcT,d,hdT,?_,?_,?_,hT (by simp),?_⟩
  · exact Or.inr ⟨h0 ▸ hx,hxs,hy⟩
  · exact Or.inr ⟨h0 ▸ hx,hxs,hz⟩
  · exact fun he => hyz (congrArg Fin.val he)
  · intro he
    rcases hb with h | h | h
    · exact T.property.2 c hcT _ he ((crosses_ear_at_tip hn _ _).mpr (Or.inl (Fin.ext h)))
    · exact T.property.2 c hcT _ he ((crosses_ear_at_tip hn _ _).mpr (Or.inr (Fin.ext h)))
    · exact T.property.2 d hdT _ he ((crosses_ear_at_tip hn _ _).mpr (Or.inr (Fin.ext h)))


/-- Cover the interior vertices of a polygon by noncrossing chords, with one
chosen interior vertex allowed to have no incident chord. -/
private theorem cover_other_vertices {m : ℕ} {k : Fin m} (hk : 0 < k.val)
    (hk' : k.val+1 < m) :
    ∃ C : Finset (Chord m), (∀ c ∈ C, ∀ d ∈ C, ¬ ChordsCross c d) ∧
      ∀ v : Fin m, 0 < v.val → v.val+1 < m → v ≠ k → ∃ c ∈ C, c.lo = v ∨ c.hi = v := by
  let C := (univ : Finset (Chord m)).filter (fun d =>
    (k.val = 1 ∧ d.lo.val = 0) ∨
    (2 ≤ k.val ∧ ((1 ≤ d.lo.val ∧ d.lo.val < k.val ∧ d.hi.val = k.val+1) ∨
                 (d.lo.val = 1 ∧ k.val+1 ≤ d.hi.val))))
  refine ⟨C,?_,?_⟩
  · intro c hc d hd
    have hc' := (mem_filter.mp hc).2
    have hd' := (mem_filter.mp hd).2
    unfold ChordsCross
    omega
  · intro v hv hv' hne
    have hne' : v.val ≠ k.val := fun he => hne (Fin.ext he)
    by_cases h1 : k.val = 1
    · let d : Chord m := ⟨⟨0,by omega⟩,v,by dsimp; omega,by dsimp; omega⟩
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨h1,rfl⟩⟩,Or.inr rfl⟩
    by_cases hlt : v.val < k.val
    · let d : Chord m := ⟨v,⟨k.val+1,hk'⟩,by dsimp; omega,by dsimp; omega⟩
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨by omega,Or.inl ⟨hv,hlt,rfl⟩⟩⟩,Or.inl rfl⟩
    · let d : Chord m := ⟨⟨1,by omega⟩,v,by dsimp; omega,by dsimp; omega⟩
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨by omega,Or.inr ⟨rfl,by dsimp [d]; omega⟩⟩⟩,Or.inr rfl⟩

theorem support (hs : 3 ≤ s) {S : Record} (hS : S ∈ records s) :
    0 < u s S ↔ S.Nonempty := by
  refine ⟨u_pos_nonempty hs,?_⟩
  rintro ⟨i,hi⟩
  have hbound := (mem_records.mp hS).1
  have hstab := (mem_records.mp hS).2
  have hi' := mem_positions.mp (hbound hi)
  have hn : 4 ≤ s+1 := by omega
  let V := (univ : Finset (Fin (s+1))).filter (fun v => v.val ∉ S)
  let e := V.orderEmbOfFin (k := V.card) rfl
  have he (v : Fin V.card) : (e v).val ∉ S := (mem_filter.mp (V.orderEmbOfFin_mem rfl v)).2
  have hpre (v : Fin (s+1)) (hv : v.val ∉ S) : ∃ j : Fin V.card, e j = v := by
    change v ∈ Set.range e
    rw [range_orderEmbOfFin]
    exact mem_filter.mpr ⟨mem_univ _,hv⟩
  let low : Fin (s+1) := ⟨0,by omega⟩
  let high : Fin (s+1) := ⟨s,by omega⟩
  obtain ⟨l,hl⟩ := hpre low (fun h => by have := mem_positions.mp (hbound h); dsimp [low] at this; omega)
  obtain ⟨r,hr⟩ := hpre high (fun h => by have := mem_positions.mp (hbound h); dsimp [high] at this; omega)
  have hindex (v : Fin V.card) (hv : 0 < (e v).val) (hv' : (e v).val < s) :
      0 < v.val ∧ v.val+1 < V.card := by
    have h₁ : e l < e v := by rw [hl]; exact hv
    have h₂ : e v < e r := by rw [hr]; exact hv'
    have hl' := e.lt_iff_lt.mp h₁
    have hr' := e.lt_iff_lt.mp h₂
    have := r.isLt
    change l.val < v.val at hl'
    change v.val < r.val at hr'
    omega
  obtain ⟨j,hjl,hjr,hji⟩ : ∃ j : ℕ, 1 ≤ j ∧ j < s ∧ Adj i j := by
    by_cases h : i = 1
    · exact ⟨2,by omega,by omega,Or.inl (by omega)⟩
    · exact ⟨i-1,by omega,by omega,Or.inr (by omega)⟩
  let a : Fin (s+1) := ⟨j,by omega⟩
  obtain ⟨k,hk⟩ := hpre a (fun h => stable_not_adj hstab hi h hji)
  obtain ⟨hkl,hkr⟩ := hindex k (by rw [hk]; exact hjl) (by rw [hk]; exact hjr)
  obtain ⟨C,hC,hcover⟩ := cover_other_vertices hkl hkr
  let ears := (univ : Finset (Chord (s+1))).filter (fun d =>
    ∃ i ∈ S, earChord (s+1) hn (cyclicShift i 0) = d)
  have htip (i : ℕ) (hi : i ∈ S) : (cyclicShift i (0 : Fin (s+1))).val = i := by
    have hh := mem_positions.mp (hbound hi)
    simp [cyclicShift_val,Nat.mod_eq_of_lt (by omega : i < s+1)]
  have hcross (c : Chord V.card) (d : Chord (s+1)) (hd : d ∈ ears) :
      ¬ ChordsCross (embedChord e c) d := by
    obtain ⟨k,hk,rfl⟩ := (mem_filter.mp hd).2
    rw [crosses_ear_at_tip hn]
    intro hh
    have h (v : Fin V.card) (heq : e v = cyclicShift k 0) : False := by
      apply he v
      rwa [heq,htip k hk]
    exact hh.elim (h c.lo) (h c.hi)
  have hncall : ∀ c ∈ ears ∪ C.map (embedChord e), ∀ d ∈ ears ∪ C.map (embedChord e),
      ¬ ChordsCross c d := by
    intro c hc d hd hc'
    rcases mem_union.mp hc with h | h <;> rcases mem_union.mp hd with h' | h'
    · obtain ⟨i,hi,rfl⟩ := (mem_filter.mp h).2
      obtain ⟨j,hj,rfl⟩ := (mem_filter.mp h').2
      have i' := mem_positions.mp (hbound hi)
      have j' := mem_positions.mp (hbound hj)
      exact stable_not_adj hstab hi hj
        ((offset_ears_cross_iff hn i'.1 (by omega) j'.1 (by omega)).mp hc')
    · obtain ⟨d',_,rfl⟩ := mem_map.mp h'
      exact hcross d' _ h (chordsCross_symm hc')
    · obtain ⟨c',_,rfl⟩ := mem_map.mp h
      exact hcross c' _ h' hc'
    · obtain ⟨c',hcC,rfl⟩ := mem_map.mp h
      obtain ⟨d',hdC,rfl⟩ := mem_map.mp h'
      exact hC c' hcC d' hdC ((embed_cross e c' d').mp hc')
  obtain ⟨T,hT⟩ := extend_noncrossing (s+1) (by omega) _ hncall
  have hsub : S ⊆ tips s 0 T := by
    intro v hv
    exact mem_filter.mpr ⟨hbound hv,hn,hT (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,v,hv,rfl⟩))⟩
  have heq : tips s 0 T = S := by
    refine Subset.antisymm ?_ hsub
    intro v hv
    by_contra hnv
    have htv : Stable (tips s 0 T) := (mem_records.mp (tips_mem (s := s) hn (by omega) 0 T)).2
    have hnp : v ≠ j := fun heq => stable_not_adj htv (hsub hi) hv (heq.symm ▸ hji)
    obtain ⟨hvp,_,hEar⟩ := mem_filter.mp hv
    have hpos := mem_positions.mp hvp
    have hval : (cyclicShift v (0 : Fin (s+1))).val = v := by
      simp [cyclicShift_val,Nat.mod_eq_of_lt (by omega : v < s+1)]
    obtain ⟨t,ht⟩ := hpre (cyclicShift v 0) (by rwa [hval])
    have htneq : t ≠ k := by
      intro h
      have hvk : e t = a := by rw [h,hk]
      have hh := congrArg Fin.val (ht.symm.trans hvk)
      exact hnp (by simpa only [hval,a] using hh)
    obtain ⟨htl,htr⟩ := hindex t (by rw [ht,hval]; exact hpos.1) (by rw [ht,hval]; exact hpos.2)
    obtain ⟨d,hd,hv⟩ := hcover t htl htr htneq
    have hD := hT (mem_union_right _ (mem_map.mpr ⟨d,hd,rfl⟩))
    apply T.property.2 _ hD _ hEar
    apply (crosses_ear_at_tip hn _ _).mpr
    exact hv.elim (fun h => Or.inl ((congrArg e h).trans ht))
      (fun h => Or.inr ((congrArg e h).trans ht))
  have hp : 0 < countAt s s S := card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,heq⟩⟩
  unfold u
  exact_mod_cast hp


theorem choose_shortest {E : Finset (Chord n)} (hne : ∃ f ∈ E, ¬ IsEar f) :
    ∃ f, Shortest E f := by
  obtain ⟨d, hd, hne'⟩ := hne
  have h : (E.filter fun c => ¬ IsEar c).Nonempty := ⟨d, mem_filter.mpr ⟨hd,hne'⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image _ span h
  exact ⟨f, (mem_filter.mp hf).1, (mem_filter.mp hf).2,
    fun c hc hnc => hmin c (mem_filter.mpr ⟨hc, hnc⟩)⟩

/-- Every hypothesis local to one removal step. -/
structure Step (n : ℕ) where
  hn : 4 ≤ n
  E : Finset (Chord n)
  ears : allEars n hn ⊆ E
  F : Family n
  opt : Maximum E F
  f : Chord n
  shortest : Shortest E f

/-- Six times P times the joint probability on the support.
If both neighbors are ends (s=4), each receives three of the six units. -/
def tickets (s : ℕ) (ij : ℕ × ℕ) : ℤ :=
  let i := ij.1
  let j := ij.2
  p s i * (if i = 1 ∨ i+1 = s then 6
           else if s = 4 then 3
           else if j = 1 ∨ j+1 = s then 4
           else if i = 2 ∨ i+2 = s then 2 else 3)

theorem tickets_pos (s : ℕ) (ij : ℕ × ℕ) : 0 < tickets s ij := by
  unfold tickets p
  dsimp
  split_ifs <;> decide

private theorem sum_second_choice {i : ℕ} (hi : i ∈ positions s) (f : ℕ × ℕ → ℤ) :
    (∑ ij ∈ (choices s).filter (fun ij => ij.2 = i), f ij) =
      ∑ j ∈ (positions s).filter (Adj i), f (j,i) := by
  refine sum_nbij' Prod.fst (fun j => (j,i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    have hh := mem_filter.mp hab
    rcases hh.2 with rfl
    exact mem_filter.mpr ⟨(mem_choices.mp hh.1).1, (mem_choices.mp hh.1).2.2.symm⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_choices.mpr
      ⟨(mem_filter.mp hj).1, hi, (mem_filter.mp hj).2.symm⟩, rfl⟩
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl
  · intro j hj; rfl
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl

theorem ticket_marginals (hs : 3 ≤ s) {i : ℕ} (hi : i ∈ positions s) :
    (∑ ij ∈ (choices s).filter (fun ij => ij.1 = i), tickets s ij) = 6*p s i ∧
    (if s ≤ 12 then 12 else 16) ≤ 
      ∑ ij ∈ (choices s).filter (fun ij => ij.2 = i), tickets s ij := by
  rw [sum_first_choice hi, sum_second_choice hi, neighbors]
  have hpos := mem_positions.mp hi
  have hd : i-1 ≠ i+1 := by omega
  have hp (i : ℕ) : p s i = 3 ∨ p s i = 4 := by unfold p; split_ifs <;> simp
  by_cases hl : i = 1
  · have hN : ({i-1, i+1} : Record) ∩ positions s = {i+1} := by
      ext j
      simp only [mem_inter, mem_insert, mem_singleton, mem_positions]
      omega
    rw [hN, sum_singleton, sum_singleton]
    simp only [tickets, hl, p, true_or, ite_true]
    split_ifs <;> simp_all
  by_cases hr : i+1 = s
  · have hN : ({i-1, i+1} : Record) ∩ positions s = {i-1} := by
      ext j
      simp only [mem_inter, mem_insert, mem_singleton, mem_positions]
      omega
    rw [hN, sum_singleton, sum_singleton]
    unfold tickets p
    dsimp only
    split_ifs <;> omega
  have hN : ({i-1, i+1} : Record) ∩ positions s = {i-1,i+1} := by
    apply inter_eq_left.mpr
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_positions]
    omega
  rw [hN, sum_pair hd, sum_pair hd]
  constructor
  · simp only [tickets, p, hl, hr, or_self, ite_false]
    split_ifs <;> omega
  · simp only [tickets, p]
    split_ifs <;> omega

def keep (s : ℕ) (M : Finset Record) (ij : ℕ × ℕ) (S : Record) : Prop :=
  ij.1 ∈ S ∨ ij.2 ∈ exits s M S

private theorem keep_disjoint (s : ℕ) (M : Finset Record) (S : Record) (ij : ℕ × ℕ)
    (hij : ij ∈ choices s) : ¬ (ij.1 ∈ S ∧ ij.2 ∈ exits s M S) := by
  rintro ⟨hi, hj⟩
  have ht := (mem_filter.mp (mem_filter.mp hj).1).2.2
  exact stable_not_adj ht (mem_insert_of_mem hi) (mem_insert_self _ _)
    (mem_choices.mp hij).2.2

private theorem selected_tickets (hs : 3 ≤ s) (M : Finset Record) {S : Record}
    (hS : S ∈ records s) :
    6 * mass s S + (if s ≤ 12 then 12 else 16) * (exits s M S).card ≤ 
      ∑ ij ∈ (choices s).filter (fun ij => keep s M ij S), tickets s ij := by
  have hsplit : ((choices s).filter (fun ij => keep s M ij S)) =
      ((choices s).filter (fun ij => ij.1 ∈ S)) ∪
      ((choices s).filter (fun ij => ij.2 ∈ exits s M S)) := by
    ext ij
    rw [mem_union]
    constructor
    · intro hj
      obtain ⟨hj, hk⟩ := mem_filter.mp hj
      rcases hk with hi | hi
      · exact Or.inl (mem_filter.mpr ⟨hj, hi⟩)
      · exact Or.inr (mem_filter.mpr ⟨hj, hi⟩)
    · rintro (hj | hj)
      · exact mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inl (mem_filter.mp hj).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inr (mem_filter.mp hj).2⟩
  have hdisj : Disjoint ((choices s).filter (fun ij => ij.1 ∈ S))
      ((choices s).filter (fun ij => ij.2 ∈ exits s M S)) :=
    disjoint_left.mpr fun ij hi hj => keep_disjoint s M S ij (mem_filter.mp hi).1
      ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  rw [hsplit, sum_union hdisj, ← sum_fiberwise_eq_sum_filter _ _ Prod.fst,
    ← sum_fiberwise_eq_sum_filter _ _ Prod.snd, mass, Finset.mul_sum]
  apply add_le_add
  · apply le_of_eq
    exact sum_congr rfl fun i hi => (ticket_marginals hs ((mem_records.mp hS).1 hi)).1.symm
  · calc
      _ = ∑ j ∈ exits s M S, (if s ≤ 12 then (12 : ℤ) else 16) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_comm _ _
      _ ≤ _ := sum_le_sum fun j hj =>
        (ticket_marginals hs (mem_filter.mp (mem_filter.mp hj).1).1).2

/-- Averaging at one exterior triangulation, with both sides scaled by 6P. -/
theorem local_average (hs : 3 ≤ s) (hpath : PathBound s)
    {M : Finset Record} (hM : M ⊆ records s) :
    (6 * total s) * (∑ S ∈ M, u s S) ≤ 
    ∑ ij ∈ choices s, tickets s ij * (∑ S ∈ M.filter (keep s M ij), w s S) := by
  have hw (S : Record) : 0 ≤ w s S := Int.natCast_nonneg _
  have hbound := hpath M hM
  simp only [excess, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hbound
  have hjoin : (6 * total s) * (∑ S ∈ M, u s S) ≤ 
      ∑ S ∈ M, (6 * mass s S + (if s ≤ 12 then 12 else 16) * (exits s M S).card) * w s S := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum]
    split_ifs at hbound ⊢ <;> linarith
  refine hjoin.trans ?_
  calc
    _ ≤ ∑ S ∈ M, (∑ ij ∈ (choices s).filter (fun ij => keep s M ij S), tickets s ij) * w s S :=
      sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (selected_tickets hs M (hM hS)) (hw S)
    _ = _ := by
      simp only [sum_filter, Finset.mul_sum, Finset.sum_mul, ite_mul, mul_ite, zero_mul, mul_zero]
      rw [sum_comm]

namespace Step
variable (D : Step n)

abbrev len := span D.f

theorem len_ge : 3 ≤ D.len := by
  have h := D.shortest.2.1
  have h1 := D.f.lo_add_pair_le
  have h2 := D.f.hi_add_succ_lt
  unfold IsEar at h
  unfold len span
  omega

def Partner (A B : Triangulation n) : Prop :=
  A ≠ B ∧ D.f ∈ A.val ∧ D.f ∈ B.val ∧
    ∀ d ∈ D.E, d ∈ A.val → d ∈ B.val → d = D.f

def Marked (A : Triangulation n) : Prop := ∃ B ∈ D.F, D.Partner A B

def exteriors : Finset (Finset (Chord n)) :=
  (D.F.filter fun T => D.f ∈ T.val).image (exterior D.f)

def markedAt (W : Finset (Chord n)) : Finset Record :=
  (D.F.filter fun T => D.Marked T ∧ exterior D.f T = W).image (recOf D.f)

/-- All fillings of the short side for a given exterior W and record S. -/
def original (W : Finset (Chord n)) (S : Record) : Family n :=
  univ.filter fun T => D.f ∈ T.val ∧ exterior D.f T = W ∧ recOf D.f T = S

/-- Keeping all exterior diagonals fixes every exterior triangle except the
one incident with f. Omitting f allows that triangle to be retriangulated. -/
def enlarged (W : Finset (Chord n)) (S : Record) : Family n :=
  univ.filter fun T => W ⊆ T.val ∧ recOf D.f T = S

def chosen (ij : ℕ × ℕ) : Family n :=
  D.F.filter fun T => D.Marked T ∧
    keep D.len (D.markedAt (exterior D.f T)) ij (recOf D.f T)

def outcome (ij : ℕ × ℕ) : Family n :=
  (D.F.filter fun T => ¬ D.Marked T) ∪
  (D.chosen ij).biUnion (fun T => D.enlarged (exterior D.f T) (recOf D.f T))

theorem len_lt : D.len < n := by
  have h := D.f.hi.isLt
  unfold len span
  omega

theorem rec_valid (T : Triangulation n) : recOf D.f T ∈ records D.len :=
  tips_mem D.hn D.len_lt _ T

theorem Marked.has_f {D : Step n} {A : Triangulation n} (h : D.Marked A) : D.f ∈ A.val := by
  obtain ⟨_, _, ab⟩ := h
  exact ab.2.1

theorem Partner.symm {D : Step n} {A B : Triangulation n} (h : D.Partner A B) : D.Partner B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun c hc cb ca => h.2.2.2 c hc ca cb⟩

private theorem record_ear {T : Triangulation n} {i : ℕ} (hi : i ∈ recOf D.f T) :
    earChord n D.hn (cyclicShift i (start D.f)) ∈ T.val :=
  let ⟨_, _, h⟩ := mem_filter.mp hi
  h

private theorem ear_allowed (i : ℕ) : earChord n D.hn (cyclicShift i (start D.f)) ∈ D.E :=
  D.ears (earChord_mem_allEars _ _ _)

private theorem ear_ne_cut (i : ℕ) : earChord n D.hn (cyclicShift i (start D.f)) ≠ D.f := by
  intro he
  exact D.shortest.2.1 (he ▸ (isEar_iff_mem_allEars D.hn _).mpr (earChord_mem_allEars _ _ _))

/-- The allowed chords other than the cut are determined by the exterior and the record. -/
private theorem allowed_mem_iff {T : Triangulation n} (hf : D.f ∈ T.val)
    {d : Chord n} (hd : d ∈ D.E) (hne : d ≠ D.f) :
    d ∈ T.val ↔ d ∈ exterior D.f T ∨
      ∃ i ∈ recOf D.f T, earChord n D.hn (cyclicShift i (start D.f)) = d := by
  constructor
  · intro hT
    by_cases hi : shortInterior D.f d.lo ∨ shortInterior D.f d.hi
    · obtain ⟨i,hi,he⟩ := short_side_ear D.hn D.shortest hd (T.property.2 d hT D.f hf) hi
      exact Or.inr ⟨i,ear_mem_record D.hn hi (he.symm ▸ hT),he⟩
    · exact Or.inl (mem_filter.mpr ⟨hT,hne,fun h => hi (Or.inl h),fun h => hi (Or.inr h)⟩)
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact (mem_filter.mp h).1
    · exact D.record_ear hi

private theorem retain_allowed {A B : Triangulation n} (hfa : D.f ∈ A.val)
    (hv : exterior D.f A ⊆ B.val) (hr : recOf D.f A ⊆ recOf D.f B)
    {d : Chord n} (hd : d ∈ D.E) (hne : d ≠ D.f) (ha : d ∈ A.val) : d ∈ B.val := by
  rcases (D.allowed_mem_iff hfa hd hne).mp ha with hv' | ⟨i,hi,rfl⟩
  · exact hv hv'
  · exact D.record_ear (hr hi)

private theorem allowed_in_old {A B : Triangulation n} (ha : D.f ∈ A.val)
    (hW : exterior D.f A ⊆ B.val) (hrec : recOf D.f B ⊆ recOf D.f A) {d : Chord n}
    (hd : d ∈ D.E) (hb : d ∈ B.val) (hne : d ≠ D.f) (hnc : ¬ ChordsCross d D.f) :
    d ∈ A.val := by
  by_cases hi : shortInterior D.f d.lo ∨ shortInterior D.f d.hi
  · obtain ⟨i,hi,he⟩ := short_side_ear D.hn D.shortest hd hnc hi
    exact he ▸ D.record_ear (hrec (ear_mem_record D.hn hi (he.symm ▸ hb)))
  · exact exterior_chord_determined (by have := D.hn; omega) hW hb hne
      (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) ha

private theorem enlarged_original_of_cut {A B : Triangulation n} (ha : D.f ∈ A.val)
    (hb : D.f ∈ B.val) (he : B ∈ D.enlarged (exterior D.f A) (recOf D.f A)) :
    B ∈ D.original (exterior D.f A) (recOf D.f A) := by
  obtain ⟨hW,hrec⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,hb,
    exterior_eq_of_contains (by have := D.hn; omega) hW ha,hrec⟩

theorem marked_valid (W : Finset (Chord n)) : D.markedAt W ⊆ records D.len := by
  intro S hS
  obtain ⟨T, _, rfl⟩ := mem_image.mp hS
  exact D.rec_valid T

theorem filling_counts {W : Finset (Chord n)} (hW : W ∈ D.exteriors)
    {S : Record} (_hS : S ∈ records D.len) :
    ((D.original W S).card : ℤ) = u D.len S ∧
    ((D.enlarged W S).card : ℤ) = w D.len S := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
  have ha := (mem_filter.mp hA).2
  let f := rotateChord n (arcRotation D.f) D.f
  let φ := rotateTriangulation n (arcRotation D.f)
  have hfa : f ∈ (φ A).val := (mem_rotateTriangulation_iff _ _ _ _).mpr ha
  have ⟨h₀,hlen⟩ := arcRotation_cut D.f
  change f.lo.val = 0 at h₀
  change f.hi.val = D.len at hlen
  obtain ⟨hc,hd⟩ := cut_counts h₀ D.hn (hlen.symm ▸ D.len_ge) hfa S
  rw [hlen] at hc hd
  have hW' (T : Triangulation n) :
      cutExterior f (φ A) ⊆ (φ T).val ↔ exterior D.f A ⊆ T.val := by
    rw [← cutExterior_rotation D.f A]
    constructor
    · intro h d hd
      exact (mem_rotateTriangulation_iff _ _ _ _).mp (h (mem_map.mpr ⟨d,hd,rfl⟩))
    · intro h d hd
      obtain ⟨c,hc,rfl⟩ := mem_map.mp hd
      exact (mem_rotateTriangulation_iff _ _ _ _).mpr (h hc)
  have htip (T : Triangulation n) : tips D.len (origin (by have := D.hn; omega)) (φ T) =
      recOf D.f T := tips_rotation D.hn D.f T
  have horig : (D.original (exterior D.f A) S).card =
      (univ.filter fun T : Triangulation n => insert f (cutExterior f (φ A)) ⊆ T.val ∧
        tips D.len (origin (by have := D.hn; omega)) T = S).card := by
    unfold original
    apply card_filter_transport φ
    intro T
    rw [insert_subset_iff,hW' T,htip T]
    have htf : f ∈ (φ T).val ↔ D.f ∈ T.val := mem_rotateTriangulation_iff _ _ _ _
    rw [htf]
    constructor
    · rintro ⟨hf,he,hr⟩
      exact ⟨⟨hf, he ▸ filter_subset _ _⟩,hr⟩
    · rintro ⟨⟨hf,he⟩,hr⟩
      exact ⟨hf,exterior_eq_of_contains (by have := D.hn; omega) he ha,hr⟩
  have henlarged : (D.enlarged (exterior D.f A) S).card =
      (univ.filter fun T : Triangulation n => cutExterior f (φ A) ⊆ T.val ∧
        tips D.len (origin (by have := D.hn; omega)) T = S).card := by
    unfold enlarged
    exact card_filter_transport φ _ _ (fun T => by rw [hW' T,htip T])
  rw [horig,henlarged]
  exact ⟨hc,hd⟩

theorem rec_nonempty {T : Triangulation n} (hT : T ∈ D.F) (hf : D.f ∈ T.val) :
    (recOf D.f T).Nonempty := by
  have hW : exterior D.f T ∈ D.exteriors :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hT, hf⟩)
  have hcount := (D.filling_counts hW (D.rec_valid T)).1
  have hpos : (0 : ℤ) < ((D.original (exterior D.f T) (recOf D.f T)).card : ℤ) := by
    exact_mod_cast card_pos.mpr (⟨T, mem_filter.mpr ⟨mem_univ _, hf, rfl, rfl⟩⟩ :
      (D.original (exterior D.f T) (recOf D.f T)).Nonempty)
  rw [hcount] at hpos
  exact u_pos_nonempty D.len_ge hpos

theorem larger_records {A : Triangulation n} (hA : A ∈ D.F) (hf : D.f ∈ A.val)
    {R : Record} (_hR : R ∈ records D.len) (hle : recOf D.f A ⊆ R) :
    D.original (exterior D.f A) R ⊆ D.F := by
  intro B hB
  obtain ⟨hbf,hbe,hbr⟩ := (mem_filter.mp hB).2
  have hlift : exterior D.f A ⊆ B.val := hbe ▸ filter_subset _ _
  have hrec : recOf D.f A ⊆ recOf D.f B := hbr ▸ hle
  have hpair (T : Triangulation n) (hT : T ∈ D.F) :
      ∃ d ∈ D.E, d ∈ B.val ∧ d ∈ T.val := by
    by_cases ht : D.f ∈ T.val
    · exact ⟨D.f,D.shortest.1,hbf,ht⟩
    have hne : A ≠ T := fun he => ht (he ▸ hf)
    obtain ⟨d,hd,ha,ht'⟩ := D.opt.1 A hA T hT hne
    have hdf : d ≠ D.f := fun he => ht (he ▸ ht')
    exact ⟨d,hd,D.retain_allowed hf hlift hrec hd hdf ha,ht'⟩
  by_contra hnot
  have hmeet : MeetsOn D.E (insert B D.F) := by
    intro T hT U hU hne
    simp only [mem_insert] at hT hU
    rcases hT with he | hT <;> rcases hU with he' | hU
    · exact (hne (he.trans he'.symm)).elim
    · subst T
      exact hpair U hU
    · subst U
      obtain ⟨d,hd,ha,hb⟩ := hpair T hT
      exact ⟨d,hd,hb,ha⟩
    · exact D.opt.1 T hT U hU hne
  have hle := D.opt.2 _ hmeet
  rw [card_insert_of_notMem hnot] at hle
  omega

theorem marking_constant {A B : Triangulation n} (ha : A ∈ D.F) (hb : B ∈ D.F)
    (hfa : D.f ∈ A.val) (hfb : D.f ∈ B.val)
    (hv : exterior D.f A = exterior D.f B) (hr : recOf D.f A = recOf D.f B) :
    D.Marked A ↔ D.Marked B := by
  have htransfer {A B : Triangulation n} (ha : A ∈ D.F) (hfa : D.f ∈ A.val)
      (hfb : D.f ∈ B.val) (hv : exterior D.f A = exterior D.f B)
      (hr : recOf D.f A = recOf D.f B) (hma : D.Marked A) : D.Marked B := by
    obtain ⟨C,hC,hp⟩ := hma
    have hne : B ≠ C := by
      intro he
      subst C
      obtain ⟨i,hi⟩ := D.rec_nonempty ha hfa
      exact D.ear_ne_cut i
        (hp.2.2.2 _ (D.ear_allowed i) (D.record_ear hi) (D.record_ear (hr ▸ hi)))
    refine ⟨C,hC,hne,hfb,hp.2.2.1,?_⟩
    intro d hd hdb hdc
    by_contra he
    have hW : exterior D.f B ⊆ A.val := hv.symm ▸ filter_subset _ _
    exact he (hp.2.2.2 _ hd (D.retain_allowed hfb hW hr.ge hd he hdb) hdc)
  exact ⟨htransfer ha hfa hfb hv hr,htransfer hb hfb hfa hv.symm hr.symm⟩

theorem partners_have_second_tip {A B : Triangulation n} (ha : A ∈ D.F) (hb : B ∈ D.F)
    (hab : D.Partner A B) {j : ℕ}
    (hj : j ∈ exits D.len (D.markedAt (exterior D.f A)) (recOf D.f A)) :
    j ∈ recOf D.f B := by
  have hj' := (mem_filter.mp hj).1
  have hm := (mem_filter.mp hj).2
  have hR := move_record (D.rec_valid A) hj'
  have hW : exterior D.f A ∈ D.exteriors :=
    mem_image_of_mem _ (mem_filter.mpr ⟨ha,hab.2.1⟩)
  have hu := (support D.len_ge hR).mpr ⟨j,mem_insert_self _ _⟩
  rw [← (D.filling_counts hW hR).1] at hu
  obtain ⟨T,hT⟩ := card_pos.mp (by exact_mod_cast hu)
  obtain ⟨hf,hv,hr⟩ := (mem_filter.mp hT).2
  have htF := D.larger_records ha hab.2.1 hR (subset_insert _ _) hT
  by_contra hn
  have htB : T ≠ B := by
    intro he; subst T
    exact hn (hr ▸ mem_insert_self _ _)
  have hp : D.Partner T B := by
    refine ⟨htB,hf,hab.2.2.1,?_⟩
    intro d hd ht hdb
    by_contra hne
    apply hne
    apply hab.2.2.2 d hd _ hdb
    apply (D.allowed_mem_iff hab.2.1 hd hne).mpr
    rcases (D.allowed_mem_iff hf hd hne).mp ht with h | ⟨i,hi,he⟩
    · exact Or.inl (hv ▸ h)
    · rcases mem_insert.mp (hr ▸ hi) with rfl | hi'
      · have hjpos := (mem_filter.mp hj').1
        exact (hn (ear_mem_record D.hn hjpos (he.symm ▸ hdb))).elim
      · exact Or.inr ⟨i,hi',he⟩
  exact hm (mem_image.mpr ⟨T,mem_filter.mpr ⟨htF,⟨B,hb,hp⟩,hv⟩,hr⟩)

theorem no_selected_partners {ij : ℕ × ℕ} (hij : ij ∈ choices D.len)
    {A B : Triangulation n} (ha : A ∈ D.chosen ij) (hb : B ∈ D.chosen ij) :
    ¬ D.Partner A B := by
  intro hp
  obtain ⟨haF, _, hka⟩ := mem_filter.mp ha
  obtain ⟨hbF, _, hkb⟩ := mem_filter.mp hb
  have hsecondA : ij.2 ∉ recOf D.f A := by
    rcases hka with hi | hj
    · exact fun hj => stable_not_adj (mem_records.mp (D.rec_valid A)).2 hi hj
        (mem_choices.mp hij).2.2
    · exact (mem_filter.mp (mem_filter.mp hj).1).2.1
  have hsecondB : ij.2 ∉ recOf D.f B := by
    rcases hkb with hi | hj
    · exact fun hj => stable_not_adj (mem_records.mp (D.rec_valid B)).2 hi hj
        (mem_choices.mp hij).2.2
    · exact (mem_filter.mp (mem_filter.mp hj).1).2.1
  rcases hka with ha' | ha'
  · rcases hkb with hb' | hb'
    · let e := earChord n D.hn (cyclicShift ij.1 (start D.f))
      have he : e ∈ allEars n D.hn := earChord_mem_allEars _ _ _
      have h := hp.2.2.2 e (D.ears he) (D.record_ear ha') (D.record_ear hb')
      exact D.shortest.2.1 (h ▸ (isEar_iff_mem_allEars D.hn e).mpr he)
    · exact hsecondA (D.partners_have_second_tip hbF haF (Partner.symm hp) hb')
  · exact hsecondB (D.partners_have_second_tip haF hbF hp ha')

theorem extra_absent {A B : Triangulation n} (_ha : A ∈ D.F) (hm : D.Marked A)
    (hb : B ∈ D.enlarged (exterior D.f A) (recOf D.f A)) (hf : D.f ∉ B.val) :
    B ∉ D.F := by
  intro hbF
  obtain ⟨C,hC,hp⟩ := hm
  have hne : B ≠ C := fun h => hf (h ▸ hp.2.2.1)
  obtain ⟨d,hd,hdb,hdc⟩ := D.opt.1 B hbF C hC hne
  have hdf : d ≠ D.f := fun h => hf (h ▸ hdb)
  obtain ⟨hW,hrec⟩ := (mem_filter.mp hb).2
  exact hdf (hp.2.2.2 _ hd
    (D.allowed_in_old hp.2.1 hW hrec.le hd hdb hdf (C.property.2 d hdc D.f hp.2.2.1)) hdc)


private def Source (ij : ℕ × ℕ) (T A : Triangulation n) : Prop :=
  (A = T ∧ ¬ D.Marked A) ∨
    (A ∈ D.chosen ij ∧ T ∈ D.enlarged (exterior D.f A) (recOf D.f A))

private theorem outcome_source {ij : ℕ × ℕ} {T : Triangulation n} (ht : T ∈ D.outcome ij) :
    ∃ A ∈ D.F, D.Source ij T A := by
  rcases mem_union.mp ht with hu | hs
  · exact ⟨T,(mem_filter.mp hu).1,Or.inl ⟨rfl,(mem_filter.mp hu).2⟩⟩
  · obtain ⟨A,ha,hf⟩ := mem_biUnion.mp hs
    exact ⟨A,(mem_filter.mp ha).1,Or.inr ⟨ha,hf⟩⟩

private theorem source_retains {ij : ℕ × ℕ} {T A : Triangulation n} (ha : D.Source ij T A)
    {d : Chord n} (hd : d ∈ D.E.erase D.f) (hda : d ∈ A.val) : d ∈ T.val := by
  rcases ha with ⟨rfl,_⟩ | ⟨hc,he⟩
  · exact hda
  · obtain ⟨hW,hr⟩ := (mem_filter.mp he).2
    exact D.retain_allowed (Marked.has_f (mem_filter.mp hc).2.1) hW hr.ge
      (mem_erase.mp hd).2 (mem_erase.mp hd).1 hda

theorem outcome_valid {ij : ℕ × ℕ} (hij : ij ∈ choices D.len) :
    MeetsOn (D.E.erase D.f) (D.outcome ij) := by
  intro T ht U hu hne
  obtain ⟨A,hA,ha⟩ := D.outcome_source ht
  obtain ⟨B,hB,hb⟩ := D.outcome_source hu
  by_cases he : A = B
  · subst B
    have hchosen : A ∈ D.chosen ij := by
      rcases ha with ⟨hat,han⟩ | ⟨hc,_⟩
      · rcases hb with ⟨hau,_⟩ | ⟨hc,_⟩
        · exact (hne (hat.symm.trans hau)).elim
        · exact (han (mem_filter.mp hc).2.1).elim
      · exact hc
    obtain ⟨i,hi⟩ := D.rec_nonempty hA (Marked.has_f (mem_filter.mp hchosen).2.1)
    refine ⟨_,mem_erase.mpr ⟨D.ear_ne_cut i,D.ear_allowed i⟩,?_⟩
    exact ⟨D.source_retains ha (mem_erase.mpr ⟨D.ear_ne_cut i,D.ear_allowed i⟩) (D.record_ear hi),
      D.source_retains hb (mem_erase.mpr ⟨D.ear_ne_cut i,D.ear_allowed i⟩) (D.record_ear hi)⟩
  have hnp : ¬ D.Partner A B := by
    intro hp
    rcases ha with ⟨_,ha'⟩ | ⟨ha',_⟩
    · exact ha' ⟨B,hB,hp⟩
    · rcases hb with ⟨_,hb'⟩ | ⟨hb',_⟩
      · exact hb' ⟨A,hA,hp.symm⟩
      · exact D.no_selected_partners hij ha' hb' hp
  have hshare : ∃ d ∈ D.E.erase D.f, d ∈ A.val ∧ d ∈ B.val := by
    by_contra hn
    have hall (d : Chord n) (hd : d ∈ D.E) (hda : d ∈ A.val) (hdb : d ∈ B.val) :
        d = D.f := by
      by_contra hdf
      exact hn ⟨d,mem_erase.mpr ⟨hdf,hd⟩,hda,hdb⟩
    obtain ⟨d,hd,hda,hdb⟩ := D.opt.1 A hA B hB he
    have hd' := hall d hd hda hdb
    exact hnp ⟨he,hd' ▸ hda,hd' ▸ hdb,hall⟩
  obtain ⟨d,hd,hda,hdb⟩ := hshare
  exact ⟨d,hd,D.source_retains ha hd hda,D.source_retains hb hd hdb⟩


private theorem exterior_mem_exteriors {A : Triangulation n} (hA : A ∈ D.F) (hAf : D.f ∈ A.val) :
    exterior D.f A ∈ D.exteriors :=
  mem_image_of_mem _ (mem_filter.mpr ⟨hA,hAf⟩)

private theorem enlarged_has_exterior {W : Finset (Chord n)} (hW : W ∈ D.exteriors)
    {S : Record} {T : Triangulation n} (ht : T ∈ D.enlarged W S) :
    exterior D.f T = W := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
  exact exterior_eq_of_contains (by have := D.hn; omega) (mem_filter.mp ht).2.1 (mem_filter.mp hA).2

private theorem original_subset_enlarged (W : Finset (Chord n)) (S : Record) :
    D.original W S ⊆ D.enlarged W S := by
  intro T ht
  obtain ⟨hf,hW,hS⟩ := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,hW ▸ filter_subset _ _,hS⟩

private theorem original_marked {W : Finset (Chord n)} {S : Record} (hS : S ∈ D.markedAt W)
    {T : Triangulation n} (hT : T ∈ D.original W S) : T ∈ D.F ∧ D.Marked T := by
  obtain ⟨A,hAm,rfl⟩ := mem_image.mp hS
  obtain ⟨hA,hm,hW⟩ := mem_filter.mp hAm
  have hl := D.larger_records hA (Marked.has_f hm) (D.rec_valid A) Subset.rfl (hW.symm ▸ hT)
  obtain ⟨hf,hw,hr⟩ := (mem_filter.mp hT).2
  exact ⟨hl,(D.marking_constant hA hl (Marked.has_f hm) hf (hW.trans hw.symm) hr.symm).mp hm⟩

private theorem card_classes (C : Finset (Chord n) → Finset Record)
    (G : Finset (Chord n) → Record → Family n)
    (hG : ∀ W S, G W S ⊆ D.enlarged W S) :
    ((D.exteriors.biUnion fun W => (C W).biUnion (G W)).card : ℤ) =
      ∑ W ∈ D.exteriors, ∑ S ∈ C W, ((G W S).card : ℤ) := by
  have hdis (W : Finset (Chord n)) :
      ((C W : Finset Record) : Set Record).PairwiseDisjoint (G W) := by
    intro S hs S' hs' hne
    apply disjoint_left.mpr
    intro T ht ht'
    exact hne (((mem_filter.mp (hG W S ht)).2.2).symm.trans
      (mem_filter.mp (hG W S' ht')).2.2)
  have hout : (D.exteriors : Set (Finset (Chord n))).PairwiseDisjoint
      (fun W => (C W).biUnion (G W)) := by
    intro W hw W' hw' hne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨S,_,hS⟩ := mem_biUnion.mp ht
    obtain ⟨S',_,hS'⟩ := mem_biUnion.mp ht'
    exact hne ((D.enlarged_has_exterior hw (hG W S hS)).symm.trans
      (D.enlarged_has_exterior hw' (hG W' S' hS')))
  rw [card_biUnion hout, Nat.cast_sum]
  exact sum_congr rfl fun W _ => by rw [card_biUnion (hdis W), Nat.cast_sum]

theorem outcome_counts {ij : ℕ × ℕ} (_hij : ij ∈ choices D.len) :
    ((D.outcome ij).card : ℤ) - D.F.card =
      ∑ W ∈ D.exteriors,
        ((∑ S ∈ (D.markedAt W).filter (keep D.len (D.markedAt W) ij), w D.len S) -
         ∑ S ∈ D.markedAt W, u D.len S) := by

  let kept := fun W => (D.markedAt W).filter (keep D.len (D.markedAt W) ij)
  let marked := D.exteriors.biUnion fun W => (D.markedAt W).biUnion (D.original W)
  let added := D.exteriors.biUnion fun W => (kept W).biUnion (D.enlarged W)
  let unmarked := D.F.filter fun T => ¬ D.Marked T
  have hF : D.F = unmarked ∪ marked := by
    ext T
    constructor
    · intro ht
      by_cases hm : D.Marked T
      · refine mem_union_right _ (mem_biUnion.mpr ⟨exterior D.f T,
          D.exterior_mem_exteriors ht (Marked.has_f hm),mem_biUnion.mpr ⟨recOf D.f T,?_,?_⟩⟩)
        · exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,hm,rfl⟩)
        · exact mem_filter.mpr ⟨mem_univ _,Marked.has_f hm,rfl,rfl⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,hm⟩)
    · intro ht
      rcases mem_union.mp ht with h | h
      · exact (mem_filter.mp h).1
      · obtain ⟨W,_,hW⟩ := mem_biUnion.mp h
        obtain ⟨S,hS,hT⟩ := mem_biUnion.mp hW
        exact (D.original_marked hS hT).1
  have hout : D.outcome ij = unmarked ∪ added := by
    unfold outcome
    congr 1
    ext T
    constructor
    · intro ht
      obtain ⟨A,hA,hT⟩ := mem_biUnion.mp ht
      obtain ⟨haf,hm,hk⟩ := mem_filter.mp hA
      refine mem_biUnion.mpr ⟨exterior D.f A,D.exterior_mem_exteriors haf (Marked.has_f hm),
        mem_biUnion.mpr ⟨recOf D.f A,?_,hT⟩⟩
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨haf,hm,rfl⟩),hk⟩
    · intro ht
      obtain ⟨W,_,hw⟩ := mem_biUnion.mp ht
      obtain ⟨S,hk,hT⟩ := mem_biUnion.mp hw
      obtain ⟨hS,hk⟩ := mem_filter.mp hk
      obtain ⟨A,ha,hr⟩ := mem_image.mp hS
      obtain ⟨hA,hm,hW⟩ := mem_filter.mp ha
      refine mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨hA,hm,?_⟩,?_⟩
      · simpa only [hW,hr] using hk
      · simpa only [hW,hr] using hT
  have hdF : Disjoint unmarked marked := by
    apply disjoint_left.mpr
    intro T hu hm
    obtain ⟨W,_,hW⟩ := mem_biUnion.mp hm
    obtain ⟨S,hS,ht⟩ := mem_biUnion.mp hW
    exact (mem_filter.mp hu).2 (D.original_marked hS ht).2
  have hdout : Disjoint unmarked added := by
    apply disjoint_left.mpr
    intro T hu hm
    obtain ⟨W,_,hW⟩ := mem_biUnion.mp hm
    obtain ⟨S,hS,ht⟩ := mem_biUnion.mp hW
    have hs := (mem_filter.mp hS).1
    obtain ⟨A,hA,hr⟩ := mem_image.mp hs
    obtain ⟨hA,ha,hv⟩ := mem_filter.mp hA
    have ht' : T ∈ D.enlarged (exterior D.f A) (recOf D.f A) := by simpa only [hv,hr] using ht
    by_cases hf : D.f ∈ T.val
    · have hO := D.enlarged_original_of_cut (Marked.has_f ha) hf ht'
      rw [hv,hr] at hO
      exact (mem_filter.mp hu).2 (D.original_marked hs hO).2
    · exact D.extra_absent hA ha ht' hf (mem_filter.mp hu).1
  have hcF : (marked.card : ℤ) = ∑ W ∈ D.exteriors, ∑ S ∈ D.markedAt W, u D.len S := by
    rw [show marked = _ from rfl, D.card_classes D.markedAt D.original D.original_subset_enlarged]
    exact sum_congr rfl fun W hW => sum_congr rfl fun S hS =>
      (D.filling_counts hW (D.marked_valid W hS)).1
  have hcout : (added.card : ℤ) = ∑ W ∈ D.exteriors, ∑ S ∈ kept W, w D.len S := by
    rw [show added = _ from rfl, D.card_classes kept D.enlarged (fun _ _ => Subset.rfl)]
    exact sum_congr rfl fun W hW => sum_congr rfl fun S hS =>
      (D.filling_counts hW (D.marked_valid W (mem_filter.mp hS).1)).2
  rw [hF,hout,card_union_of_disjoint hdF,card_union_of_disjoint hdout]
  push_cast
  rw [hcF,hcout,sum_sub_distrib]
  dsimp only [kept]
  omega


theorem average (hpath : PathBound D.len) :
    (∑ ij ∈ choices D.len, tickets D.len ij * (D.F.card : ℤ)) ≤ 
      ∑ ij ∈ choices D.len, tickets D.len ij * ((D.outcome ij).card : ℤ) := by
  have htotal : ∑ ij ∈ choices D.len, tickets D.len ij = 6 * total D.len := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := positions D.len)
      (fun ij hij => (mem_choices.mp hij).1), total, mass, Finset.mul_sum]
    exact sum_congr rfl fun i hi => (ticket_marginals D.len_ge hi).1
  have hW (W : Finset (Chord n)) (hW : W ∈ D.exteriors) :
      0 ≤ ∑ ij ∈ choices D.len, tickets D.len ij *
        ((∑ S ∈ (D.markedAt W).filter (keep D.len (D.markedAt W) ij), w D.len S) -
         ∑ S ∈ D.markedAt W, u D.len S) := by
    have h := local_average D.len_ge hpath (D.marked_valid W)
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, htotal]
    omega
  rw [← sub_nonneg, ← sum_sub_distrib]
  calc
    0 ≤ ∑ W ∈ D.exteriors, ∑ ij ∈ choices D.len, tickets D.len ij *
        ((∑ S ∈ (D.markedAt W).filter (keep D.len (D.markedAt W) ij), w D.len S) -
          ∑ S ∈ D.markedAt W, u D.len S) := sum_nonneg hW
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ij hij
      rw [← mul_sub, D.outcome_counts hij, Finset.mul_sum]

theorem equality_of_sizes (hpath : PathBound D.len)
    (hle : ∀ ij ∈ choices D.len, (D.outcome ij).card ≤ D.F.card) :
    ∀ ij ∈ choices D.len, (D.outcome ij).card = D.F.card := by
  intro ij hij
  by_contra ne
  have strict := lt_of_le_of_ne (hle ij hij) ne
  apply (D.average hpath).not_gt
  apply Finset.sum_lt_sum
  · intro x hx
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle x hx) (tickets_pos _ _).le
  · exact ⟨ij, hij, mul_lt_mul_of_pos_left (by exact_mod_cast strict) (tickets_pos _ _)⟩

/-- Two chords crossing f with distinct endpoints on the opposite arc. -/
def TwoEnds (T : Triangulation n) : Prop :=
  ∃ c ∈ T.val, ∃ d ∈ T.val, ChordsCross c D.f ∧ ChordsCross d D.f ∧
    ∃ v ∈ ({c.lo, c.hi} : Finset (Fin n)), ∃ w' ∈ ({d.lo, d.hi} : Finset (Fin n)),
      ¬ shortInterior D.f v ∧ ¬ shortInterior D.f w' ∧ v ≠ w'


private theorem no_two_ends_of_exterior {A T : Triangulation n} (hA : D.f ∈ A.val)
    (hW : exterior D.f A ⊆ T.val) : ¬ D.TwoEnds T := by
  let f := rotateChord n (arcRotation D.f) D.f
  let φ := rotateTriangulation n (arcRotation D.f)
  have hf : f ∈ (φ A).val := (mem_rotateTriangulation_iff _ _ _ _).mpr hA
  obtain ⟨h₀,hlen⟩ := arcRotation_cut D.f
  change f.lo.val = 0 at h₀
  change f.hi.val = D.len at hlen
  obtain ⟨a,ha,han,hz,hs⟩ := outside_apex h₀ hf
  have hw : cutExterior f (φ A) ⊆ (φ T).val := by
    rw [← cutExterior_rotation D.f A]
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hd
    exact (mem_rotateTriangulation_iff _ _ _ _).mpr (hW hc)
  have hends (d : Chord n) (hd : d ∈ T.val) (hc : ChordsCross d D.f) {v : Fin n}
      (hv : v ∈ ({d.lo,d.hi} : Finset (Fin n))) (hvout : ¬ shortInterior D.f v) :
      offset D.f v = a := by
    let c := rotateChord n (arcRotation D.f) d
    have hcT : c ∈ (φ T).val := (mem_rotateTriangulation_iff _ _ _ _).mpr hd
    have hc₁ : ChordsCross c f :=
      (chordsCross_rotateChord_iff _ _ _ _).mpr hc
    have hc₂ : 0 < c.lo.val ∧ c.lo.val < f.hi.val ∧ f.hi.val < c.hi.val := by
      unfold ChordsCross at hc₁
      omega
    obtain ⟨h1,h2⟩ := exterior_apex_constraints hz hs (fun b hb => (φ T).property.2 c hcT b (hw hb))
    have hc₃ : c.hi.val = a := by omega
    have hlr := arcRotation_ends D.f d
    change (c.lo.val = offset D.f d.lo ∧ c.hi.val = offset D.f d.hi) ∨
      (c.lo.val = offset D.f d.hi ∧ c.hi.val = offset D.f d.lo) at hlr
    simp only [mem_insert,mem_singleton] at hv
    have hlo : 0 < c.lo.val ∧ c.lo.val < D.len := ⟨hc₂.1, hlen ▸ hc₂.2.1⟩
    rcases hlr with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hv with rfl | rfl
    · exact (hvout (by unfold shortInterior; rw [← h₁]; exact hlo)).elim
    · exact h₂.symm.trans hc₃
    · exact h₂.symm.trans hc₃
    · exact (hvout (by unfold shortInterior; rw [← h₁]; exact hlo)).elim
  rintro ⟨c,hc,d,hd,hcf,hdf,v,hv,w,hwv,hvo,hwo,hne⟩
  apply hne
  apply (rotateVertex n (arcRotation D.f)).injective
  apply Fin.ext
  rw [arcRotation_vertex,arcRotation_vertex,hends c hc hcf hv hvo,hends d hd hdf hwv hwo]

theorem two_ends_original {ij : ℕ × ℕ} (_hij : ij ∈ choices D.len)
    {T : Triangulation n} (hT : T ∈ D.outcome ij) (ht : D.TwoEnds T) :
    T ∈ D.F ∧ D.f ∉ T.val := by
  have ht' := ht
  obtain ⟨c,hc,_,_,hcf,_⟩ := ht'
  have hnf : D.f ∉ T.val := fun hf => T.property.2 c hc D.f hf hcf
  refine ⟨?_,hnf⟩
  rcases mem_union.mp hT with h | h
  · exact (mem_filter.mp h).1
  · obtain ⟨A,hA,hB⟩ := mem_biUnion.mp h
    exact (D.no_two_ends_of_exterior (Marked.has_f (mem_filter.mp hA).2.1)
      (mem_filter.mp hB).2.1 ht).elim

/-- The short opposite arc can require interchanging the two centers. -/
theorem separating_triangulation {c d : Chord n}
    (hc : IsEar c) (hd : IsEar d) (hne : c ≠ d) (hcd : ¬ ChordsCross c d)
    (hcf : ¬ ChordsCross c D.f) (hdf : ¬ ChordsCross d D.f) :
    ∃ T : Triangulation n, D.TwoEnds T ∧
      ((c ∈ T.val ∧ d ∉ T.val) ∨ (d ∈ T.val ∧ c ∉ T.val)) := by
  let ρ := rotateChord n (arcRotation D.f)
  let φ := rotateTriangulation n (arcRotation D.f)
  let f := ρ D.f
  have ⟨h₀,hlen⟩ := arcRotation_cut D.f
  change f.lo.val = 0 at h₀
  change f.hi.val = span D.f at hlen
  have hn5 : 5 ≤ n := by
    have hs : 3 ≤ span D.f := D.len_ge
    have hn := span_double_le D.f
    omega
  have htip (d : Chord n) (he : IsEar d) : ∃ v : Fin n, earChord n D.hn v = ρ d := by
    have hh : IsEar (ρ d) := (span_eq_two _).mp
      ((rotate_span (arcRotation D.f) d).trans ((span_eq_two _).mpr he))
    obtain ⟨v,_,hv⟩ := mem_image.mp ((isEar_iff_mem_allEars D.hn _).mp hh)
    exact ⟨v,hv⟩
  obtain ⟨a,ha⟩ := htip c hc
  obtain ⟨b,hb⟩ := htip d hd
  have hstrict (p : Chord n) (v : Fin n) (he : earChord n D.hn v = ρ p)
      (hv : ¬ ChordsCross p D.f) : 0 < v.val ∧ v.val < n ∧ v.val ≠ f.hi.val := by
    have hh : ¬ ChordsCross f (earChord n D.hn v) := by
      rw [he]
      exact fun hn => hv (chordsCross_symm ((chordsCross_rotateChord_iff _ _ _ _).mp hn))
    rw [crosses_ear_at_tip] at hh
    simp only [Fin.ext_iff,h₀] at hh
    exact ⟨by omega,v.isLt,by omega⟩
  have hna : ¬ Adj a.val b.val := by
    intro hh
    have hc₁ : ChordsCross (earChord n D.hn a) (earChord n D.hn b) := by
      apply (chordsCross_earChord_iff hn5 _ _).mpr
      have hne' : a ≠ b := fun h => hne (ρ.injective (ha.symm.trans (h ▸ hb)))
      by_cases hl : a.val < b.val
      · exact (cyclicAdj_iff_val hl).mpr (Or.inl (by unfold Adj at hh; omega))
      · have hr : b.val < a.val := by
          have hab := fun h => hne' (Fin.ext h)
          omega
        exact cyclicAdj_symm ((cyclicAdj_iff_val hr).mpr (Or.inl (by unfold Adj at hh; omega)))
    rw [ha,hb] at hc₁
    exact hcd ((chordsCross_rotateChord_iff _ _ _ _).mp hc₁)
  have hnab : a.val ≠ b.val := fun h => hne (ρ.injective
    (ha.symm.trans ((Fin.ext h : a = b) ▸ hb)))
  have hg := choose_cross_triangle (hlen.symm ▸ D.len_ge)
    (hlen.symm ▸ span_double_le D.f) (hstrict c a ha hcf) (hstrict d b hb hdf) hnab hna
  have hex : ∃ T : Triangulation n, (∃ x ∈ T.val, ∃ y ∈ T.val,
      ChordsCross x f ∧ ChordsCross y f ∧ x.hi ≠ y.hi) ∧
      ((ρ c ∈ T.val ∧ ρ d ∉ T.val) ∨ (ρ d ∈ T.val ∧ ρ c ∉ T.val)) := by
    rcases hg with h | h
    · obtain ⟨T,x,hx,y,hy,hxf,hyf,hxy,hac,hbd⟩ := extend_cross_triangle h₀ D.hn h
      exact ⟨T,⟨x,hx,y,hy,hxf,hyf,hxy⟩,Or.inl ⟨ha ▸ hac,hb ▸ hbd⟩⟩
    · obtain ⟨T,x,hx,y,hy,hxf,hyf,hxy,hbd,hac⟩ := extend_cross_triangle h₀ D.hn h
      exact ⟨T,⟨x,hx,y,hy,hxf,hyf,hxy⟩,Or.inr ⟨hb ▸ hbd,ha ▸ hac⟩⟩
  obtain ⟨T,⟨x,hx,y,hy,hxf,hyf,hxy⟩,hT⟩ := hex
  have hmem (k : Chord n) : k ∈ (φ.symm T).val ↔ ρ k ∈ T.val := by
    rw [← show ρ k ∈ (φ (φ.symm T)).val ↔ k ∈ (φ.symm T).val from
      mem_rotateTriangulation_iff _ _ _ _,Equiv.apply_symm_apply]
  obtain ⟨p,rfl⟩ := ρ.surjective x
  obtain ⟨q,rfl⟩ := ρ.surjective y
  have hent (k : Chord n) (h : ChordsCross (ρ k) f) :
      ∃ v ∈ ({k.lo,k.hi} : Finset (Fin n)), ¬ shortInterior D.f v ∧
        rotateVertex n (arcRotation D.f) v = (ρ k).hi := by
    have h' : f.hi.val < (ρ k).hi.val := by unfold ChordsCross at h; omega
    rcases rotate_ordered_ends (arcRotation D.f) k with ⟨_,he⟩ | ⟨_,he⟩
    · refine ⟨k.hi,mem_insert_of_mem (mem_singleton_self _),?_,he.symm⟩
      unfold shortInterior
      rw [← arcRotation_vertex,← he,← hlen]
      exact fun h => (not_lt_of_gt h') h.2
    · refine ⟨k.lo,mem_insert_self _ _,?_,he.symm⟩
      unfold shortInterior
      rw [← arcRotation_vertex,← he,← hlen]
      exact fun h => (not_lt_of_gt h') h.2
  obtain ⟨v,hv,hvo,hve⟩ := hent p hxf
  obtain ⟨w,hw,hwo,hwe⟩ := hent q hyf
  have hne' : v ≠ w := fun h => hxy (hve.symm.trans (h ▸ hwe))
  refine ⟨φ.symm T,⟨p,(hmem p).mpr hx,q,(hmem q).mpr hy,
    (chordsCross_rotateChord_iff _ _ _ _).mp hxf,(chordsCross_rotateChord_iff _ _ _ _).mp hyf,
    v,hv,w,hw,hvo,hwo,hne'⟩,?_⟩
  simpa only [hmem] using hT

private theorem choice_exists_of_pos {i : ℕ} (hi : i ∈ positions D.len) :
    ∃ j : ℕ, (i,j) ∈ choices D.len := by
  have hp := mem_positions.mp hi
  by_cases h : i+1 < D.len
  · exact ⟨i+1, mem_choices.mpr ⟨hi, mem_positions.mpr ⟨by omega, h⟩, Or.inl rfl⟩⟩
  · have hs := D.len_ge
    exact ⟨i-1, mem_choices.mpr ⟨hi, mem_positions.mpr ⟨by omega, by omega⟩, Or.inr (by omega)⟩⟩

private theorem choices_nonempty : (choices D.len).Nonempty := by
  obtain ⟨j, hj⟩ := D.choice_exists_of_pos (i := 1) (mem_positions.mpr ⟨by decide,
    by have := D.len_ge; omega⟩)
  exact ⟨(1,j), hj⟩

private theorem chosen_mem_outcome {ij : ℕ × ℕ} {T : Triangulation n}
    (h : T ∈ D.chosen ij) : T ∈ D.outcome ij :=
  mem_union_right _ (mem_biUnion.mpr ⟨T, h,
    mem_filter.mpr ⟨mem_univ _, filter_subset _ _, rfl⟩⟩)

theorem outcome_cover : D.F ⊆ (choices D.len).biUnion D.outcome := by
  intro T hT
  apply mem_biUnion.mpr
  by_cases hm : D.Marked T
  · obtain ⟨i, hi⟩ := D.rec_nonempty hT (Marked.has_f hm)
    obtain ⟨j, hj⟩ := D.choice_exists_of_pos ((mem_records.mp (D.rec_valid T)).1 hi)
    exact ⟨(i,j), hj, D.chosen_mem_outcome (mem_filter.mpr ⟨hT, hm, Or.inl hi⟩)⟩
  obtain ⟨ij, hij⟩ := D.choices_nonempty
  exact ⟨ij, hij, mem_union_left _ (mem_filter.mpr ⟨hT, hm⟩)⟩

theorem common_star (hpath : PathBound D.len) (hrich : catalan (n-3) ≤ D.F.card)
    (hs : ∀ ij ∈ choices D.len, FullStar (D.outcome ij)) :
    FullStar D.F := by
  obtain ⟨ij, hij⟩ := D.choices_nonempty
  by_cases hmarked : ∃ T ∈ D.F, D.Marked T
  swap
  · have he : D.outcome ij = D.F := by
      ext T
      simp only [outcome, chosen, mem_union, mem_filter, mem_biUnion]
      constructor
      · rintro (⟨ht, _⟩ | ⟨A, ⟨ha, hm, _⟩, _⟩)
        · exact ht
        · exact (hmarked ⟨A, ha, hm⟩).elim
      · exact fun ht => Or.inl ⟨ht, fun hm => hmarked ⟨T, ht, hm⟩⟩
    exact he ▸ hs ij hij
  obtain ⟨T, hT, hfT⟩ : ∃ T ∈ D.F, D.f ∉ T.val := by
    by_contra! hh
    have hsub : D.F ⊆ earStar n D.f := fun T hT => mem_filter.mpr ⟨mem_univ _, hh T hT⟩
    exact (nonEar_star_lt D.hn D.shortest.2.1).not_ge (hrich.trans (card_le_card hsub))
  have hall (x : ℕ × ℕ) : T ∈ D.outcome x :=
    mem_union_left _ (mem_filter.mpr ⟨hT, fun hm => hfT (Marked.has_f hm)⟩)
  have hsame := D.equality_of_sizes hpath fun x hx =>
    (fullStar_card D.hn (hs x hx)).le.trans hrich
  have hchoose (x : ℕ × ℕ) (hx : x ∈ choices D.len) : (D.chosen x).Nonempty := by
    by_contra! he
    have hcard : (D.outcome x).card < D.F.card := by
      simp only [outcome, he, biUnion_empty, union_empty]
      obtain ⟨B, hB, hm⟩ := hmarked
      apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩)
      intro eq
      have hb : B ∈ D.F.filter (fun A => ¬ D.Marked A) := by rwa [eq]
      exact (mem_filter.mp hb).2 hm
    exact (Nat.ne_of_lt hcard) (hsame x hx)
  obtain ⟨c, hc, hsc⟩ := hs ij hij
  have hcenters (x : ℕ × ℕ) (hx : x ∈ choices D.len) (d : Chord n) (hd : IsEar d)
      (hsd : IsEarStar d (D.outcome x)) : c = d := by
    by_contra hne
    have hnc (x : ℕ × ℕ) (hx : x ∈ choices D.len) (e : Chord n)
        (hse : IsEarStar e (D.outcome x)) : ¬ ChordsCross e D.f := by
      obtain ⟨A, hA⟩ := hchoose x hx
      exact A.property.2 e ((hse A).mp (D.chosen_mem_outcome hA)) D.f
        (Marked.has_f (mem_filter.mp hA).2.1)
    have hcd := T.property.2 c ((hsc T).mp (hall ij)) d ((hsd T).mp (hall x))
    obtain ⟨U, hu, h⟩ := D.separating_triangulation hc hd hne hcd
      (hnc ij hij c hsc) (hnc x hx d hsd)
    rcases h with h | h
    · have huF := D.two_ends_original hij ((hsc U).mpr h.1) hu
      exact h.2 ((hsd U).mp (mem_union_left _ (mem_filter.mpr
        ⟨huF.1, fun hm => huF.2 (Marked.has_f hm)⟩)))
    · have huF := D.two_ends_original hx ((hsd U).mpr h.1) hu
      exact h.2 ((hsc U).mp (mem_union_left _ (mem_filter.mpr
        ⟨huF.1, fun hm => huF.2 (Marked.has_f hm)⟩)))
  have hsub : D.F ⊆ D.outcome ij := by
    intro A hA
    obtain ⟨x, hx, ha⟩ := mem_biUnion.mp (D.outcome_cover hA)
    obtain ⟨d, hd, hsd⟩ := hs x hx
    exact (hsc A).mpr (hcenters x hx d hd hsd ▸ (hsd A).mp ha)
  have hcard := fullStar_card D.hn ⟨c, hc, hsc⟩
  have he := eq_of_subset_of_card_le hsub (hcard.le.trans hrich)
  exact he.symm ▸ ⟨c, hc, hsc⟩

end Step

/-! ## Main argument. Only the case of all ears uses the imported EKR theorem. -/

def Sharp (E : Finset (Chord n)) : Prop :=
  ∀ F : Family n, MeetsOn E F → catalan (n-3) ≤ F.card → FullStar F

theorem sharp_ears (hn : 4 ≤ n) : Sharp (allEars n hn) := by
  intro F hF hge
  have he := ear_case hn hF
  have hthm := kalai_meagher_ear_intersecting_theorem hn he
  have hcnt : polyTriangCount (n - 1) = catalan (n - 3) := by
    unfold polyTriangCount
    exact congrArg catalan (by omega)
  rw [hcnt] at hthm
  obtain ⟨e, hmem, hstar⟩ := hthm.2.mp (le_antisymm hthm.1 hge)
  exact ⟨e, (isEar_iff_mem_allEars hn e).mpr hmem, (isEarStar_iff_eq_earStar e F).mpr hstar⟩

theorem sharp_of_maxima (hn : 4 ≤ n) {E : Finset (Chord n)}
    (hm : ∀ G : Family n, Maximum E G → catalan (n-3) ≤ G.card → FullStar G) :
    Sharp E := by
  intro F hF hge
  obtain ⟨G, hG⟩ := largest_exists E
  have hFG := hG.2 F hF
  have hcard := fullStar_card hn (hm G hG (hge.trans hFG))
  exact hm F ⟨hF, fun H hH => (hG.2 H hH).trans (hcard.le.trans hge)⟩ hge

theorem Step.remove (D : Step n) (hpath : PathBound D.len) (ih : Sharp (D.E.erase D.f))
    (hrich : catalan (n-3) ≤ D.F.card) : FullStar D.F := by
  have le : ∀ ij ∈ choices D.len, (D.outcome ij).card ≤ D.F.card := by
    intro ij hij
    by_contra! h
    have hs := ih _ (D.outcome_valid hij) (hrich.trans h.le)
    exact h.not_ge ((fullStar_card D.hn hs).le.trans hrich)
  have same := D.equality_of_sizes hpath le
  apply D.common_star hpath hrich
  intro ij hij
  exact ih _ (D.outcome_valid hij) (hrich.trans (same ij hij).ge)

/-- The geometric reduction to the cut inequality on the shorter arc. -/
theorem sharp_of_path_bound (hn : 4 ≤ n) (E : Finset (Chord n))
    (he : allEars n hn ⊆ E) (hp : ∀ f ∈ E, ¬ IsEar f → PathBound (span f)) : Sharp E := by
  induction hcount : E.card using Nat.strong_induction_on generalizing E with
  | h k ih =>
    by_cases extra : ∃ f ∈ E, ¬ IsEar f
    · obtain ⟨f, hf⟩ := choose_shortest extra
      have he' : allEars n hn ⊆ E.erase f := by
        intro c hc
        refine mem_erase.mpr ⟨?_, he hc⟩
        intro hcf
        subst c
        exact hf.2.1 ((isEar_iff_mem_allEars hn f).mpr hc)
      have dec := card_erase_lt_of_mem hf.1
      rw [hcount] at dec
      have smaller := ih _ dec _ he' (fun d hd => hp d (mem_of_mem_erase hd)) rfl
      apply sharp_of_maxima hn
      intro F hF hge
      exact (Step.mk hn E he F hF f hf).remove (hp f hf.1 hf.2.1) smaller hge
    · have eq : E = allEars n hn := by
        apply Finset.Subset.antisymm _ he
        intro c hc
        apply (isEar_iff_mem_allEars hn c).mp
        exact Classical.byContradiction fun h => extra ⟨c, hc, h⟩
      rw [eq]
      exact sharp_ears hn


theorem sharp_allowed (hn : 4 ≤ n) (E : Finset (Chord n)) (he : allEars n hn ⊆ E) :
    Sharp E := sharp_of_path_bound hn E he (fun f _ h => path_bound (by
      have h₁ := f.lo_add_pair_le
      have h₂ := f.hi_add_succ_lt
      unfold span IsEar at *
      omega))

/-- An allowed family of diagonals all of whose shorter arcs have length at most twelve
already satisfies the sharp bound and its equality case. -/
theorem sharp_short_spans (hn : 4 ≤ n) (E : Finset (Chord n)) (he : allEars n hn ⊆ E)
    (hs : ∀ f ∈ E, span f ≤ 12) : Sharp E := by
  refine sharp_of_path_bound hn E he (fun f hf h => path_short ?_ (hs f hf))
  have h₁ := f.lo_add_pair_le
  have h₂ := f.hi_add_succ_lt
  unfold span IsEar at *
  omega

/-- The verified short-arc certificates suffice for polygons through twenty-five vertices. -/
theorem sharp_through_twenty_five (hn : 4 ≤ n) (hsmall : n ≤ 25) :
    Sharp (univ : Finset (Chord n)) :=
  sharp_short_spans hn _ (subset_univ _) (fun f _ => by have := span_double_le f; omega)


theorem intersecting_card_le_through_twenty_five (hn : 4 ≤ n) (hsmall : n ≤ 25)
    {F : Family n} (hF : Intersecting F) : F.card ≤ catalan (n-3) := by
  by_cases h : F.card ≤ catalan (n-3)
  · exact h
  have hmeet : MeetsOn (univ : Finset (Chord n)) F := by
    intro A ha B hb hne
    obtain ⟨d,hda,hdb⟩ := hF A ha B hb hne
    exact ⟨d,mem_univ _,hda,hdb⟩
  exact (fullStar_card hn (sharp_through_twenty_five hn hsmall F hmeet (by omega))).le

theorem intersecting_card_eq_iff_through_twenty_five (hn : 4 ≤ n) (hsmall : n ≤ 25)
    {F : Family n} (hF : Intersecting F) : F.card = catalan (n-3) ↔ FullStar F := by
  refine ⟨fun h => sharp_through_twenty_five hn hsmall F ?_ h.ge,fullStar_card hn⟩
  intro A ha B hb hne
  obtain ⟨d,hda,hdb⟩ := hF A ha B hb hne
  exact ⟨d,mem_univ _,hda,hdb⟩

theorem large_intersecting (hn : 4 ≤ n) {F : Family n}
    (hF : Intersecting F) (hge : catalan (n-3) ≤ F.card) : FullStar F := by
  apply sharp_allowed hn univ (Finset.subset_univ _) F _ hge
  intro A ha B hb hne
  obtain ⟨d, hd, hd'⟩ := hF A ha B hb hne
  exact ⟨d, mem_univ _, hd, hd'⟩

/-- Both conclusions of the conjecture follow from the two profile formulas. -/
theorem kalai_meagher_of_profiles (hn : 4 ≤ n) {F : Family n} (hF : Intersecting F)
    (hgap : ∀ s, 13 ≤ s → GapProfiles s)
    (hexpansion : ∀ s, 13 ≤ s → ∀ S ∈ records s, ExpansionProfile s S) :
    F.card ≤ catalan (n-3) ∧ (F.card = catalan (n-3) ↔ FullStar F) := by
  have hsharp := sharp_of_path_bound hn (univ : Finset (Chord n)) (subset_univ _)
    (fun f _ hne => path_bound_of_profiles (by
      have h₁ := f.lo_add_pair_le
      have h₂ := f.hi_add_succ_lt
      unfold span IsEar at *
      omega) (hgap (span f)) (hexpansion (span f)))
  have hmeet : MeetsOn (univ : Finset (Chord n)) F := by
    intro A ha B hb hne
    obtain ⟨d,hda,hdb⟩ := hF A ha B hb hne
    exact ⟨d,mem_univ _,hda,hdb⟩
  refine ⟨?_,⟨fun h => hsharp F hmeet h.ge, fullStar_card hn⟩⟩
  by_cases h : F.card ≤ catalan (n-3)
  · exact h
  exact (fullStar_card hn (hsharp F hmeet (by omega))).le

/-- Draft Theorem 1.3, upper bound for arbitrary shared diagonals. -/
theorem intersecting_card_le (hn : 4 ≤ n) {F : Finset (Triangulation n)}
    (hF : Intersecting F) : F.card ≤ catalan (n - 3) := by
  rcases le_total F.card (catalan (n-3)) with h | h
  · exact h
  · exact (fullStar_card hn (large_intersecting hn hF h)).le

/-- Draft Theorem 1.3, uniqueness of the full star of an ear. -/
theorem intersecting_card_eq_iff (hn : 4 ≤ n) {F : Finset (Triangulation n)}
    (hF : Intersecting F) :
    F.card = catalan (n - 3) ↔ ∃ e : Chord n, IsEar e ∧ IsEarStar e F :=
  ⟨fun h => large_intersecting hn hF h.ge, fullStar_card hn⟩

end TruthMines.KalaiMeagher
