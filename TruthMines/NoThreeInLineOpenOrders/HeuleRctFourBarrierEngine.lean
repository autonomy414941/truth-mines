import TruthMines.NoThreeInLineOpenOrders.Defs
import TruthMines.NoThreeInLineOpenOrders.NearQuarterTurnStructure
import TruthMines.NoThreeInLineOpenOrders.HeuleRctFourChecker
import Mathlib.Data.List.NodupEquivFin

set_option autoImplicit false

/-!
# Semantic Soundness Engine for Heule `rct4` LRAT Neighborhood Barriers

Bridges the pure-`Nat` certificate checkers (`HeuleRctFourChecker`) and tree-structured LRAT
unsatisfiability engine (`LratEngine`) to `Finset (GridPoint (2 * m + 1))`. Proves that whenever
`checkFrontEndSetup` and either single-batch (`checkLratTree`) or three-batch (`checkStepBatch` +
`checkLratTree`) LRAT verification return `true`, no `2 * (2 * m + 1)`-point canonical `rct4`
no-three-in-line configuration can retain at least `seedOrbs.length - maxDel` seed orbits (nor
retain enough seed points to force that orbit count).
-/

namespace TruthMines.NoThreeInLineOpenOrders

open Finset

/-- Boolean test whether `(r, c) : ℕ × ℕ` lies inside `Fin n × Fin n` and belongs to `S`. -/
def inSetCoord (n : ℕ) (S : Finset (GridPoint n)) (p : ℕ × ℕ) : Bool :=
  if h : p.1 < n ∧ p.2 < n then decide ((⟨p.1, h.1⟩, ⟨p.2, h.2⟩) ∈ S) else false

theorem inSetCoord_eq_true_iff {n : ℕ} {S : Finset (GridPoint n)} {p : ℕ × ℕ} :
    inSetCoord n S p = true ↔
      ∃ (h1 : p.1 < n) (h2 : p.2 < n), (⟨p.1, h1⟩, ⟨p.2, h2⟩) ∈ S := by
  unfold inSetCoord
  split
  · rename_i hbds
    simp only [decide_eq_true_eq]
    exact ⟨fun hm => ⟨hbds.1, hbds.2, hm⟩, fun ⟨_, _, hm⟩ => hm⟩
  · rename_i hnbds
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, _⟩
    exact hnbds ⟨h1, h2⟩

theorem coordEq_iff {p q : ℕ × ℕ} : coordEq p q = true ↔ p = q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  simp [coordEq, Nat.beq_eq]

theorem memCoords_iff {p : ℕ × ℕ} :
    ∀ {l : List (ℕ × ℕ)}, memCoords p l = true ↔ p ∈ l
  | [] => by simp [memCoords]
  | q :: qs => by
      have ih := @memCoords_iff p qs
      simp [memCoords, Bool.or_eq_true, coordEq_iff, ih]

theorem memNat_iff {x : ℕ} :
    ∀ {l : List ℕ}, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | y :: ys => by
      have ih := @memNat_iff x ys
      simp [memNat, Bool.or_eq_true, Nat.beq_eq, ih]

theorem nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]; intro heq; rw [Nat.beq_eq.mpr heq] at h; cases h
  · simp only [Bool.true_eq_false, false_iff, Classical.not_not]; exact Nat.beq_eq.mp h

theorem isValidRep_iff {m : ℕ} {rep : ℕ × ℕ} :
    isValidRep m rep = true ↔ m < 64 ∧ rep.1 ≤ m ∧ rep.2 < m ∧ rep.1 + rep.2 ≠ 2 * m := by
  simp only [isValidRep, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, nat_beq_false_iff]
  omega

theorem repKey_lt_trieCap {m : ℕ} {rep : ℕ × ℕ} (hv : isValidRep m rep = true) :
    repKey rep < trieCap := by
  rcases isValidRep_iff.mp hv with ⟨hm, h1, h2, _⟩
  dsimp [repKey, trieCap]
  omega

theorem repKey_inj {m : ℕ} {a b : ℕ × ℕ}
    (ha : isValidRep m a = true) (hb : isValidRep m b = true)
    (heq : repKey a = repKey b) : a = b := by
  rcases isValidRep_iff.mp ha with ⟨hm, ha1, ha2, _⟩
  rcases isValidRep_iff.mp hb with ⟨_, hb1, hb2, _⟩
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  dsimp [repKey] at heq ha1 ha2 hb1 hb2
  exact Prod.ext (by omega) (by omega)

/-- Every point in `orbitCoords m rep` lies in `S` whenever `rep` lies in a canonical `rct4` set `S`. -/
theorem orbitCoords_inSet_of_rep {m : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hrct : IsCanonicalRctFour (2 * m + 1) S) {rep : ℕ × ℕ}
    (hv : isValidRep m rep = true)
    (hin : inSetCoord (2 * m + 1) S rep = true) :
    ∀ q ∈ orbitCoords m rep, inSetCoord (2 * m + 1) S q = true := by
  rcases isValidRep_iff.mp hv with ⟨_, h1, h2, hanti⟩
  rcases inSetCoord_eq_true_iff.mp hin with ⟨hr1, hr2, hmem⟩
  let pt : GridPoint (2 * m + 1) := (⟨rep.1, hr1⟩, ⟨rep.2, hr2⟩)
  intro q hq
  unfold orbitCoords at hq
  by_cases heq : Nat.beq rep.1 rep.2 = true
  · simp only [heq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiag : rep.1 = rep.2 := Nat.eq_of_beq_eq_true heq
    rcases hq with rfl | rfl
    · exact inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, by simpa [pt, hdiag] using hmem⟩
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.1 pt hmem
      convert hrot using 1
      ext <;> simp [pt, rotHalf, hdiag]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hne : rep.1 ≠ rep.2 := fun h => heq (Nat.beq_eq.mpr h)
    rcases hq with rfl | rfl | rfl | rfl
    · exact hin
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.2.1 pt hmem hne
      convert hrot using 1
      ext <;> simp [pt, rotQuarter]
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.1 pt hmem
      convert hrot using 1
      ext <;> simp [pt, rotHalf]
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.2.1 (rotHalf (2 * m + 1) pt) (hrct.1 pt hmem)
        (by simp [pt, rotHalf]; omega)
      convert hrot using 1
      ext <;> simp [pt, rotQuarter, rotHalf]; omega

/-- Conversely, if any point of `orbitCoords m rep` lies in a canonical `rct4` set `S`, so does `rep`. -/
theorem rep_inSet_of_orbitCoord {m : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hrct : IsCanonicalRctFour (2 * m + 1) S) {rep q : ℕ × ℕ}
    (hv : isValidRep m rep = true)
    (hq : q ∈ orbitCoords m rep)
    (hin : inSetCoord (2 * m + 1) S q = true) :
    inSetCoord (2 * m + 1) S rep = true := by
  rcases isValidRep_iff.mp hv with ⟨_, h1, h2, _⟩
  rcases inSetCoord_eq_true_iff.mp hin with ⟨hq1, hq2, hmem⟩
  let pt : GridPoint (2 * m + 1) := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
  unfold orbitCoords at hq
  by_cases heq : Nat.beq rep.1 rep.2 = true
  · simp only [heq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiag : rep.1 = rep.2 := Nat.eq_of_beq_eq_true heq
    rcases hq with rfl | rfl
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      convert hmem using 1
      ext <;> simp [hdiag]
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.1 pt hmem
      convert hrot using 1
      ext <;> simp [pt, rotHalf] <;> omega
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hne : rep.1 ≠ rep.2 := fun h => heq (Nat.beq_eq.mpr h)
    rcases hq with rfl | rfl | rfl | rfl
    · exact hin
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.2.1 (rotHalf (2 * m + 1) pt) (hrct.1 pt hmem)
        (by simp [pt, rotHalf]; omega)
      convert hrot using 1
      ext <;> simp [pt, rotQuarter, rotHalf] <;> omega
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.1 pt hmem
      convert hrot using 1
      ext <;> simp [pt, rotHalf] <;> omega
    · refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.2.1 pt hmem (by dsimp [pt]; omega)
      convert hrot using 1
      ext <;> simp [pt, rotQuarter]; omega

/-- For any `p ∈ S` (`m < 64`), `canonRep m p.1.1 p.2.1` is valid and belongs to `S`. -/
theorem canonRep_valid_and_inSet {m : ℕ} (hm64 : m < 64)
    {S : Finset (GridPoint (2 * m + 1))} (hrct : IsCanonicalRctFour (2 * m + 1) S)
    (p : GridPoint (2 * m + 1)) (hp : p ∈ S) :
    isValidRep m (canonRep m p.1.1 p.2.1) = true ∧
    inSetCoord (2 * m + 1) S (canonRep m p.1.1 p.2.1) = true := by
  have hp1 := p.1.2
  have hp2 := p.2.2
  have hanti : p.1.1 + p.2.1 ≠ 2 * m := by
    have h := hrct.2.2 p hp
    omega
  unfold canonRep
  by_cases hA : (Nat.ble p.1.1 m && Nat.ble (p.2.1 + 1) m) = true
  · simp only [hA, ↓reduceIte]
    simp only [Bool.and_eq_true, Nat.ble_eq] at hA
    refine ⟨isValidRep_iff.mpr ⟨hm64, hA.1, hA.2, hanti⟩, ?_⟩
    exact inSetCoord_eq_true_iff.mpr ⟨hp1, hp2, hp⟩
  · simp only [hA, Bool.false_eq_true, ↓reduceIte]
    by_cases hB : (Nat.ble (p.1.1 + 1) m && Nat.ble m p.2.1) = true
    · simp only [hB, ↓reduceIte]
      simp only [Bool.and_eq_true, Nat.ble_eq] at hB
      refine ⟨isValidRep_iff.mpr ⟨hm64, by omega, by omega, by omega⟩, ?_⟩
      refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
      have hrot := hrct.2.1 (rotHalf (2 * m + 1) p) (hrct.1 p hp)
        (by simp [rotHalf]; omega)
      convert hrot using 1
      ext <;> simp [rotQuarter, rotHalf]; omega
    · simp only [hB, Bool.false_eq_true, ↓reduceIte]
      by_cases hC : (Nat.ble m p.1.1 && Nat.ble (m + 1) p.2.1) = true
      · simp only [hC, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hC
        refine ⟨isValidRep_iff.mpr ⟨hm64, by omega, by omega, by omega⟩, ?_⟩
        refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
        have hrot := hrct.1 p hp
        convert hrot using 1
        ext <;> simp [rotHalf]
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        have hD : m < p.1.1 ∧ p.2.1 ≤ m := by
          have nA : ¬(p.1.1 ≤ m ∧ p.2.1 + 1 ≤ m) := by
            intro ⟨u, v⟩; exact hA (by simp [Nat.ble_eq.mpr u, Nat.ble_eq.mpr v])
          have nB : ¬(p.1.1 + 1 ≤ m ∧ m ≤ p.2.1) := by
            intro ⟨u, v⟩; exact hB (by simp [Nat.ble_eq.mpr u, Nat.ble_eq.mpr v])
          have nC : ¬(m ≤ p.1.1 ∧ m + 1 ≤ p.2.1) := by
            intro ⟨u, v⟩; exact hC (by simp [Nat.ble_eq.mpr u, Nat.ble_eq.mpr v])
          omega
        refine ⟨isValidRep_iff.mpr ⟨hm64, hD.2, by omega, by omega⟩, ?_⟩
        refine inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ?_⟩
        have hrot := hrct.2.1 p hp (by omega)
        convert hrot using 1
        ext <;> simp [rotQuarter]

/-- Three coordinates passing `isDistinctCollinearTriple` cannot all belong to a no-three-in-line set `S`. -/
theorem not_all_inSet_of_collinearTriple {m : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hS : IsNoThreeInLineSet S) {p q r : ℕ × ℕ}
    (hcol : isDistinctCollinearTriple m p q r = true) :
    ¬(inSetCoord (2 * m + 1) S p = true ∧
      inSetCoord (2 * m + 1) S q = true ∧
      inSetCoord (2 * m + 1) S r = true) := by
  rintro ⟨hp, hq, hr⟩
  rcases inSetCoord_eq_true_iff.mp hp with ⟨hp1, hp2, hpm⟩
  rcases inSetCoord_eq_true_iff.mp hq with ⟨hq1, hq2, hqm⟩
  rcases inSetCoord_eq_true_iff.mp hr with ⟨hr1, hr2, hrm⟩
  simp only [isDistinctCollinearTriple, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcol
  rcases hcol with ⟨⟨⟨⟨_, hneq_pq⟩, hneq_pr⟩, hneq_qr⟩, hdet⟩
  let gp : GridPoint (2 * m + 1) := (⟨p.1, hp1⟩, ⟨p.2, hp2⟩)
  let gq : GridPoint (2 * m + 1) := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
  let gr : GridPoint (2 * m + 1) := (⟨r.1, hr1⟩, ⟨r.2, hr2⟩)
  have hgpq : gp ≠ gq := fun h => by
    have heq : p = q := Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
    rw [coordEq_iff.mpr heq] at hneq_pq; cases hneq_pq
  have hgpr : gp ≠ gr := fun h => by
    have heq : p = r := Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
    rw [coordEq_iff.mpr heq] at hneq_pr; cases hneq_pr
  have hgqr : gq ≠ gr := fun h => by
    have heq : q = r := Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
    rw [coordEq_iff.mpr heq] at hneq_qr; cases hneq_qr
  have hc : CollinearPts gp gq gr := by
    unfold CollinearPts
    dsimp [gp, gq, gr]
    have hz : ((q.1 * r.2 + q.2 * p.1 + p.2 * r.1 : ℕ) : ℤ) =
              ((q.2 * r.1 + q.1 * p.2 + p.1 * r.2 : ℕ) : ℤ) := congrArg Nat.cast hdet
    push_cast at hz
    linarith
  exact hS gp hpm gq hqm gr hrm hgpq hgpr hgqr hc

theorem trieGet_buildIndexedRepTrie_getElem :
    ∀ (idx : ℕ) (L : List (ℕ × ℕ)) (off : ℕ) (_ : off < L.length),
      idx + L.length ≤ trieCap →
      trieGet (buildIndexedRepTrie idx L) (idx + off) = some (L[off])
  | _, [], off, h, _ => by simp at h
  | idx, x :: rest, 0, _, hlim => by
      dsimp only [buildIndexedRepTrie]
      rw [withStrictTrie_eq]
      have hlt : idx < trieCap := by simp at hlim; omega
      have hble : Nat.ble (idx + 1) trieCap = true := Nat.ble_eq.mpr hlt
      simp [hble, trieGet_trieSet_eq _ hlt]
  | idx, x :: rest, off + 1, h, hlim => by
      dsimp only [buildIndexedRepTrie]
      rw [withStrictTrie_eq]
      have hlt : idx < trieCap := by simp at hlim; omega
      have hoff_lt : off < rest.length := by simp at h; omega
      have hm : idx + (off + 1) < trieCap := by simp at hlim; omega
      have hble : Nat.ble (idx + 1) trieCap = true := Nat.ble_eq.mpr hlt
      have hne : idx ≠ idx + (off + 1) := by omega
      simp only [hble, ↓reduceIte, trieGet_trieSet_ne _ hlt hm x hne]
      have ih := trieGet_buildIndexedRepTrie_getElem (idx + 1) rest off hoff_lt (by simp at hlim; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem trieGet_buildIndexedRepTrie_mem :
    ∀ (idx : ℕ) (L : List (ℕ × ℕ)) (j : ℕ) (rep : ℕ × ℕ),
      idx + L.length ≤ trieCap →
      j < trieCap →
      trieGet (buildIndexedRepTrie idx L) j = some rep →
      ∃ off, ∃ (_ : off < L.length), j = idx + off ∧ rep = L[off]
  | _, [], j, rep, _, _, h => by simp [buildIndexedRepTrie, trieGet_empty] at h
  | idx, x :: rest, j, rep, hlim, hj, h => by
      dsimp only [buildIndexedRepTrie] at h
      rw [withStrictTrie_eq] at h
      have hlt : idx < trieCap := by simp at hlim; omega
      have hble : Nat.ble (idx + 1) trieCap = true := Nat.ble_eq.mpr hlt
      simp only [hble, ↓reduceIte] at h
      by_cases hij : idx = j
      · subst hij
        rw [trieGet_trieSet_eq _ hlt] at h
        injection h with hx
        exact ⟨0, by simp, rfl, hx.symm⟩
      · rw [trieGet_trieSet_ne _ hlt hj x hij] at h
        rcases trieGet_buildIndexedRepTrie_mem (idx + 1) rest j rep (by simp at hlim; omega) hj h with
          ⟨off, hoff, hj_eq, hrep_eq⟩
        exact ⟨off + 1, by simp; omega, by omega, hrep_eq⟩

theorem addDisjointSeeds_sound (numSeeds : ℕ) :
    ∀ (sidxs seen seen' : List ℕ),
      seen.Nodup →
      addDisjointSeeds numSeeds seen sidxs = some seen' →
      seen'.Nodup ∧
      (∀ x ∈ seen, x ∈ seen') ∧
      (∀ s ∈ sidxs, s < numSeeds ∧ s ∉ seen ∧ s ∈ seen')
  | [], seen, seen', hnd, h => by
      simp only [addDisjointSeeds, Option.some.injEq] at h
      subst h
      exact ⟨hnd, fun _ hx => hx, fun _ hs => by simp at hs⟩
  | s :: ss, seen, seen', hnd, h => by
      dsimp only [addDisjointSeeds] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq,
          Bool.eq_false_iff, ne_eq, memNat_iff] at hok
        have hnd1 : (s :: seen).Nodup := List.nodup_cons.mpr ⟨hok.2, hnd⟩
        rcases addDisjointSeeds_sound numSeeds ss (s :: seen) seen' hnd1 h with
          ⟨hnd', hsub, hss⟩
        refine ⟨hnd', fun x hx => hsub x (List.mem_cons_of_mem s hx), ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hrest
        · exact ⟨by omega, hok.2, hsub z (List.mem_cons_self)⟩
        · rcases hss z hrest with ⟨hz_lt, hz_not, hz_in⟩
          exact ⟨hz_lt, fun hmem => hz_not (List.mem_cons_of_mem s hmem), hz_in⟩
      · simp at h

theorem inRepOrSeeds_sound {m : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs : List (ℕ × ℕ)} (hseed_cap : seedOrbs.length ≤ trieCap)
    {rep p : ℕ × ℕ} (hv_rep : isValidRep m rep = true)
    (hrep_in : inSetCoord (2 * m + 1) S rep = true) :
    ∀ (sidxs : List ℕ),
      (∀ s ∈ sidxs, ∃ (hs : s < seedOrbs.length), inSetCoord (2 * m + 1) S (seedOrbs[s]) = true) →
      inRepOrSeeds m (buildIndexedRepTrie 0 seedOrbs) rep p sidxs = true →
      inSetCoord (2 * m + 1) S p = true
  | [], _, h =>
      orbitCoords_inSet_of_rep hrct hv_rep hrep_in p (memCoords_iff.mp h)
  | s :: ss, hall, h => by
      simp only [inRepOrSeeds, Bool.or_eq_true] at h
      rcases h with hhead | htail
      · rcases hall s (by simp) with ⟨hs_lt, hs_in⟩
        have hget := trieGet_buildIndexedRepTrie_getElem 0 seedOrbs s hs_lt (by omega)
        simp only [Nat.zero_add] at hget
        rw [hget] at hhead
        simp only [Bool.and_eq_true] at hhead
        exact orbitCoords_inSet_of_rep hrct hhead.1 hs_in p (memCoords_iff.mp hhead.2)
      · exact inRepOrSeeds_sound hrct hseed_cap hv_rep hrep_in ss
          (fun x hx => hall x (List.mem_cons_of_mem s hx)) htail

theorem checkBlockerList_bad_seeds {m : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hS : IsNoThreeInLineSet S) (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs : List (ℕ × ℕ)} (hseed_cap : seedOrbs.length ≤ trieCap)
    {rep : ℕ × ℕ} (hv_rep : isValidRep m rep = true)
    (hrep_in : inSetCoord (2 * m + 1) S rep = true) :
    ∀ (bs : List BlockerCert) (seen : List ℕ),
      seen.Nodup →
      checkBlockerList m seedOrbs.length (buildIndexedRepTrie 0 seedOrbs) rep seen bs = true →
      ∃ bad : List ℕ,
        bad.length = bs.length ∧
        bad.Nodup ∧
        ∀ s ∈ bad, s ∉ seen ∧ ∃ (hs : s < seedOrbs.length),
          inSetCoord (2 * m + 1) S (seedOrbs[s]) = false
  | [], _, _, _ => ⟨[], rfl, List.nodup_nil, fun _ hs => by simp at hs⟩
  | b :: bs, seen, hnd, h => by
      unfold checkBlockerList at h
      cases hadd : addDisjointSeeds seedOrbs.length seen b.seedIdxs with
      | none => simp [hadd] at h
      | some seen' =>
          rw [hadd] at h
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨⟨⟨⟨hcol, hpA⟩, hpB⟩, hpC⟩, hrest⟩
          rcases addDisjointSeeds_sound seedOrbs.length b.seedIdxs seen seen' hnd hadd with
            ⟨hnd', hsub_seen, hb_seeds⟩
          have hex_bad : ∃ s₀ ∈ b.seedIdxs, ∃ (hs₀ : s₀ < seedOrbs.length),
              inSetCoord (2 * m + 1) S (seedOrbs[s₀]) = false := by
            by_contra hnone
            have hall : ∀ s ∈ b.seedIdxs, ∃ (hs : s < seedOrbs.length),
                inSetCoord (2 * m + 1) S (seedOrbs[s]) = true := by
              intro s hs
              have hslt := (hb_seeds s hs).1
              refine ⟨hslt, ?_⟩
              cases hval : inSetCoord (2 * m + 1) S (seedOrbs[s])
              · exact False.elim (hnone ⟨s, hs, hslt, hval⟩)
              · rfl
            exact not_all_inSet_of_collinearTriple hS hcol
              ⟨inRepOrSeeds_sound hrct hseed_cap hv_rep hrep_in b.seedIdxs hall hpA,
               inRepOrSeeds_sound hrct hseed_cap hv_rep hrep_in b.seedIdxs hall hpB,
               inRepOrSeeds_sound hrct hseed_cap hv_rep hrep_in b.seedIdxs hall hpC⟩
          rcases hex_bad with ⟨s₀, hs₀_mem, hs₀_lt, hs₀_false⟩
          rcases hb_seeds s₀ hs₀_mem with ⟨_, hs₀_nseen, hs₀_in_seen'⟩
          rcases checkBlockerList_bad_seeds hS hrct hseed_cap hv_rep hrep_in bs seen' hnd' hrest with
            ⟨badTail, hlenT, hndT, htail_prop⟩
          refine ⟨s₀ :: badTail, by simp [hlenT], ?_, ?_⟩
          · refine List.nodup_cons.mpr ⟨?_, hndT⟩
            intro hmemT
            exact (htail_prop s₀ hmemT).1 hs₀_in_seen'
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hzT
            · exact ⟨hs₀_nseen, hs₀_lt, hs₀_false⟩
            · rcases htail_prop z hzT with ⟨hz_nseen', hz_lt, hz_false⟩
              exact ⟨fun hm => hz_nseen' (hsub_seen z hm), hz_lt, hz_false⟩

theorem filter_length_add_bad_le {α : Type} (L : List α) (p : α → Bool) (bad : List ℕ)
    (hnd : bad.Nodup)
    (hbad : ∀ s ∈ bad, ∃ (hs : s < L.length), p (L[s]) = false) :
    (L.filter p).length + bad.length ≤ L.length := by
  -- Map `Fin L.length` into the partition `{i | p L[i] = true}` and `{i | p L[i] = false}`
  let goodF : Finset (Fin L.length) := univ.filter (fun i => p (L[i.1]) = true)
  let badF : Finset (Fin L.length) := univ.filter (fun i => p (L[i.1]) = false)
  have hpart : goodF.card + badF.card = L.length := by
    have hdisj : Disjoint goodF badF := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [goodF, badF, mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    have hunion : goodF ∪ badF = (univ : Finset (Fin L.length)) := by
      ext i
      simp only [goodF, badF, mem_union, mem_filter, mem_univ, true_and]
      cases p (L[i.1]) <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  -- Step 1: `(L.filter p).length = goodF.card`
  have hgood_eq : (L.filter p).length = goodF.card := by
    clear hbad hnd bad hpart badF
    induction L with
    | nil => simp [goodF]
    | cons a tl ih =>
        have hsplit : (univ : Finset (Fin (a :: tl).length)).filter
            (fun i : Fin (a :: tl).length => p ((a :: tl)[i.1]) = true) =
            (if p a = true then {(0 : Fin (tl.length + 1))} else ∅) ∪
            ((univ : Finset (Fin tl.length)).filter (fun j => p (tl[j.1]) = true)).image Fin.succ := by
          ext i
          cases i using Fin.cases with
          | zero =>
              by_cases hpa : p a = true <;> simp [hpa]
          | succ j =>
              by_cases hpa : p a = true <;> simp [hpa, Fin.succ_inj]
        have hdisj : Disjoint
            (if p a = true then {(0 : Fin (tl.length + 1))} else ∅)
            (((univ : Finset (Fin tl.length)).filter (fun j => p (tl[j.1]) = true)).image Fin.succ) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          by_cases hpa : p a = true
          · simp only [hpa, ↓reduceIte, mem_singleton] at hx1
            subst hx1
            rcases mem_image.mp hx2 with ⟨j, _, hj⟩
            exact Fin.succ_ne_zero j hj
          · simp [hpa] at hx1
        change (List.filter p (a :: tl)).length =
          ((univ : Finset (Fin (a :: tl).length)).filter (fun i => p ((a :: tl)[i.1]) = true)).card
        rw [hsplit, card_union_of_disjoint hdisj,
          card_image_of_injective _ (Fin.succ_injective _), ← ih]
        cases hpa : p a <;> simp [List.filter, hpa]
        omega
  -- Step 2: `bad.length ≤ badF.card` via injection `s ↦ ⟨s, _⟩`
  have hbad_le : bad.length ≤ badF.card := by
    let img := bad.toFinset.attach.image (fun x => (⟨x.1, (hbad x.1 (List.mem_toFinset.mp x.2)).1⟩ : Fin L.length))
    have hinj : Function.Injective
        (fun x : {s : ℕ // s ∈ bad.toFinset} => (⟨x.1, (hbad x.1 (List.mem_toFinset.mp x.2)).1⟩ : Fin L.length)) := by
      intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
    have hsub : img ⊆ badF := by
      intro i hi
      rcases mem_image.mp hi with ⟨⟨s, hs⟩, _, rfl⟩
      simp only [badF, mem_filter, mem_univ, true_and]
      exact (hbad s (List.mem_toFinset.mp hs)).2
    have hcard_img : img.card = bad.length := by
      rw [card_image_of_injective _ hinj, card_attach, List.toFinset_card_of_nodup hnd]
    calc bad.length = img.card := hcard_img.symm
      _ ≤ badF.card := card_le_card hsub
  omega

theorem not_inSet_of_checkPrunedCert {m maxDel : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hS : IsNoThreeInLineSet S) (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs : List (ℕ × ℕ)} (hseed_cap : seedOrbs.length ≤ trieCap)
    (hret : seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel)
    {cert : PrunedCert}
    (hok : checkPrunedCert m seedOrbs.length maxDel (buildIndexedRepTrie 0 seedOrbs) cert = true) :
    inSetCoord (2 * m + 1) S cert.rep = false := by
  cases hval : inSetCoord (2 * m + 1) S cert.rep
  · rfl
  · exfalso
    simp only [checkPrunedCert, Bool.and_eq_true, Nat.beq_eq] at hok
    rcases hok with ⟨⟨hv_rep, hlen_bl⟩, hbl⟩
    rcases checkBlockerList_bad_seeds hS hrct hseed_cap hv_rep hval cert.blockers []
      List.nodup_nil hbl with ⟨bad, hbad_len, hbad_nd, hbad_prop⟩
    have hle := filter_length_add_bad_le seedOrbs (inSetCoord (2 * m + 1) S) bad hbad_nd
      (fun s hs => (hbad_prop s hs).2)
    omega

/-- Invariant on `domainTrie : NatTrie DomainStatus`. -/
def DomainTrieSound (m : ℕ) (S : Finset (GridPoint (2 * m + 1)))
    (activeTrie : NatTrie (ℕ × ℕ)) (dom : NatTrie DomainStatus) : Prop :=
  ∀ (rep : ℕ × ℕ), isValidRep m rep = true →
    ∀ (st : DomainStatus), trieGet dom (repKey rep) = some st →
      match st with
      | .pruned => inSetCoord (2 * m + 1) S rep = false
      | .active vid => vid < trieCap ∧ trieGet activeTrie vid = some rep

theorem domainTrieSound_insertActive {m : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    {activeTrie : NatTrie (ℕ × ℕ)} :
    ∀ (L : List (ℕ × ℕ)) (idx : ℕ) (dom dom' : NatTrie DomainStatus),
      DomainTrieSound m S activeTrie dom →
      (∀ (off : ℕ) (h : off < L.length),
        idx + off < trieCap → trieGet activeTrie (idx + off) = some (L[off])) →
      insertActiveDomain m idx dom L = some dom' →
      DomainTrieSound m S activeTrie dom'
  | [], _, dom, dom', hdom, _, h => by
      simp only [insertActiveDomain, Option.some.injEq] at h
      subst h; exact hdom
  | rep :: rest, idx, dom, dom', hdom, hact, h => by
      unfold insertActiveDomain at h
      split at h
      · rename_i hok
        rw [withStrictTrie_eq] at h
        simp only [Bool.and_eq_true, Nat.ble_eq] at hok
        have hidx_lt : idx < trieCap := by omega
        have hkey_lt : repKey rep < trieCap := repKey_lt_trieCap hok.1
        have hdom1 : DomainTrieSound m S activeTrie (trieSet dom (repKey rep) (.active idx)) := by
          intro r' hr' st hget
          have hr'_lt : repKey r' < trieCap := repKey_lt_trieCap hr'
          by_cases hkeq : repKey rep = repKey r'
          · have hreq : rep = r' := repKey_inj hok.1 hr' hkeq
            subst hreq
            rw [trieGet_trieSet_eq _ hkey_lt] at hget
            injection hget with hst
            subst hst
            have h0 := hact 0 (by simp) hidx_lt
            simp only [Nat.add_zero, List.getElem_cons_zero] at h0
            exact ⟨hidx_lt, h0⟩
          · rw [trieGet_trieSet_ne _ hkey_lt hr'_lt _ hkeq] at hget
            exact hdom r' hr' st hget
        exact domainTrieSound_insertActive rest (idx + 1) _ dom' hdom1
          (fun off hoff hlt => by
            have := hact (off + 1) (by simp; omega) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this) h
      · simp at h

theorem domainTrieSound_insertPruned {m maxDel : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hS : IsNoThreeInLineSet S) (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs : List (ℕ × ℕ)} (hseed_cap : seedOrbs.length ≤ trieCap)
    (hret : seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel)
    {activeTrie : NatTrie (ℕ × ℕ)} :
    ∀ (t : ProofTree PrunedCert) (dom dom' : NatTrie DomainStatus),
      DomainTrieSound m S activeTrie dom →
      insertPrunedTree m seedOrbs.length maxDel (buildIndexedRepTrie 0 seedOrbs) dom t = some dom' →
      DomainTrieSound m S activeTrie dom'
  | .leaf cert, dom, dom', hdom, h => by
      unfold insertPrunedTree at h
      split at h
      · rename_i hok
        simp only [withStrictTrie_eq, Option.some.injEq] at h
        subst h
        have hv_rep : isValidRep m cert.rep = true := by
          simp only [checkPrunedCert, Bool.and_eq_true] at hok
          exact hok.1.1
        have hfalse := not_inSet_of_checkPrunedCert hS hrct hseed_cap hret hok
        have hkey_lt := repKey_lt_trieCap hv_rep
        intro r' hr' st hget
        have hr'_lt := repKey_lt_trieCap hr'
        by_cases hkeq : repKey cert.rep = repKey r'
        · have hreq := repKey_inj hv_rep hr' hkeq
          subst hreq
          rw [trieGet_trieSet_eq _ hkey_lt] at hget
          injection hget with hst
          subst hst
          exact hfalse
        · rw [trieGet_trieSet_ne _ hkey_lt hr'_lt _ hkeq] at hget
          exact hdom r' hr' st hget
      · simp at h
  | .node l r, dom, dom', hdom, h => by
      unfold insertPrunedTree at h
      cases hl : insertPrunedTree m seedOrbs.length maxDel (buildIndexedRepTrie 0 seedOrbs) dom l with
      | none => simp [hl] at h
      | some domM =>
          rw [hl] at h
          exact domainTrieSound_insertPruned hS hrct hseed_cap hret r domM dom'
            (domainTrieSound_insertPruned hS hrct hseed_cap hret l dom domM hdom hl) h

/-- Assignment `a : ℕ → Bool` induced by `S` over `activeTrie`. -/
def assignOfActiveTrie (m : ℕ) (S : Finset (GridPoint (2 * m + 1)))
    (activeTrie : NatTrie (ℕ × ℕ)) (vid : ℕ) : Bool :=
  match trieGet activeTrie vid with
  | none => false
  | some rep => inSetCoord (2 * m + 1) S rep

theorem hasPosVar_mem {vid : ℕ} :
    ∀ {c : List Lit}, hasPosVar vid c = true → (true, vid) ∈ c
  | [], h => by simp [hasPosVar] at h
  | (b, v) :: ls, h => by
      simp only [hasPosVar, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨hb, rfl⟩ | htl
      · subst hb; exact List.Mem.head ls
      · exact List.Mem.tail _ (hasPosVar_mem htl)

theorem hasNegOrbitCovering_inSet {m : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {activeTrie : NatTrie (ℕ × ℕ)} {p : ℕ × ℕ} :
    ∀ {c : List Lit},
      ¬ClauseSat (assignOfActiveTrie m S activeTrie) c →
      hasNegOrbitCovering m activeTrie p c = true →
      inSetCoord (2 * m + 1) S p = true
  | [], _, h => by simp [hasNegOrbitCovering] at h
  | l :: ls, hnsat, h => by
      simp only [hasNegOrbitCovering, Bool.or_eq_true] at h
      rcases h with hhead | htail
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhead
        rcases l with ⟨lb, lv⟩
        dsimp only at hhead
        rcases hhead with ⟨hlb, hhead⟩
        subst hlb
        cases hget : trieGet activeTrie lv with
        | none => simp [hget] at hhead
        | some rep =>
            rw [hget] at hhead
            simp only [Bool.and_eq_true] at hhead
            have hev_false : evalLit (assignOfActiveTrie m S activeTrie) (false, lv) = false := by
              cases hev : evalLit (assignOfActiveTrie m S activeTrie) (false, lv)
              · rfl
              · exact False.elim (hnsat ⟨(false, lv), List.Mem.head ls, hev⟩)
            have hin_rep : inSetCoord (2 * m + 1) S rep = true := by
              simp [evalLit, assignOfActiveTrie, hget] at hev_false
              exact hev_false
            exact orbitCoords_inSet_of_rep hrct hhead.1 hin_rep p (memCoords_iff.mp hhead.2)
      · exact hasNegOrbitCovering_inSet hrct
          (fun ⟨x, hx, hs⟩ => hnsat ⟨x, List.Mem.tail l hx, hs⟩) htail

theorem checkRowCols_get (m : ℕ) (dom : NatTrie DomainStatus)
    (clause : List Lit) (r cOmit : ℕ) :
    ∀ (fuel c : ℕ),
      c < fuel →
      c ≠ cOmit →
      r + c ≠ 2 * m →
      checkRowCols m dom clause r cOmit fuel = true →
      match trieGet dom (repKey (canonRep m r c)) with
      | none => False
      | some .pruned => True
      | some (.active vid) => (true, vid) ∈ clause
  | 0, _, hlt, _, _, _ => by omega
  | fuel + 1, c, hlt, hne_omit, hanti, h => by
      simp only [checkRowCols, Bool.and_eq_true] at h
      by_cases hcf : c = fuel
      · subst hcf
        have hfalse1 : Nat.beq c cOmit = false := nat_beq_false_iff.mpr hne_omit
        have hfalse2 : Nat.beq (r + c) (2 * m) = false := nat_beq_false_iff.mpr hanti
        have hok := h.1
        simp only [hfalse1, hfalse2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
        cases hget : trieGet dom (repKey (canonRep m r c)) with
        | none => simp [hget] at hok
        | some st =>
            rw [hget] at hok
            cases st with
            | pruned => trivial
            | active vid => exact hasPosVar_mem hok
      · exact checkRowCols_get m dom clause r cOmit fuel c (by omega) hne_omit hanti h.2

theorem checkDiagCols_get (dom : NatTrie DomainStatus) (clause : List Lit) :
    ∀ (fuel t : ℕ),
      t < fuel →
      checkDiagCols dom clause fuel = true →
      match trieGet dom (repKey (t, t)) with
      | none => False
      | some .pruned => True
      | some (.active vid) => (true, vid) ∈ clause
  | 0, _, hlt, _ => by omega
  | fuel + 1, t, hlt, h => by
      simp only [checkDiagCols, Bool.and_eq_true] at h
      by_cases htf : t = fuel
      · subst htf
        have hok := h.1
        cases hget : trieGet dom (repKey (t, t)) with
        | none => simp [hget] at hok
        | some st =>
            rw [hget] at hok
            cases st with
            | pruned => trivial
            | active vid => exact hasPosVar_mem hok
      · exact checkDiagCols_get dom clause fuel t (by omega) h.2

theorem checkTaggedClause_sound {m : ℕ} (hm2 : 2 ≤ m) (hm64 : m < 64)
    {S : Finset (GridPoint (2 * m + 1))}
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * (2 * m + 1))
    (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {activeTrie : NatTrie (ℕ × ℕ)} {dom : NatTrie DomainStatus}
    (hdom : DomainTrieSound m S activeTrie dom)
    {tc : TaggedClause}
    (hok : checkTaggedClause m activeTrie dom tc = true) :
    ClauseSat (assignOfActiveTrie m S activeTrie) tc.clause := by
  unfold checkTaggedClause at hok
  cases htag : tc.tag with
  | collin pA pB pC =>
      rw [htag] at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨hcol, hcA⟩, hcB⟩, hcC⟩
      by_contra hnsat
      exact not_all_inSet_of_collinearTriple hS hcol
        ⟨hasNegOrbitCovering_inSet hrct hnsat hcA,
         hasNegOrbitCovering_inSet hrct hnsat hcB,
         hasNegOrbitCovering_inSet hrct hnsat hcC⟩
  | rowAlo r cOmit =>
      rw [htag] at hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      rcases hok with ⟨hr_le, hcols⟩
      let rFin : Fin (2 * m + 1) := ⟨r, by omega⟩
      have hrow2 := card_rowPts_eq_two hS hcard rFin
      rcases one_lt_card.mp (by omega : 1 < (rowPts S rFin).card) with ⟨p1, hp1, p2, hp2, hp12⟩
      simp only [rowPts, mem_filter] at hp1 hp2
      have hr1 : p1.1.1 = r := congrArg Fin.val hp1.2
      have hr2 : p2.1.1 = r := congrArg Fin.val hp2.2
      have hc12 : p1.2.1 ≠ p2.2.1 := fun h =>
        hp12 (Prod.ext (Fin.ext (hr1.trans hr2.symm)) (Fin.ext h))
      have hex_pt : ∃ p ∈ S, p.1.1 = r ∧ p.2.1 ≠ cOmit := by
        by_cases h1 : p1.2.1 = cOmit
        · exact ⟨p2, hp2.1, hr2, by omega⟩
        · exact ⟨p1, hp1.1, hr1, h1⟩
      rcases hex_pt with ⟨p, hp_mem, hp_r, hp_cne⟩
      have hp_anti : r + p.2.1 ≠ 2 * m := by
        have h := hrct.2.2 p hp_mem
        omega
      rcases canonRep_valid_and_inSet hm64 hrct p hp_mem with ⟨hv_rep, hin_rep⟩
      rw [hp_r] at hv_rep hin_rep
      have hcol_res := checkRowCols_get m dom tc.clause r cOmit (2 * m + 1) p.2.1
        p.2.2 hp_cne hp_anti hcols
      cases hget : trieGet dom (repKey (canonRep m r p.2.1)) with
      | none => rw [hget] at hcol_res; exact False.elim hcol_res
      | some st =>
          rw [hget] at hcol_res
          have hst := hdom (canonRep m r p.2.1) hv_rep st hget
          cases st with
          | pruned => rw [hst] at hin_rep; cases hin_rep
          | active vid =>
              exact ⟨(true, vid), hcol_res, by simp [evalLit, assignOfActiveTrie, hst.2, hin_rep]⟩
  | diagAlo =>
      rw [htag] at hok
      rcases mainDiag_pair_of_rctFour hm2 rfl hS hcard hrct with ⟨t, ht_lt, ht_mem, _, _⟩
      have hv_t : isValidRep m (t, t) = true :=
        isValidRep_iff.mpr ⟨hm64, by omega, ht_lt, by omega⟩
      have hin_t : inSetCoord (2 * m + 1) S (t, t) = true :=
        inSetCoord_eq_true_iff.mpr ⟨by omega, by omega, ht_mem⟩
      have hdiag_res := checkDiagCols_get dom tc.clause m t ht_lt hok
      cases hget : trieGet dom (repKey (t, t)) with
      | none => rw [hget] at hdiag_res; exact False.elim hdiag_res
      | some st =>
          rw [hget] at hdiag_res
          have hst := hdom (t, t) hv_t st hget
          cases st with
          | pruned => rw [hst] at hin_t; cases hin_t
          | active vid =>
              exact ⟨(true, vid), hdiag_res, by simp [evalLit, assignOfActiveTrie, hst.2, hin_t]⟩

theorem untagClauseTree_forall {P : List Lit → Prop} :
    ∀ {t : ProofTree TaggedClause},
      ProofTreeForall (fun tc => P tc.clause) t →
      ProofTreeForall (fun entry => P entry.2) (untagClauseTree t)
  | .leaf _, h => h
  | .node _ _, ⟨hl, hr⟩ => ⟨untagClauseTree_forall hl, untagClauseTree_forall hr⟩

theorem insertActiveDomain_len_le {m : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (idx : ℕ) (dom dom' : NatTrie DomainStatus),
      insertActiveDomain m idx dom L = some dom' →
      L = [] ∨ idx + L.length ≤ trieCap
  | [], _, _, _, _ => Or.inl rfl
  | rep :: rest, idx, dom, dom', h => by
      unfold insertActiveDomain at h
      split at h
      · rename_i hok
        rw [withStrictTrie_eq] at h
        simp only [Bool.and_eq_true, Nat.ble_eq] at hok
        rcases insertActiveDomain_len_le rest (idx + 1) _ dom' h with rfl | hrest
        · right; simp; omega
        · right; simp at hrest ⊢; omega
      · simp at h

theorem frontEnd_clauses_sat {m maxDel : ℕ} (hm2 : 2 ≤ m) (hm64 : m < 64)
    {S : Finset (GridPoint (2 * m + 1))}
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * (2 * m + 1))
    (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs survOther : List (ℕ × ℕ)}
    (hret : seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel)
    {prunedTree : ProofTree PrunedCert}
    {taggedClauses : ProofTree TaggedClause}
    (hfront : checkFrontEndSetup m maxDel seedOrbs survOther prunedTree taggedClauses = true) :
    ProofTreeForall
      (fun entry => ClauseSat (assignOfActiveTrie m S (buildIndexedRepTrie 1 (seedOrbs ++ survOther))) entry.2)
      (untagClauseTree taggedClauses) := by
  unfold checkFrontEndSetup at hfront
  dsimp only at hfront
  rw [withStrictTrie_eq, withStrictTrie_eq] at hfront
  cases hact : insertActiveDomain m 1 .empty (seedOrbs ++ survOther) with
  | none => simp [hact] at hfront
  | some domA =>
      rw [hact] at hfront
      dsimp only at hfront
      rw [withStrictTrie_eq] at hfront
      have hcap_all : 1 + (seedOrbs ++ survOther).length ≤ trieCap := by
        rcases insertActiveDomain_len_le (seedOrbs ++ survOther) 1 .empty domA hact with hemp | hle
        · simp [hemp, trieCap]
        · exact hle
      have hseed_cap : seedOrbs.length ≤ trieCap := by
        rw [List.length_append] at hcap_all; omega
      have hdom0 : DomainTrieSound m S (buildIndexedRepTrie 1 (seedOrbs ++ survOther)) .empty := by
        intro _ _ _ hg; rw [trieGet_empty] at hg; cases hg
      have hdomA : DomainTrieSound m S (buildIndexedRepTrie 1 (seedOrbs ++ survOther)) domA :=
        domainTrieSound_insertActive (seedOrbs ++ survOther) 1 .empty domA hdom0
          (fun off hoff _ => trieGet_buildIndexedRepTrie_getElem 1 (seedOrbs ++ survOther) off hoff hcap_all)
          hact
      cases hpr : insertPrunedTree m seedOrbs.length maxDel (buildIndexedRepTrie 0 seedOrbs) domA prunedTree with
      | none => simp [hpr] at hfront
      | some domFull =>
          rw [hpr] at hfront
          dsimp only at hfront
          rw [withStrictTrie_eq] at hfront
          have hdomFull := domainTrieSound_insertPruned hS hrct hseed_cap hret prunedTree domA domFull hdomA hpr
          apply untagClauseTree_forall
          exact proofTreeForall_of_all
            (fun tc htc => checkTaggedClause_sound hm2 hm64 hS hcard hrct hdomFull htc)
            hfront

/-- Single-batch master `rct4` LRAT barrier theorem (orbit-retention form). -/
theorem heule_rctFour_orbit_barrier_of_single_lrat {m maxDel : ℕ}
    (hm2 : 2 ≤ m) (hm64 : m < 64)
    (seedOrbs survOther : List (ℕ × ℕ))
    (prunedTree : ProofTree PrunedCert)
    (taggedClauses : ProofTree TaggedClause)
    (lratSteps : ProofTree LratStep)
    (hfront : checkFrontEndSetup m maxDel seedOrbs survOther prunedTree taggedClauses = true)
    (hlrat : checkLratTree (buildClauseDB (untagClauseTree taggedClauses)) lratSteps = true) :
    ¬∃ S : Finset (GridPoint (2 * m + 1)),
      IsNoThreeInLineSet S ∧
      S.card = 2 * (2 * m + 1) ∧
      IsCanonicalRctFour (2 * m + 1) S ∧
      seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel := by
  rintro ⟨S, hS, hcard, hrct, hret⟩
  exact verifyLratTree_unsat (untagClauseTree taggedClauses) lratSteps
    (frontEnd_clauses_sat hm2 hm64 hS hcard hrct hret hfront) hlrat

theorem domainTrieSound_insertPrunedRepsOnly {m maxDel : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hS : IsNoThreeInLineSet S) (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs : List (ℕ × ℕ)} (hseed_cap : seedOrbs.length ≤ trieCap)
    (hret : seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel)
    {activeTrie : NatTrie (ℕ × ℕ)} :
    ∀ (t : ProofTree PrunedCert) (dom dom' : NatTrie DomainStatus),
      ProofTreeForall (fun cert => checkPrunedCert m seedOrbs.length maxDel (buildIndexedRepTrie 0 seedOrbs) cert = true) t →
      DomainTrieSound m S activeTrie dom →
      insertPrunedRepsOnly m dom t = some dom' →
      DomainTrieSound m S activeTrie dom'
  | .leaf cert, dom, dom', hok, hdom, h => by
      unfold insertPrunedRepsOnly at h
      split at h
      · rename_i hv_rep
        simp only [withStrictTrie_eq, Option.some.injEq] at h
        subst h
        have hfalse := not_inSet_of_checkPrunedCert hS hrct hseed_cap hret hok
        have hkey_lt := repKey_lt_trieCap hv_rep
        intro r' hr' st hget
        have hr'_lt := repKey_lt_trieCap hr'
        by_cases hkeq : repKey cert.rep = repKey r'
        · have hreq := repKey_inj hv_rep hr' hkeq
          subst hreq
          rw [trieGet_trieSet_eq _ hkey_lt] at hget
          injection hget with hst
          subst hst
          exact hfalse
        · rw [trieGet_trieSet_ne _ hkey_lt hr'_lt _ hkeq] at hget
          exact hdom r' hr' st hget
      · simp at h
  | .node l r, dom, dom', ⟨hl_ok, hr_ok⟩, hdom, h => by
      unfold insertPrunedRepsOnly at h
      cases hl : insertPrunedRepsOnly m dom l with
      | none => simp [hl] at h
      | some domM =>
          rw [hl] at h
          exact domainTrieSound_insertPrunedRepsOnly hS hrct hseed_cap hret r domM dom' hr_ok
            (domainTrieSound_insertPrunedRepsOnly hS hrct hseed_cap hret l dom domM hl_ok hdom hl) h

theorem frontEnd_clauses_sat_split {m maxDel : ℕ} {S : Finset (GridPoint (2 * m + 1))}
    (hm2 : 2 ≤ m) (hm64 : m < 64)
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * (2 * m + 1))
    (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs survOther : List (ℕ × ℕ)}
    (hret : seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel)
    {prA prB prC prD : ProofTree PrunedCert} {taggedClauses : ProofTree TaggedClause}
    (hprA : checkPrunedChunk m maxDel seedOrbs prA = true)
    (hprB : checkPrunedChunk m maxDel seedOrbs prB = true)
    (hprC : checkPrunedChunk m maxDel seedOrbs prC = true)
    (hprD : checkPrunedChunk m maxDel seedOrbs prD = true)
    (htagged : checkTaggedSetup m seedOrbs survOther
      (.node (.node prA prB) (.node prC prD)) taggedClauses = true) :
    ProofTreeForall (fun x => ClauseSat (assignOfActiveTrie m S (buildIndexedRepTrie 1 (seedOrbs ++ survOther))) x.2)
      (untagClauseTree taggedClauses) := by
  unfold checkTaggedSetup at htagged
  dsimp only at htagged
  rw [withStrictTrie_eq] at htagged
  cases hact : insertActiveDomain m 1 .empty (seedOrbs ++ survOther) with
  | none => simp [hact] at htagged
  | some domA =>
      rw [hact] at htagged
      dsimp only at htagged
      rw [withStrictTrie_eq] at htagged
      have hcap_all : 1 + (seedOrbs ++ survOther).length ≤ trieCap := by
        rcases insertActiveDomain_len_le (seedOrbs ++ survOther) 1 .empty domA hact with hemp | hle
        · simp [hemp, trieCap]
        · exact hle
      have hseed_cap : seedOrbs.length ≤ trieCap := by
        rw [List.length_append] at hcap_all; omega
      have hdom0 : DomainTrieSound m S (buildIndexedRepTrie 1 (seedOrbs ++ survOther)) .empty := by
        intro _ _ _ hg; rw [trieGet_empty] at hg; cases hg
      have hdomA : DomainTrieSound m S (buildIndexedRepTrie 1 (seedOrbs ++ survOther)) domA :=
        domainTrieSound_insertActive (seedOrbs ++ survOther) 1 .empty domA hdom0
          (fun off hoff _ => trieGet_buildIndexedRepTrie_getElem 1 (seedOrbs ++ survOther) off hoff hcap_all)
          hact
      cases hpr : insertPrunedRepsOnly m domA (.node (.node prA prB) (.node prC prD)) with
      | none => simp [hpr] at htagged
      | some domFull =>
          rw [hpr] at htagged
          dsimp only at htagged
          rw [withStrictTrie_eq] at htagged
          unfold checkPrunedChunk at hprA hprB hprC hprD
          rw [withStrictTrie_eq] at hprA hprB hprC hprD
          have hforall_pr : ProofTreeForall
              (fun cert => checkPrunedCert m seedOrbs.length maxDel (buildIndexedRepTrie 0 seedOrbs) cert = true)
              (.node (.node prA prB) (.node prC prD)) :=
            ⟨⟨proofTreeForall_of_all (fun _ hc => hc) hprA, proofTreeForall_of_all (fun _ hc => hc) hprB⟩,
             ⟨proofTreeForall_of_all (fun _ hc => hc) hprC, proofTreeForall_of_all (fun _ hc => hc) hprD⟩⟩
          have hdomFull := domainTrieSound_insertPrunedRepsOnly hS hrct hseed_cap hret
            (.node (.node prA prB) (.node prC prD)) domA domFull hforall_pr hdomA hpr
          apply untagClauseTree_forall
          exact proofTreeForall_of_all
            (fun tc htc => checkTaggedClause_sound hm2 hm64 hS hcard hrct hdomFull htc)
            htagged

/-- Single-batch master `rct4` LRAT barrier theorem (split front-end). -/
theorem heule_rctFour_orbit_barrier_of_single_lrat_split {m maxDel : ℕ}
    (hm2 : 2 ≤ m) (hm64 : m < 64)
    (seedOrbs survOther : List (ℕ × ℕ))
    (prA prB prC prD : ProofTree PrunedCert)
    (taggedClauses : ProofTree TaggedClause)
    (lratSteps : ProofTree LratStep)
    (hprA : checkPrunedChunk m maxDel seedOrbs prA = true)
    (hprB : checkPrunedChunk m maxDel seedOrbs prB = true)
    (hprC : checkPrunedChunk m maxDel seedOrbs prC = true)
    (hprD : checkPrunedChunk m maxDel seedOrbs prD = true)
    (htagged : checkTaggedSetup m seedOrbs survOther
      (.node (.node prA prB) (.node prC prD)) taggedClauses = true)
    (hlrat : checkLratTree (buildClauseDB (untagClauseTree taggedClauses)) lratSteps = true) :
    ¬∃ S : Finset (GridPoint (2 * m + 1)),
      IsNoThreeInLineSet S ∧
      S.card = 2 * (2 * m + 1) ∧
      IsCanonicalRctFour (2 * m + 1) S ∧
      seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel := by
  rintro ⟨S, hS, hcard, hrct, hret⟩
  exact verifyLratTree_unsat (untagClauseTree taggedClauses) lratSteps
    (frontEnd_clauses_sat_split hm2 hm64 hS hcard hrct hret hprA hprB hprC hprD htagged) hlrat

/-- Three-batch master `rct4` LRAT barrier theorem (split front-end). -/
theorem heule_rctFour_orbit_barrier_of_three_batch_lrat_split {m maxDel : ℕ}
    (hm2 : 2 ≤ m) (hm64 : m < 64)
    (seedOrbs survOther : List (ℕ × ℕ))
    (prA prB prC prD : ProofTree PrunedCert)
    (taggedClauses : ProofTree TaggedClause)
    (stepsA stepsB stepsC : ProofTree LratStep)
    (hprA : checkPrunedChunk m maxDel seedOrbs prA = true)
    (hprB : checkPrunedChunk m maxDel seedOrbs prB = true)
    (hprC : checkPrunedChunk m maxDel seedOrbs prC = true)
    (hprD : checkPrunedChunk m maxDel seedOrbs prD = true)
    (htagged : checkTaggedSetup m seedOrbs survOther
      (.node (.node prA prB) (.node prC prD)) taggedClauses = true)
    (hA : checkStepBatch (buildClauseDB (untagClauseTree taggedClauses)) stepsA = true)
    (hB : checkStepBatch
      (insertStepClauses (buildClauseDB (untagClauseTree taggedClauses)) stepsA) stepsB = true)
    (hC : checkLratTree
      (insertStepClauses
        (insertStepClauses (buildClauseDB (untagClauseTree taggedClauses)) stepsA) stepsB)
      stepsC = true) :
    ¬∃ S : Finset (GridPoint (2 * m + 1)),
      IsNoThreeInLineSet S ∧
      S.card = 2 * (2 * m + 1) ∧
      IsCanonicalRctFour (2 * m + 1) S ∧
      seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel := by
  rintro ⟨S, hS, hcard, hrct, hret⟩
  exact verifyLratThreeBatches_unsat (untagClauseTree taggedClauses) stepsA stepsB stepsC
    (frontEnd_clauses_sat_split hm2 hm64 hS hcard hrct hret hprA hprB hprC hprD htagged) hA hB hC

/-- Three-batch master `rct4` LRAT barrier theorem (orbit-retention form). -/
theorem heule_rctFour_orbit_barrier_of_three_batch_lrat {m maxDel : ℕ}
    (hm2 : 2 ≤ m) (hm64 : m < 64)
    (seedOrbs survOther : List (ℕ × ℕ))
    (prunedTree : ProofTree PrunedCert)
    (taggedClauses : ProofTree TaggedClause)
    (stepsA stepsB stepsC : ProofTree LratStep)
    (hfront : checkFrontEndSetup m maxDel seedOrbs survOther prunedTree taggedClauses = true)
    (hA : checkStepBatch (buildClauseDB (untagClauseTree taggedClauses)) stepsA = true)
    (hB : checkStepBatch
      (insertStepClauses (buildClauseDB (untagClauseTree taggedClauses)) stepsA) stepsB = true)
    (hC : checkLratTree
      (insertStepClauses
        (insertStepClauses (buildClauseDB (untagClauseTree taggedClauses)) stepsA) stepsB)
      stepsC = true) :
    ¬∃ S : Finset (GridPoint (2 * m + 1)),
      IsNoThreeInLineSet S ∧
      S.card = 2 * (2 * m + 1) ∧
      IsCanonicalRctFour (2 * m + 1) S ∧
      seedOrbs.length ≤ (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length + maxDel := by
  rintro ⟨S, hS, hcard, hrct, hret⟩
  exact verifyLratThreeBatches_unsat (untagClauseTree taggedClauses) stepsA stepsB stepsC
    (frontEnd_clauses_sat hm2 hm64 hS hcard hrct hret hfront) hA hB hC

/-! ## Point-Overlap / Hamming-Ball Corollary for `Finset (GridPoint (2 * m + 1))` -/

/-- Constructs the explicit `Finset (GridPoint (2 * m + 1))` of a list of canonical `rct4` orbit representatives. -/
def seedFinsetOfOrbs (m : ℕ) (seedOrbs : List (ℕ × ℕ)) : Finset (GridPoint (2 * m + 1)) :=
  finsetOfCoords (2 * m + 1) (seedOrbs.flatMap (orbitCoords m))

theorem card_finsetOfCoords_le (n : ℕ) :
    ∀ (coords : List (ℕ × ℕ)), (finsetOfCoords n coords).card ≤ coords.length
  | [] => by simp [finsetOfCoords]
  | p :: rest => by
      dsimp only [finsetOfCoords]
      split
      · exact Nat.le_trans (card_insert_le _ _) (Nat.succ_le_succ (card_finsetOfCoords_le n rest))
      · exact Nat.le_trans (card_finsetOfCoords_le n rest) (Nat.le_succ _)

theorem orbitCoords_length_le_four (m : ℕ) (rep : ℕ × ℕ) :
    (orbitCoords m rep).length ≤ 4 := by
  unfold orbitCoords
  split <;> simp

theorem flatMap_orbitCoords_length_le (m : ℕ) :
    ∀ (L : List (ℕ × ℕ)), (L.flatMap (orbitCoords m)).length ≤ 4 * L.length
  | [] => by simp
  | r :: rs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := orbitCoords_length_le_four m r
      have h2 := flatMap_orbitCoords_length_le m rs
      omega

theorem orbitCoords_bounds_of_valid {m : ℕ} {rep : ℕ × ℕ} (hv : isValidRep m rep = true) :
    ∀ q ∈ orbitCoords m rep, q.1 < 2 * m + 1 ∧ q.2 < 2 * m + 1 := by
  rcases isValidRep_iff.mp hv with ⟨_, h1, h2, _⟩
  intro q hq
  unfold orbitCoords at hq
  by_cases heq : Nat.beq rep.1 rep.2 = true
  · simp only [heq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨by omega, by omega⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

/-- Point-overlap bound: for any canonical `rct4` set `S`, `(S ∩ seedFinsetOfOrbs m seedOrbs).card`
is at most `4` times the number of retained seed orbits. -/
theorem card_inter_seedFinset_le_four_mul_retained {m : ℕ}
    {S : Finset (GridPoint (2 * m + 1))} (hrct : IsCanonicalRctFour (2 * m + 1) S)
    {seedOrbs : List (ℕ × ℕ)} (hvalid : seedOrbs.all (isValidRep m) = true) :
    (S ∩ seedFinsetOfOrbs m seedOrbs).card ≤
      4 * (seedOrbs.filter (inSetCoord (2 * m + 1) S)).length := by
  let retained := seedOrbs.filter (inSetCoord (2 * m + 1) S)
  have hbds_all : ∀ q ∈ seedOrbs.flatMap (orbitCoords m), q.1 < 2 * m + 1 ∧ q.2 < 2 * m + 1 := by
    intro q hq
    rcases List.mem_flatMap.mp hq with ⟨rep, hrep, hqo⟩
    exact orbitCoords_bounds_of_valid ((List.all_eq_true.mp hvalid) rep hrep) q hqo
  have hbds_ret : ∀ q ∈ retained.flatMap (orbitCoords m), q.1 < 2 * m + 1 ∧ q.2 < 2 * m + 1 := by
    intro q hq
    rcases List.mem_flatMap.mp hq with ⟨rep, hrep, hqo⟩
    have hrep_in : rep ∈ seedOrbs := (List.mem_filter.mp hrep).1
    exact orbitCoords_bounds_of_valid ((List.all_eq_true.mp hvalid) rep hrep_in) q hqo
  have hsub : S ∩ seedFinsetOfOrbs m seedOrbs ⊆
      finsetOfCoords (2 * m + 1) (retained.flatMap (orbitCoords m)) := by
    intro pt hpt
    rcases mem_inter.mp hpt with ⟨hptS, hptSeed⟩
    rw [seedFinsetOfOrbs, mem_finsetOfCoords _ hbds_all] at hptSeed
    rcases List.mem_flatMap.mp hptSeed with ⟨rep, hrep, hqo⟩
    have hv_rep := (List.all_eq_true.mp hvalid) rep hrep
    have hin_pt : inSetCoord (2 * m + 1) S (pt.1.1, pt.2.1) = true :=
      inSetCoord_eq_true_iff.mpr ⟨pt.1.2, pt.2.2, hptS⟩
    have hin_rep := rep_inSet_of_orbitCoord hrct hv_rep hqo hin_pt
    rw [mem_finsetOfCoords _ hbds_ret]
    exact List.mem_flatMap.mpr ⟨rep, List.mem_filter.mpr ⟨hrep, hin_rep⟩, hqo⟩
  calc (S ∩ seedFinsetOfOrbs m seedOrbs).card
      ≤ (finsetOfCoords (2 * m + 1) (retained.flatMap (orbitCoords m))).card := card_le_card hsub
    _ ≤ (retained.flatMap (orbitCoords m)).length := card_finsetOfCoords_le _ _
    _ ≤ 4 * retained.length := flatMap_orbitCoords_length_le m retained

end TruthMines.NoThreeInLineOpenOrders
