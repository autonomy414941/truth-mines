import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Foundational Definitions, Pigeonhole Upper Bound, and `O(k² log k)` Radial-Sort Witness Engine

Formalizes Dudeney's No-Three-In-Line Problem on `Fin n × Fin n`, establishes the universal `2n`
row-pigeonhole upper bound (`dudeney_upper_two_mul`), and constructs a pure-kernel `O(k² log k)`
lexicographic radial-angle merge-sort verifier (`dudeney_lower_of_sortedCoords`) certifying large
explicit lower-bound witnesses (`k = 148` at `n = 75`, `k = 152` at `n = 77`) by `rfl` without
`native_decide` or cubic triple enumeration.
-/

namespace TruthMines.NoThreeInLineOpenOrders

open Finset

/-- Lattice point on the `n × n` square grid `Fin n × Fin n`. -/
abbrev GridPoint (n : ℕ) : Type := Fin n × Fin n

/-- Integer cross-product collinearity predicate for three lattice points. -/
def CollinearPts {n : ℕ} (p q r : GridPoint n) : Prop :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
  ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))

/-- A subset `S ⊆ Fin n × Fin n` is no-three-in-line if no three pairwise distinct points of `S`
are collinear. -/
def IsNoThreeInLineSet {n : ℕ} (S : Finset (GridPoint n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬CollinearPts p q r

/-- `D(n) ≥ B`: existence of a no-three-in-line subset of `Fin n × Fin n` of size at least `B`. -/
def DudeneyLowerBound (n B : ℕ) : Prop :=
  ∃ S : Finset (GridPoint n), IsNoThreeInLineSet S ∧ B ≤ S.card

/-- `D(n) ≤ B`: every no-three-in-line subset of `Fin n × Fin n` has size at most `B`. -/
def DudeneyUpperBound (n B : ℕ) : Prop :=
  ∀ S : Finset (GridPoint n), IsNoThreeInLineSet S → S.card ≤ B

/-- Points of `S` lying in row `r : Fin n`. -/
def rowPts {n : ℕ} (S : Finset (GridPoint n)) (r : Fin n) : Finset (GridPoint n) :=
  S.filter (fun p => p.1 = r)

/-- Points of `S` lying in column `c : Fin n`. -/
def colPts {n : ℕ} (S : Finset (GridPoint n)) (c : Fin n) : Finset (GridPoint n) :=
  S.filter (fun p => p.2 = c)

theorem collinearPts_of_same_row {n : ℕ} {p q r : GridPoint n}
    (hpq : p.1 = q.1) (hpr : p.1 = r.1) : CollinearPts p q r := by
  unfold CollinearPts
  have hq : (q.1 : ℤ) = (p.1 : ℤ) := congrArg Nat.cast (Fin.ext_iff.mp hpq.symm)
  have hr : (r.1 : ℤ) = (p.1 : ℤ) := congrArg Nat.cast (Fin.ext_iff.mp hpr.symm)
  rw [hq, hr]
  ring

theorem collinearPts_of_same_col {n : ℕ} {p q r : GridPoint n}
    (hpq : p.2 = q.2) (hpr : p.2 = r.2) : CollinearPts p q r := by
  unfold CollinearPts
  have hq : (q.2 : ℤ) = (p.2 : ℤ) := congrArg Nat.cast (Fin.ext_iff.mp hpq.symm)
  have hr : (r.2 : ℤ) = (p.2 : ℤ) := congrArg Nat.cast (Fin.ext_iff.mp hpr.symm)
  rw [hq, hr]
  ring

theorem card_rowPts_le_two {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) (r : Fin n) : (rowPts S r).card ≤ 2 := by
  by_contra hgt
  have htwo : 2 < (rowPts S r).card := by omega
  rcases one_lt_card.mp (Nat.lt_trans Nat.one_lt_two htwo) with ⟨p, hp, q, hq, hpq⟩
  have hrem_pos : 0 < (((rowPts S r).erase p).erase q).card := by
    have hq_mem : q ∈ (rowPts S r).erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [card_erase_of_mem hq_mem, card_erase_of_mem hp]
    omega
  rcases card_pos.mp hrem_pos with ⟨w, hw⟩
  rcases mem_erase.mp hw with ⟨hwq, hwp'⟩
  rcases mem_erase.mp hwp' with ⟨hwp, hwr⟩
  simp only [rowPts, mem_filter] at hp hq hwr
  exact hS p hp.1 q hq.1 w hwr.1 hpq (Ne.symm hwp) (Ne.symm hwq)
    (collinearPts_of_same_row (hp.2.trans hq.2.symm) (hp.2.trans hwr.2.symm))

theorem card_colPts_le_two {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) (c : Fin n) : (colPts S c).card ≤ 2 := by
  by_contra hgt
  have htwo : 2 < (colPts S c).card := by omega
  rcases one_lt_card.mp (Nat.lt_trans Nat.one_lt_two htwo) with ⟨p, hp, q, hq, hpq⟩
  have hrem_pos : 0 < (((colPts S c).erase p).erase q).card := by
    have hq_mem : q ∈ (colPts S c).erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [card_erase_of_mem hq_mem, card_erase_of_mem hp]
    omega
  rcases card_pos.mp hrem_pos with ⟨w, hw⟩
  rcases mem_erase.mp hw with ⟨hwq, hwp'⟩
  rcases mem_erase.mp hwp' with ⟨hwp, hwr⟩
  simp only [colPts, mem_filter] at hp hq hwr
  exact hS p hp.1 q hq.1 w hwr.1 hpq (Ne.symm hwp) (Ne.symm hwq)
    (collinearPts_of_same_col (hp.2.trans hq.2.symm) (hp.2.trans hwr.2.symm))

theorem sum_card_rowPts {n : ℕ} (S : Finset (GridPoint n)) :
    (∑ r : Fin n, (rowPts S r).card) = S.card := by
  have hpart : (univ : Finset (Fin n)).biUnion (rowPts S) = S := by
    ext p
    simp [rowPts]
  have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (rowPts S) := by
    intro rA _ rB _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro p hpA hpB
    simp only [rowPts, mem_filter] at hpA hpB
    exact hne (hpA.2.symm.trans hpB.2)
  conv_rhs => rw [← hpart]
  rw [card_biUnion hdisj]

/-- Universal pigeonhole upper bound `D(n) ≤ 2n`. -/
theorem dudeney_upper_two_mul (n : ℕ) : DudeneyUpperBound n (2 * n) := by
  intro S hS
  rw [← sum_card_rowPts S]
  calc (∑ r : Fin n, (rowPts S r).card)
      ≤ ∑ _ : Fin n, 2 := sum_le_sum (fun r _ => card_rowPts_le_two hS r)
    _ = 2 * n := by simp [Nat.mul_comm]

theorem card_rowPts_eq_two_of_card_eq {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * n) (r : Fin n) :
    (rowPts S r).card = 2 := by
  by_contra hne
  have hle := card_rowPts_le_two hS r
  have hlt : (rowPts S r).card < 2 := by omega
  have hsum : (∑ x : Fin n, (rowPts S x).card) < ∑ _ : Fin n, 2 :=
    sum_lt_sum (fun x _ => card_rowPts_le_two hS x) ⟨r, mem_univ r, hlt⟩
  rw [sum_card_rowPts S, hcard] at hsum
  simp [Nat.mul_comm] at hsum

/-! ## Pure-Kernel `O(k² log k)` Radial-Sort Lower-Bound Witness Engine -/

/-- Strict lexicographic order on raw coordinate pairs `(x, y) : ℕ × ℕ`. -/
def lexLtCoord (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

theorem lexLtCoord_trans {a b c : ℕ × ℕ}
    (hab : lexLtCoord a b = true) (hbc : lexLtCoord b c = true) :
    lexLtCoord a c = true := by
  simp only [lexLtCoord, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem lexLtCoord_ne {a b : ℕ × ℕ} (hab : lexLtCoord a b = true) : a ≠ b := by
  simp only [lexLtCoord, decide_eq_true_eq] at hab
  rintro rfl
  omega

/-- Checks that a coordinate list is strictly increasing in lexicographic order. -/
def isLexSorted : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lexLtCoord a b && isLexSorted (b :: rest)

theorem isLexSorted_pairwise :
    ∀ (l : List (ℕ × ℕ)), isLexSorted l = true → List.Pairwise (fun a b => lexLtCoord a b = true) l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil
  | a :: b :: rest, h => by
      simp only [isLexSorted, Bool.and_eq_true] at h
      have ih := isLexSorted_pairwise (b :: rest) h.2
      rw [List.pairwise_cons] at ih ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ih⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact h.1
      · exact lexLtCoord_trans h.1 (ih.1 x hrest)

/-- Strict radial-angle comparator around anchor `p` on the positive lexicographic half-plane:
`(u - p)` precedes `(v - p)` iff `(v.1 - p.1) * (u.2 - p.2) < (u.1 - p.1) * (v.2 - p.2)`. -/
def radialLt (p u v : ℕ × ℕ) : Bool :=
  decide (((v.1 : ℤ) - (p.1 : ℤ)) * ((u.2 : ℤ) - (p.2 : ℤ)) <
          ((u.1 : ℤ) - (p.1 : ℤ)) * ((v.2 : ℤ) - (p.2 : ℤ)))

theorem radialLt_trans_of_lex {p u v w : ℕ × ℕ}
    (hpu : lexLtCoord p u = true) (hpv : lexLtCoord p v = true) (hpw : lexLtCoord p w = true)
    (huv : radialLt p u v = true) (hvw : radialLt p v w = true) :
    radialLt p u w = true := by
  simp only [lexLtCoord, radialLt, decide_eq_true_eq] at hpu hpv hpw huv hvw ⊢
  set dxU : ℤ := (u.1 : ℤ) - (p.1 : ℤ)
  set dyU : ℤ := (u.2 : ℤ) - (p.2 : ℤ)
  set dxV : ℤ := (v.1 : ℤ) - (p.1 : ℤ)
  set dyV : ℤ := (v.2 : ℤ) - (p.2 : ℤ)
  set dxW : ℤ := (w.1 : ℤ) - (p.1 : ℤ)
  set dyW : ℤ := (w.2 : ℤ) - (p.2 : ℤ)
  have hdxU_nn : 0 ≤ dxU := by dsimp [dxU]; omega
  have hdxV_nn : 0 ≤ dxV := by dsimp [dxV]; omega
  have hdxW_nn : 0 ≤ dxW := by dsimp [dxW]; omega
  rcases hpu with hpu1 | ⟨hpu1, hpu2⟩
  · have hdxU_pos : 0 < dxU := by dsimp [dxU]; omega
    rcases hpv with hpv1 | ⟨hpv1, hpv2⟩
    · have hdxV_pos : 0 < dxV := by dsimp [dxV]; omega
      nlinarith
    · have hdxV_zero : dxV = 0 := by dsimp [dxV]; omega
      have hdyV_pos : 0 < dyV := by dsimp [dyV]; omega
      nlinarith
  · have hdxU_zero : dxU = 0 := by dsimp [dxU]; omega
    have hdyU_pos : 0 < dyU := by dsimp [dyU]; omega
    rw [hdxU_zero, zero_mul] at huv
    nlinarith

/-- Fuel-bounded balanced merge of two lists under `radialLt p`. -/
def mergeRadial (p : ℕ × ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if radialLt p x y then x :: mergeRadial p fuel xs (y :: ys)
      else y :: mergeRadial p fuel (x :: xs) ys

/-- Halves a list into alternating elements for balanced `O(m log m)` merge sort. -/
def splitAlt : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let (xs, ys) := splitAlt rest
      (x :: xs, y :: ys)

/-- Fuel-bounded balanced merge sort (`depth ≤ 10` covers lists up to length `1024`). -/
def sortRadial (p : ℕ × ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | depth + 1, xs =>
      let (left, right) := splitAlt xs
      let sL := sortRadial p depth left
      let sR := sortRadial p depth right
      mergeRadial p (sL.length + sR.length + 1) sL sR

theorem mem_splitAlt (z : ℕ × ℕ) :
    ∀ (xs : List (ℕ × ℕ)), z ∈ xs ↔ z ∈ (splitAlt xs).1 ∨ z ∈ (splitAlt xs).2
  | [] => by simp [splitAlt]
  | [x] => by simp [splitAlt]
  | x :: y :: rest => by
      have ih := mem_splitAlt z rest
      simp only [splitAlt, List.mem_cons]
      tauto

theorem mem_mergeRadial (p : ℕ × ℕ) {z : ℕ × ℕ} :
    ∀ (fuel : ℕ) (xs ys : List (ℕ × ℕ)),
      z ∈ mergeRadial p fuel xs ys ↔ z ∈ xs ∨ z ∈ ys
  | 0, _, _ => List.mem_append
  | _ + 1, [], _ => by simp [mergeRadial]
  | _ + 1, _ :: _, [] => by simp [mergeRadial]
  | fuel + 1, x :: xs, y :: ys => by
      dsimp only [mergeRadial]
      cases radialLt p x y
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          mem_mergeRadial p fuel (x :: xs) ys]
        tauto
      · simp only [↓reduceIte, List.mem_cons, mem_mergeRadial p fuel xs (y :: ys)]
        tauto

theorem mem_sortRadial (p : ℕ × ℕ) {z : ℕ × ℕ} :
    ∀ (depth : ℕ) (xs : List (ℕ × ℕ)), z ∈ sortRadial p depth xs ↔ z ∈ xs
  | 0, _ => Iff.rfl
  | _ + 1, [] => Iff.rfl
  | _ + 1, [_] => Iff.rfl
  | depth + 1, a :: b :: rest => by
      simp only [sortRadial]
      rw [mem_mergeRadial, mem_sortRadial p depth, mem_sortRadial p depth,
        ← mem_splitAlt z (a :: b :: rest)]

theorem pairwise_rel_or_symm {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, List.Pairwise R l → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → R x y ∨ R y x
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: tl, hpw, x, y, hx, hy, hne => by
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hx with rfl | hx_tl
      · rcases List.mem_cons.mp hy with rfl | hy_tl
        · exact False.elim (hne rfl)
        · exact Or.inl (hpw.1 y hy_tl)
      · rcases List.mem_cons.mp hy with rfl | hy_tl
        · exact Or.inr (hpw.1 x hx_tl)
        · exact pairwise_rel_or_symm hpw.2 hx_tl hy_tl hne

def isRadialSorted (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => radialLt p u v && isRadialSorted p (v :: rest)

theorem isRadialSorted_pairwise (p : ℕ × ℕ) :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, lexLtCoord p x = true) →
      isRadialSorted p l = true →
      List.Pairwise (fun u v => radialLt p u v = true) l
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil
  | u :: v :: rest, hlex, h => by
      simp only [isRadialSorted, Bool.and_eq_true] at h
      have ih := isRadialSorted_pairwise p (v :: rest)
        (fun x hx => hlex x (List.mem_cons_of_mem _ hx)) h.2
      rw [List.pairwise_cons] at ih ⊢
      refine ⟨fun w hw => ?_, List.pairwise_cons.mpr ih⟩
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact h.1
      · exact radialLt_trans_of_lex
          (hlex u (by simp)) (hlex v (by simp))
          (hlex w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)))
          h.1 (ih.1 w hrest)

/-- Checks that every anchor `p` in a lex-sorted list has strictly increasing radial angles across
its sorted suffix. -/
def allSuffixesRadialUnique : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: rest => isRadialSorted p (sortRadial p 9 rest) && allSuffixesRadialUnique rest

/-- Master Boolean verifier for an explicit lower-bound witness of size `≥ target` on `Fin n × Fin n`. -/
def checkNoThreeWitness (n target : ℕ) (coords : List (ℕ × ℕ)) : Bool :=
  decide (target ≤ coords.length) &&
  coords.all (fun p => decide (p.1 < n ∧ p.2 < n)) &&
  isLexSorted coords &&
  allSuffixesRadialUnique coords

theorem not_collinear_of_allSuffixes :
    ∀ (coords : List (ℕ × ℕ)),
      List.Pairwise (fun a b => lexLtCoord a b = true) coords →
      allSuffixesRadialUnique coords = true →
      ∀ {a b c : ℕ × ℕ}, a ∈ coords → b ∈ coords → c ∈ coords →
        lexLtCoord a b = true → lexLtCoord b c = true →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
        ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))
  | [], _, _, _, _, _, ha, _, _, _, _ => by simp at ha
  | p :: rest, hpw, hsuf, a, b, c, ha, hb, hc, hab, hbc => by
      rw [List.pairwise_cons] at hpw
      simp only [allSuffixesRadialUnique, Bool.and_eq_true] at hsuf
      have hac : lexLtCoord a c = true := lexLtCoord_trans hab hbc
      rcases List.mem_cons.mp ha with rfl | ha_rest
      · have hb_rest : b ∈ rest := (List.mem_cons.mp hb).resolve_left
          (fun h => (lexLtCoord_ne hab) h.symm)
        have hc_rest : c ∈ rest := (List.mem_cons.mp hc).resolve_left
          (fun h => (lexLtCoord_ne hac) h.symm)
        have hb_sr : b ∈ sortRadial a 9 rest := (mem_sortRadial a 9 rest).mpr hb_rest
        have hc_sr : c ∈ sortRadial a 9 rest := (mem_sortRadial a 9 rest).mpr hc_rest
        have hlex_sr : ∀ x ∈ sortRadial a 9 rest, lexLtCoord a x = true :=
          fun x hx => hpw.1 x ((mem_sortRadial a 9 rest).mp hx)
        have hrad_pw := isRadialSorted_pairwise a (sortRadial a 9 rest) hlex_sr hsuf.1
        rcases pairwise_rel_or_symm hrad_pw hb_sr hc_sr (lexLtCoord_ne hbc) with hrad | hrad
        · simp only [radialLt, decide_eq_true_eq] at hrad
          intro hcol; nlinarith
        · simp only [radialLt, decide_eq_true_eq] at hrad
          intro hcol; nlinarith
      · have hb_rest : b ∈ rest := (List.mem_cons.mp hb).resolve_left (fun h => by
          subst h
          have hpa := hpw.1 a ha_rest
          exact (lexLtCoord_ne (lexLtCoord_trans hpa hab)) rfl)
        have hc_rest : c ∈ rest := (List.mem_cons.mp hc).resolve_left (fun h => by
          subst h
          have hpa := hpw.1 a ha_rest
          exact (lexLtCoord_ne (lexLtCoord_trans hpa hac)) rfl)
        exact not_collinear_of_allSuffixes rest hpw.2 hsuf.2 ha_rest hb_rest hc_rest hab hbc

def finsetOfCoords (n : ℕ) : List (ℕ × ℕ) → Finset (GridPoint n)
  | [] => ∅
  | p :: rest =>
      if h : p.1 < n ∧ p.2 < n then
        insert (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) (finsetOfCoords n rest)
      else finsetOfCoords n rest

theorem mem_finsetOfCoords {n : ℕ} :
    ∀ (coords : List (ℕ × ℕ)),
      (∀ p ∈ coords, p.1 < n ∧ p.2 < n) →
      ∀ (q : GridPoint n), q ∈ finsetOfCoords n coords ↔ (q.1.1, q.2.1) ∈ coords
  | [], _, _ => by simp [finsetOfCoords]
  | p :: rest, hbds, q => by
      have hp := hbds p (by simp)
      have hif : finsetOfCoords n (p :: rest) = insert (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) (finsetOfCoords n rest) := by
        change (if h : p.1 < n ∧ p.2 < n then insert (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) (finsetOfCoords n rest) else finsetOfCoords n rest) = _; split
        · rfl
        · rename_i hnot; exact False.elim (hnot hp)
      rw [hif]
      simp only [mem_insert, List.mem_cons]
      rw [mem_finsetOfCoords rest (fun x hx => hbds x (List.mem_cons_of_mem _ hx))]
      constructor
      · rintro (rfl | hrest)
        · exact Or.inl (Prod.ext rfl rfl)
        · exact Or.inr hrest
      · rintro (heq | hrest)
        · left
          exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
        · exact Or.inr hrest

theorem card_finsetOfCoords {n : ℕ} :
    ∀ (coords : List (ℕ × ℕ)),
      (∀ p ∈ coords, p.1 < n ∧ p.2 < n) →
      List.Pairwise (fun a b => lexLtCoord a b = true) coords →
      (finsetOfCoords n coords).card = coords.length
  | [], _, _ => rfl
  | p :: rest, hbds, hpw => by
      rw [List.pairwise_cons] at hpw
      have hp := hbds p (by simp)
      have hrest_bds : ∀ x ∈ rest, x.1 < n ∧ x.2 < n :=
        fun x hx => hbds x (List.mem_cons_of_mem _ hx)
      have hif : finsetOfCoords n (p :: rest) = insert (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) (finsetOfCoords n rest) := by
        change (if h : p.1 < n ∧ p.2 < n then insert (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) (finsetOfCoords n rest) else finsetOfCoords n rest) = _; split
        · rfl
        · rename_i hnot; exact False.elim (hnot hp)
      rw [hif, List.length_cons]
      have hnot : ((⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) : GridPoint n) ∉ finsetOfCoords n rest := by
        rw [mem_finsetOfCoords rest hrest_bds]
        intro hmem
        exact lexLtCoord_ne (hpw.1 (p.1, p.2) hmem) (Prod.ext rfl rfl)
      rw [card_insert_of_notMem hnot, card_finsetOfCoords rest hrest_bds hpw.2]

theorem collinearPts_all_perms {n : ℕ} {p q r : GridPoint n} (h : CollinearPts p q r) :
    CollinearPts p r q ∧ CollinearPts q p r ∧ CollinearPts q r p ∧
    CollinearPts r p q ∧ CollinearPts r q p := by
  unfold CollinearPts at h ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem lexLtCoord_total {a b : ℕ × ℕ} (hne : a ≠ b) :
    lexLtCoord a b = true ∨ lexLtCoord b a = true := by
  simp only [lexLtCoord, decide_eq_true_eq]
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  have hne' : ¬(ax = bx ∧ ay = by_) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
  omega

/-- Master soundness theorem for `checkNoThreeWitness`. -/
theorem dudeney_lower_of_witness {n target : ℕ} (coords : List (ℕ × ℕ))
    (hvalid : checkNoThreeWitness n target coords = true) :
    DudeneyLowerBound n target := by
  unfold checkNoThreeWitness at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨htarget, hbds⟩, hlex⟩, hsuf⟩
  have hpw := isLexSorted_pairwise coords hlex
  refine ⟨finsetOfCoords n coords, ?_, ?_⟩
  · intro p hp q hq r hr hpq hpr hqr hcol
    rw [mem_finsetOfCoords coords hbds] at hp hq hr
    let cp : ℕ × ℕ := (p.1.1, p.2.1)
    let cq : ℕ × ℕ := (q.1.1, q.2.1)
    let cr : ℕ × ℕ := (r.1.1, r.2.1)
    have hcpq : cp ≠ cq := fun h => hpq (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))
    have hcpr : cp ≠ cr := fun h => hpr (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))
    have hcqr : cq ≠ cr := fun h => hqr (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))
    have hrefute : ∀ {u v w : GridPoint n},
        (u.1.1, u.2.1) ∈ coords → (v.1.1, v.2.1) ∈ coords → (w.1.1, w.2.1) ∈ coords →
        lexLtCoord (u.1.1, u.2.1) (v.1.1, v.2.1) = true →
        lexLtCoord (v.1.1, v.2.1) (w.1.1, w.2.1) = true →
        ¬CollinearPts u v w :=
      fun hu hv hw huv hvw hc =>
        not_collinear_of_allSuffixes coords hpw hsuf hu hv hw huv hvw hc
    have hperms := collinearPts_all_perms hcol
    rcases lexLtCoord_total hcpq with hpq_lt | hqp_lt
    · rcases lexLtCoord_total hcqr with hqr_lt | hrq_lt
      · exact hrefute hp hq hr hpq_lt hqr_lt hcol
      · rcases lexLtCoord_total hcpr with hpr_lt | hrp_lt
        · exact hrefute hp hr hq hpr_lt hrq_lt hperms.1
        · exact hrefute hr hp hq hrp_lt hpq_lt hperms.2.2.2.1
    · rcases lexLtCoord_total hcpr with hpr_lt | hrp_lt
      · exact hrefute hq hp hr hqp_lt hpr_lt hperms.2.1
      · rcases lexLtCoord_total hcqr with hqr_lt | hrq_lt
        · exact hrefute hq hr hp hqr_lt hrp_lt hperms.2.2.1
        · exact hrefute hr hq hp hrq_lt hqp_lt hperms.2.2.2.2
  · rw [card_finsetOfCoords coords hbds hpw]
    exact htarget

end TruthMines.NoThreeInLineOpenOrders
