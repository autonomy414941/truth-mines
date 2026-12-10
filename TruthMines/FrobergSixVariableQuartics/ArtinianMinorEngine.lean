import TruthMines.FrobergSixVariableQuartics.GradedPolynomialHilbert
import TruthMines.FrobergSixVariableQuartics.MinorCertChecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Basic

/-!
# Artinian Monomial Quotient Engine, `GF(2)` Minor Soundness, and Zariski Openness for Six-Variable Quartics

This module bridges the dependency-free `GF(2)` binary-search-tree certificate checker
(`MinorCertChecker.lean`) with the graded Hilbert-function framework on `MvPolynomial (Fin 6) K`
(`GradedPolynomialHilbert.lean`):

1. **Monomial Complete-Intersection & High-Count Regimes (`0 ≤ r ≤ 6` and `r ≥ 126`)**:
   Proves over every field `K` that `(X_0^4, ..., X_{r-1}^4)` attains `frobergPredictedHilbert 6 4 r`
   for `0 ≤ r ≤ 6`, and spanning all `126` quartic monomials attains `frobergPredictedHilbert 6 4 r`
   for all `r ≥ 126`.
2. **Soundness of `verifyMinorCert` (`quotientHilbertFunc_le_of_verifyMinorCert`)**:
   Proves that `verifyMinorCert s j m forms bTree bst cTree = true` certifies an `m × m` integer
   Macaulay submatrix `N_ℤ` with `B · N_{ZMod 2} = 1`, hence odd integer determinant `det N_ℤ`,
   forcing `det N_K ≠ 0` over every field `K` with `CharZero K ∨ ringChar K = 2` and bounding
   `quotientHilbertFunc (artinianWitnessForms K forms s) j ≤ |A_j| - m`.
3. **One-Example-to-Principal-Zariski-Open Theorem (`zariski_open_froberg_of_witness`)**:
   Extracts nonsingular maximal minors via Schur-complement induction (`Matrix.det_fromBlocks₁₁`)
   to construct a nonzero universal determinant-product polynomial
   `P ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P ≠ 0`) on whose principal Zariski-open locus
   `{c | eval c P ≠ 0}` the Hilbert function equals `frobergPredictedHilbert 6 4 r` in all degrees.
-/

set_option autoImplicit false

namespace TruthMines.FrobergSixVariableQuartics

open MvPolynomial Module
open scoped BigOperators Matrix

/-! ## Section 1: `Mon6` Exponent Conversion and `RowBST` / `ColTree` Verification Soundness -/

/-- Function view `Fin 6 → ℕ` of a 6-tuple `m : Mon6`. -/
def mon6Fun (m : Mon6) : Fin 6 → ℕ
  | ⟨0, _⟩ => m.1
  | ⟨1, _⟩ => m.2.1
  | ⟨2, _⟩ => m.2.2.1
  | ⟨3, _⟩ => m.2.2.2.1
  | ⟨4, _⟩ => m.2.2.2.2.1
  | ⟨5, _⟩ => m.2.2.2.2.2

/-- Inverse conversion `(Fin 6 → ℕ) → Mon6`. -/
def funToMon6 (v : Fin 6 → ℕ) : Mon6 :=
  (v 0, v 1, v 2, v 3, v 4, v 5)

theorem funToMon6_mon6Fun (m : Mon6) : funToMon6 (mon6Fun m) = m := rfl

theorem mon6Fun_funToMon6 (v : Fin 6 → ℕ) : mon6Fun (funToMon6 v) = v := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso; omega

theorem mon6Fun_injective : Function.Injective mon6Fun := fun a b h => by
  rw [← funToMon6_mon6Fun a, ← funToMon6_mon6Fun b, h]

noncomputable def mon6ToFinsupp (m : Mon6) : Fin 6 →₀ ℕ :=
  (finsuppEquivFun 6).symm (mon6Fun m)

@[simp]
theorem mon6ToFinsupp_apply (m : Mon6) (k : Fin 6) :
    mon6ToFinsupp m k = mon6Fun m k := by
  change finsuppEquivFun 6 ((finsuppEquivFun 6).symm (mon6Fun m)) k = _
  rw [(finsuppEquivFun 6).apply_symm_apply]

theorem mon6ToFinsupp_injective : Function.Injective mon6ToFinsupp := fun _ _ h =>
  mon6Fun_injective ((finsuppEquivFun 6).symm.injective h)

theorem mon6ToFinsupp_add (a b : Mon6) :
    mon6ToFinsupp (addMon6 a b) = mon6ToFinsupp a + mon6ToFinsupp b := by
  ext k
  rw [Finsupp.coe_add, Pi.add_apply, mon6ToFinsupp_apply, mon6ToFinsupp_apply, mon6ToFinsupp_apply]
  rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso; omega

theorem degree_mon6ToFinsupp (m : Mon6) :
    (mon6ToFinsupp m).degree =
      m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 + m.2.2.2.2.1 + m.2.2.2.2.2 := by
  rw [Finsupp.degree_eq_sum]
  have h6 : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [h6]
  simp [mon6Fun]
  omega

theorem isHomogDeg_iff (j : ℕ) (m : Mon6) :
    isHomogDeg j m = true ↔ (mon6ToFinsupp m).degree = j := by
  simp only [isHomogDeg, beq_iff_eq, degree_mon6ToFinsupp]

theorem isArtinianDeg_iff (j : ℕ) (m : Mon6) :
    isArtinianDeg j m = true ↔
      (mon6ToFinsupp m).degree = j ∧ ∀ k : Fin 6, mon6ToFinsupp m k ≤ 3 := by
  unfold isArtinianDeg
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [degree_mon6ToFinsupp]
  constructor
  · intro h
    refine ⟨h.2, fun k => ?_⟩
    rw [mon6ToFinsupp_apply]
    rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    · exact h.1.1.1.1.1.1
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exfalso; omega
  · rintro ⟨hsum, hall⟩
    exact ⟨⟨⟨⟨⟨⟨hall 0, hall 1⟩, hall 2⟩, hall 3⟩, hall 4⟩, hall 5⟩, hsum⟩

/-! ### Lexicographic `cmpMon6` Properties and `RowBST` Lookup Soundness -/

private theorem nat_compare_self (x : ℕ) : compare x x = .eq :=
  Nat.compare_eq_eq.mpr rfl

theorem cmpMon6_eq_eq (a b : Mon6) : cmpMon6 a b = .eq ↔ a = b := by
  unfold cmpMon6
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  by_cases h0 : a0 = b0
  · subst h0; rw [nat_compare_self]
    by_cases h1 : a1 = b1
    · subst h1; rw [nat_compare_self]
      by_cases h2 : a2 = b2
      · subst h2; rw [nat_compare_self]
        by_cases h3 : a3 = b3
        · subst h3; rw [nat_compare_self]
          by_cases h4 : a4 = b4
          · subst h4; rw [nat_compare_self]
            simp
          · rcases lt_or_gt_of_ne h4 with hlt | hgt
            · simp [Nat.compare_eq_lt.mpr hlt, h4]
            · simp [Nat.compare_eq_gt.mpr hgt, h4]
        · rcases lt_or_gt_of_ne h3 with hlt | hgt
          · simp [Nat.compare_eq_lt.mpr hlt, h3]
          · simp [Nat.compare_eq_gt.mpr hgt, h3]
      · rcases lt_or_gt_of_ne h2 with hlt | hgt
        · simp [Nat.compare_eq_lt.mpr hlt, h2]
        · simp [Nat.compare_eq_gt.mpr hgt, h2]
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · simp [Nat.compare_eq_lt.mpr hlt, h1]
      · simp [Nat.compare_eq_gt.mpr hgt, h1]
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · simp [Nat.compare_eq_lt.mpr hlt, h0]
    · simp [Nat.compare_eq_gt.mpr hgt, h0]

/-- Strict lexicographic `<` predicate matching `cmpMon6 a b = .lt`. -/
def mon6Lt (a b : Mon6) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ (a.2.2.2.1 < b.2.2.2.1 ∨
        (a.2.2.2.1 = b.2.2.2.1 ∧ (a.2.2.2.2.1 < b.2.2.2.2.1 ∨
          (a.2.2.2.2.1 = b.2.2.2.2.1 ∧ a.2.2.2.2.2 < b.2.2.2.2.2)))))))))

theorem cmpMon6_eq_lt_iff (a b : Mon6) : cmpMon6 a b = .lt ↔ mon6Lt a b := by
  unfold cmpMon6 mon6Lt
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases lt_trichotomy a0 b0 with h0 | rfl | h0
  · simp [Nat.compare_eq_lt.mpr h0, h0]
  · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
    rcases lt_trichotomy a1 b1 with h1 | rfl | h1
    · simp [Nat.compare_eq_lt.mpr h1, h1]
    · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
      rcases lt_trichotomy a2 b2 with h2 | rfl | h2
      · simp [Nat.compare_eq_lt.mpr h2, h2]
      · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
        rcases lt_trichotomy a3 b3 with h3 | rfl | h3
        · simp [Nat.compare_eq_lt.mpr h3, h3]
        · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
          rcases lt_trichotomy a4 b4 with h4 | rfl | h4
          · simp [Nat.compare_eq_lt.mpr h4, h4]
          · rw [nat_compare_self]; simp [Nat.compare_eq_lt]
          · simp [Nat.compare_eq_gt.mpr h4, asymm h4, ne_of_gt h4]
        · simp [Nat.compare_eq_gt.mpr h3, asymm h3, ne_of_gt h3]
      · simp [Nat.compare_eq_gt.mpr h2, asymm h2, ne_of_gt h2]
    · simp [Nat.compare_eq_gt.mpr h1, asymm h1, ne_of_gt h1]
  · simp [Nat.compare_eq_gt.mpr h0, asymm h0, ne_of_gt h0]

theorem cmpMon6_eq_gt_iff (a b : Mon6) : cmpMon6 a b = .gt ↔ mon6Lt b a := by
  unfold cmpMon6 mon6Lt
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases lt_trichotomy a0 b0 with h0 | rfl | h0
  · simp [Nat.compare_eq_lt.mpr h0, asymm h0, ne_of_gt h0]
  · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
    rcases lt_trichotomy a1 b1 with h1 | rfl | h1
    · simp [Nat.compare_eq_lt.mpr h1, asymm h1, ne_of_gt h1]
    · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
      rcases lt_trichotomy a2 b2 with h2 | rfl | h2
      · simp [Nat.compare_eq_lt.mpr h2, asymm h2, ne_of_gt h2]
      · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
        rcases lt_trichotomy a3 b3 with h3 | rfl | h3
        · simp [Nat.compare_eq_lt.mpr h3, asymm h3, ne_of_gt h3]
        · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
          rcases lt_trichotomy a4 b4 with h4 | rfl | h4
          · simp [Nat.compare_eq_lt.mpr h4, asymm h4, ne_of_gt h4]
          · rw [nat_compare_self]; simp [Nat.compare_eq_gt]
          · simp [Nat.compare_eq_gt.mpr h4, h4]
        · simp [Nat.compare_eq_gt.mpr h3, h3]
      · simp [Nat.compare_eq_gt.mpr h2, h2]
    · simp [Nat.compare_eq_gt.mpr h1, h1]
  · simp [Nat.compare_eq_gt.mpr h0, h0]

theorem mon6Lt_trans {a b c : Mon6} (hab : mon6Lt a b) (hbc : mon6Lt b c) : mon6Lt a c := by
  unfold mon6Lt at hab hbc ⊢
  omega

/-- Extracts the pivot monomial stored at index `i` in `RowBST`. -/
def RowBST.atIdx : RowBST → ℕ → Mon6
  | .empty, _ => (0, 0, 0, 0, 0, 0)
  | .branch mon idx l r, i =>
    if i = idx then mon else if i < idx then l.atIdx i else r.atIdx i

private def optUpperOk (m : Mon6) : Option Mon6 → Prop
  | none => True
  | some u => mon6Lt m u

private def optLowerOk (m : Mon6) : Option Mon6 → Prop
  | none => True
  | some w => mon6Lt w m

theorem RowBST.validRange_spec (t : RowBST) (j lo hi : ℕ) (upper lower : Option Mon6)
    (hv : t.validRange j lo hi upper lower = true) :
    lo ≤ hi ∧
    (∀ i, lo ≤ i → i < hi →
      isArtinianDeg j (t.atIdx i) = true ∧
      optUpperOk (t.atIdx i) upper ∧
      optLowerOk (t.atIdx i) lower ∧
      t.find? (t.atIdx i) = some i) ∧
    (∀ k idx, t.find? k = some idx → lo ≤ idx ∧ idx < hi ∧ t.atIdx idx = k) := by
  induction t generalizing lo hi upper lower with
  | empty =>
    simp only [RowBST.validRange, beq_iff_eq] at hv
    subst hv
    refine ⟨le_refl lo, fun i h1 h2 => (Nat.not_lt.mpr h1 h2).elim, fun k idx h => ?_⟩
    simp [RowBST.find?] at h
  | branch mon idx l r ihl ihr =>
    simp only [RowBST.validRange, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hart⟩, hup⟩, hlow⟩, hl⟩, hr⟩
    have hup_mon : optUpperOk mon upper := by
      cases upper with
      | none => trivial
      | some u =>
        simp only [beq_iff_eq] at hup
        exact (cmpMon6_eq_lt_iff mon u).mp hup
    have hlow_mon : optLowerOk mon lower := by
      cases lower with
      | none => trivial
      | some w =>
        simp only [beq_iff_eq] at hlow
        exact (cmpMon6_eq_lt_iff w mon).mp hlow
    obtain ⟨_, hl_at, hl_find⟩ := ihl lo idx upper (some mon) hl
    obtain ⟨_, hr_at, hr_find⟩ := ihr (idx + 1) hi (some mon) lower hr
    refine ⟨by omega, fun i h1 h2 => ?_, fun k q hfind => ?_⟩
    · by_cases hi_eq : i = idx
      · subst hi_eq
        simp only [RowBST.atIdx, ↓reduceIte, hart, hup_mon, hlow_mon, true_and]
        unfold RowBST.find?
        rw [(cmpMon6_eq_eq mon mon).mpr rfl]
      · by_cases hi_lt : i < idx
        · have hne : i ≠ idx := ne_of_lt hi_lt
          simp only [RowBST.atIdx, hne, ↓reduceIte, hi_lt]
          obtain ⟨ha_i, hup_i, hlow_i, hfind_i⟩ := hl_at i h1 hi_lt
          have hgt_i : cmpMon6 (l.atIdx i) mon = .gt :=
            (cmpMon6_eq_gt_iff _ _).mpr hlow_i
          have hlow_trans : optLowerOk (l.atIdx i) lower := by
            cases lower with
            | none => trivial
            | some w => exact mon6Lt_trans hlow_mon hlow_i
          refine ⟨ha_i, hup_i, hlow_trans, ?_⟩
          unfold RowBST.find?
          rw [hgt_i]
          exact hfind_i
        · have hgt_idx : idx + 1 ≤ i := by omega
          have hne : i ≠ idx := by omega
          simp only [RowBST.atIdx, hne, ↓reduceIte, hi_lt]
          obtain ⟨ha_i, hup_i, hlow_i, hfind_i⟩ := hr_at i hgt_idx h2
          have hlt_i : cmpMon6 (r.atIdx i) mon = .lt :=
            (cmpMon6_eq_lt_iff _ _).mpr hup_i
          have hup_trans : optUpperOk (r.atIdx i) upper := by
            cases upper with
            | none => trivial
            | some u => exact mon6Lt_trans hup_i hup_mon
          refine ⟨ha_i, hup_trans, hlow_i, ?_⟩
          unfold RowBST.find?
          rw [hlt_i]
          exact hfind_i
    · unfold RowBST.find? at hfind
      cases hcmp : cmpMon6 k mon with
      | eq =>
        rw [hcmp] at hfind
        simp only [Option.some.injEq] at hfind
        subst hfind
        have hkm : k = mon := (cmpMon6_eq_eq k mon).mp hcmp
        subst hkm
        simp [RowBST.atIdx, hlo, hhi]
      | gt =>
        rw [hcmp] at hfind
        obtain ⟨hq1, hq2, hqk⟩ := hl_find k q hfind
        have hne : q ≠ idx := ne_of_lt hq2
        exact ⟨hq1, lt_trans hq2 hhi, by simp [RowBST.atIdx, hne, hq2, hqk]⟩
      | lt =>
        rw [hcmp] at hfind
        obtain ⟨hq1, hq2, hqk⟩ := hr_find k q hfind
        have hne : q ≠ idx := by omega
        have hnotlt : ¬ q < idx := by omega
        exact ⟨by omega, hq2, by simp [RowBST.atIdx, hne, hnotlt, hqk]⟩

theorem BTree.all_getD {α : Type} (p : α → Bool) (dflt : α) (hdflt : p dflt = true)
    (t : BTree α) (hall : t.all p = true) (idx : ℕ) :
    p (t.getD dflt idx) = true := by
  induction t generalizing idx with
  | empty => simpa [BTree.getD] using hdflt
  | leaf v =>
    simp only [BTree.all] at hall
    unfold BTree.getD
    split_ifs
    · exact hall
    · exact hdflt
  | node leftSz l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at hall
    unfold BTree.getD
    split_ifs
    · exact ihl hall.1 idx
    · exact ihr hall.2 (idx - leftSz)

/-- Flattens a `ColTree` into its in-order list of `(formIdx, multMon)` pairs. -/
def ColTree.toList : ColTree → List (ℕ × Mon6)
  | .leaf fIdx u _ _ => [(fIdx, u)]
  | .node l r => l.toList ++ r.toList

theorem verifyColTree_spec (s jSub : ℕ) (forms : BTree (List Mon6))
    (bTree : BTree ℕ) (bst : RowBST) (cTree : ColTree)
    (colIdx endIdx endPow2 : ℕ)
    (hv : verifyColTree s jSub forms bTree bst colIdx (2 ^ colIdx) cTree =
      some (endIdx, endPow2)) :
    endIdx = colIdx + cTree.toList.length ∧
    endPow2 = 2 ^ endIdx ∧
    ∀ (p : ℕ) (hp : p < cTree.toList.length),
      let pair := cTree.toList[p]'hp
      pair.1 < s ∧
      isHomogDeg jSub pair.2 = true ∧
      xorFormTerms bTree bst pair.2 (forms.getD [] pair.1) 0 = 2 ^ (colIdx + p) := by
  induction cTree generalizing colIdx endIdx endPow2 with
  | leaf fIdx u expIdx expPow2 =>
    unfold verifyColTree at hv
    by_cases hcond :
        (colIdx == expIdx && 2 ^ colIdx == expPow2 && decide (fIdx < s) && isHomogDeg jSub u) = true
    · change (if (colIdx == expIdx && 2 ^ colIdx == expPow2 && decide (fIdx < s) &&
          isHomogDeg jSub u) = true then _ else _) = _ at hv
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hv
      by_cases hxor : (xorFormTerms bTree bst u (forms.getD [] fIdx) 0 == expPow2) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxor)] at hv
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond hxor
        rcases hcond with ⟨⟨⟨hidx, hpow⟩, hflt⟩, hdeg⟩
        subst hidx
        subst hpow
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        refine ⟨rfl, by rw [pow_succ'], fun p hp => ?_⟩
        simp only [ColTree.toList, List.length_singleton] at hp
        have hp0 : p = 0 := by omega
        subst hp0
        simpa [ColTree.toList] using ⟨hflt, hdeg, hxor⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxor)] at hv
        simp at hv
    · change (if (colIdx == expIdx && 2 ^ colIdx == expPow2 && decide (fIdx < s) &&
          isHomogDeg jSub u) = true then _ else _) = _ at hv
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hv
      simp at hv
  | node l r ihl ihr =>
    unfold verifyColTree at hv
    cases hvl : verifyColTree s jSub forms bTree bst colIdx (2 ^ colIdx) l with
    | none => rw [hvl] at hv; simp at hv
    | some mid =>
      rw [hvl] at hv
      rcases mid with ⟨midIdx, midPow2⟩
      obtain ⟨hmid_len, hmid_pow, hl_spec⟩ := ihl colIdx midIdx midPow2 hvl
      rw [hmid_pow] at hv
      obtain ⟨hend_len, hend_pow, hr_spec⟩ := ihr midIdx endIdx endPow2 hv
      simp only [ColTree.toList, List.length_append]
      refine ⟨by omega, hend_pow, fun p hp => ?_⟩
      by_cases hpl : p < l.toList.length
      · simp only [List.getElem_append_left hpl]
        exact hl_spec p hpl
      · have hge : l.toList.length ≤ p := Nat.not_lt.mp hpl
        have hpr : p - l.toList.length < r.toList.length := by omega
        simp only [List.getElem_append_right hge]
        have hspec := hr_spec (p - l.toList.length) hpr
        have hidx : midIdx + (p - l.toList.length) = colIdx + p := by omega
        rwa [hidx] at hspec

/-! ## Section 2: Partial Artinian Projections, `0 ≤ r ≤ 6` Attainment, and `r ≥ 126` Span -/

noncomputable section

/-- Degree-`j` exponent tuples with `d k ≤ 3` on the first `r` variables. -/
def partialArtinianExponents6 (r j : ℕ) : Finset (Fin 6 →₀ ℕ) :=
  (homogExponents6 j).filter fun d => ∀ k : Fin 6, k.1 < r → d k ≤ 3

theorem mem_partialArtinianExponents6 {r j : ℕ} (d : Fin 6 →₀ ℕ) :
    d ∈ partialArtinianExponents6 r j ↔
      d.degree = j ∧ ∀ k : Fin 6, k.1 < r → d k ≤ 3 := by
  simp [partialArtinianExponents6, mem_homogExponents6]

/-- Monomial regular sequence `(X_0^4, ..., X_{r-1}^4)` for `r ≤ 6`. -/
def pureFourthForms (K : Type*) [Field K] (r : ℕ) (hr : r ≤ 6) :
    Fin r → MvPolynomial (Fin 6) K :=
  fun i => (MvPolynomial.X (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin 6)) ^ 4

theorem pureFourthForms_isHomogeneous (K : Type*) [Field K] (r : ℕ) (hr : r ≤ 6) :
    ∀ i, (pureFourthForms K r hr i).IsHomogeneous 4 :=
  fun i => MvPolynomial.isHomogeneous_X_pow (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin 6) 4

/-- Coefficient restriction `HomogSpace K j →ₗ[K] (partialArtinianExponents6 r j → K)`. -/
def partialArtinianProj (K : Type*) [Field K] (r j : ℕ) :
    HomogSpace K j →ₗ[K] (↥(partialArtinianExponents6 r j) → K) where
  toFun p d := (p : MvPolynomial (Fin 6) K).coeff d.1
  map_add' p₁ p₂ := by
    funext d
    exact map_add (MvPolynomial.coeffAddMonoidHom d.1)
      (p₁ : MvPolynomial (Fin 6) K) (p₂ : MvPolynomial (Fin 6) K)
  map_smul' c p := by funext d; simp

theorem partialArtinianProj_surjective (K : Type*) [Field K] (r j : ℕ) :
    Function.Surjective (partialArtinianProj K r j) := by
  intro f
  let poly : MvPolynomial (Fin 6) K :=
    ∑ d ∈ (partialArtinianExponents6 r j).attach, MvPolynomial.monomial d.1 (f d)
  have hpoly : poly ∈ MvPolynomial.homogeneousSubmodule (Fin 6) K j := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d _ => ?_
    have hd := (mem_partialArtinianExponents6 d.1).mp d.2
    exact MvPolynomial.isHomogeneous_monomial (f d) hd.1
  refine ⟨⟨poly, hpoly⟩, ?_⟩
  funext d₀
  change poly.coeff d₀.1 = f d₀
  dsimp only [poly]
  rw [MvPolynomial.coeff_sum]
  have hite : ∀ d ∈ (partialArtinianExponents6 r j).attach,
      (MvPolynomial.monomial d.1 (f d)).coeff d₀.1 = if d = d₀ then f d₀ else 0 := by
    intro d _
    rw [MvPolynomial.coeff_monomial]
    by_cases hd : d = d₀
    · subst hd; simp
    · have hne : d.1 ≠ d₀.1 := fun h => hd (Subtype.ext h)
      simp [hd, hne]
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ d₀]
  have hmem : d₀ ∈ (partialArtinianExponents6 r j).attach := Finset.mem_attach _ d₀
  exact ite_eq_left_of_eq_true _ _ (eq_true hmem)

theorem ker_partialArtinianProj_eq (K : Type*) [Field K] {r : ℕ} (hr : r ≤ 6) (j : ℕ) :
    LinearMap.ker (partialArtinianProj K r j) =
      idealHomogSubmodule (pureFourthForms K r hr) j := by
  ext p
  simp only [LinearMap.mem_ker, mem_idealHomogSubmodule]
  constructor
  · intro hker
    have hp_hom : (p : MvPolynomial (Fin 6) K).IsHomogeneous j := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
    refine Ideal.sum_mem _ fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    by_cases hpart : d ∈ partialArtinianExponents6 r j
    · have hzero : (p : MvPolynomial (Fin 6) K).coeff d = 0 :=
        congrFun hker ⟨d, hpart⟩
      rw [hzero, map_zero]
      exact Ideal.zero_mem _
    · rw [mem_partialArtinianExponents6] at hpart
      have hex : ∃ k : Fin 6, k.1 < r ∧ 4 ≤ d k := by
        by_contra hno
        apply hpart
        refine ⟨hd.2, fun k hkr => ?_⟩
        by_contra hgt
        exact hno ⟨k, hkr, by omega⟩
      rcases hex with ⟨k, hkr, hdk⟩
      let d' : Fin 6 →₀ ℕ := d - Finsupp.single k 4
      have hd'_add : Finsupp.single k 4 + d' = d := by
        ext i
        simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hik : k = i
        · subst hik; simp; omega
        · simp [hik]
      have hfac : MvPolynomial.monomial d ((p : MvPolynomial (Fin 6) K).coeff d) =
          MvPolynomial.monomial d' ((p : MvPolynomial (Fin 6) K).coeff d) *
            pureFourthForms K r hr ⟨k.1, hkr⟩ := by
        have hk_eq : (⟨k.1, lt_of_lt_of_le hkr hr⟩ : Fin 6) = k := Fin.ext rfl
        simp only [pureFourthForms, hk_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, add_comm d' (Finsupp.single k 4), hd'_add]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨k.1, hkr⟩, rfl⟩)
  · intro hp
    rw [Ideal.mem_span_range_iff_exists_fun] at hp
    rcases hp with ⟨c, hc⟩
    funext d
    change (p : MvPolynomial (Fin 6) K).coeff d.1 = 0
    rw [← hc, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    let ki : Fin 6 := ⟨i.1, lt_of_lt_of_le i.2 hr⟩
    have hd_le : d.1 ki ≤ 3 := ((mem_partialArtinianExponents6 d.1).mp d.2).2 ki i.2
    rw [mul_comm (c i)]
    change ((MvPolynomial.X ki ^ 4) * c i).coeff d.1 = 0
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬ Finsupp.single ki 4 ≤ d.1 := fun hle => by
      have := hle ki
      simp at this
      omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

theorem finrank_ker_partialArtinianProj (K : Type*) [Field K] (r j : ℕ) :
    Module.finrank K (LinearMap.ker (partialArtinianProj K r j)) +
      (partialArtinianExponents6 r j).card = Nat.choose (j + 5) 5 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (partialArtinianProj K r j)
  have hsurj : LinearMap.range (partialArtinianProj K r j) = ⊤ :=
    LinearMap.range_eq_top.mpr (partialArtinianProj_surjective K r j)
  rw [hsurj, finrank_top, Module.finrank_pi, finrank_homogSpace] at hrn
  simp only [Fintype.card_coe] at hrn
  omega

theorem quotientHilbertFunc_pureFourthForms (K : Type*) [Field K] {r : ℕ} (hr : r ≤ 6) (j : ℕ) :
    quotientHilbertFunc (pureFourthForms K r hr) j = (partialArtinianExponents6 r j).card := by
  have h1 := quotientHilbertFunc_add_finrank (pureFourthForms K r hr) j
  have h2 := finrank_ker_partialArtinianProj K r j
  rw [ker_partialArtinianProj_eq K hr j] at h2
  omega

private theorem frobergUntruncatedCoeff_succ_r (r j : ℕ) :
    frobergUntruncatedCoeff 6 4 (r + 1) j =
      frobergUntruncatedCoeff 6 4 r j -
        if 4 ≤ j then frobergUntruncatedCoeff 6 4 r (j - 4) else 0 := by
  by_cases hj : j < 4
  · have hnot : ¬ 4 ≤ j := by omega
    have hdiv : j / 4 = 0 := Nat.div_eq_of_lt hj
    simp [frobergUntruncatedCoeff, hdiv, hnot]
  · have hj4 : 4 ≤ j := Nat.not_lt.mp hj
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj4)]
    unfold frobergUntruncatedCoeff
    dsimp only [Nat.reduceSub]
    have hdiv : j / 4 = (j - 4) / 4 + 1 := by omega
    rw [hdiv]
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => enter [1]; rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, one_mul, Nat.zero_mul, Nat.sub_zero]
    have hcombine :
        (∑ k ∈ Finset.range ((j - 4) / 4 + 1),
          (-1 : ℤ) ^ (k + 1) * (Nat.choose (r + 1) (k + 1) : ℤ) *
            (Nat.choose (j - (k + 1) * 4 + 5) 5 : ℤ)) =
        (∑ k ∈ Finset.range ((j - 4) / 4 + 1),
          (-1 : ℤ) ^ (k + 1) * (Nat.choose r (k + 1) : ℤ) *
            (Nat.choose (j - (k + 1) * 4 + 5) 5 : ℤ)) -
        (∑ k ∈ Finset.range ((j - 4) / 4 + 1),
          (-1 : ℤ) ^ k * (Nat.choose r k : ℤ) *
            (Nat.choose (j - 4 - k * 4 + 5) 5 : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : j - (k + 1) * 4 = j - 4 - k * 4 := by omega
      rw [hsub, Nat.choose_succ_succ r k, pow_succ]
      push_cast
      ring
    rw [hcombine]
    ring

theorem card_partialArtinianExponents6_eq_froberg {r : ℕ} (hr : r ≤ 6) (j : ℕ) :
    ((partialArtinianExponents6 r j).card : ℤ) = frobergUntruncatedCoeff 6 4 r j := by
  induction r generalizing j with
  | zero =>
    have heq : partialArtinianExponents6 0 j = homogExponents6 j := by
      ext d
      simp [partialArtinianExponents6]
    rw [heq, card_homogExponents6]
    unfold frobergUntruncatedCoeff
    rw [Finset.sum_range_succ']
    have htail :
        (∑ k ∈ Finset.range (j / 4),
          (-1 : ℤ) ^ (k + 1) * (Nat.choose 0 (k + 1) : ℤ) *
            (Nat.choose (j - (k + 1) * 4 + 5) 5 : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [htail]
    simp
  | succ r ih =>
    have hr_lt : r < 6 := by omega
    let kr : Fin 6 := ⟨r, hr_lt⟩
    have hsplit :
        (partialArtinianExponents6 r j).card =
          (partialArtinianExponents6 (r + 1) j).card +
            ((partialArtinianExponents6 r j).filter (fun d => 4 ≤ d kr)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext d
        simp only [Finset.mem_union, Finset.mem_filter, mem_partialArtinianExponents6]
        constructor
        · intro hd
          by_cases hle : d kr ≤ 3
          · left
            refine ⟨hd.1, fun k hk => ?_⟩
            by_cases hkr : k.1 < r
            · exact hd.2 k hkr
            · have hkeq : k = kr := Fin.ext (by change k.1 = r; omega)
              rwa [hkeq]
          · right
            exact ⟨hd, by omega⟩
        · rintro (hd | ⟨hd, _⟩)
          · exact ⟨hd.1, fun k hk => hd.2 k (by omega)⟩
          · exact hd
      · rw [Finset.disjoint_left]
        intro d h1 h2
        simp only [Finset.mem_filter, mem_partialArtinianExponents6] at h1 h2
        have hle := h1.2 kr (Nat.lt_succ_self r)
        omega
    have hshift :
        ((partialArtinianExponents6 r j).filter (fun d => 4 ≤ d kr)).card =
          if 4 ≤ j then (partialArtinianExponents6 r (j - 4)).card else 0 := by
      split_ifs with hj4
      · symm
        refine Finset.card_bij (fun d _ => d + Finsupp.single kr 4)
          (fun d hd => ?_) (fun d₁ _ d₂ _ h => add_right_cancel h) (fun d hd => ?_)
        · simp only [Finset.mem_filter, mem_partialArtinianExponents6] at hd ⊢
          refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
          · rw [map_add, hd.1, Finsupp.degree_single]
            omega
          · have hne : kr ≠ k := fun h => by
              have : r = k.1 := congrArg Fin.val h
              omega
            simp [hne, hd.2 k hk]
          · simp
        · simp only [Finset.mem_filter, mem_partialArtinianExponents6] at hd
          let d' : Fin 6 →₀ ℕ := d - Finsupp.single kr 4
          have hd'_add : d' + Finsupp.single kr 4 = d := by
            ext i
            simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hik : kr = i
            · subst hik; simp; have := hd.2; omega
            · simp [hik]
          refine ⟨d', ?_, hd'_add⟩
          rw [mem_partialArtinianExponents6]
          refine ⟨?_, fun k hk => ?_⟩
          · have hdeg := congrArg Finsupp.degree hd'_add
            rw [map_add, Finsupp.degree_single, hd.1.1] at hdeg
            omega
          · have hne : kr ≠ k := fun h => by
              have : r = k.1 := congrArg Fin.val h
              omega
            simp [d', hne, hd.1.2 k hk]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d hd
        rw [mem_partialArtinianExponents6] at hd
        have hle : d kr ≤ d.degree := Finsupp.le_degree kr d
        omega
    rw [hshift] at hsplit
    rw [frobergUntruncatedCoeff_succ_r r j, ← ih (by omega) j]
    split_ifs with hj4
    · rw [← ih (by omega) (j - 4)]
      have hsplitZ :
          ((partialArtinianExponents6 r j).card : ℤ) =
            ((partialArtinianExponents6 (r + 1) j).card : ℤ) +
              ((partialArtinianExponents6 r (j - 4)).card : ℤ) := by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj4)] at hsplit
        exact_mod_cast hsplit
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj4), add_zero] at hsplit
      rw [hsplit, sub_zero]

private def checkArtinianPosUpTo18 : Bool :=
  (List.range 19).all fun j => decide (0 < frobergUntruncatedCoeff 6 4 6 j)

private theorem checkArtinianPosUpTo18_ok : checkArtinianPosUpTo18 = true := by decide

theorem card_partialArtinianExponents6_eq_predicted {r : ℕ} (hr : r ≤ 6) (j : ℕ) :
    (partialArtinianExponents6 r j).card = frobergPredictedHilbert 6 4 r j := by
  by_cases hr5 : r ≤ 5
  · have hpos : ∀ m : ℕ, 0 < frobergUntruncatedCoeff 6 4 r m := by
      intro m
      rw [← card_partialArtinianExponents6_eq_froberg hr m]
      have hmem : Finsupp.single (5 : Fin 6) m ∈ partialArtinianExponents6 r m := by
        rw [mem_partialArtinianExponents6]
        refine ⟨by simp, fun k hk => ?_⟩
        have hne : (5 : Fin 6) ≠ k := fun h => by
          have : 5 = k.1 := congrArg Fin.val h
          omega
        simp [hne]
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    unfold frobergPredictedHilbert
    have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m := fun m _ => hpos m
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ← card_partialArtinianExponents6_eq_froberg hr j]
    simp
  · have hr6 : r = 6 := by omega
    subst hr6
    by_cases hj18 : j ≤ 18
    · have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 6 m := by
        intro m hm
        have hmem : m ∈ List.range 19 := List.mem_range.mpr (by omega)
        exact of_decide_eq_true ((List.all_eq_true.mp checkArtinianPosUpTo18_ok) m hmem)
      unfold frobergPredictedHilbert
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall),
        ← card_partialArtinianExponents6_eq_froberg (le_refl 6) j]
      simp
    · have hempty : partialArtinianExponents6 6 j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        rw [mem_partialArtinianExponents6, Finsupp.degree_eq_sum] at hd
        have hle18 : ∑ k : Fin 6, d k ≤ ∑ _k : Fin 6, 3 :=
          Finset.sum_le_sum fun k _ => hd.2 k k.isLt
        simp at hle18
        omega
      have hc19 : frobergUntruncatedCoeff 6 4 6 19 ≤ 0 := by decide
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 6 m) := fun hall => by
        have := hall 19 (by omega)
        omega
      rw [hempty, Finset.card_empty]
      unfold frobergPredictedHilbert
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- **Complete-Intersection Attainment (`0 ≤ r ≤ 6`)**: over any field `K` of arbitrary
characteristic, `(X_0^4, ..., X_{r-1}^4)` attains `frobergPredictedHilbert 6 4 r` in every degree. -/
theorem exists_quartic_witness_of_le_six (K : Type*) [Field K] {r : ℕ} (hr : r ≤ 6) :
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 4 r j :=
  ⟨pureFourthForms K r hr, pureFourthForms_isHomogeneous K r hr, fun j => by
    rw [quotientHilbertFunc_pureFourthForms K hr j, card_partialArtinianExponents6_eq_predicted hr j]⟩

/-- **High-Count Full-Span Attainment (`r ≥ 126`)**: over any field `K` of arbitrary
characteristic, enumerating all `126` quartic monomials (padded with `0`) attains
`frobergPredictedHilbert 6 4 r` in every degree. -/
theorem exists_quartic_witness_of_ge_126 (K : Type*) [Field K] {r : ℕ} (hr : 126 ≤ r) :
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 4 r j := by
  have hcard : Fintype.card {d : Fin 6 →₀ ℕ | d.degree = 4} = 126 := by
    rw [card_degSet6]
    decide
  let e := (Fintype.equivFin {d : Fin 6 →₀ ℕ | d.degree = 4}).symm
  let F : Fin r → MvPolynomial (Fin 6) K := fun i =>
    if h : i.1 < Fintype.card {d : Fin 6 →₀ ℕ | d.degree = 4} then
      MvPolynomial.monomial (e ⟨i.1, h⟩).1 1
    else 0
  have hF : ∀ i, (F i).IsHomogeneous 4 := by
    intro i
    dsimp only [F]
    split_ifs with h
    · exact MvPolynomial.isHomogeneous_monomial 1 (e ⟨i.1, h⟩).2
    · exact MvPolynomial.isHomogeneous_zero (σ := Fin 6) (R := K) 4
  have hq4 : quotientHilbertFunc F 4 = 0 := by
    suffices htop : idealHomogSubmodule F 4 = ⊤ by
      have hsum := quotientHilbertFunc_add_finrank F 4
      rw [htop, finrank_top, finrank_homogSpace] at hsum
      omega
    rw [Submodule.eq_top_iff']
    intro p
    rw [mem_idealHomogSubmodule]
    have hp_hom : (p : MvPolynomial (Fin 6) K).IsHomogeneous 4 := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
    refine Ideal.sum_mem _ fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    let idx := e.symm ⟨d, hd.2⟩
    have hlt_r : idx.1 < r := by omega
    have hF_idx : F ⟨idx.1, hlt_r⟩ = MvPolynomial.monomial d 1 := by
      simp only [F, idx.isLt, ↓reduceDIte]
      have he : e ⟨idx.1, idx.isLt⟩ = ⟨d, hd.2⟩ := e.apply_symm_apply ⟨d, hd.2⟩
      rw [he]
    have hfac : MvPolynomial.monomial d ((p : MvPolynomial (Fin 6) K).coeff d) =
        MvPolynomial.C ((p : MvPolynomial (Fin 6) K).coeff d) * F ⟨idx.1, hlt_r⟩ := by
      rw [hF_idx, MvPolynomial.C_mul_monomial, mul_one]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨idx.1, hlt_r⟩, rfl⟩)
  refine ⟨F, hF, fun j => ?_⟩
  by_cases hj4 : j < 4
  · rw [quotientHilbertFunc_of_lt_four F hF hj4, frobergPredictedHilbert_of_lt_four r hj4]
  · have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
    rw [quotientHilbertFunc_eq_zero_of_ge F hq4 hj4']
    have hc4 : frobergUntruncatedCoeff 6 4 r 4 = 126 - (r : ℤ) := by
      unfold frobergUntruncatedCoeff
      have hdiv : 4 / 4 = 1 := rfl
      have hc9 : Nat.choose 9 5 = 126 := by decide
      rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right, hc9]
      ring
    have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m) := fun hall => by
      have := hall 4 hj4'
      omega
    unfold frobergPredictedHilbert
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-! ## Section 3: Soundness of `verifyMinorCert` over Characteristic `0` and Characteristic `2` -/

/-- Builds `∑_{t ∈ ts} monomial (mon6ToFinsupp t) 1` in `MvPolynomial (Fin 6) K`. -/
def formOfMonList (K : Type*) [CommSemiring K] (ts : List Mon6) : MvPolynomial (Fin 6) K :=
  (ts.map fun t => MvPolynomial.monomial (mon6ToFinsupp t) (1 : K)).sum

theorem formOfMonList_isHomogeneous (K : Type*) [CommSemiring K] {j : ℕ} {ts : List Mon6}
    (hts : ts.all (isHomogDeg j) = true) :
    (formOfMonList K ts).IsHomogeneous j := by
  induction ts with
  | nil => exact MvPolynomial.isHomogeneous_zero (σ := Fin 6) (R := K) j
  | cons t rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hts
    unfold formOfMonList
    simp only [List.map_cons, List.sum_cons]
    exact (MvPolynomial.isHomogeneous_monomial 1 ((isHomogDeg_iff j t).mp hts.1)).add
      (ih hts.2)

theorem coeff_monomial_mul_formOfMonList (K : Type*) [CommRing K] (u r : Mon6) (ts : List Mon6) :
    (MvPolynomial.monomial (mon6ToFinsupp u) (1 : K) * formOfMonList K ts).coeff
        (mon6ToFinsupp r) =
      (((ts.filter fun t => decide (addMon6 u t = r)).length : ℕ) : K) := by
  induction ts with
  | nil => simp [formOfMonList]
  | cons t rest ih =>
    unfold formOfMonList at ih ⊢
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hadd :
        (MvPolynomial.monomial (mon6ToFinsupp u) (1 : K) *
            MvPolynomial.monomial (mon6ToFinsupp t) (1 : K) +
          MvPolynomial.monomial (mon6ToFinsupp u) (1 : K) *
            (rest.map fun t => MvPolynomial.monomial (mon6ToFinsupp t) (1 : K)).sum).coeff
          (mon6ToFinsupp r) =
        (MvPolynomial.monomial (mon6ToFinsupp u) (1 : K) *
            MvPolynomial.monomial (mon6ToFinsupp t) (1 : K)).coeff (mon6ToFinsupp r) +
        (MvPolynomial.monomial (mon6ToFinsupp u) (1 : K) *
            (rest.map fun t => MvPolynomial.monomial (mon6ToFinsupp t) (1 : K)).sum).coeff
          (mon6ToFinsupp r) :=
      map_add (MvPolynomial.coeffAddMonoidHom (mon6ToFinsupp r)) _ _
    rw [hadd, ih,
      MvPolynomial.monomial_mul_monomial, one_mul, ← mon6ToFinsupp_add,
      MvPolynomial.coeff_monomial, List.filter_cons]
    by_cases heq : addMon6 u t = r
    · have hfeq : mon6ToFinsupp (addMon6 u t) = mon6ToFinsupp r := congrArg mon6ToFinsupp heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hfeq), decide_eq_true heq]
      simp [add_comm]
    · have hfne : mon6ToFinsupp (addMon6 u t) ≠ mon6ToFinsupp r :=
        fun h => heq (mon6ToFinsupp_injective h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfne), decide_eq_false heq]
      simp

/-- The `(6 + s)`-tuple `(X_0^4, ..., X_5^4, G_0, ..., G_{s-1})` attached to `forms`. -/
def artinianWitnessForms (K : Type*) [Field K] (forms : BTree (List Mon6)) (s : ℕ) :
    Fin (6 + s) → MvPolynomial (Fin 6) K :=
  fun i =>
    if h : i.1 < 6 then
      (MvPolynomial.X (⟨i.1, h⟩ : Fin 6)) ^ 4
    else
      formOfMonList K (forms.getD [] (i.1 - 6))

theorem artinianWitnessForms_isHomogeneous (K : Type*) [Field K]
    (forms : BTree (List Mon6)) (s : ℕ)
    (hforms : forms.all (fun ts => ts.all (isHomogDeg 4)) = true) :
    ∀ i, (artinianWitnessForms K forms s i).IsHomogeneous 4 := by
  intro i
  unfold artinianWitnessForms
  split_ifs with h
  · exact MvPolynomial.isHomogeneous_X_pow (⟨i.1, h⟩ : Fin 6) 4
  · exact formOfMonList_isHomogeneous K
      (BTree.all_getD (fun ts => ts.all (isHomogDeg 4)) [] rfl forms hforms (i.1 - 6))

theorem artinianWitnessForms_castLE (K : Type*) [Field K]
    (forms : BTree (List Mon6)) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    (fun i : Fin (6 + s₀) =>
      artinianWitnessForms K forms s (Fin.castLE (Nat.add_le_add_left hs 6) i)) =
      artinianWitnessForms K forms s₀ := by
  funext i
  simp only [artinianWitnessForms, Fin.val_castLE]

private theorem zmod2_indicator_xor (p q : Bool) :
    (if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) =
      if xor p q then (1 : ZMod 2) else 0 := by
  cases p <;> cases q <;> decide

private theorem xorFormTerms_zmod2_sum {m : ℕ} (bTree : BTree ℕ) (bst : RowBST)
    (j : ℕ) (hbst : bst.validRange j 0 m none none = true)
    (i : Fin m) (u : Mon6) (ts : List Mon6) (acc : ℕ) :
    (if (xorFormTerms bTree bst u ts acc).testBit i.1 then (1 : ZMod 2) else 0) =
      (if acc.testBit i.1 then (1 : ZMod 2) else 0) +
      ∑ r : Fin m,
        (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
          (((ts.filter fun t => decide (addMon6 u t = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
  obtain ⟨_, hbst_at, hbst_find⟩ := RowBST.validRange_spec bst j 0 m none none hbst
  induction ts generalizing acc with
  | nil =>
    simp only [xorFormTerms, List.filter_nil, List.length_nil, Nat.cast_zero,
      mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  | cons t rest ih =>
    unfold xorFormTerms
    have hstep :
        (∑ r : Fin m,
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            ((((t :: rest).filter fun x => decide (addMon6 u x = bst.atIdx r.1)).length : ℕ) : ZMod 2)) =
        (match bst.find? (addMon6 u t) with
          | none => (0 : ZMod 2)
          | some idx => if (bTree.getD 0 idx).testBit i.1 then 1 else 0) +
        (∑ r : Fin m,
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            (((rest.filter fun x => decide (addMon6 u x = bst.atIdx r.1)).length : ℕ) : ZMod 2)) := by
      have hterm : ∀ r : Fin m,
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            ((((t :: rest).filter fun x => decide (addMon6 u x = bst.atIdx r.1)).length : ℕ) : ZMod 2) =
          (if addMon6 u t = bst.atIdx r.1 then
            (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0)
          else 0) +
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            (((rest.filter fun x => decide (addMon6 u x = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
        intro r
        simp only [List.filter_cons]
        by_cases hr : addMon6 u t = bst.atIdx r.1
        · simp [hr, mul_add, add_comm]
        · simp [hr]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      cases hf : bst.find? (addMon6 u t) with
      | none =>
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : addMon6 u t ≠ bst.atIdx r.1 := fun heq => by
          have := (hbst_at r.1 (Nat.zero_le _) r.2).2.2.2
          rw [← heq, hf] at this
          simp at this
        exact ite_eq_right_of_eq_false _ _ (eq_false hne)
      | some idx =>
        obtain ⟨_, hidx_lt, hat_idx⟩ := hbst_find (addMon6 u t) idx hf
        let r₀ : Fin m := ⟨idx, hidx_lt⟩
        have hite_r : ∀ r : Fin m,
            (if addMon6 u t = bst.atIdx r.1 then
              (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0)
            else 0) =
            if r = r₀ then
              (if (bTree.getD 0 idx).testBit i.1 then (1 : ZMod 2) else 0)
            else 0 := by
          intro r
          by_cases hrr : r = r₀
          · subst hrr
            simp [r₀, hat_idx]
          · have hne : addMon6 u t ≠ bst.atIdx r.1 := fun heq => by
              have h1 := (hbst_at r.1 (Nat.zero_le _) r.2).2.2.2
              rw [← heq, hf] at h1
              simp only [Option.some.injEq] at h1
              exact hrr (Fin.ext h1.symm)
            simp [hrr, hne]
        simp_rw [hite_r]
        simp
    rw [ih, hstep, ← add_assoc]
    congr 1
    cases bst.find? (addMon6 u t) with
    | none => simp
    | some idx =>
      rw [Nat.testBit_xor, ← zmod2_indicator_xor]

private theorem intCast_ne_zero_of_zmod2_ne_zero {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) {z : ℤ} (hz : (z : ZMod 2) ≠ 0) :
    (z : K) ≠ 0 := by
  have hnot_dvd : ¬ (2 : ℤ) ∣ z := by
    intro hdvd
    exact hz ((CharP.intCast_eq_zero_iff (ZMod 2) 2 z).mpr hdvd)
  rcases hchar with h0 | h2
  · have : CharZero K := h0
    have hzne : z ≠ 0 := fun h => hnot_dvd (h ▸ dvd_zero 2)
    exact Int.cast_ne_zero.mpr hzne
  · intro hk0
    have hdvd_rc : (ringChar K : ℤ) ∣ z :=
      (CharP.intCast_eq_zero_iff K (ringChar K) z).mp hk0
    rw [h2] at hdvd_rc
    exact hnot_dvd hdvd_rc

/-- **Soundness of `verifyMinorCert`**: over any field `K` of characteristic `0` or `2`, a
certified `m × m` minor bounds `quotientHilbertFunc (artinianWitnessForms K forms s) j` above by
`(partialArtinianExponents6 6 j).card - m`. -/
theorem quotientHilbertFunc_le_of_verifyMinorCert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s j m : ℕ} {forms : BTree (List Mon6)}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true) :
    quotientHilbertFunc (artinianWitnessForms K forms s) j ≤
      (partialArtinianExponents6 6 j).card - m := by
  unfold verifyMinorCert at hcert
  cases hvc : verifyColTree s (j - 4) forms bTree bst 0 1 cTree with
  | none =>
    rw [hvc] at hcert
    simp at hcert
  | some res =>
    rw [hvc] at hcert
    rcases res with ⟨endIdx, endPow2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨hj4, hforms⟩, hbst⟩, hend_eq⟩
    subst endIdx
    obtain ⟨_, hbst_at, _⟩ := RowBST.validRange_spec bst j 0 m none none hbst
    obtain ⟨hlen, _, hcol_spec⟩ := verifyColTree_spec s (j - 4) forms bTree bst cTree 0
      m endPow2 hvc
    simp only [zero_add] at hlen hcol_spec
    let cols := cTree.toList
    have hcols_len : cols.length = m := hlen.symm
    let colPair : Fin m → ℕ × Mon6 := fun p => cols[p.1]'(by omega)
    let N_Z : Matrix (Fin m) (Fin m) ℤ := fun r p =>
      (((forms.getD [] (colPair p).1).filter
        (fun t => decide (addMon6 (colPair p).2 t = bst.atIdx r.1))).length : ℤ)
    let B_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) := fun i r =>
      if (bTree.getD 0 r.1).testBit i.1 then 1 else 0
    let N_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) :=
      (Int.castRingHom (ZMod 2)).mapMatrix N_Z
    have hBN : B_mod2 * N_mod2 = 1 := by
      ext i p
      rw [Matrix.mul_apply, Matrix.one_apply]
      obtain ⟨_, _, hxor_p⟩ := hcol_spec p.1 (by omega)
      have hsum_z2 := xorFormTerms_zmod2_sum bTree bst j hbst i (colPair p).2
        (forms.getD [] (colPair p).1) 0
      simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at hsum_z2
      have hcast_eq :
          (∑ r : Fin m, B_mod2 i r * N_mod2 r p) =
          ∑ r : Fin m,
            (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
              ((((forms.getD [] (colPair p).1).filter
                fun t => decide (addMon6 (colPair p).2 t = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        change B_mod2 i r * (Int.castRingHom (ZMod 2)) (N_Z r p) = _
        dsimp only [B_mod2, N_Z]
        simp
      rw [hcast_eq, ← hsum_z2, hxor_p, Nat.testBit_two_pow]
      by_cases hip : i = p
      · subst hip; simp
      · have hne : p.1 ≠ i.1 := fun h => hip (Fin.ext h.symm)
        simp [hip, hne]
    have hdet_mod2 : N_mod2.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hBN
    have hdet_Z_mod2 : (N_Z.det : ZMod 2) ≠ 0 := by
      have hmap : (Int.castRingHom (ZMod 2)) N_Z.det = N_mod2.det :=
        RingHom.map_det (Int.castRingHom (ZMod 2)) N_Z
      intro h0
      apply hdet_mod2
      rw [← hmap]
      exact h0
    let N_K : Matrix (Fin m) (Fin m) K := (Int.castRingHom K).mapMatrix N_Z
    have hdet_K : N_K.det ≠ 0 := by
      have hmap : (Int.castRingHom K) N_Z.det = N_K.det :=
        RingHom.map_det (Int.castRingHom K) N_Z
      rw [← hmap]
      exact intCast_ne_zero_of_zmod2_ne_zero hchar hdet_Z_mod2
    let F := artinianWitnessForms K forms s
    let W : Submodule K (↥(partialArtinianExponents6 6 j) → K) :=
      (idealHomogSubmodule F j).map (partialArtinianProj K 6 j)
    let rowExp : Fin m → ↥(partialArtinianExponents6 6 j) := fun r =>
      ⟨mon6ToFinsupp (bst.atIdx r.1), by
        rw [mem_partialArtinianExponents6]
        have ha := (isArtinianDeg_iff j (bst.atIdx r.1)).mp
          (hbst_at r.1 (Nat.zero_le _) r.2).1
        exact ⟨ha.1, fun k _ => ha.2 k⟩⟩
    let vSub : Fin m → HomogSpace K j := fun p =>
      ⟨MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K) *
        formOfMonList K (forms.getD [] (colPair p).1), by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        obtain ⟨_, hdeg_u, _⟩ := hcol_spec p.1 (by omega)
        have hu : (MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K)).IsHomogeneous (j - 4) :=
          MvPolynomial.isHomogeneous_monomial 1 ((isHomogDeg_iff (j - 4) _).mp hdeg_u)
        have hf : (formOfMonList K (forms.getD [] (colPair p).1)).IsHomogeneous 4 :=
          formOfMonList_isHomogeneous K
            (BTree.all_getD (fun ts => ts.all (isHomogDeg 4)) [] rfl forms hforms _)
        simpa [show (j - 4) + 4 = j by omega] using hu.mul hf⟩
    have hvSub_mem : ∀ p : Fin m, vSub p ∈ idealHomogSubmodule F j := by
      intro p
      rw [mem_idealHomogSubmodule]
      obtain ⟨hfp_lt, _, _⟩ := hcol_spec p.1 (by omega)
      have hcp_lt : (colPair p).1 < s := hfp_lt
      let idxF : Fin (6 + s) := ⟨6 + (colPair p).1, by omega⟩
      have hF_eq : F idxF = formOfMonList K (forms.getD [] (colPair p).1) := by
        unfold F artinianWitnessForms
        have hnot : ¬ (6 + (colPair p).1) < 6 := by omega
        simp [idxF, hnot]
      change MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K) *
        formOfMonList K (forms.getD [] (colPair p).1) ∈ Ideal.span (Set.range F)
      rw [← hF_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨idxF, rfl⟩)
    let wVec : Fin m → W := fun p =>
      ⟨partialArtinianProj K 6 j (vSub p), Submodule.mem_map_of_mem (hvSub_mem p)⟩
    have hli_w : LinearIndependent K wVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : N_K *ᵥ c = 0 := by
        funext r
        change ∑ p : Fin m, N_K r p * c p = 0
        have hval : (∑ p : Fin m, c p • (wVec p).1) (rowExp r) = 0 := by
          have hc' : W.subtype (∑ p : Fin m, c p • wVec p) = 0 := by rw [hc, map_zero]
          rw [map_sum] at hc'
          have hc'' := congrFun hc' (rowExp r)
          simpa using hc''
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
        rw [← hval]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hcoeff := coeff_monomial_mul_formOfMonList K (colPair p).2 (bst.atIdx r.1)
          (forms.getD [] (colPair p).1)
        change (((((forms.getD [] (colPair p).1).filter
          fun t => decide (addMon6 (colPair p).2 t = bst.atIdx r.1)).length : ℤ) : K)) * c p =
          c p * ((vSub p : MvPolynomial (Fin 6) K).coeff (mon6ToFinsupp (bst.atIdx r.1)))
        rw [Int.cast_natCast, ← hcoeff, mul_comm]
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_K hmul)
    have hcard_le_W : m ≤ Module.finrank K W := by
      simpa using hli_w.fintype_card_le_finrank
    have hker_sub : LinearMap.ker (partialArtinianProj K 6 j) ≤ idealHomogSubmodule F j := by
      rw [ker_partialArtinianProj_eq K (le_refl 6) j]
      intro q hq
      rw [mem_idealHomogSubmodule] at hq ⊢
      refine Ideal.span_mono ?_ hq
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp [F, artinianWitnessForms, i.isLt, pureFourthForms]
    let qMap := W.mkQ.comp (partialArtinianProj K 6 j)
    have hqMap_surj : Function.Surjective qMap :=
      (Submodule.mkQ_surjective W).comp (partialArtinianProj_surjective K 6 j)
    have hqMap_ker : LinearMap.ker qMap = idealHomogSubmodule F j := by
      ext p
      simp only [qMap, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, W, Submodule.mem_map]
      constructor
      · rintro ⟨q, hq_mem, hqp⟩
        have hdiff : p - q ∈ LinearMap.ker (partialArtinianProj K 6 j) := by
          rw [LinearMap.mem_ker, map_sub, hqp, sub_self]
        have hp_eq : p = (p - q) + q := by abel
        rw [hp_eq]
        exact (idealHomogSubmodule F j).add_mem (hker_sub hdiff) hq_mem
      · intro hp_mem
        exact ⟨p, hp_mem, rfl⟩
    have hrn_q := LinearMap.finrank_range_add_finrank_ker qMap
    rw [LinearMap.range_eq_top.mpr hqMap_surj, finrank_top, hqMap_ker, finrank_homogSpace] at hrn_q
    have hquot_W := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_pi] at hquot_W
    simp only [Fintype.card_coe] at hquot_W
    have hqf := quotientHilbertFunc_add_finrank F j
    change quotientHilbertFunc F j ≤ _
    omega

/-! ## Section 4: Schur-Complement Minor Extraction and Principal Zariski Openness -/

/-- Type of degree-`4` monomials in `6` variables (`Fintype` of cardinality `126`). -/
abbrev QuarticMonomial : Type := {d : Fin 6 →₀ ℕ | d.degree = 4}

/-- Irreducible degree-`4` exponent finset wrapper keeping `tupleSumFinset 6 4` opaque in `whnf`. -/
@[irreducible] def quarticExpFinset : Finset (Fin 6 →₀ ℕ) := homogExponents6 4

theorem mem_quarticExpFinset (d : Fin 6 →₀ ℕ) : d ∈ quarticExpFinset ↔ d.degree = 4 := by
  unfold quarticExpFinset
  exact mem_homogExponents6 d

/-- Homogeneous quartic `r`-tuple parameterized by `c : Fin r × QuarticMonomial → R`. -/
def quarticTupleOfCoeffs {R : Type*} [CommSemiring R] {r : ℕ}
    (c : Fin r × QuarticMonomial → R) : Fin r → MvPolynomial (Fin 6) R :=
  fun i => ∑ m ∈ quarticExpFinset.attach,
    MvPolynomial.monomial m.1 (c (i, ⟨m.1, (mem_quarticExpFinset m.1).mp m.2⟩))

theorem quarticTupleOfCoeffs_isHomogeneous {R : Type*} [CommSemiring R] {r : ℕ}
    (c : Fin r × QuarticMonomial → R) :
    ∀ i, (quarticTupleOfCoeffs c i).IsHomogeneous 4 :=
  fun _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
    MvPolynomial.isHomogeneous_monomial _ ((mem_quarticExpFinset m.1).mp m.2)

/-- Extracts the `Fin r × QuarticMonomial` coefficient vector of any `r`-tuple of polynomials. -/
def coeffsOfQuarticTuple {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) R) : Fin r × QuarticMonomial → R :=
  fun p => (F p.1).coeff p.2.1

theorem quarticTupleOfCoeffs_coeffs {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) R) (hF : ∀ i, (F i).IsHomogeneous 4) :
    quarticTupleOfCoeffs (coeffsOfQuarticTuple F) = F := by
  funext i
  ext d
  simp only [quarticTupleOfCoeffs, coeffsOfQuarticTuple, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = 4
  · have hd_mem : d ∈ quarticExpFinset := (mem_quarticExpFinset d).mpr hd
    let m₀ : ↥quarticExpFinset := ⟨d, hd_mem⟩
    have hite : ∀ m ∈ quarticExpFinset.attach,
        (if m.1 = d then (F i).coeff m.1 else 0) =
          if m = m₀ then (F i).coeff d else 0 := by
      intro m _
      by_cases hm : m = m₀
      · subst hm; simp [m₀]
      · have hne : m.1 ≠ d := fun h => hm (Subtype.ext h)
        simp [hm, hne]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ m₀]
    have hmem : m₀ ∈ quarticExpFinset.attach := Finset.mem_attach _ m₀
    exact ite_eq_left_of_eq_true _ _ (eq_true hmem)
  · rw [(hF i).coeff_eq_zero hd]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm4 : m.1.degree = 4 := (mem_quarticExpFinset m.1).mp m.2
    have hne : m.1 ≠ d := fun h => hd (h ▸ hm4)
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

/-- Every `Rows × Fin k` matrix over a field with linearly independent columns admits a `k × k`
row selection with nonzero determinant, proved by Schur-complement induction on `k`. -/
theorem exists_row_submatrix_det_ne_zero {K : Type*} [Field K] :
    ∀ (k : ℕ) {Rows : Type*} [Fintype Rows] (M : Matrix Rows (Fin k) K),
      LinearIndependent K (fun p : Fin k => fun d : Rows => M d p) →
      ∃ rowSel : Fin k → Rows, (M.submatrix rowSel id).det ≠ 0
  | 0, Rows, _, M, _ =>
    ⟨Fin.elim0, by simp [Matrix.det_fin_zero]⟩
  | k + 1, Rows, _, M, hli => by
    classical
    let eSum : Fin k ⊕ Unit ≃ Fin (k + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin k)) (finOneEquiv.symm)).trans finSumFinEquiv
    let M₀ : Matrix Rows (Fin k) K := fun d p => M d (eSum (Sum.inl p))
    have hli₀ : LinearIndependent K (fun p : Fin k => fun d : Rows => M₀ d p) :=
      hli.comp (fun p => eSum (Sum.inl p)) (fun a b h => Sum.inl_injective (eSum.injective h))
    obtain ⟨rowSel₀, hdet₀⟩ := exists_row_submatrix_det_ne_zero k M₀ hli₀
    let A : Matrix (Fin k) (Fin k) K := M₀.submatrix rowSel₀ id
    have hUnitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.mk0 A.det hdet₀)
    let _instInvA : Invertible A := hUnitA.invertible
    let bCol : Matrix (Fin k) Unit K := fun i _ => M (rowSel₀ i) (eSum (Sum.inr ()))
    let w : Fin k → K := fun p => (⅟A * bCol) p ()
    let v : Rows → K := fun d =>
      M d (eSum (Sum.inr ())) - ∑ p : Fin k, w p * M₀ d p
    have hv_ne : v ≠ 0 := by
      intro hv0
      let coeff : Fin (k + 1) → K := fun q =>
        match eSum.symm q with
        | Sum.inl p => - w p
        | Sum.inr () => 1
      have hcomb : ∑ q : Fin (k + 1), coeff q • (fun d : Rows => M d q) = 0 := by
        rw [← eSum.sum_comp]
        simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton]
        funext d
        have h1 : coeff (eSum (Sum.inr ())) = 1 := by simp [coeff]
        have h2 : ∀ p : Fin k, coeff (eSum (Sum.inl p)) = - w p := fun p => by simp [coeff]
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, one_mul,
          neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
        have hvd : v d = 0 := congrFun hv0 d
        unfold v M₀ at hvd
        rw [sub_eq_zero] at hvd
        rw [hvd]
        abel
      have hcoeff0 := Fintype.linearIndependent_iff.mp hli coeff hcomb (eSum (Sum.inr ()))
      simp [coeff] at hcoeff0
    obtain ⟨dLast, hdLast⟩ : ∃ d : Rows, v d ≠ 0 := by
      by_contra hall
      apply hv_ne
      funext d
      by_contra hne
      exact hall ⟨d, hne⟩
    let rowSum : Fin k ⊕ Unit → Rows := Sum.elim rowSel₀ (fun _ => dLast)
    let rowSel : Fin (k + 1) → Rows := rowSum ∘ eSum.symm
    refine ⟨rowSel, ?_⟩
    let Bsum : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) K := M.submatrix rowSum eSum
    have hB_eq : (M.submatrix rowSel id).submatrix eSum eSum = Bsum := by
      ext x y
      simp [Bsum, rowSel]
    have hdet_eq : (M.submatrix rowSel id).det = Bsum.det := by
      have hsub_det := Matrix.det_submatrix_equiv_self eSum (M.submatrix rowSel id)
      rw [hB_eq] at hsub_det
      exact hsub_det.symm
    rw [hdet_eq]
    let cRow : Matrix Unit (Fin k) K := fun _ p => M₀ dLast p
    let dBot : Matrix Unit Unit K := fun _ _ => M dLast (eSum (Sum.inr ()))
    have hBlocks : Bsum = Matrix.fromBlocks A bCol cRow dBot := by
      ext (i | u) (p | u') <;> rfl
    rw [hBlocks, Matrix.det_fromBlocks₁₁, Matrix.det_unique (dBot - cRow * ⅟A * bCol)]
    have hschur : (dBot - cRow * ⅟A * bCol) default default = v dLast := by
      rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
      dsimp only [dBot, cRow, v, w, PUnit.default_eq_unit]
      congr 1
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hschur]
    exact mul_ne_zero hdet₀ hdLast

/-- Explicit Macaulay matrix entry over `R` in degree `j ≥ 4`, indexed by `homogExponents6`. -/
def macaulayEntry {R : Type*} [CommRing R] {r : ℕ}
    (c : Fin r × QuarticMonomial → R) (j : ℕ)
    (d : ↥(homogExponents6 j)) (col : Fin r × ↥(homogExponents6 (j - 4))) : R :=
  ∑ m ∈ quarticExpFinset.attach,
    if col.2.1 + m.1 = d.1 then c (col.1, ⟨m.1, (mem_quarticExpFinset m.1).mp m.2⟩) else 0

/-- Universal Macaulay matrix with entries in `MvPolynomial (Fin r × QuarticMonomial) K`. -/
def univMacaulayMatrix (K : Type*) [Field K] (r j : ℕ) :
    Matrix ↥(homogExponents6 j) (Fin r × ↥(homogExponents6 (j - 4)))
      (MvPolynomial (Fin r × QuarticMonomial) K) :=
  Matrix.of (macaulayEntry (fun v => MvPolynomial.X v) j)

theorem macaulayEntry_eq_coeff {K : Type*} [Field K] {r : ℕ}
    (c : Fin r × QuarticMonomial → K) (j : ℕ)
    (d : ↥(homogExponents6 j))
    (col : Fin r × ↥(homogExponents6 (j - 4))) :
    macaulayEntry c j d col =
      (MvPolynomial.monomial col.2.1 (1 : K) * quarticTupleOfCoeffs c col.1).coeff d.1 := by
  simp only [macaulayEntry, quarticTupleOfCoeffs, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

theorem finrank_ideal_eq_span_macaulayCols {K : Type*} [Field K] {r : ℕ}
    (c : Fin r × QuarticMonomial → K) (j : ℕ) (hj : 4 ≤ j) :
    Module.finrank K (idealHomogSubmodule (quarticTupleOfCoeffs c) j) =
      Module.finrank K
        (Submodule.span K
          (Set.range fun col : Fin r × ↥(homogExponents6 (j - 4)) =>
            fun d : ↥(homogExponents6 j) => macaulayEntry c j d col)) := by
  let F := quarticTupleOfCoeffs c
  have hF := quarticTupleOfCoeffs_isHomogeneous c
  let coordMap : HomogSpace K j →ₗ[K] (↥(homogExponents6 j) → K) :=
    { toFun := fun p d => (p : MvPolynomial (Fin 6) K).coeff d.1
      map_add' := fun p₁ p₂ => by
        funext d
        exact map_add (MvPolynomial.coeffAddMonoidHom d.1)
          (p₁ : MvPolynomial (Fin 6) K) (p₂ : MvPolynomial (Fin 6) K)
      map_smul' := fun _ _ => by funext d; simp }
  have hcoord_inj : Function.Injective coordMap := by
    intro p₁ p₂ h
    ext1
    ext d
    by_cases hd : d.degree = j
    · exact congrFun h ⟨d, (mem_homogExponents6 d).mpr hd⟩
    · rw [(p₁.2).coeff_eq_zero hd, (p₂.2).coeff_eq_zero hd]
  let targetSpan := Submodule.span K
    (Set.range fun col : Fin r × ↥(homogExponents6 (j - 4)) =>
      fun d : ↥(homogExponents6 j) => macaulayEntry c j d col)
  have hspan_eq : (idealHomogSubmodule F j).map coordMap = targetSpan := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [idealHomogSubmodule_eq_range_macaulayMap F hF j hj] at hp
      rcases LinearMap.mem_range.mp hp with ⟨g, rfl⟩
      have hg_expand : ∀ i : Fin r,
          (g i : MvPolynomial (Fin 6) K) =
            ∑ u ∈ (homogExponents6 (j - 4)).attach,
              ((g i : MvPolynomial (Fin 6) K).coeff u.1) •
                MvPolynomial.monomial u.1 (1 : K) := by
        intro i
        have hgi : (g i : MvPolynomial (Fin 6) K).IsHomogeneous (j - 4) := (g i).2
        ext d
        simp only [MvPolynomial.coeff_sum, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
          MvPolynomial.coeff_monomial]
        by_cases hd : d.degree = j - 4
        · let u₀ : ↥(homogExponents6 (j - 4)) := ⟨d, (mem_homogExponents6 d).mpr hd⟩
          have hite : ∀ u ∈ (homogExponents6 (j - 4)).attach,
              (if u.1 = d then (g i : MvPolynomial (Fin 6) K).coeff u.1 else 0) =
                if u = u₀ then (g i : MvPolynomial (Fin 6) K).coeff d else 0 := by
            intro u _
            by_cases hu : u = u₀
            · subst hu; simp [u₀]
            · have hne : u.1 ≠ d := fun h => hu (Subtype.ext h)
              simp [hu, hne]
          rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ u₀]
          have hmem : u₀ ∈ (homogExponents6 (j - 4)).attach := Finset.mem_attach _ u₀
          exact (ite_eq_left_of_eq_true _ _ (eq_true hmem)).symm
        · rw [hgi.coeff_eq_zero hd]
          symm
          refine Finset.sum_eq_zero fun u _ => ?_
          have hu_deg : u.1.degree = j - 4 := (mem_homogExponents6 u.1).mp u.2
          have hne : u.1 ≠ d := fun h => hd (h ▸ hu_deg)
          exact ite_eq_right_of_eq_false _ _ (eq_false hne)
      have hexpr :
          coordMap (macaulayMap F hF j hj g) =
            ∑ col : Fin r × ↥(homogExponents6 (j - 4)),
              ((g col.1 : MvPolynomial (Fin 6) K).coeff col.2.1) •
                (fun d : ↥(homogExponents6 j) => macaulayEntry c j d col) := by
        funext d
        simp only [coordMap, macaulayMap, LinearMap.coe_mk, AddHom.coe_mk,
          MvPolynomial.coeff_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hg_expand i]
        rw [Finset.sum_mul, MvPolynomial.coeff_sum, Finset.attach_eq_univ]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Algebra.smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
          macaulayEntry_eq_coeff]
      rw [hexpr]
      refine Submodule.sum_mem _ fun col _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨col, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨col, rfl⟩
      let pCol : HomogSpace K j :=
        ⟨MvPolynomial.monomial col.2.1 (1 : K) * F col.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have hu : (MvPolynomial.monomial col.2.1 (1 : K)).IsHomogeneous (j - 4) :=
            MvPolynomial.isHomogeneous_monomial 1 ((mem_homogExponents6 col.2.1).mp col.2.2)
          simpa [show (j - 4) + 4 = j by omega] using hu.mul (hF col.1)⟩
      have hp_mem : pCol ∈ idealHomogSubmodule F j := by
        rw [mem_idealHomogSubmodule]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨col.1, rfl⟩)
      refine ⟨pCol, hp_mem, ?_⟩
      funext d
      exact (macaulayEntry_eq_coeff c j d col).symm
  let eSub : ↥(idealHomogSubmodule F j) ≃ₗ[K] ↥((idealHomogSubmodule F j).map coordMap) :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨coordMap x.1, Submodule.mem_map_of_mem x.2⟩
        map_add' := fun x y => Subtype.ext (map_add coordMap x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul coordMap r x.1) }
      ⟨fun x y h => Subtype.ext (hcoord_inj (congrArg Subtype.val h)),
       fun y => by
         rcases y.2 with ⟨p, hp, hpeq⟩
         exact ⟨⟨p, hp⟩, Subtype.ext hpeq⟩⟩
  change Module.finrank K ↥(idealHomogSubmodule F j) = Module.finrank K ↥targetSpan
  rw [← hspan_eq]
  exact eSub.finrank_eq

private theorem exists_nonsingular_submatrix_of_span_finrank
    {K : Type*} [Field K] {RowIdx ColIdx : Type*} [Fintype RowIdx] [Fintype ColIdx]
    (M : RowIdx → ColIdx → K) (k : ℕ)
    (hdim : Module.finrank K (Submodule.span K (Set.range fun col d => M d col)) = k) :
    ∃ (rowSel : Fin k → RowIdx) (colSel : Fin k → ColIdx),
      ((Matrix.of M).submatrix rowSel colSel).det ≠ 0 := by
  obtain ⟨bSet, hb_sub, hb_span, hli_b⟩ :=
    exists_linearIndependent K (Set.range fun col d => M d col)
  rcases ((Set.finite_range (fun col d => M d col)).subset hb_sub).nonempty_fintype with ⟨_⟩
  have hrange_b : Set.range ((↑) : bSet → (RowIdx → K)) = bSet := Subtype.range_coe
  let bBasis : Module.Basis bSet K ↥(Submodule.span K (Set.range fun col d => M d col)) :=
    (Module.Basis.span hli_b).map (LinearEquiv.ofEq _ _ (by rw [hrange_b, hb_span]))
  have hcard_b : Fintype.card bSet = k := (Module.finrank_eq_card_basis bBasis).symm.trans hdim
  let eb : Fin k ≃ bSet := (Fintype.equivFinOfCardEq hcard_b).symm
  let colSel : Fin k → ColIdx := fun p => Classical.choose (hb_sub (eb p).2)
  have hcolSel_eq : ∀ p : Fin k, (fun d => M d (colSel p)) = (eb p).1 :=
    fun p => Classical.choose_spec (hb_sub (eb p).2)
  have hli_fin : LinearIndependent K (fun p : Fin k => fun d : RowIdx => M d (colSel p)) := by
    have hcomp :
        (fun p : Fin k => fun d : RowIdx => M d (colSel p)) =
          ((↑) : bSet → (RowIdx → K)) ∘ eb := by
      funext p
      exact hcolSel_eq p
    rw [hcomp]
    exact hli_b.comp eb eb.injective
  obtain ⟨rowSel, hdet₀⟩ := exists_row_submatrix_det_ne_zero k
    (Matrix.of fun d p => M d (colSel p)) hli_fin
  exact ⟨rowSel, colSel, hdet₀⟩

private theorem le_span_finrank_of_submatrix_det_ne_zero
    {K : Type*} [Field K] {RowIdx ColIdx : Type*} [Fintype RowIdx] [Fintype ColIdx]
    (M : RowIdx → ColIdx → K) {k : ℕ}
    (rowSel : Fin k → RowIdx) (colSel : Fin k → ColIdx)
    (hdet : ((Matrix.of M).submatrix rowSel colSel).det ≠ 0) :
    k ≤ Module.finrank K (Submodule.span K (Set.range fun col d => M d col)) := by
  have hli_c : LinearIndependent K (fun p : Fin k => fun d : RowIdx => M d (colSel p)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmul : ((Matrix.of M).submatrix rowSel colSel) *ᵥ v = 0 := by
      funext i
      have hi := congrFun hv (rowSel i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [Matrix.mulVec, dotProduct]
      simpa [Matrix.submatrix_apply, Matrix.of_apply, mul_comm] using hi
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
  let S_c := Submodule.span K (Set.range fun col : ColIdx => fun d : RowIdx => M d col)
  let w_c : Fin k → S_c := fun p =>
    ⟨fun d => M d (colSel p), Submodule.subset_span ⟨colSel p, rfl⟩⟩
  have hli_wc : LinearIndependent K w_c := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    apply Fintype.linearIndependent_iff.mp hli_c v
    have hv' : S_c.subtype (∑ i : Fin k, v i • w_c i) = 0 := by rw [hv, map_zero]
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using hv'
  simpa using hli_wc.fintype_card_le_finrank

private theorem eval_det_univMacaulaySubmatrix {K : Type*} [Field K] {r j k : ℕ}
    (rowSel : Fin k → ↥(homogExponents6 j))
    (colSel : Fin k → Fin r × ↥(homogExponents6 (j - 4)))
    (c : Fin r × QuarticMonomial → K) :
    MvPolynomial.eval c (((univMacaulayMatrix K r j).submatrix rowSel colSel).det) =
      ((Matrix.of (macaulayEntry c j)).submatrix rowSel colSel).det := by
  rw [RingHom.map_det (MvPolynomial.eval c)]
  congr 1
  ext x y
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
    univMacaulayMatrix, Matrix.of_apply, macaulayEntry, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · exact MvPolynomial.eval_X _
  · exact map_zero _

/-- **One-Example-to-Principal-Zariski-Open Theorem (`r ≥ 7`)**: from any single witness `r`-tuple
`F₀` attaining `frobergPredictedHilbert 6 4 r`, constructs a nonzero universal polynomial
`P ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P ≠ 0`) whose principal Zariski-open locus
`{c | eval c P ≠ 0}` contains `coeffsOfQuarticTuple F₀` and attains `frobergPredictedHilbert 6 4 r`
in **every** degree `j : ℕ`. -/
theorem zariski_open_froberg_of_witness {K : Type*} [Field K] {r : ℕ} (hr : 7 ≤ r)
    (F₀ : Fin r → MvPolynomial (Fin 6) K) (hF₀ : ∀ i, (F₀ i).IsHomogeneous 4)
    (hwit : ∀ j : ℕ, quotientHilbertFunc F₀ j = frobergPredictedHilbert 6 4 r j) :
    ∃ P : MvPolynomial (Fin r × QuarticMonomial) K,
      P ≠ 0 ∧
      MvPolynomial.eval (coeffsOfQuarticTuple F₀) P ≠ 0 ∧
      ∀ c : Fin r × QuarticMonomial → K,
        MvPolynomial.eval c P ≠ 0 →
        ∀ j : ℕ,
          quotientHilbertFunc (quarticTupleOfCoeffs c) j =
            frobergPredictedHilbert 6 4 r j := by
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : Fin r × QuarticMonomial → K, coeffsOfQuarticTuple F₀ = c₀ :=
    ⟨_, rfl⟩
  rw [hc₀_def]
  have hc₀_eq : quarticTupleOfCoeffs c₀ = F₀ := by
    rw [← hc₀_def]
    exact quarticTupleOfCoeffs_coeffs F₀ hF₀
  have hdeg_poly : ∀ j : ℕ, 4 ≤ j →
      ∃ Δ : MvPolynomial (Fin r × QuarticMonomial) K,
        MvPolynomial.eval c₀ Δ ≠ 0 ∧
        ∀ c : Fin r × QuarticMonomial → K,
          MvPolynomial.eval c Δ ≠ 0 →
          quotientHilbertFunc (quarticTupleOfCoeffs c) j ≤
            frobergPredictedHilbert 6 4 r j := by
    intro j hj4
    obtain ⟨k, hk_def⟩ :
        ∃ k : ℕ, Module.finrank K (idealHomogSubmodule (quarticTupleOfCoeffs c₀) j) = k :=
      ⟨_, rfl⟩
    have hk_sum : frobergPredictedHilbert 6 4 r j + k = Nat.choose (j + 5) 5 := by
      have hq := quotientHilbertFunc_add_finrank (quarticTupleOfCoeffs c₀) j
      rwa [hk_def, hc₀_eq, hwit j] at hq
    obtain ⟨rowSel, colSel, hdet₀⟩ :=
      exists_nonsingular_submatrix_of_span_finrank (macaulayEntry c₀ j) k
        ((finrank_ideal_eq_span_macaulayCols c₀ j hj4).symm.trans hk_def)
    let Δ : MvPolynomial (Fin r × QuarticMonomial) K :=
      ((univMacaulayMatrix K r j).submatrix rowSel colSel).det
    have heval_det : ∀ c : Fin r × QuarticMonomial → K,
        MvPolynomial.eval c Δ =
          ((Matrix.of (macaulayEntry c j)).submatrix rowSel colSel).det :=
      eval_det_univMacaulaySubmatrix rowSel colSel
    refine ⟨Δ, by rw [heval_det c₀]; exact hdet₀, fun c hc_ne => ?_⟩
    rw [heval_det c] at hc_ne
    have hk_le : k ≤ Module.finrank K (idealHomogSubmodule (quarticTupleOfCoeffs c) j) := by
      rw [finrank_ideal_eq_span_macaulayCols c j hj4]
      exact le_span_finrank_of_submatrix_det_ne_zero (macaulayEntry c j) rowSel colSel hc_ne
    have hqc := quotientHilbertFunc_add_finrank (quarticTupleOfCoeffs c) j
    omega
  choose Δ hΔ₀ hΔ_ub using fun j : {j : ℕ // j ∈ Finset.Icc 4 11} =>
    hdeg_poly j.1 (Finset.mem_Icc.mp j.2).1
  let P : MvPolynomial (Fin r × QuarticMonomial) K :=
    ∏ j : {j : ℕ // j ∈ Finset.Icc 4 11}, Δ j
  have heval₀ : MvPolynomial.eval c₀ P ≠ 0 := by
    dsimp only [P]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hΔ₀ j
  have hP_ne : P ≠ 0 := fun h0 => heval₀ (by simp [h0])
  refine ⟨P, hP_ne, heval₀, fun c hc_ne => ?_⟩
  have hall_ne : ∀ j : {j : ℕ // j ∈ Finset.Icc 4 11}, MvPolynomial.eval c (Δ j) ≠ 0 := by
    dsimp only [P] at hc_ne
    rw [map_prod, Finset.prod_ne_zero_iff] at hc_ne
    exact fun j => hc_ne j (Finset.mem_univ j)
  have hub_11 : ∀ j : ℕ, 4 ≤ j → j ≤ 11 →
      quotientHilbertFunc (quarticTupleOfCoeffs c) j ≤ frobergPredictedHilbert 6 4 r j :=
    fun j hj4 hj11 => hΔ_ub ⟨j, Finset.mem_Icc.mpr ⟨hj4, hj11⟩⟩ c
      (hall_ne ⟨j, Finset.mem_Icc.mpr ⟨hj4, hj11⟩⟩)
  have hex_nonpos : ∃ m ≤ 11, frobergUntruncatedCoeff 6 4 r m ≤ 0 := by
    have hz11 := frobergPredictedHilbert_six_quartic_eq_zero_of_ge_11 hr (le_refl 11)
    unfold frobergPredictedHilbert at hz11
    by_contra hno
    have hall_pos : ∀ m ≤ 11, 0 < frobergUntruncatedCoeff 6 4 r m := by
      intro m hm
      by_contra hnp
      exact hno ⟨m, hm, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall_pos)] at hz11
    have h11 := hall_pos 11 (le_refl 11)
    omega
  rcases hex_nonpos with ⟨m₀, hm₀_le, hm₀_np⟩
  have hm₀_ge4 : 4 ≤ m₀ := by
    by_contra hlt4
    have hlt4' : m₀ < 4 := Nat.not_le.mp hlt4
    have hpos : (0 : ℤ) < (Nat.choose (m₀ + 5) 5 : ℤ) :=
      Int.natCast_pos.mpr (Nat.choose_pos (by omega))
    have hc_lt4 : frobergUntruncatedCoeff 6 4 r m₀ = (Nat.choose (m₀ + 5) 5 : ℤ) := by
      unfold frobergUntruncatedCoeff
      have hdiv : m₀ / 4 = 0 := Nat.div_eq_of_lt hlt4'
      rw [hdiv]
      simp
    omega
  have hfp_m₀ : frobergPredictedHilbert 6 4 r m₀ = 0 := by
    unfold frobergPredictedHilbert
    have hnot : ¬ (∀ m ≤ m₀, 0 < frobergUntruncatedCoeff 6 4 r m) := fun h => by
      have := h m₀ (le_refl m₀)
      omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  have hq_m₀ : quotientHilbertFunc (quarticTupleOfCoeffs c) m₀ = 0 := by
    have := hub_11 m₀ hm₀_ge4 hm₀_le
    omega
  by_cases hm₀_eq4 : m₀ = 4
  · subst hm₀_eq4
    intro j
    by_cases hj4 : j < 4
    · rw [quotientHilbertFunc_of_lt_four _ (quarticTupleOfCoeffs_isHomogeneous c) hj4,
        frobergPredictedHilbert_of_lt_four r hj4]
    · have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
      rw [quotientHilbertFunc_eq_zero_of_ge _ hq_m₀ hj4']
      unfold frobergPredictedHilbert
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m) := fun h => by
        have := h 4 hj4'
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  · have hq_sub : m₀ - 1 + 1 = m₀ := by omega
    refine quotientHilbertFunc_eq_froberg_of_upper_bounds hr
      (quarticTupleOfCoeffs c) (quarticTupleOfCoeffs_isHomogeneous c)
      (q := m₀ - 1) (by rwa [hq_sub]) (by rwa [hq_sub]) ?_
    intro j hj4 hjq
    exact hub_11 j hj4 (by omega)

end

end TruthMines.FrobergSixVariableQuartics
