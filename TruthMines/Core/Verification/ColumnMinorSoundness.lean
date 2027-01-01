module

public import TruthMines.Core.Verification.ColumnMinorChecker
public import TruthMines.Core.Algebra.ArtinianMinorEngine

/-! # Soundness of the column-minor certificate traversal

The row theorem applies to any comparator with its strict-order laws. The
column theorem proves the index and witness-power invariants for either
payload encoding. The XOR theorem reads every selected row as its actual
`ZMod 2` contribution, using the proved lookup correspondence.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Verification.ColumnMinorChecker

open TruthMines.Core.Algebra.ArtinianMinorEngine TruthMines.Core.Verification.IndexedBinaryTree
open scoped BigOperators

universe u v w

variable {P : Type u} {Key : Type v} {M : Type w}

/-- Membership in an optional strict upper bound. -/
def optUpperOk (lt : Key → Key → Prop) (k : Key) : Option Key → Prop
  | none => True
  | some u => lt k u

/-- Membership in an optional strict lower bound. -/
def optLowerOk (lt : Key → Key → Prop) (k : Key) : Option Key → Prop
  | none => True
  | some w => lt w k

theorem RowBST.validRange_spec (cmp : Key → Key → Ordering) (key : P → Key)
    (valid : P → Bool) (lt : Key → Key → Prop)
    (heq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hlt : ∀ a b, cmp a b = .lt ↔ lt a b)
    (hgt : ∀ a b, cmp a b = .gt ↔ lt b a)
    (htrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (zero : P) (t : RowBST P) (lo hi : ℕ) (upper lower : Option Key)
    (hv : t.validRange cmp key valid lo hi upper lower = true) :
    lo ≤ hi ∧
    (∀ i, lo ≤ i → i < hi →
      valid (t.atIdx zero i) = true ∧
      optUpperOk lt (key (t.atIdx zero i)) upper ∧
      optLowerOk lt (key (t.atIdx zero i)) lower ∧
      t.find? cmp key (key (t.atIdx zero i)) = some i) ∧
    (∀ k idx, t.find? cmp key k = some idx →
      lo ≤ idx ∧ idx < hi ∧ key (t.atIdx zero idx) = k) := by
  induction t generalizing lo hi upper lower with
  | empty =>
    simp only [RowBST.validRange, beq_iff_eq] at hv
    subst hv
    refine ⟨le_refl lo, fun i h1 h2 => (Nat.not_lt.mpr h1 h2).elim, fun k idx h => ?_⟩
    simp [RowBST.find?] at h
  | branch p idx l r ihl ihr =>
    simp only [RowBST.validRange, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hart⟩, hup⟩, hlow⟩, hl⟩, hr⟩
    have hup_mon : optUpperOk lt (key p) upper := by
      cases upper with
      | none => trivial
      | some u =>
        simp only [beq_iff_eq] at hup
        exact (hlt _ _).mp hup
    have hlow_mon : optLowerOk lt (key p) lower := by
      cases lower with
      | none => trivial
      | some w =>
        simp only [beq_iff_eq] at hlow
        exact (hlt _ _).mp hlow
    obtain ⟨_, hl_at, hl_find⟩ := ihl lo idx upper (some (key p)) hl
    obtain ⟨_, hr_at, hr_find⟩ := ihr (idx + 1) hi (some (key p)) lower hr
    refine ⟨by omega, fun i h1 h2 => ?_, fun k q hfind => ?_⟩
    · by_cases hi_eq : i = idx
      · subst hi_eq
        simp only [RowBST.atIdx, ↓reduceIte, hart, hup_mon, hlow_mon, true_and]
        unfold RowBST.find?
        rw [(heq _ _).mpr rfl]
      · by_cases hi_lt : i < idx
        · have hne : i ≠ idx := ne_of_lt hi_lt
          simp only [RowBST.atIdx, hne, ↓reduceIte, hi_lt]
          obtain ⟨ha_i, hup_i, hlow_i, hfind_i⟩ := hl_at i h1 hi_lt
          have hgt_i : cmp (key (l.atIdx zero i)) (key p) = .gt :=
            (hgt _ _).mpr hlow_i
          have hlow_trans : optLowerOk lt (key (l.atIdx zero i)) lower := by
            cases lower with
            | none => trivial
            | some w => exact htrans hlow_mon hlow_i
          refine ⟨ha_i, hup_i, hlow_trans, ?_⟩
          unfold RowBST.find?
          rw [hgt_i]
          exact hfind_i
        · have hgt_idx : idx + 1 ≤ i := by omega
          have hne : i ≠ idx := by omega
          simp only [RowBST.atIdx, hne, ↓reduceIte, hi_lt]
          obtain ⟨ha_i, hup_i, hlow_i, hfind_i⟩ := hr_at i hgt_idx h2
          have hlt_i : cmp (key (r.atIdx zero i)) (key p) = .lt :=
            (hlt _ _).mpr hup_i
          have hup_trans : optUpperOk lt (key (r.atIdx zero i)) upper := by
            cases upper with
            | none => trivial
            | some u => exact htrans hup_i hup_mon
          refine ⟨ha_i, hup_trans, hlow_i, ?_⟩
          unfold RowBST.find?
          rw [hlt_i]
          exact hfind_i
    · unfold RowBST.find? at hfind
      cases hcmp : cmp k (key p) with
      | eq =>
        rw [hcmp] at hfind
        simp only [Option.some.injEq] at hfind
        subst hfind
        have hkm : k = key p := (heq _ _).mp hcmp
        subst k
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

theorem verifyColTree_spec (valid : Nat → P → Bool) (value : Nat → P → Nat)
    (view : P → M) (good : Nat → M → Nat → Prop)
    (hleaf : ∀ f p pow, valid f p = true → value f p = pow → good f (view p) pow)
    (cTree : ColTree P) (colIdx endIdx endPow2 : ℕ)
    (hv : verifyColTree valid value colIdx (2 ^ colIdx) cTree = some (endIdx, endPow2)) :
    endIdx = colIdx + (cTree.toList view).length ∧
    endPow2 = 2 ^ endIdx ∧
    ∀ (p : ℕ) (hp : p < (cTree.toList view).length),
      let pair := (cTree.toList view)[p]'hp
      good pair.1 pair.2 (2 ^ (colIdx + p)) := by
  induction cTree generalizing colIdx endIdx endPow2 with
  | leaf f p expIdx expPow2 =>
    unfold verifyColTree at hv
    by_cases hcond : (colIdx == expIdx && 2 ^ colIdx == expPow2 && valid f p) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hv
      by_cases hxor : (value f p == expPow2) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxor)] at hv
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond hxor
        rcases hcond with ⟨⟨hidx, hpow⟩, hvalid⟩
        subst hidx
        subst hpow
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        refine ⟨rfl, by rw [pow_succ'], fun i hi => ?_⟩
        simp only [ColTree.toList, List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [ColTree.toList] using hleaf f p (2 ^ colIdx) hvalid hxor
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxor)] at hv
        simp at hv
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hv
      simp at hv
  | node l r ihl ihr =>
    unfold verifyColTree at hv
    cases hvl : verifyColTree valid value colIdx (2 ^ colIdx) l with
    | none => rw [hvl] at hv; simp at hv
    | some mid =>
      rw [hvl] at hv
      rcases mid with ⟨midIdx, midPow2⟩
      obtain ⟨hmid_len, hmid_pow, hl_spec⟩ := ihl colIdx midIdx midPow2 hvl
      rw [hmid_pow] at hv
      obtain ⟨hend_len, hend_pow, hr_spec⟩ := ihr midIdx endIdx endPow2 hv
      simp only [ColTree.toList, List.length_append]
      refine ⟨by omega, hend_pow, fun p hp => ?_⟩
      by_cases hpl : p < (l.toList view).length
      · simp only [List.getElem_append_left hpl]
        exact hl_spec p hpl
      · have hge : (l.toList view).length ≤ p := Nat.not_lt.mp hpl
        have hpr : p - (l.toList view).length < (r.toList view).length := by omega
        simp only [List.getElem_append_right hge]
        have hspec := hr_spec (p - (l.toList view).length) hpr
        have hidx : midIdx + (p - (l.toList view).length) = colIdx + p := by omega
        rwa [hidx] at hspec


/-- A successful full check validates its two prerequisites and finishes
the genuine column traversal at exactly the claimed index. -/
theorem verifyMinorCert_spec (m : Nat) (ready rowsOk : Bool)
    (valid : Nat → P → Bool) (value : Nat → P → Nat) (cTree : ColTree P)
    (h : verifyMinorCert m ready rowsOk valid value cTree = true) :
    ready = true ∧ rowsOk = true ∧
      ∃ endPow2, verifyColTree valid value 0 1 cTree = some (m, endPow2) := by
  unfold verifyMinorCert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  refine ⟨ha, hb, ?_⟩
  cases hvc : verifyColTree valid value 0 1 cTree with
  | none =>
    rw [hvc] at hc
    simp at hc
  | some p =>
    rcases p with ⟨idx, pow⟩
    rw [hvc] at hc
    simp only [beq_iff_eq] at hc
    subst idx
    exact ⟨pow, rfl⟩

/-- The XOR bit at a fixed index is the sum of actual column incidences over
`ZMod 2`. Each lookup must be within the certified finite row interval and
must agree with the mathematical incidence test on the supplied term list. -/
theorem xorTerms_zmod2_sum {m : ℕ} (bTree : BTree ℕ) (lookup : P → Option Nat)
    (incidence : P → Fin m → Bool) (i : Fin m) (ts : List P) (acc : ℕ)
    (hbound : ∀ t ∈ ts, ∀ idx, lookup t = some idx → idx < m)
    (hmatch : ∀ t ∈ ts, ∀ r : Fin m, lookup t = some r.1 ↔ incidence t r = true) :
    (if (xorTerms bTree lookup ts acc).testBit i.1 then (1 : ZMod 2) else 0) =
      (if acc.testBit i.1 then (1 : ZMod 2) else 0) +
      ∑ r : Fin m,
        (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
          (((ts.filter fun t => incidence t r).length : ℕ) : ZMod 2) := by
  induction ts generalizing acc with
  | nil =>
    simp only [xorTerms, List.filter_nil, List.length_nil, Nat.cast_zero,
      mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  | cons t rest ih =>
    have ht : t ∈ t :: rest := List.mem_cons_self
    have hb : ∀ p ∈ rest, ∀ idx, lookup p = some idx → idx < m :=
      fun p hp => hbound p (List.mem_cons_of_mem _ hp)
    have hm : ∀ p ∈ rest, ∀ r : Fin m, lookup p = some r.1 ↔ incidence p r = true :=
      fun p hp => hmatch p (List.mem_cons_of_mem _ hp)
    unfold xorTerms
    have hstep :
        (∑ r : Fin m,
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            ((((t :: rest).filter fun x => incidence x r).length : ℕ) : ZMod 2)) =
        (match lookup t with
          | none => (0 : ZMod 2)
          | some idx => if (bTree.getD 0 idx).testBit i.1 then 1 else 0) +
        (∑ r : Fin m,
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            (((rest.filter fun x => incidence x r).length : ℕ) : ZMod 2)) := by
      have hterm : ∀ r : Fin m,
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            ((((t :: rest).filter fun x => incidence x r).length : ℕ) : ZMod 2) =
          (if incidence t r then
            (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0)
          else 0) +
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            (((rest.filter fun x => incidence x r).length : ℕ) : ZMod 2) := by
        intro r
        simp only [List.filter_cons]
        by_cases hr : incidence t r = true
        · simp [hr, mul_add, add_comm]
        · simp [Bool.eq_false_of_not_eq_true hr]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      cases hf : lookup t with
      | none =>
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : incidence t r ≠ true := fun h => by
          have := (hmatch t ht r).mpr h
          rw [hf] at this
          simp at this
        simp [Bool.eq_false_of_not_eq_true hne]
      | some idx =>
        let r₀ : Fin m := ⟨idx, hbound t ht idx hf⟩
        have hite_r : ∀ r : Fin m,
            (if incidence t r then
              (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0)
            else 0) =
            if r = r₀ then
              (if (bTree.getD 0 idx).testBit i.1 then (1 : ZMod 2) else 0)
            else 0 := by
          intro r
          by_cases hrr : r = r₀
          · subst hrr
            have hz : incidence t r₀ = true := (hmatch t ht r₀).mp hf
            simp [r₀, hz]
          · have hne : incidence t r ≠ true := fun h => by
              have h1 := (hmatch t ht r).mpr h
              rw [hf] at h1
              simp only [Option.some.injEq] at h1
              exact hrr (Fin.ext h1.symm)
            simp [hrr, Bool.eq_false_of_not_eq_true hne]
        simp_rw [hite_r]
        simp
    rw [ih _ hb hm, hstep, ← add_assoc]
    congr 1
    cases lookup t with
    | none => simp
    | some idx =>
      rw [Nat.testBit_xor, ← zmod2_indicator_xor]

end TruthMines.Core.Verification.ColumnMinorChecker
