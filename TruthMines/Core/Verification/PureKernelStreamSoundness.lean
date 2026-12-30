module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Bitwise
public import TruthMines.Core.Verification.PureKernelStreamEngine

/-!
# Mathematical Soundness of the Pure-Kernel WHNF, Radix-Tree, and Bitmask Engine

Establishes full Mathlib soundness for every primitive in
`TruthMines.Core.Verification.PureKernelStreamEngine`:

1. **Order, reciprocal, and strict list helpers**: `natLt_iff`, `natLt_eq_true`, `natLt_eq_false`,
   `maxNat_eq_max`, `one_div_le_recipUpperScale_div_scale`,
   `one_div_le_recipUpperScale_of_le`, `listLen_add`, `listLen_eq`,
   `mem_of_memSorted`, and `strictListNat_eq`.
2. **Even-odd radix lookup and coverage trees (`PTree`)**: `splitEO_lengths`,
   `splitEO_getElem?`, `PTree.lookup_ofList`,
   `ptreeLookupFast_eq`, `strictPTreeList_eq`, `strictPTreeNat_eq`, `PTree.lookup_mapFalse`, and
   `PTree.lookup_markTrue`.
3. **Bitmask range and difference-sieve primitives**: `bitIsSet_iff_testBit`, `allBitsSet_sound`,
   `skipOnes_ge_and_set`, `addNewDiffs_testBit`, and `shiftOrList_testBit`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.PureKernelStream

/-! ### Pure `Nat` Order, Ceiling Reciprocal, and Strict List Soundness -/

private theorem nat_mod_eq (a b : ℕ) : a.mod b = a % b := rfl
private theorem nat_div_eq (a b : ℕ) : a.div b = a / b := rfl

theorem natLt_eq_true {a b : ℕ} : natLt a b = true ↔ a < b := by
  cases h : Nat.ble b a
  · have hle : ¬ b ≤ a := by rw [← Nat.ble_eq, h]; decide
    simp [natLt, h]; omega
  · have hle : b ≤ a := Nat.ble_eq.mp h
    simp [natLt, h]; omega

/-- Compatibility alias for `natLt_eq_true` preserved for `TruthMines.DegreeDiameterBounds`. -/
theorem natLt_iff {a b : ℕ} : natLt a b = true ↔ a < b :=
  natLt_eq_true

theorem natLt_eq_false {a b : ℕ} : natLt a b = false ↔ b ≤ a := by
  simp only [natLt, Bool.not_eq_false', Nat.ble_eq]

theorem maxNat_eq_max (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, Nat.max_eq_right h]
  · have hnb : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)
    rw [hnb]
    simp [Nat.max_eq_left (le_of_lt (Nat.lt_of_not_ge h))]

theorem one_div_le_recipUpperScale_div_scale {scale x : ℕ} (hs : 1 ≤ scale) (hx : 1 ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpperScale scale x : ℝ) / (scale : ℝ) := by
  have hmul_nat : scale ≤ recipUpperScale scale x * x := by
    have hmod := Nat.div_add_mod (scale + x - 1) x
    have hlt : (scale + x - 1) % x < x := Nat.mod_lt _ (by omega)
    unfold recipUpperScale
    rw [Nat.mul_comm]
    omega
  have hx_real : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hs_real : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [div_le_div_iff₀ hx_real hs_real, one_mul]
  exact_mod_cast hmul_nat

theorem one_div_le_recipUpperScale_of_le {scale lb x : ℕ}
    (hs : 1 ≤ scale) (hlb : 1 ≤ lb) (hle : lb ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpperScale scale lb : ℝ) / (scale : ℝ) := by
  have hlb_real : (0 : ℝ) < (lb : ℝ) := by exact_mod_cast hlb
  have hle_real : (lb : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
  exact le_trans (one_div_le_one_div_of_le hlb_real hle_real)
    (one_div_le_recipUpperScale_div_scale hs hlb)

theorem listLen_add {α : Type} :
    ∀ (xs : List α) (acc : ℕ), listLen xs acc = acc + xs.length
  | [], acc => by simp [listLen]
  | _ :: xs, acc => by
    simp only [listLen, forceNatK_eq, Nat.add_eq, listLen_add xs (acc + 1), List.length_cons]
    omega

theorem listLen_eq {α : Type} (xs : List α) : listLen xs 0 = xs.length := by
  simpa using listLen_add xs 0

theorem mem_of_memSorted : ∀ {ns : List ℕ} {y : ℕ}, memSorted ns y = true → y ∈ ns
  | [], _, h => by simp [memSorted] at h
  | x :: xs, y, h => by
    simp only [memSorted] at h
    cases hxy : Nat.beq x y
    · simp only [hxy] at h
      cases hle : Nat.ble x y
      · simp only [hle] at h; cases h
      · simp only [hle] at h
        exact List.mem_cons_of_mem x (mem_of_memSorted h)
    · exact List.mem_cons.mpr (Or.inl (Nat.beq_eq.mp hxy).symm)

theorem strictListNat_eq : ∀ xs : List ℕ, strictListNat xs = some xs
  | [] => rfl
  | x :: xs => by simp [strictListNat, forceNatK_eq, strictListNat_eq xs]

/-! ### `splitEO`, `ChunkTree`, and `WordStream` Soundness -/

theorem splitEO_lengths {α : Type} :
    ∀ xs : List α,
      (splitEO xs).1.length = (xs.length + 1) / 2 ∧
      (splitEO xs).2.length = xs.length / 2
  | [] => by simp [splitEO]
  | a :: rest => by
    rcases splitEO_lengths rest with ⟨h1, h2⟩
    simp only [splitEO]
    cases hsp : splitEO rest with
    | mk ev od =>
      rw [hsp] at h1 h2
      simp only [List.length_cons] at h1 h2 ⊢
      omega

theorem splitEO_getElem? {α : Type} :
    ∀ (xs : List α) (k : ℕ),
      (splitEO xs).1[k]? = xs[2 * k]? ∧
      (splitEO xs).2[k]? = xs[2 * k + 1]?
  | [], _ => by simp [splitEO]
  | _ :: rest, k => by
    have ih := splitEO_getElem? rest
    simp only [splitEO]
    cases hsp : splitEO rest with
    | mk ev od =>
      have hev : ∀ m, ev[m]? = rest[2 * m]? := fun m => by
        have := (ih m).1; simpa [hsp] using this
      have hod : ∀ m, od[m]? = rest[2 * m + 1]? := fun m => by
        have := (ih m).2; simpa [hsp] using this
      cases k with
      | zero =>
        simp [hev 0]
      | succ m =>
        have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have e2 : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by omega
        refine ⟨?_, ?_⟩
        · rw [e1, List.getElem?_cons_succ, List.getElem?_cons_succ, hod m]
        · rw [e2, List.getElem?_cons_succ, hev (m + 1)]

/-! ### `PTree` Lookup, Fast Unrolled Lookup, and Coverage Soundness -/

theorem strictPTreeList_eq : ∀ t : PTree (List ℕ), strictPTreeList t = some t
  | .empty => rfl
  | .leaf xs => by simp [strictPTreeList, strictListNat_eq xs]
  | .node l r => by simp [strictPTreeList, strictPTreeList_eq l, strictPTreeList_eq r]

theorem strictPTreeNat_eq : ∀ t : PTree ℕ, strictPTreeNat t = some t
  | .empty => rfl
  | .leaf _ => by simp [strictPTreeNat, forceNatK_eq]
  | .node l r => by simp [strictPTreeNat, strictPTreeNat_eq l, strictPTreeNat_eq r]

theorem PTree.lookup_ofList {α : Type} :
    ∀ (fuel : ℕ) (xs : List α) (i : ℕ),
      xs.length ≤ 2 ^ fuel → i < xs.length →
      (PTree.ofList fuel xs).lookup i = xs[i]?
  | _, [], _, _, hi => by simp at hi
  | fuel, [_], i, _, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; cases fuel <;> rfl
  | 0, _ :: _ :: _, _, hlen, _ => by
    simp only [List.length_cons, pow_zero] at hlen; omega
  | fuel + 1, a :: b :: rest, i, hlen, hi => by
    have hsp_len := splitEO_lengths (a :: b :: rest)
    have hsp_get := splitEO_getElem? (a :: b :: rest) (i / 2)
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    simp only [PTree.ofList]
    cases hsp : splitEO (a :: b :: rest) with
    | mk ev od =>
      rw [hsp] at hsp_len hsp_get
      dsimp only at hsp_len hsp_get
      simp only [PTree.lookup, nat_mod_eq, nat_div_eq]
      by_cases hev : i % 2 = 0
      · have hbeq : Nat.beq (i % 2) 0 = true := Nat.beq_eq.mpr hev
        rw [hbeq]
        dsimp only
        have hlen1 : ev.length ≤ 2 ^ fuel := by omega
        have hi1 : i / 2 < ev.length := by omega
        rw [PTree.lookup_ofList fuel ev (i / 2) hlen1 hi1, hsp_get.1]
        have heq : 2 * (i / 2) = i := by omega
        rw [heq]
      · have hbeq : Nat.beq (i % 2) 0 = false := by
          have : i % 2 = 1 := by omega
          rw [this]; rfl
        rw [hbeq]
        dsimp only
        have hlen2 : od.length ≤ 2 ^ fuel := by omega
        have hi2 : i / 2 < od.length := by omega
        rw [PTree.lookup_ofList fuel od (i / 2) hlen2 hi2, hsp_get.2]
        have heq : 2 * (i / 2) + 1 = i := by omega
        rw [heq]

private def ptreeDepth {α : Type} : PTree α → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node l r => 1 + max (ptreeDepth l) (ptreeDepth r)

private theorem ptreeLookupFast_eq_aux {α : Type} :
    ∀ (s : ℕ) (t : PTree α), ptreeDepth t ≤ s → ∀ j : ℕ, ptreeLookupFast t j = t.lookup j
  | _, .empty, _, _ => rfl
  | _, .leaf _, _, j => by cases j <;> rfl
  | 0, .node _ _, hs, _ => by simp [ptreeDepth] at hs
  | s + 1, .node .empty r, hs, j => by
    have hr : ptreeDepth r ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s r hr (j / 2)
    · rfl
  | s + 1, .node (.leaf a) r, hs, j => by
    have hr : ptreeDepth r ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s r hr (j / 2)
    · exact ptreeLookupFast_eq_aux s (.leaf a) (by simp [ptreeDepth]) (j / 2)
  | s + 1, .node (.node c0 c2) .empty, hs, j => by
    have hl : ptreeDepth (.node c0 c2) ≤ s := by simp only [ptreeDepth] at hs ⊢; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · rfl
    · exact ptreeLookupFast_eq_aux s (.node c0 c2) hl (j / 2)
  | s + 1, .node (.node c0 c2) (.leaf b), hs, j => by
    have hl : ptreeDepth (.node c0 c2) ≤ s := by simp only [ptreeDepth] at hs ⊢; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s (.leaf b) (by simp [ptreeDepth]) (j / 2)
    · exact ptreeLookupFast_eq_aux s (.node c0 c2) hl (j / 2)
  | s + 1, .node (.node c0 c2) (.node c1 c3), hs, j => by
    have h0 : ptreeDepth c0 ≤ s := by simp [ptreeDepth] at hs; omega
    have h1 : ptreeDepth c1 ≤ s := by simp [ptreeDepth] at hs; omega
    have h2 : ptreeDepth c2 ≤ s := by simp [ptreeDepth] at hs; omega
    have h3 : ptreeDepth c3 ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    have hj4 : (j / 2) / 2 = j / 4 := by omega
    have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hcases with hc0 | hc1 | hc2 | hc3
    · have hm1 : j % 2 = 0 := by omega
      have hm2 : (j / 2) % 2 = 0 := by omega
      rw [hc0, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c0 h0 (j / 4)
    · have hm1 : j % 2 = 1 := by omega
      have hm2 : (j / 2) % 2 = 0 := by omega
      rw [hc1, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c1 h1 (j / 4)
    · have hm1 : j % 2 = 0 := by omega
      have hm2 : (j / 2) % 2 = 1 := by omega
      rw [hc2, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c2 h2 (j / 4)
    · have hm1 : j % 2 = 1 := by omega
      have hm2 : (j / 2) % 2 = 1 := by omega
      rw [hc3, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c3 h3 (j / 4)

theorem ptreeLookupFast_eq {α : Type} (t : PTree α) (j : ℕ) :
    ptreeLookupFast t j = t.lookup j :=
  ptreeLookupFast_eq_aux (ptreeDepth t) t (le_refl _) j

theorem lookup_mapFalse {α : Type} (t : PTree α) (j : ℕ) :
    t.mapFalse.lookup j = (t.lookup j).map (fun _ => false) := by
  induction t generalizing j with
  | empty => rfl
  | leaf _ => cases j <;> rfl
  | node l r ihl ihr =>
    simp only [PTree.mapFalse, PTree.lookup, nat_mod_eq, nat_div_eq]
    cases Nat.beq (j % 2) 0
    · exact ihr (j / 2)
    · exact ihl (j / 2)

theorem lookup_markTrue {s s' : PTree Bool} {j : ℕ} (h : s.markTrue j = some s') :
    s.lookup j = some false ∧
      ∀ k, s'.lookup k = if k = j then some true else s.lookup k := by
  induction s generalizing s' j with
  | empty => simp [PTree.markTrue] at h
  | leaf b =>
    cases b with
    | false =>
      cases j with
      | zero =>
        simp only [PTree.markTrue, Option.some.injEq] at h
        subst h
        refine ⟨rfl, fun k => ?_⟩
        cases k <;> rfl
      | succ _ => simp [PTree.markTrue] at h
    | true =>
      cases j <;> simp [PTree.markTrue] at h
  | node l r ihl ihr =>
    simp only [PTree.markTrue, nat_mod_eq, nat_div_eq] at h
    by_cases hje : Nat.beq (j % 2) 0 = true
    · rw [hje] at h
      dsimp only at h
      cases hm : l.markTrue (j / 2) with
      | none => rw [hm] at h; simp at h
      | some l' =>
        rw [hm] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases ihl hm with ⟨hlj, hlk⟩
        have hjmod : j % 2 = 0 := Nat.beq_eq.mp hje
        refine ⟨?_, fun k => ?_⟩
        · simp [PTree.lookup, nat_mod_eq, nat_div_eq, hje, hlj]
        · simp only [PTree.lookup, nat_mod_eq, nat_div_eq]
          by_cases hke : Nat.beq (k % 2) 0 = true
          · have hkmod : k % 2 = 0 := Nat.beq_eq.mp hke
            rw [hke]; dsimp only
            rw [hlk (k / 2)]
            have hiff : k / 2 = j / 2 ↔ k = j := by omega
            by_cases hkj : k = j
            · subst hkj; simp
            · have hne : k / 2 ≠ j / 2 := fun hh => hkj (hiff.mp hh)
              simp [hkj, hne]
          · have hkne : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr hke
            have hkmod : k % 2 ≠ 0 := fun hh => hke (Nat.beq_eq.mpr hh)
            have hkj : k ≠ j := by omega
            rw [hkne]; dsimp only
            simp [hkj]
    · have hjne : Nat.beq (j % 2) 0 = false := Bool.eq_false_iff.mpr hje
      rw [hjne] at h
      dsimp only at h
      cases hm : r.markTrue (j / 2) with
      | none => rw [hm] at h; simp at h
      | some r' =>
        rw [hm] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases ihr hm with ⟨hrj, hrk⟩
        have hjmod : j % 2 = 1 := by
          have : j % 2 ≠ 0 := fun hh => hje (Nat.beq_eq.mpr hh)
          omega
        refine ⟨?_, fun k => ?_⟩
        · simp [PTree.lookup, nat_mod_eq, nat_div_eq, hjne, hrj]
        · simp only [PTree.lookup, nat_mod_eq, nat_div_eq]
          by_cases hke : Nat.beq (k % 2) 0 = true
          · have hkmod : k % 2 = 0 := Nat.beq_eq.mp hke
            have hkj : k ≠ j := by omega
            rw [hke]; dsimp only
            simp [hkj]
          · have hkne : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr hke
            have hkmod : k % 2 = 1 := by
              have : k % 2 ≠ 0 := fun hh => hke (Nat.beq_eq.mpr hh)
              omega
            rw [hkne]; dsimp only
            rw [hrk (k / 2)]
            have hiff : k / 2 = j / 2 ↔ k = j := by omega
            by_cases hkj : k = j
            · subst hkj; simp
            · have hne : k / 2 ≠ j / 2 := fun hh => hkj (hiff.mp hh)
              simp [hkj, hne]

/-! ### Bitmask Range and Difference-Sieve Soundness -/

theorem bitIsSet_iff_testBit (mask z : ℕ) :
    bitIsSet mask z = true ↔ mask.testBit z = true := by
  unfold bitIsSet
  have h1 : Nat.land (Nat.shiftRight mask z) 1 = (mask >>> z) % 2 :=
    Nat.and_one_is_mod (mask >>> z)
  have h2 : (1 &&& (mask >>> z)) = (mask >>> z) % 2 := by
    rw [Nat.and_comm]
    exact Nat.and_one_is_mod (mask >>> z)
  rw [Nat.beq_eq, h1, Nat.testBit, h2]
  have hlt : (mask >>> z) % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [bne_iff_ne, ne_eq]
  omega

theorem allBitsSet_sound {mask lo hi : ℕ} (h : allBitsSet mask lo hi = true) :
    ∀ z : ℕ, lo ≤ z → z < hi → mask.testBit z = true := by
  intro z hlo hhi
  unfold allBitsSet at h
  have hnot : Nat.ble hi lo = false := Bool.eq_false_iff.mpr fun hle => by
    have := Nat.ble_eq.mp hle; omega
  rw [hnot] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at h
  have h1 : (1 : ℕ) <<< (hi - lo) - 1 = 2 ^ (hi - lo) - 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hbit := congrArg (fun n => n.testBit (z - lo)) h
  change (((mask >>> lo) &&& (1 <<< (hi - lo) - 1)).testBit (z - lo) =
    (1 <<< (hi - lo) - 1).testBit (z - lo)) at hbit
  rw [h1, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hbit
  have hsub : lo + (z - lo) = z := by omega
  have hlt : decide (z - lo < hi - lo) = true := decide_eq_true (by omega)
  rw [hsub, hlt, Bool.and_true] at hbit
  exact hbit

theorem skipOnes_ge_and_set (mask limit : ℕ) :
    ∀ (fuel cur : ℕ), cur ≤ skipOnes mask limit fuel cur ∧
      ∀ z : ℕ, cur ≤ z → z < skipOnes mask limit fuel cur → mask.testBit z = true
  | 0, cur => ⟨le_rfl, fun _ hlo hhi => absurd hhi (not_lt_of_ge hlo)⟩
  | fuel + 1, cur => by
    unfold skipOnes
    split_ifs with h
    · simp only [Bool.and_eq_true, bitIsSet_iff_testBit] at h
      obtain ⟨hle, hset⟩ := skipOnes_ge_and_set mask limit fuel (cur + 1)
      refine ⟨by omega, fun z hlo hhi => ?_⟩
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact h.2
      · exact hset z (by omega) hhi
    · exact ⟨le_rfl, fun _ hlo hhi => absurd hhi (not_lt_of_ge hlo)⟩

theorem addNewDiffs_testBit (cand : ℕ) :
    ∀ (xs : List ℕ) (acc d : ℕ),
      (addNewDiffs cand xs acc).testBit d = true ↔
        acc.testBit d = true ∨ ∃ s ∈ xs, cand - s = d
  | [], acc, d => by simp [addNewDiffs]
  | s :: ss, acc, d => by
    simp only [addNewDiffs, addNewDiffs_testBit cand ss, List.mem_cons]
    have hor : (Nat.lor acc (Nat.shiftLeft 1 (cand - s))).testBit d =
        (acc.testBit d || ((1 : ℕ) <<< (cand - s)).testBit d) := Nat.testBit_or _ _ _
    have hsh : ((1 : ℕ) <<< (cand - s)).testBit d = decide (cand - s = d) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    rw [hor, hsh]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl rfl, h⟩
      · exact Or.inr ⟨u, Or.inr hu, rfl⟩
    · rintro (h | ⟨u, rfl | hu, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨u, hu, rfl⟩

theorem shiftOrList_testBit (mask : ℕ) :
    ∀ (xs : List ℕ) (acc z : ℕ),
      (shiftOrList mask xs acc).testBit z = true ↔
        acc.testBit z = true ∨ ∃ s ∈ xs, s ≤ z ∧ mask.testBit (z - s) = true
  | [], acc, z => by simp [shiftOrList]
  | s :: ss, acc, z => by
    simp only [shiftOrList, shiftOrList_testBit mask ss, List.mem_cons]
    have hor : (Nat.lor acc (Nat.shiftLeft mask s)).testBit z =
        (acc.testBit z || (mask <<< s).testBit z) := Nat.testBit_or _ _ _
    rw [hor, Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro ((h | ⟨hle, hm⟩) | ⟨u, hu, hle, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl rfl, hle, hm⟩
      · exact Or.inr ⟨u, Or.inr hu, hle, hm⟩
    · rintro (h | ⟨u, rfl | hu, hle, hm⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hle, hm⟩)
      · exact Or.inr ⟨u, hu, hle, hm⟩

end TruthMines.Core.Verification.PureKernelStream
