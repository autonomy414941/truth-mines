import Mathlib.Data.Finset.Basic
import TruthMines.ScholzAdditionChains.PolynomialHansenCheckAndBarriers

/-!
# Clift's `m = 47` Impossible Building-Block Chain and Symbolic `n = 9,307,543` Mersenne Chain

This module formalizes two landmark higher-order phenomena discovered by Neill M. Clift (2009–2011)
in the study of **Scholz's Conjecture on Addition Chains** (`ℓ(2^n - 1) ≤ n - 1 + ℓ(n)`):

1. **General-to-Strictly-Increasing Addition-Chain Compression & `m = 47` Building-Block Obstruction**:
   - `strictAdditionChain_compression`: every general addition chain `c` for `n` compresses to a
     strictly increasing addition chain `s` for `n` with `s.length ≤ c.length` that retains every
     entry `x ∈ c` satisfying `x ≤ n`.
   - `chainLength_fortySeven_eq_eight`: pure-kernel exhaustive bounded DFS (`276` states) proves
     `chainLength 47 = 8` over all general addition chains.
   - `no_optimal_fortySeven_chain_contains_eleven_and_twentyFour`: pure-kernel exhaustive bounded
     DFS (`4,497` states) proves that **no** length-`8` addition chain for `47` contains both `11`
     and `24`, whereas Clift's length-`54` Mersenne addition chain (`chainLength (2^47 - 1) ≤ 54`)
     assembles `2^47 - 1` from the shifted Mersenne blocks `2^3(2^11 - 1)`, `2^2(2^23 - 1)`, and
     `2^24 - 1`.
2. **Symbolic Shifted-Mersenne Verification of Clift's Strict-Inequality Witness `n = 9,307,543`**:
   - Proves unconditionally in the pure kernel (`clift_nineMillion_mersenne_upper_bound`) that
     `chainLength (2 ^ 9307543 - 1) ≤ 9307570`, together with `chainLength 9307543 ≤ 29` and the
     conditional strict-inequality reduction
     `29 ≤ chainLength 9307543 → chainLength (2 ^ 9307543 - 1) < 9307543 - 1 + chainLength 9307543`.
-/

set_option autoImplicit false

namespace TruthMines.ScholzAdditionChains

/-! ## Section A: General-to-Strictly-Increasing Addition-Chain Compression -/

/-- In a `List.Pairwise (· < ·)` list `s`, `i < j < s.length` implies `s[i] < s[j]`. -/
theorem pairwise_lt_getD :
    ∀ {s : List ℕ}, s.Pairwise (· < ·) →
      ∀ {i j : ℕ}, i < j → j < s.length → s.getD i 0 < s.getD j 0
  | [], _, _, _, hij, hj => by simp at hj
  | x :: xs, hPair, 0, j + 1, _, hj => by
      rw [List.pairwise_cons] at hPair
      simp only [List.length_cons] at hj
      have hjLt : j < xs.length := by omega
      have hMem : xs.getD j 0 ∈ xs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]
        exact List.getElem_mem hjLt
      simpa using hPair.1 _ hMem
  | x :: xs, hPair, i + 1, j + 1, hij, hj => by
      rw [List.pairwise_cons] at hPair
      simp only [List.length_cons] at hj
      exact pairwise_lt_getD hPair.2 (by omega) (by omega)

/-- Membership `x ∈ s` yields an index `idx < s.length` with `s.getD idx 0 = x`. -/
theorem exists_index_getD_of_mem :
    ∀ {s : List ℕ} {x : ℕ}, x ∈ s → ∃ idx : ℕ, idx < s.length ∧ s.getD idx 0 = x
  | [], _, hMem => by simp at hMem
  | y :: ys, x, hMem => by
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTail
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨idx, hLt, hEq⟩ := exists_index_getD_of_mem hTail
        exact ⟨idx + 1, by simp; omega, hEq⟩

/-- **Universal Strictly-Increasing Chain Compression Theorem**:
Every general addition chain `c` for `n` compresses to a strictly increasing addition chain `s`
for `n` with `s.length ≤ c.length` containing every entry `x ∈ c` with `x ≤ n`. -/
theorem strictAdditionChain_compression {c : List ℕ} {n : ℕ} (hc : IsAdditionChain c n) :
    ∃ s : List ℕ,
      IsStrictAdditionChain s n ∧
        s.length ≤ c.length ∧
        ∀ x ∈ c, x ≤ n → x ∈ s := by
  have hLenPos : 1 ≤ c.length := hc.1
  have hnPos : 1 ≤ n := additionChain_target_pos hc
  let pred : ℕ → Bool := fun x => decide (1 ≤ x ∧ ∃ t : ℕ, t < c.length ∧ c.getD t 0 = x)
  let s : List ℕ := (List.range (n + 1)).filter pred
  have hMemIff : ∀ x : ℕ, x ∈ s ↔ x ≤ n ∧ 1 ≤ x ∧ ∃ t : ℕ, t < c.length ∧ c.getD t 0 = x := by
    intro x
    simp only [s, pred, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hLt, hOne, hEx⟩; exact ⟨by omega, hOne, hEx⟩
    · rintro ⟨hLe, hOne, hEx⟩; exact ⟨by omega, hOne, hEx⟩
  have hPair : s.Pairwise (· < ·) := List.Pairwise.filter pred List.pairwise_lt_range
  have hNodup : s.Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hPair
  have hOneMem : 1 ∈ s := (hMemIff 1).mpr ⟨hnPos, le_refl 1, 0, by omega, hc.2.1⟩
  have hTargetMem : n ∈ s :=
    (hMemIff n).mpr ⟨le_refl n, hnPos, c.length - 1, by omega, hc.2.2.1⟩
  have hsLenPos : 1 ≤ s.length := by
    cases hS : s with
    | nil => rw [hS] at hOneMem; simp at hOneMem
    | cons _ _ => simp
  have hsSubC : ∀ x ∈ s, x ∈ c := by
    intro x hx
    obtain ⟨_, _, t, htLt, rfl⟩ := (hMemIff x).mp hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htLt]
    exact List.getElem_mem htLt
  have hsLenLe : s.length ≤ c.length := by
    have hCardS : s.toFinset.card = s.length := List.toFinset_card_of_nodup hNodup
    have hSubFin : s.toFinset ⊆ c.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hsSubC x hx
    have hLe1 : s.toFinset.card ≤ c.toFinset.card := Finset.card_le_card hSubFin
    have hLe2 : c.toFinset.card ≤ c.length := List.toFinset_card_le c
    omega
  have hsZero : s.getD 0 0 = 1 := by
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := exists_index_getD_of_mem hOneMem
    by_cases hZ : idx = 0
    · subst hZ; exact hIdxEq
    · have hLt := pairwise_lt_getD hPair (i := 0) (j := idx) (by omega) hIdxLt
      have hHeadMem : s.getD 0 0 ∈ s := by
        have hZeroLt : 0 < s.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hZeroLt]
        exact List.getElem_mem hZeroLt
      have hGeOne := ((hMemIff (s.getD 0 0)).mp hHeadMem).2.1
      omega
  have hsLast : s.getD (s.length - 1) 0 = n := by
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := exists_index_getD_of_mem hTargetMem
    by_cases hTop : idx = s.length - 1
    · subst hTop; exact hIdxEq
    · have hLt := pairwise_lt_getD hPair (i := idx) (j := s.length - 1) (by omega) (by omega)
      have hLastMem : s.getD (s.length - 1) 0 ∈ s := by
        have hLastLt : s.length - 1 < s.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLastLt]
        exact List.getElem_mem hLastLt
      have hLeN := ((hMemIff (s.getD (s.length - 1) 0)).mp hLastMem).1
      omega
  refine ⟨s, ⟨⟨hsLenPos, hsZero, hsLast, fun i hiLo hiHi => ?_⟩, fun i hiLo hiHi => ?_⟩,
    hsLenLe, fun x hxMem hxLe => ?_⟩
  · have hxMemS : s.getD i 0 ∈ s := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiHi]
      exact List.getElem_mem hiHi
    obtain ⟨hxLeN, _, t, htLt, htEq⟩ := (hMemIff (s.getD i 0)).mp hxMemS
    have hxGtOne : 1 < s.getD i 0 := by
      have hLt := pairwise_lt_getD hPair (i := 0) (j := i) (by omega) hiHi
      rwa [hsZero] at hLt
    have htPos : 1 ≤ t := by
      by_cases htZ : t = 0
      · subst htZ; rw [hc.2.1] at htEq; omega
      · omega
    obtain ⟨tj, tk, htjLt, htkLt, hcSum⟩ := hc.2.2.2 t htPos htLt
    have hPosJ := additionChain_entry_pos hc (lt_trans htjLt htLt)
    have hPosK := additionChain_entry_pos hc (lt_trans htkLt htLt)
    have hJMemS : c.getD tj 0 ∈ s :=
      (hMemIff (c.getD tj 0)).mpr ⟨by omega, hPosJ, tj, lt_trans htjLt htLt, rfl⟩
    have hKMemS : c.getD tk 0 ∈ s :=
      (hMemIff (c.getD tk 0)).mpr ⟨by omega, hPosK, tk, lt_trans htkLt htLt, rfl⟩
    obtain ⟨j, hjLtS, hjEq⟩ := exists_index_getD_of_mem hJMemS
    obtain ⟨k, hkLtS, hkEq⟩ := exists_index_getD_of_mem hKMemS
    have hjLtI : j < i := by
      by_contra hNotLt
      by_cases hEq : j = i
      · subst hEq; omega
      · have hGt := pairwise_lt_getD hPair (i := i) (j := j) (by omega) hjLtS
        omega
    have hkLtI : k < i := by
      by_contra hNotLt
      by_cases hEq : k = i
      · subst hEq; omega
      · have hGt := pairwise_lt_getD hPair (i := i) (j := k) (by omega) hkLtS
        omega
    exact ⟨j, k, hjLtI, hkLtI, by omega⟩
  · exact pairwise_lt_getD hPair (i := i - 1) (j := i) (by omega) hiHi
  · obtain ⟨t, htLt, rfl⟩ := exists_index_getD_of_mem hxMem
    exact (hMemIff (c.getD t 0)).mpr ⟨hxLe, additionChain_entry_pos hc htLt, t, htLt, rfl⟩

/-! ## Section B: Exhaustive Waypoint-Pruned Strictly-Increasing DFS and `m = 47` Obstruction -/

/-- Bounded exhaustive DFS over strictly increasing addition chains ending at `target` within `rem`
further steps from reversed prefix `rev`, subject to mandatory ordered waypoints `wpA, wpB ∈ s`
(so no step from `cur < wpA` can jump past `wpA`, and no step from `cur < wpB` can jump past
`wpB`). Setting `wpA = wpB = target` searches all strictly increasing chains for `target`. -/
def strictWaypointDFS (wpA wpB target : ℕ) : ℕ → List ℕ → Bool
  | 0, rev => rev.headD 0 == target
  | rem + 1, rev =>
      let cur := rev.headD 0
      (cur == target) ||
        let cap := if cur < wpA then wpA else if cur < wpB then wpB else target
        rev.any (fun x =>
          rev.any (fun y =>
            Nat.ble y x &&
              Nat.ble (cur + 1) (x + y) &&
              Nat.ble (x + y) cap &&
              Nat.ble target ((x + y) * 2 ^ rem) &&
              strictWaypointDFS wpA wpB target rem ((x + y) :: rev)))

/-- In a strictly increasing addition chain `s`, if `s[idx] < w` and `w ∈ s` (`idx + 1 < s.length`),
then the immediate next entry satisfies `s[idx + 1] ≤ w`. -/
theorem strictAdditionChain_next_le_waypoint {s : List ℕ} {n idx w : ℕ}
    (hs : IsStrictAdditionChain s n) (hNxtLt : idx + 1 < s.length)
    (hMemW : w ∈ s) (hCurLtW : s.getD idx 0 < w) :
    s.getD (idx + 1) 0 ≤ w := by
  obtain ⟨jw, hjwLt, hjwEq⟩ := exists_index_getD_of_mem hMemW
  have hIdxLtJw : idx < jw := by
    by_contra hNotLt
    have hGe := strictAdditionChain_mono hs (j := jw) (i := idx) (by omega) (by omega)
    omega
  have hLe := strictAdditionChain_mono hs (j := idx + 1) (i := jw) (by omega) hjwLt
  omega

/-- Doubling growth bound from any index `m` in a strictly increasing addition chain `s`:
`m + d < s.length → s[m + d] ≤ s[m] * 2^d`. -/
theorem strictAdditionChain_growth {s : List ℕ} {n : ℕ} (hs : IsStrictAdditionChain s n) :
    ∀ {m : ℕ} (d : ℕ), m + d < s.length → s.getD (m + d) 0 ≤ s.getD m 0 * 2 ^ d
  | m, 0, _ => by simp
  | m, d + 1, hLt => by
      obtain ⟨j, k, hjLt, hkLt, hSum⟩ := hs.1.2.2.2 (m + (d + 1)) (by omega) hLt
      have hjLe := strictAdditionChain_mono hs (j := j) (i := m + d) (by omega) (by omega)
      have hkLe := strictAdditionChain_mono hs (j := k) (i := m + d) (by omega) (by omega)
      have hPrev := strictAdditionChain_growth hs (m := m) d (by omega)
      have hPow : s.getD m 0 * 2 ^ (d + 1) = 2 * (s.getD m 0 * 2 ^ d) := by
        rw [Nat.pow_succ]; ring
      omega

/-- Reversed prefix `[s[idx], s[idx - 1], ..., s[0]]` of a list `s`. -/
def revPrefix (s : List ℕ) : ℕ → List ℕ
  | 0 => [s.getD 0 0]
  | idx + 1 => s.getD (idx + 1) 0 :: revPrefix s idx

theorem headD_revPrefix (s : List ℕ) :
    ∀ idx : ℕ, (revPrefix s idx).headD 0 = s.getD idx 0
  | 0 => rfl
  | _ + 1 => rfl

theorem mem_revPrefix_of_le (s : List ℕ) :
    ∀ {idx j : ℕ}, j ≤ idx → s.getD j 0 ∈ revPrefix s idx
  | 0, j, hj => by
      have hjZ : j = 0 := by omega
      subst hjZ
      simp [revPrefix]
  | idx + 1, j, hj => by
      by_cases hTop : j = idx + 1
      · subst hTop; simp [revPrefix]
      · exact List.mem_cons_of_mem _ (mem_revPrefix_of_le s (by omega))

/-- Completeness of `strictWaypointDFS` along `revPrefix s idx` whenever `wpA ∈ s` and `wpB ∈ s`. -/
theorem strictWaypointDFS_complete_aux {s : List ℕ} {wpA wpB target : ℕ}
    (hs : IsStrictAdditionChain s target) (hMemA : wpA ∈ s) (hMemB : wpB ∈ s) :
    ∀ (rem idx : ℕ), idx < s.length → s.length - 1 - idx ≤ rem →
      strictWaypointDFS wpA wpB target rem (revPrefix s idx) = true
  | 0, idx, hIdxLt, hRem => by
      have hTop : idx = s.length - 1 := by omega
      subst hTop
      dsimp [strictWaypointDFS]
      rw [headD_revPrefix, hs.1.2.2.1]
      simp
  | rem + 1, idx, hIdxLt, hRem => by
      by_cases hTop : idx = s.length - 1
      · subst hTop
        dsimp [strictWaypointDFS]
        rw [Bool.or_eq_true]
        left
        rw [headD_revPrefix, hs.1.2.2.1]
        simp
      · dsimp [strictWaypointDFS]
        rw [Bool.or_eq_true]
        right
        rw [headD_revPrefix]
        let cur := s.getD idx 0
        let nxt := s.getD (idx + 1) 0
        have hNxtLtLen : idx + 1 < s.length := by omega
        have hStepInc : cur + 1 ≤ nxt := by
          have h := hs.2 (idx + 1) (by omega) hNxtLtLen
          dsimp at h
          dsimp [cur, nxt]
          omega
        have hNxtLeCap : nxt ≤ (if cur < wpA then wpA else if cur < wpB then wpB else target) := by
          split_ifs with hLtA hLtB
          · exact strictAdditionChain_next_le_waypoint hs hNxtLtLen hMemA hLtA
          · exact strictAdditionChain_next_le_waypoint hs hNxtLtLen hMemB hLtB
          · have h := strictAdditionChain_mono hs (j := idx + 1) (i := s.length - 1)
              (by omega) (by omega)
            rwa [hs.1.2.2.1] at h
        have hTargetLeScale : target ≤ nxt * 2 ^ rem := by
          let d := s.length - 1 - (idx + 1)
          have hdEq : (idx + 1) + d = s.length - 1 := by dsimp [d]; omega
          have hGrow := strictAdditionChain_growth hs (m := idx + 1) d (by omega)
          rw [hdEq, hs.1.2.2.1] at hGrow
          have hPowMono : 2 ^ d ≤ 2 ^ rem :=
            Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
          exact le_trans hGrow (Nat.mul_le_mul_left nxt hPowMono)
        obtain ⟨j, k, hjLt, hkLt, hSum⟩ := hs.1.2.2.2 (idx + 1) (by omega) hNxtLtLen
        have hMemJ : s.getD j 0 ∈ revPrefix s idx := mem_revPrefix_of_le s (by omega)
        have hMemK : s.getD k 0 ∈ revPrefix s idx := mem_revPrefix_of_le s (by omega)
        have hRec : strictWaypointDFS wpA wpB target rem (nxt :: revPrefix s idx) = true :=
          strictWaypointDFS_complete_aux hs hMemA hMemB rem (idx + 1) hNxtLtLen (by omega)
        simp only [List.any_eq_true, Bool.and_eq_true, Nat.ble_eq]
        by_cases hKJ : s.getD k 0 ≤ s.getD j 0
        · refine ⟨s.getD j 0, hMemJ, s.getD k 0, hMemK, ?_⟩
          have hEqNxt : s.getD j 0 + s.getD k 0 = nxt := hSum.symm
          rw [hEqNxt]
          exact ⟨⟨⟨⟨hKJ, hStepInc⟩, hNxtLeCap⟩, hTargetLeScale⟩, hRec⟩
        · refine ⟨s.getD k 0, hMemK, s.getD j 0, hMemJ, ?_⟩
          have hJK : s.getD j 0 ≤ s.getD k 0 := by omega
          have hEqNxt : s.getD k 0 + s.getD j 0 = nxt := by dsimp [nxt]; omega
          rw [hEqNxt]
          exact ⟨⟨⟨⟨hJK, hStepInc⟩, hNxtLeCap⟩, hTargetLeScale⟩, hRec⟩

/-- Top-level completeness of `strictWaypointDFS` starting from `[1]`. -/
theorem strictWaypointDFS_complete_from_one {s : List ℕ} {wpA wpB target rem : ℕ}
    (hs : IsStrictAdditionChain s target) (hLen : s.length - 1 ≤ rem)
    (hMemA : wpA ∈ s) (hMemB : wpB ∈ s) :
    strictWaypointDFS wpA wpB target rem [1] = true := by
  have hZero : revPrefix s 0 = [1] := by
    dsimp [revPrefix]
    rw [hs.1.2.1]
  rw [← hZero]
  exact strictWaypointDFS_complete_aux hs hMemA hMemB rem 0 (by have := hs.1.1; omega) (by omega)

/-- Explicit length-`8` addition chain `[1, 2, 3, 5, 10, 20, 23, 46, 47]` for `47`. -/
def fortySevenOptimalWitness : List ℕ :=
  [1, 2, 3, 5, 10, 20, 23, 46, 47]

theorem strictWaypointDFS_fortySeven_seven_eq_false :
    strictWaypointDFS 47 47 47 7 [1] = false := by
  decide +kernel

theorem strictWaypointDFS_fortySeven_eight_eleven_twentyFour_eq_false :
    strictWaypointDFS 11 24 47 8 [1] = false := by
  decide +kernel

/-- **Exact Optimal Addition-Chain Length of `47`**: `chainLength 47 = 8` over all general addition
chains. -/
theorem chainLength_fortySeven_eq_eight :
    chainLength 47 = 8 := by
  have hCheck : checkStrictAdditionChainBool fortySevenOptimalWitness 47 = true := by
    decide +kernel
  have hValid : IsAdditionChain fortySevenOptimalWitness 47 :=
    (checkStrictAdditionChainBool_sound hCheck).1
  have hUpper : chainLength 47 ≤ 8 := by
    have hLe := chainLength_le_of_isAdditionChain hValid
    have hLen : fortySevenOptimalWitness.length - 1 = 8 := rfl
    omega
  have hLower : 8 ≤ chainLength 47 := by
    obtain ⟨cOpt, hcOpt, hOptEq⟩ := exists_optimal_additionChain (n := 47) (by decide)
    by_contra hLt
    obtain ⟨s, hsStrict, hsLenLe, _⟩ := strictAdditionChain_compression hcOpt
    have hsRem : s.length - 1 ≤ 7 := by omega
    have hTargetMem : 47 ∈ s := by
      have hTopLt : s.length - 1 < s.length := by have := hsStrict.1.1; omega
      have hMemLast : s.getD (s.length - 1) 0 ∈ s := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopLt]
        exact List.getElem_mem hTopLt
      rwa [hsStrict.1.2.2.1] at hMemLast
    have hTrue := strictWaypointDFS_complete_from_one hsStrict hsRem hTargetMem hTargetMem
    rw [strictWaypointDFS_fortySeven_seven_eq_false] at hTrue
    simp at hTrue
  omega

/-- **Clift's `m = 47` Optimal Building-Block Obstruction**:
No general addition chain `c` for `47` of optimal length `c.length - 1 ≤ 8` (`= chainLength 47`)
can simultaneously contain both `11` and `24`. -/
theorem no_optimal_fortySeven_chain_contains_eleven_and_twentyFour
    {c : List ℕ} (hc : IsAdditionChain c 47) (hOpt : c.length - 1 ≤ chainLength 47) :
    ¬ (11 ∈ c ∧ 24 ∈ c) := by
  rw [chainLength_fortySeven_eq_eight] at hOpt
  rintro ⟨hMemEleven, hMemTwentyFour⟩
  obtain ⟨s, hsStrict, hsLenLe, hKeep⟩ := strictAdditionChain_compression hc
  have hElevenS : 11 ∈ s := hKeep 11 hMemEleven (by decide)
  have hTwentyFourS : 24 ∈ s := hKeep 24 hMemTwentyFour (by decide)
  have hTrue :=
    strictWaypointDFS_complete_from_one hsStrict (rem := 8) (by omega) hElevenS hTwentyFourS
  rw [strictWaypointDFS_fortySeven_eight_eleven_twentyFour_eq_false] at hTrue
  simp at hTrue

/-! ## Section C: Symbolic Shifted-Mersenne Verification of `2^47 - 1` and `2^9307543 - 1` -/

/-- Single symbolic shifted-Mersenne step: given `c` ending at `2^s * (2^b - 1)` and containing
`2^t * (2^a - 1)` with `s + d = a + t` (`1 ≤ d`), `d` doublings of the top entry followed by one
addition produces an addition chain for `2^t * (2^(a + b) - 1)` of length `c.length + (d + 1)`,
preserving all prior `InChain` witnesses. -/
theorem isAdditionChain_shifted_step {c : List ℕ} {s b d a t : ℕ}
    (hc : IsAdditionChain c (2 ^ s * (2 ^ b - 1)))
    (hdPos : 1 ≤ d)
    (hShiftEq : s + d = a + t)
    (hBlock : InChain c (2 ^ t * (2 ^ a - 1))) :
    ∃ cNext : List ℕ,
      IsAdditionChain cNext (2 ^ t * (2 ^ (a + b) - 1)) ∧
        cNext.length = c.length + (d + 1) ∧
        (∀ z : ℕ, InChain c z → InChain cNext z) ∧
        InChain cNext (2 ^ t * (2 ^ (a + b) - 1)) := by
  have hTop : InChain c (2 ^ s * (2 ^ b - 1)) := inChain_target hc
  obtain ⟨cMid, hcMid, hLenMid, hSubMid, hPowMid⟩ :=
    isAdditionChain_append_doublings hc hTop d
  have hdNe : d ≠ 0 := by omega
  simp only [hdNe, ↓reduceIte] at hcMid
  have hProd : 2 ^ d * (2 ^ s * (2 ^ b - 1)) = 2 ^ (a + t) * (2 ^ b - 1) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm d s, hShiftEq]
  rw [hProd] at hcMid
  have hMidTop : InChain cMid (2 ^ (a + t) * (2 ^ b - 1)) := inChain_target hcMid
  have hMidBlock : InChain cMid (2 ^ t * (2 ^ a - 1)) := hSubMid _ hBlock
  obtain ⟨cNext, hcNext, hLenNext, hSubNext, hInNext⟩ :=
    isAdditionChain_append_sum hcMid hMidTop hMidBlock
  rw [shifted_mersenne_glue a b t, Nat.add_comm a b] at hcNext hInNext
  -- Note: `a + b` vs `b + a` — rewrite back to `a + b`!
  rw [Nat.add_comm b a] at hcNext hInNext
  exact ⟨cNext, hcNext, by omega, fun z hz => hSubNext z (hSubMid z hz), hInNext⟩

/-- `k` iterated Mersenne doublings `m -> 2m -> 4m -> ... -> 2^k * m`: starting from any addition
chain `c` for `2^m - 1` (`1 ≤ m`), produces an addition chain for `2^(2^k * m) - 1` of length
`c.length + ((2^k - 1) * m + k)`, preserving all prior `InChain` witnesses. -/
theorem isAdditionChain_mersenne_iterated_doubling {c : List ℕ} {m : ℕ} (hmPos : 1 ≤ m)
    (hc : IsAdditionChain c (2 ^ m - 1)) :
    ∀ k : ℕ,
      ∃ cNext : List ℕ,
        IsAdditionChain cNext (2 ^ (2 ^ k * m) - 1) ∧
          cNext.length = c.length + ((2 ^ k - 1) * m + k) ∧
          (∀ z : ℕ, InChain c z → InChain cNext z) ∧
          InChain cNext (2 ^ (2 ^ k * m) - 1)
  | 0 => by
      refine ⟨c, by simpa using hc, by simp, fun _ hz => hz, ?_⟩
      simpa using inChain_target hc
  | k + 1 => by
      obtain ⟨cPrev, hcPrev, hLenPrev, hSubPrev, hInPrev⟩ :=
        isAdditionChain_mersenne_iterated_doubling hmPos hc k
      let bigM := 2 ^ k * m
      have hPowPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hBigMPos : 1 ≤ bigM := Nat.mul_le_mul hPowPos hmPos
      have hcPrevShifted : IsAdditionChain cPrev (2 ^ 0 * (2 ^ bigM - 1)) := by
        simpa [bigM] using hcPrev
      have hInPrevShifted : InChain cPrev (2 ^ 0 * (2 ^ bigM - 1)) := by
        simpa [bigM] using hInPrev
      obtain ⟨cNext, hcNext, hLenNext, hSubNext, hInNext⟩ :=
        isAdditionChain_shifted_step hcPrevShifted hBigMPos
          (a := bigM) (t := 0) (by omega) hInPrevShifted
      have hExp : bigM + bigM = 2 ^ (k + 1) * m := by
        dsimp [bigM]
        rw [Nat.pow_succ]
        ring
      simp only [Nat.pow_zero, Nat.one_mul, hExp] at hcNext hInNext
      have hStepCount :
          ((2 ^ k - 1) * m + k) + (bigM + 1) = (2 ^ (k + 1) - 1) * m + (k + 1) := by
        dsimp [bigM]
        have hSub : (2 ^ k - 1) * m + 2 ^ k * m = (2 ^ (k + 1) - 1) * m := by
          rw [← Nat.add_mul]
          congr 1
          rw [Nat.pow_succ]
          omega
        omega
      exact ⟨cNext, hcNext, by omega, fun z hz => hSubNext z (hSubPrev z hz), hInNext⟩

/-- Clift's 32-element (length-`31`) prefix assembling the shifted Mersenne blocks
`16376 = 2^3 * (2^11 - 1)`, `16777215 = 2^24 - 1`, and `33554428 = 2^2 * (2^23 - 1)`. -/
def cliftFortySevenPrefix : List ℕ :=
  [ 1, 2, 3, 6, 12, 24, 30, 60, 120, 240, 480, 483, 963, 1926, 3852, 7704,
    8187, 8189, 16376, 32752, 65504, 131008, 262016, 524032, 1048064,
    2096128, 4192256, 8384512, 16769024, 16777213, 16777215, 33554428 ]

theorem cliftFortySevenPrefix_audit :
    ((cliftFortySevenPrefix.length == 32) &&
      checkStrictAdditionChainBool cliftFortySevenPrefix (2 ^ 2 * (2 ^ 23 - 1)) &&
      (cliftFortySevenPrefix.getD 18 0 == 2 ^ 3 * (2 ^ 11 - 1)) &&
      (cliftFortySevenPrefix.getD 30 0 == 2 ^ 0 * (2 ^ 24 - 1)) &&
      (cliftFortySevenPrefix.getD 31 0 == 2 ^ 2 * (2 ^ 23 - 1))) = true := by
  decide +kernel

/-- **Clift's `2^47 - 1` Impossible Building-Block Addition Chain**:
Constructs a valid addition chain `c` for `2^47 - 1` of length `54 = (47 - 1) + chainLength 47`
that simultaneously contains `2^3 * (2^11 - 1)`, `2^2 * (2^23 - 1)`, and `2^24 - 1`
(hence `chainLength (2^47 - 1) ≤ 54`). -/
theorem clift_fortySeven_mersenne_chain_with_blocks :
    ∃ c : List ℕ,
      IsAdditionChain c (2 ^ 47 - 1) ∧
        c.length = 55 ∧
        InChain c (2 ^ 3 * (2 ^ 11 - 1)) ∧
        InChain c (2 ^ 2 * (2 ^ 23 - 1)) ∧
        InChain c (2 ^ 0 * (2 ^ 24 - 1)) ∧
        InChain c (2 ^ 0 * (2 ^ 47 - 1)) := by
  have hAud := cliftFortySevenPrefix_audit
  simp only [Bool.and_eq_true, beq_iff_eq] at hAud
  rcases hAud with ⟨⟨⟨⟨hLen, hStrictB⟩, hB11⟩, hB24⟩, hB23⟩
  have hcPref : IsAdditionChain cliftFortySevenPrefix (2 ^ 2 * (2 ^ 23 - 1)) :=
    (checkStrictAdditionChainBool_sound hStrictB).1
  have hIn11 : InChain cliftFortySevenPrefix (2 ^ 3 * (2 ^ 11 - 1)) :=
    ⟨18, by omega, hB11⟩
  have hIn24 : InChain cliftFortySevenPrefix (2 ^ 0 * (2 ^ 24 - 1)) :=
    ⟨30, by omega, hB24⟩
  have hIn23 : InChain cliftFortySevenPrefix (2 ^ 2 * (2 ^ 23 - 1)) :=
    ⟨31, by omega, hB23⟩
  obtain ⟨cFortySeven, hcFS, hLenFS, hSubFS, hInFS⟩ :=
    isAdditionChain_shifted_step hcPref (d := 22) (a := 24) (t := 0)
      (by decide) (by decide) hIn24
  have hcFSPure : IsAdditionChain cFortySeven (2 ^ 47 - 1) := by
    simpa using hcFS
  have hInFSPure : InChain cFortySeven (2 ^ 0 * (2 ^ 47 - 1)) := by
    simpa using hInFS
  exact ⟨cFortySeven, hcFSPure, by omega,
    hSubFS _ hIn11, hSubFS _ hIn23, hSubFS _ hIn24, hInFSPure⟩

theorem scholz_holds_fortySeven :
    chainLength (2 ^ 47 - 1) ≤ 54 ∧
      chainLength (2 ^ 47 - 1) ≤ 47 - 1 + chainLength 47 := by
  obtain ⟨c, hc, hLen, _⟩ := clift_fortySeven_mersenne_chain_with_blocks
  have hLe := chainLength_le_of_isAdditionChain hc
  rw [chainLength_fortySeven_eq_eight]
  omega

/-- **Unconditional Pure-Kernel Verification of Clift's `2^9307543 - 1` Mersenne Bound**:
`chainLength (2 ^ 9307543 - 1) ≤ 9307570`. -/
theorem clift_nineMillion_mersenne_upper_bound :
    chainLength (2 ^ 9307543 - 1) ≤ 9307570 := by
  have toZeroShift : ∀ {l : List ℕ} {e : ℕ},
      IsAdditionChain l (2 ^ e - 1) → IsAdditionChain l (2 ^ 0 * (2 ^ e - 1)) := by
    intro l e h
    simpa only [Nat.pow_zero, Nat.one_mul] using h
  have fromZeroShift : ∀ {l : List ℕ} {e : ℕ},
      IsAdditionChain l (2 ^ 0 * (2 ^ e - 1)) → IsAdditionChain l (2 ^ e - 1) := by
    intro l e h
    simpa only [Nat.pow_zero, Nat.one_mul] using h
  have inZeroShift : ∀ {l : List ℕ} {e : ℕ},
      InChain l (2 ^ e - 1) → InChain l (2 ^ 0 * (2 ^ e - 1)) := by
    intro l e h
    simpa only [Nat.pow_zero, Nat.one_mul] using h
  obtain ⟨cFS, hcFS, hLenFS, hIn11_0, hIn23_0, hIn24_0, _⟩ :=
    clift_fortySeven_mersenne_chain_with_blocks
  -- Step 2: `2^47 - 1 -> 2^71 - 1` (`d = 24`, length `55 + 25 = 80`)
  obtain ⟨cSeventyOne, hcSO, hLenSO, hSubSO, _⟩ :=
    isAdditionChain_shifted_step (toZeroShift hcFS) (d := 24) (a := 24) (t := 0)
      (by decide) (by decide) hIn24_0
  have hAddFS : 24 + 47 = 71 := by decide
  rw [hAddFS] at hcSO
  -- Step 3: `9` Mersenne doublings `71 -> 36352 = 2^9 * 71` (length `80 + 36290 = 36370`)
  obtain ⟨cThirtySixK, hcTSK, hLenTSK, hSubTSK, hInTSK⟩ :=
    isAdditionChain_mersenne_iterated_doubling (m := 71) (by decide) (fromZeroShift hcSO) 9
  have hMulNine : 2 ^ 9 * 71 = 36352 := by decide
  rw [hMulNine] at hcTSK hInTSK
  -- Step 4: `2^36352 - 1 -> 2^3 * (2^36363 - 1)` using `2^3 * (2^11 - 1)` (`d = 14`, length `36385`)
  have hIn11_3 : InChain cThirtySixK (2 ^ 3 * (2 ^ 11 - 1)) :=
    hSubTSK _ (hSubSO _ hIn11_0)
  obtain ⟨cThirtySixPlus, hcTSP, hLenTSP, hSubTSP, _⟩ :=
    isAdditionChain_shifted_step (toZeroShift hcTSK) (d := 14) (a := 11) (t := 3)
      (by decide) (by decide) hIn11_3
  have hAddEleven : 11 + 36352 = 36363 := by decide
  rw [hAddEleven] at hcTSP
  -- Step 5: `2^3 * (2^36363 - 1) -> 2^72715 - 1` using `2^0 * (2^36352 - 1)` (`d = 36349`, length `72735`)
  obtain ⟨cSeventyTwoK, hcSTK, hLenSTK, hSubSTK, _⟩ :=
    isAdditionChain_shifted_step hcTSP (d := 36349) (a := 36352) (t := 0)
      (by decide) (by decide) (hSubTSP _ (inZeroShift hInTSK))
  have hAddTSK : 36352 + 36363 = 72715 := by decide
  rw [hAddTSK] at hcSTK
  -- Step 6: `6` Mersenne doublings `72715 -> 4653760 = 2^6 * 72715` (length `72735 + 4581051 = 4653786`)
  obtain ⟨cFourM, hcFM, hLenFM, hSubFM, hInFM⟩ :=
    isAdditionChain_mersenne_iterated_doubling (m := 72715) (by decide) (fromZeroShift hcSTK) 6
  have hMulSix : 2 ^ 6 * 72715 = 4653760 := by decide
  rw [hMulSix] at hcFM hInFM
  -- Step 7: `2^4653760 - 1 -> 2^2 * (2^4653783 - 1)` using `2^2 * (2^23 - 1)` (`d = 25`, length `4653812`)
  have hIn23_6 : InChain cFourM (2 ^ 2 * (2 ^ 23 - 1)) :=
    hSubFM _ (hSubSTK _ (hSubTSP _ (hSubTSK _ (hSubSO _ hIn23_0))))
  obtain ⟨cFourMPlus, hcFMP, hLenFMP, hSubFMP, _⟩ :=
    isAdditionChain_shifted_step (toZeroShift hcFM) (d := 25) (a := 23) (t := 2)
      (by decide) (by decide) hIn23_6
  have hAddTwentyThree : 23 + 4653760 = 4653783 := by decide
  rw [hAddTwentyThree] at hcFMP
  -- Step 8: `2^2 * (2^4653783 - 1) -> 2^9307543 - 1` using `2^0 * (2^4653760 - 1)` (`d = 4653758`, length `9307571`)
  obtain ⟨cNineM, hcNM, hLenNM, _, _⟩ :=
    isAdditionChain_shifted_step hcFMP (d := 4653758) (a := 4653760) (t := 0)
      (by decide) (by decide) (hSubFMP _ (inZeroShift hInFM))
  have hAddFinal : 4653760 + 4653783 = 9307543 := by decide
  rw [hAddFinal] at hcNM
  have hLe := chainLength_le_of_isAdditionChain (fromZeroShift hcNM)
  have hTotalLen : cNineM.length - 1 = 9307570 := by
    rw [hLenNM, hLenFMP, hLenFM, hLenSTK, hLenTSP, hLenTSK, hLenSO, hLenFS]
    decide
  rwa [hTotalLen] at hLe

/-- Explicit length-`29` strictly increasing addition chain for `n = 9,307,543`. -/
def cliftNineMillionExponentChain : List ℕ :=
  [ 1, 2, 3, 4, 8, 11, 12, 23, 24, 47, 71,
    142, 284, 568, 1136, 2272, 4544, 9088, 18176, 36352,
    36363, 72715,
    145430, 290860, 581720, 1163440, 2326880, 4653760,
    4653783, 9307543 ]

theorem clift_nineMillion_exponent_upper_bound :
    chainLength 9307543 ≤ 29 ∧
      (29 ≤ chainLength 9307543 →
        chainLength (2 ^ 9307543 - 1) < 9307543 - 1 + chainLength 9307543) := by
  have hCheck : checkStrictAdditionChainBool cliftNineMillionExponentChain 9307543 = true := by
    decide +kernel
  have hValid : IsAdditionChain cliftNineMillionExponentChain 9307543 :=
    (checkStrictAdditionChainBool_sound hCheck).1
  have hLe := chainLength_le_of_isAdditionChain hValid
  have hLen : cliftNineMillionExponentChain.length - 1 = 29 := rfl
  rw [hLen] at hLe
  refine ⟨hLe, fun hLower => ?_⟩
  have hStep : 9307570 < 9307543 - 1 + chainLength 9307543 := by omega
  exact Nat.lt_of_le_of_lt clift_nineMillion_mersenne_upper_bound hStep

end TruthMines.ScholzAdditionChains
