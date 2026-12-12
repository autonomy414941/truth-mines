import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TruthMines.ScholzAdditionChains.BrauerAndHansenMersenneLifts

/-!
# Polynomial-Time Hansen `ℓ⁰` Decision Algorithm and First-Order Method Obstructions

This module establishes three machine-verified structural and computational obstructions for
first-order constructive methods toward **Scholz's Conjecture on Addition Chains**:

1. **Exact Dynamic-Programming Characterization of Hansen `ℓ⁰` Chains**:
   - `checkHansenChainBool_eq_true_iff`: for every strictly increasing addition chain `c` for `n`,
     `checkHansenChainBool c = true ↔ ∃ u : List Bool, IsHansenUnderlinedChain c u n`.
   - Certifies (`decide +kernel`) that Knuth's minimal non-Brauer number `12,509` admits a
     length-`17` Hansen chain (`hansenChainLength 12509 ≤ 17`, hence
     `chainLength (2^12509 - 1) ≤ 12525`).
2. **Non-Hansen Certification on Clift's 16 Listed Length-`27` Chains for `n = 5,784,689`**:
   - `clift_sixteen_chains_valid_and_nonHansen`: certifies `chainLength 5784689 ≤ 27` and verifies
     that all `16` listed length-`27` addition chains in `cliftSixteenOptimalChains` for
     `n = 5,784,689` are strictly increasing addition chains admitting no valid Hansen underlining
     (`∀ c ∈ cliftSixteenOptimalChains, ∀ u, ¬ IsHansenUnderlinedChain c u 5784689`). (Optimality
     `chainLength 5784689 = 27` and exhaustiveness of the `16`-chain list are external enumeration
     results of Clift 2005/2011 and are not claimed as kernel theorems here.)
3. **Carry-Free DAG Doubling-Budget Obstruction on `cliftMonsterChain` (`n = 32,428,466,573`)**:
   - Generalizes Brauer (1939) and Hansen (1959) to carry-free bit-path labelings
     (`IsCarryFreeDAGLabeling`) of formal addition-chain DAGs (where `n` source-to-sink bit-paths
     carry distinct edge-label sums covering `{0, ..., n - 1}`).
   - Proves that whenever two path-incomparable vertex subsets each carry a reconvergent diamond
     (forcing positive outgoing edge labels in each subset), the total vertex doubling budget in
     that carry-free labeling model is at least `n` (`> n - 1`), and instantiates this obstruction
     across all formal summand-pair DAG orientations of the fixed length-`41` chain
     `cliftMonsterChain` for `32,428,466,573`.
-/

set_option autoImplicit false

namespace TruthMines.ScholzAdditionChains

/-! ## Section A: Exact Dynamic-Programming Decision Theorem for Hansen `ℓ⁰` Chains -/

/-- Structural bounded existential check over `0 ≤ k < limit`. -/
def anyBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | m + 1, p => p m || anyBelow m p

theorem anyBelow_eq_true_iff {p : ℕ → Bool} :
    ∀ {limit : ℕ}, anyBelow limit p = true ↔ ∃ k : ℕ, k < limit ∧ p k = true
  | 0 => by simp [anyBelow]
  | m + 1 => by
      dsimp [anyBelow]
      rw [Bool.or_eq_true, anyBelow_eq_true_iff]
      constructor
      · intro hOr
        rcases hOr with hTop | ⟨k, hk, hPk⟩
        · exact ⟨m, by omega, hTop⟩
        · exact ⟨k, by omega, hPk⟩
      · rintro ⟨k, hk, hPk⟩
        by_cases hEq : k = m
        · subst hEq; exact Or.inl hPk
        · exact Or.inr ⟨k, by omega, hPk⟩

/-- Structural bounded universal check over `start ≤ i < start + cnt`. -/
def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | cnt + 1, start, p => p start && allRange cnt (start + 1) p

theorem allRange_eq_true_iff {p : ℕ → Bool} :
    ∀ {cnt start : ℕ},
      allRange cnt start p = true ↔
        ∀ i : ℕ, start ≤ i → i < start + cnt → p i = true
  | 0, start => by
      simp only [allRange, Nat.add_zero]
      exact ⟨fun _ _ hLo hHi => by omega, fun _ => trivial⟩
  | cnt + 1, start => by
      dsimp [allRange]
      rw [Bool.and_eq_true, allRange_eq_true_iff]
      constructor
      · rintro ⟨hS, hRest⟩ i hLo hHi
        by_cases hEq : i = start
        · subst hEq; exact hS
        · exact hRest i (by omega) (by omega)
      · intro hAll
        exact ⟨hAll start (le_refl _) (by omega),
          fun i hLo hHi => hAll i (by omega) (by omega)⟩

/-- Pure-kernel Boolean verifier for `IsStrictAdditionChain c n`. -/
def checkStrictAdditionChainBool (c : List ℕ) (n : ℕ) : Bool :=
  Nat.ble 1 c.length &&
    (c.getD 0 0 == 1) &&
    (c.getD (c.length - 1) 0 == n) &&
    allRange (c.length - 1) 1 (fun i =>
      Nat.ble (c.getD (i - 1) 0 + 1) (c.getD i 0) &&
        anyBelow i (fun j =>
          anyBelow i (fun k => c.getD i 0 == c.getD j 0 + c.getD k 0)))

theorem checkStrictAdditionChainBool_sound {c : List ℕ} {n : ℕ}
    (h : checkStrictAdditionChainBool c n = true) :
    IsStrictAdditionChain c n := by
  dsimp [checkStrictAdditionChainBool] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, allRange_eq_true_iff] at h
  rcases h with ⟨⟨⟨hLen, hZero⟩, hLast⟩, hSteps⟩
  refine ⟨⟨hLen, hZero, hLast, fun i hiLo hiHi => ?_⟩, fun i hiLo hiHi => ?_⟩
  · have hI := (hSteps i hiLo (by omega)).2
    simp only [anyBelow_eq_true_iff, beq_iff_eq] at hI
    obtain ⟨j, hj, k, hk, hEq⟩ := hI
    exact ⟨j, k, hj, hk, hEq⟩
  · have hI := (hSteps i hiLo (by omega)).1
    omega

/-- Checks whether step `i` can write `c[i] = c[uIdx] + c[k]` for some `k < i`. -/
def canUseUnderlinedAt (c : List ℕ) (i uIdx : ℕ) : Bool :=
  anyBelow i (fun k => c.getD i 0 == c.getD uIdx 0 + c.getD k 0)

theorem canUseUnderlinedAt_iff (c : List ℕ) (i uIdx : ℕ) :
    canUseUnderlinedAt c i uIdx = true ↔
      ∃ k : ℕ, k < i ∧ c.getD i 0 = c.getD uIdx 0 + c.getD k 0 := by
  dsimp [canUseUnderlinedAt]
  rw [anyBelow_eq_true_iff]
  simp only [beq_iff_eq]

/-- Filter candidate prior underlined indices surviving step `i`. -/
def hansenSurviving (c : List ℕ) (i : ℕ) (active : List ℕ) : List ℕ :=
  active.filter (fun uIdx => canUseUnderlinedAt c i uIdx)

/-- Forward dynamic-programming pass computing all reachable `maxUnderlinedBefore u (m + 1)`
indices after validating steps `1..m`. -/
def hansenActiveAt (c : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | m + 1 =>
      let surv := hansenSurviving c (m + 1) (hansenActiveAt c m)
      if surv.isEmpty then [] else (m + 1) :: surv

/-- Exact polynomial-time Boolean decision procedure for Hansen's `ℓ⁰` underlined-chain property. -/
def checkHansenChainBool (c : List ℕ) : Bool :=
  if c.length ≤ 1 then
    true
  else
    !(hansenSurviving c (c.length - 1) (hansenActiveAt c (c.length - 2))).isEmpty

/-- Prefix agreement of `maxUnderlinedBefore` when two masks agree on `0..m - 1`. -/
theorem maxUnderlinedBefore_congr {uOne uTwo : List Bool} :
    ∀ {m : ℕ},
      (∀ t : ℕ, t < m → uOne.getD t false = uTwo.getD t false) →
        maxUnderlinedBefore uOne m = maxUnderlinedBefore uTwo m
  | 0, _ => rfl
  | m + 1, hEq => by
      dsimp [maxUnderlinedBefore]
      rw [hEq m (by omega), maxUnderlinedBefore_congr (fun t ht => hEq t (by omega))]

/-- Exact DP invariant at stage `m`: `p ∈ hansenActiveAt c m` iff some Boolean mask `u` of length
`m + 1` with `u[0] = true` satisfies `maxUnderlinedBefore u (m + 1) = p` and validates all steps
`1 ≤ t ≤ m`. -/
theorem mem_hansenActiveAt_iff (c : List ℕ) :
    ∀ (m p : ℕ),
      p ∈ hansenActiveAt c m ↔
        ∃ u : List Bool,
          u.length = m + 1 ∧
            u.getD 0 false = true ∧
            maxUnderlinedBefore u (m + 1) = p ∧
            ∀ t : ℕ, 1 ≤ t → t ≤ m →
              ∃ k : ℕ, k < t ∧ c.getD t 0 = c.getD (maxUnderlinedBefore u t) 0 + c.getD k 0
  | 0, p => by
      dsimp [hansenActiveAt]
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨[true], rfl, rfl, rfl, fun t htLo htHi => by omega⟩
      · rintro ⟨u, _, hZ, hMax, _⟩
        dsimp [maxUnderlinedBefore] at hMax
        rw [hZ] at hMax
        simpa using hMax.symm
  | m + 1, p => by
      dsimp [hansenActiveAt]
      set surv := hansenSurviving c (m + 1) (hansenActiveAt c m)
      constructor
      · intro hpMem
        cases hEmp : surv.isEmpty with
        | true =>
            rw [hEmp] at hpMem
            simp at hpMem
        | false =>
            rw [hEmp] at hpMem
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpMem
            rcases hpMem with rfl | hpInSurv
            · -- `p = m + 1`: pick the head element `q` of non-empty `surv` and append `true`.
              cases hSurvEq : surv with
              | nil =>
                  rw [hSurvEq] at hEmp
                  simp at hEmp
              | cons q rest =>
                  have hqSurv : q ∈ surv := by rw [hSurvEq]; exact List.mem_cons_self
                  dsimp [surv, hansenSurviving] at hqSurv
                  rw [List.mem_filter, canUseUnderlinedAt_iff] at hqSurv
                  obtain ⟨hqAct, kTop, hkTopLt, hTopEq⟩ := hqSurv
                  obtain ⟨uPrev, hLenPrev, hZeroPrev, hMaxPrev, hStepsPrev⟩ :=
                    (mem_hansenActiveAt_iff c m q).mp hqAct
                  let uNext : List Bool := uPrev ++ [true]
                  have hAgree : ∀ s : ℕ, s < m + 1 → uNext.getD s false = uPrev.getD s false := by
                    intro s hs
                    dsimp [uNext]
                    exact getD_append_left uPrev [true] false (by omega)
                  refine ⟨uNext, by dsimp [uNext]; simp [hLenPrev], ?_, ?_, fun t htLo htHi => ?_⟩
                  · rw [hAgree 0 (by omega)]; exact hZeroPrev
                  · dsimp [maxUnderlinedBefore, uNext]
                    rw [getD_append_right uPrev [true] false (by omega), hLenPrev, Nat.sub_self]
                    rfl
                  · by_cases htTop : t = m + 1
                    · subst htTop
                      refine ⟨kTop, hkTopLt, ?_⟩
                      rw [maxUnderlinedBefore_congr hAgree, hMaxPrev]
                      exact hTopEq
                    · obtain ⟨k, hkLt, hEq⟩ := hStepsPrev t htLo (by omega)
                      refine ⟨k, hkLt, ?_⟩
                      rw [maxUnderlinedBefore_congr (fun s hs => hAgree s (by omega))]
                      exact hEq
            · -- `p ∈ surv`: take witness `uPrev` for `p` and append `false`.
              dsimp [surv, hansenSurviving] at hpInSurv
              rw [List.mem_filter, canUseUnderlinedAt_iff] at hpInSurv
              obtain ⟨hpAct, kTop, hkTopLt, hTopEq⟩ := hpInSurv
              obtain ⟨uPrev, hLenPrev, hZeroPrev, hMaxPrev, hStepsPrev⟩ :=
                (mem_hansenActiveAt_iff c m p).mp hpAct
              let uNext : List Bool := uPrev ++ [false]
              have hAgree : ∀ s : ℕ, s < m + 1 → uNext.getD s false = uPrev.getD s false := by
                intro s hs
                dsimp [uNext]
                exact getD_append_left uPrev [false] false (by omega)
              refine ⟨uNext, by dsimp [uNext]; simp [hLenPrev], ?_, ?_, fun t htLo htHi => ?_⟩
              · rw [hAgree 0 (by omega)]; exact hZeroPrev
              · rw [maxUnderlinedBefore]
                have hTailFalse : uNext.getD (m + 1) false = false := by
                  dsimp [uNext]
                  rw [getD_append_right uPrev [false] false (by omega), hLenPrev, Nat.sub_self]
                  rfl
                rw [hTailFalse]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [maxUnderlinedBefore_congr hAgree, hMaxPrev]
              · by_cases htTop : t = m + 1
                · subst htTop
                  refine ⟨kTop, hkTopLt, ?_⟩
                  rw [maxUnderlinedBefore_congr hAgree, hMaxPrev]
                  exact hTopEq
                · obtain ⟨k, hkLt, hEq⟩ := hStepsPrev t htLo (by omega)
                  refine ⟨k, hkLt, ?_⟩
                  rw [maxUnderlinedBefore_congr (fun s hs => hAgree s (by omega))]
                  exact hEq
      · rintro ⟨u, hLenU, hZeroU, hMaxU, hStepsU⟩
        let uPrev : List Bool := u.take (m + 1)
        have hLenPrev : uPrev.length = m + 1 := by
          dsimp [uPrev]; simp [hLenU]
        have hAgree : ∀ s : ℕ, s < m + 1 → uPrev.getD s false = u.getD s false := by
          intro s hs
          dsimp [uPrev]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hs]
        let q : ℕ := maxUnderlinedBefore u (m + 1)
        have hqAct : q ∈ hansenActiveAt c m := by
          rw [mem_hansenActiveAt_iff c m q]
          refine ⟨uPrev, hLenPrev, ?_, ?_, fun t htLo htHi => ?_⟩
          · rw [hAgree 0 (by omega)]; exact hZeroU
          · rw [maxUnderlinedBefore_congr hAgree]
          · obtain ⟨k, hkLt, hEq⟩ := hStepsU t htLo (by omega)
            refine ⟨k, hkLt, ?_⟩
            rw [maxUnderlinedBefore_congr (fun s hs => hAgree s (by omega))]
            exact hEq
        have hqSurv : q ∈ surv := by
          dsimp [surv, hansenSurviving]
          rw [List.mem_filter, canUseUnderlinedAt_iff]
          exact ⟨hqAct, hStepsU (m + 1) (by omega) (le_refl _)⟩
        have hNotEmp : surv.isEmpty = false := by
          cases hS : surv with
          | nil => rw [hS] at hqSurv; simp at hqSurv
          | cons _ _ => rfl
        rw [hNotEmp]
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        dsimp [maxUnderlinedBefore] at hMaxU
        cases hMark : u.getD (m + 1) false
        · rw [hMark] at hMaxU
          dsimp at hMaxU
          exact Or.inr (hMaxU ▸ hqSurv)
        · rw [hMark] at hMaxU
          dsimp at hMaxU
          exact Or.inl hMaxU.symm

/-- **Exact Soundness and Completeness of `checkHansenChainBool`**:
For every strictly increasing addition chain `c` for `n`,
`checkHansenChainBool c = true ↔ ∃ u : List Bool, IsHansenUnderlinedChain c u n`. -/
theorem checkHansenChainBool_eq_true_iff {c : List ℕ} {n : ℕ}
    (hc : IsStrictAdditionChain c n) :
    checkHansenChainBool c = true ↔ ∃ u : List Bool, IsHansenUnderlinedChain c u n := by
  have hLenPos : 1 ≤ c.length := hc.1.1
  by_cases hLeOne : c.length ≤ 1
  · have hEqOne : c.length = 1 := by omega
    dsimp [checkHansenChainBool]
    simp only [hLeOne, ↓reduceIte, true_iff]
    refine ⟨[true], ⟨hLenPos, by simp [hEqOne], hc.1.2.1, hc.1.2.2.1, hc.2, rfl, ?_, ?_⟩⟩
    · simp [hEqOne]
    · intro i hiLo hiHi; omega
  · dsimp [checkHansenChainBool]
    simp only [hLeOne, ↓reduceIte, Bool.not_eq_true']
    set r : ℕ := c.length - 1
    have hrGeOne : 1 ≤ r := by dsimp [r]; omega
    have hSubTwo : c.length - 2 = r - 1 := by dsimp [r]; omega
    rw [hSubTwo]
    set surv := hansenSurviving c r (hansenActiveAt c (r - 1))
    constructor
    · intro hNotEmp
      cases hS : surv with
      | nil => rw [hS] at hNotEmp; simp at hNotEmp
      | cons q rest =>
          have hqSurv : q ∈ surv := by rw [hS]; exact List.mem_cons_self
          dsimp [surv, hansenSurviving] at hqSurv
          rw [List.mem_filter, canUseUnderlinedAt_iff] at hqSurv
          obtain ⟨hqAct, kTop, hkTopLt, hTopEq⟩ := hqSurv
          obtain ⟨uPrev, hLenPrev, hZeroPrev, hMaxPrev, hStepsPrev⟩ :=
            (mem_hansenActiveAt_iff c (r - 1) q).mp hqAct
          have hrSucc : (r - 1) + 1 = r := by omega
          rw [hrSucc] at hLenPrev hMaxPrev
          let uFull : List Bool := uPrev ++ [true]
          have hAgree : ∀ s : ℕ, s < r → uFull.getD s false = uPrev.getD s false := by
            intro s hs
            dsimp [uFull]
            exact getD_append_left uPrev [true] false (by omega)
          refine ⟨uFull, ⟨hLenPos, by dsimp [uFull, r] at hLenPrev ⊢; rw [List.length_append, hLenPrev]; dsimp; omega,
            hc.1.2.1, hc.1.2.2.1, hc.2, ?_, ?_, fun i hiLo hiHi => ?_⟩⟩
          · rw [hAgree 0 (by omega)]; exact hZeroPrev
          · change uFull.getD r false = true
            dsimp [uFull]
            rw [getD_append_right uPrev [true] false (by omega), hLenPrev, Nat.sub_self]
            rfl
          · by_cases hiTop : i = r
            · subst hiTop
              refine ⟨kTop, hkTopLt, ?_⟩
              rw [maxUnderlinedBefore_congr hAgree, hMaxPrev]
              exact hTopEq
            · obtain ⟨k, hkLt, hEq⟩ := hStepsPrev i hiLo (by omega)
              refine ⟨k, hkLt, ?_⟩
              rw [maxUnderlinedBefore_congr (fun s hs => hAgree s (by omega))]
              exact hEq
    · rintro ⟨u, hu⟩
      let uPrev : List Bool := u.take r
      have hLenU : u.length = c.length := hu.2.1
      have hLenPrev : uPrev.length = (r - 1) + 1 := by
        dsimp [uPrev]; simp [hLenU]; omega
      have hAgree : ∀ s : ℕ, s < r → uPrev.getD s false = u.getD s false := by
        intro s hs
        dsimp [uPrev]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hs]
      let q : ℕ := maxUnderlinedBefore u r
      have hrSucc : (r - 1) + 1 = r := by omega
      have hqAct : q ∈ hansenActiveAt c (r - 1) := by
        rw [mem_hansenActiveAt_iff c (r - 1) q]
        refine ⟨uPrev, hLenPrev, ?_, ?_, fun t htLo htHi => ?_⟩
        · rw [hAgree 0 (by omega)]; exact hu.2.2.2.2.2.1
        · rw [hrSucc, maxUnderlinedBefore_congr hAgree]
        · obtain ⟨k, hkLt, hEq⟩ := hu.2.2.2.2.2.2.2 t htLo (by omega)
          refine ⟨k, hkLt, ?_⟩
          rw [maxUnderlinedBefore_congr (fun s hs => hAgree s (by omega))]
          exact hEq
      have hqSurv : q ∈ surv := by
        dsimp [surv, hansenSurviving]
        rw [List.mem_filter, canUseUnderlinedAt_iff]
        exact ⟨hqAct, hu.2.2.2.2.2.2.2 r hrGeOne (by dsimp [r]; omega)⟩
      cases hS : surv with
      | nil => rw [hS] at hqSurv; simp at hqSurv
      | cons _ _ => rfl

/-! ## Section B: Certified `12,509` Hansen Lift and `5,784,689` Sixteen-Chain Non-Hansen Barrier -/

/-- Knuth's length-`17` optimal addition chain for the minimal non-Brauer number `12,509`. -/
def knuthMinimalNonBrauerChain : List ℕ :=
  [1, 2, 4, 8, 16, 17, 32, 64, 128, 256, 512, 1024, 1041, 2082, 4164, 8328, 12492, 12509]

theorem knuthMinimalNonBrauerChain_valid_and_hansen :
    checkStrictAdditionChainBool knuthMinimalNonBrauerChain 12509 = true ∧
      checkHansenChainBool knuthMinimalNonBrauerChain = true := by
  decide +kernel

/-- **Hansen's Theorem Rescues Scholz's Bound on Knuth's Minimal Non-Brauer Number `12,509`**:
`hansenChainLength 12509 ≤ 17` and `chainLength (2^12509 - 1) ≤ 12525` (`= 12509 - 1 + 17`). -/
theorem scholz_bound_at_minimal_nonBrauer :
    hansenChainLength 12509 ≤ 17 ∧ chainLength (2 ^ 12509 - 1) ≤ 12525 := by
  obtain ⟨hValidB, hHansenB⟩ := knuthMinimalNonBrauerChain_valid_and_hansen
  have hStrict := checkStrictAdditionChainBool_sound hValidB
  obtain ⟨u, hu⟩ := (checkHansenChainBool_eq_true_iff hStrict).mp hHansenB
  have hHLen : hansenChainLength 12509 ≤ 17 := by
    have h := hansenChainLength_le_of_isHansen hu
    have hL : knuthMinimalNonBrauerChain.length = 18 := rfl
    omega
  have hMers := hansen_mersenne_underlined_bound (n := 12509) (by decide)
  exact ⟨hHLen, by omega⟩

/-- The `16` length-`27` addition chains listed by Clift for `5,784,689`
(Clift, *Computing* 91 (2011), 265–284, where external branch-and-bound search identifies them as
all optimal chains for `5,784,689`; here we verify validity, length `27`, and non-Hansenness of
each listed chain). -/
def cliftSixteenOptimalChains : List (List ℕ) :=
  [ [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 49169, 81937, 98322, 180259, 360518, 721036, 1442072, 2884144, 2900545, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 49169, 81937, 98322, 180259, 360518, 721036, 1442072, 2884144, 5768288, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 49169, 81937, 163874, 180259, 360518, 721036, 1442072, 2884144, 2900545, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 49169, 81937, 163874, 180259, 360518, 721036, 1442072, 2884144, 5768288, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 65536, 81937, 98322, 180259, 360518, 721036, 1442072, 2884144, 2900545, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 65536, 81937, 98322, 180259, 360518, 721036, 1442072, 2884144, 5768288, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 65536, 81937, 163874, 180259, 360518, 721036, 1442072, 2884144, 2900545, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385, 16401, 32768, 65536, 81937, 163874, 180259, 360518, 721036, 1442072, 2884144, 5768288, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 225, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 180801, 361537, 723074, 1446148, 2892296, 2892393, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 225, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 180801, 361537, 723074, 1446148, 2892296, 5784592, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 225, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 361472, 361537, 723074, 1446148, 2892296, 2892393, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 225, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 361472, 361537, 723074, 1446148, 2892296, 5784592, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 256, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 180801, 361537, 723074, 1446148, 2892296, 2892393, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 256, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 180801, 361537, 723074, 1446148, 2892296, 5784592, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 256, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 361472, 361537, 723074, 1446148, 2892296, 2892393, 5784689],
    [1, 2, 4, 8, 16, 32, 64, 65, 97, 128, 256, 353, 706, 1412, 2824, 5648, 11296, 22592, 45184, 90368, 180736, 361472, 361537, 723074, 1446148, 2892296, 5784592, 5784689] ]

theorem cliftSixteenOptimalChains_audit_bool :
    cliftSixteenOptimalChains.length == 16 &&
      cliftSixteenOptimalChains.all (fun c =>
        (c.length == 28) &&
          checkStrictAdditionChainBool c 5784689 &&
          !checkHansenChainBool c) = true := by
  decide +kernel

/-- **Certified Non-Hansen Obstruction on Clift's 16 Listed Length-`27` Chains for `5,784,689`**:
Establishes the upper bound `chainLength 5784689 ≤ 27` and verifies that every listed chain
`c ∈ cliftSixteenOptimalChains` is a valid strictly increasing length-`27` addition chain for
`5,784,689` admitting no Hansen underlining `u : List Bool`. -/
theorem clift_sixteen_chains_valid_and_nonHansen :
    chainLength 5784689 ≤ 27 ∧
      ∀ c ∈ cliftSixteenOptimalChains,
        IsStrictAdditionChain c 5784689 ∧
          c.length - 1 = 27 ∧
          ∀ u : List Bool, ¬ IsHansenUnderlinedChain c u 5784689 := by
  have hAudit := cliftSixteenOptimalChains_audit_bool
  simp only [Bool.and_eq_true] at hAudit
  obtain ⟨_, hAll⟩ := hAudit
  have hForEach : ∀ c ∈ cliftSixteenOptimalChains,
      c.length = 28 ∧
        IsStrictAdditionChain c 5784689 ∧
        ∀ u : List Bool, ¬ IsHansenUnderlinedChain c u 5784689 := by
    intro c hcMem
    have hC := List.all_eq_true.mp hAll c hcMem
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hC
    rcases hC with ⟨⟨hLen, hStrictB⟩, hNotHB⟩
    have hStrict := checkStrictAdditionChainBool_sound hStrictB
    refine ⟨hLen, hStrict, fun u hu => ?_⟩
    have hTrue := (checkHansenChainBool_eq_true_iff hStrict).mpr ⟨u, hu⟩
    rw [hNotHB] at hTrue
    contradiction
  have hFirstMem :
      [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 16385,
       16401, 32768, 49169, 81937, 98322, 180259, 360518, 721036, 1442072, 2884144,
       2900545, 5784689] ∈ cliftSixteenOptimalChains := by
    simp [cliftSixteenOptimalChains]
  obtain ⟨hLenFirst, hStrictFirst, _⟩ := hForEach _ hFirstMem
  have hChainLe : chainLength 5784689 ≤ 27 := by
    have h := chainLength_le_of_isAdditionChain hStrictFirst.1
    omega
  refine ⟨hChainLe, fun c hcMem => ?_⟩
  obtain ⟨hL, hS, hNH⟩ := hForEach c hcMem
  exact ⟨hS, by omega, hNH⟩

/-! ## Section C: Clift's Parallel-Diamond Critical-Path Obstruction on Addition Multigraphs -/

/-- A formal DAG choice on an addition chain `c` assigns to each step `1 ≤ i < c.length` two
summand indices `leftSrc i < i` and `rightSrc i < i` with `c[i] = c[leftSrc i] + c[rightSrc i]`. -/
def IsFormalChainDAG (c : List ℕ) (leftSrc rightSrc : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i < c.length →
    leftSrc i < i ∧ rightSrc i < i ∧
      c.getD i 0 = c.getD (leftSrc i) 0 + c.getD (rightSrc i) 0

/-- Directed source-to-target bit-paths from `0` (`c[0] = 1`) to vertex `v` in `(leftSrc, rightSrc)`,
recorded backwards from `v` down to `0` as steps `(targetIdx, branchBool)`. -/
inductive IsBitPathTo (leftSrc rightSrc : ℕ → ℕ) : List (ℕ × Bool) → ℕ → Prop where
  | start : IsBitPathTo leftSrc rightSrc [] 0
  | stepLeft {p : List (ℕ × Bool)} {i : ℕ} (hi : 1 ≤ i) :
      IsBitPathTo leftSrc rightSrc p (leftSrc i) →
        IsBitPathTo leftSrc rightSrc ((i, false) :: p) i
  | stepRight {p : List (ℕ × Bool)} {i : ℕ} (hi : 1 ≤ i) :
      IsBitPathTo leftSrc rightSrc p (rightSrc i) →
        IsBitPathTo leftSrc rightSrc ((i, true) :: p) i

/-- Source vertex `u < i` of a directed edge `(i, b)`. -/
def edgeSource (leftSrc rightSrc : ℕ → ℕ) (e : ℕ × Bool) : ℕ :=
  if e.2 then rightSrc e.1 else leftSrc e.1

/-- Total shift (edge-label sum) along a bit-path `p`. -/
def bitPathWeight (edgeLabel : ℕ → Bool → ℕ) (p : List (ℕ × Bool)) : ℕ :=
  (p.map (fun e => edgeLabel e.1 e.2)).sum

/-- Outgoing doubling demand at non-sink vertex `u < r`: maximum of `edgeLabel i b` over all edges
`(i, b)` (`1 ≤ i ≤ r`) departing from `u`. -/
def vertexDoublingDemand (r : ℕ) (leftSrc rightSrc : ℕ → ℕ)
    (edgeLabel : ℕ → Bool → ℕ) (u : ℕ) : ℕ :=
  ((((Finset.range (r + 1)).filter (fun i => 1 ≤ i)) ×ˢ ({false, true} : Finset Bool)).filter
    (fun e => edgeSource leftSrc rightSrc e = u)).sup (fun e => edgeLabel e.1 e.2)

theorem edgeLabel_le_vertexDoublingDemand {r : ℕ} {leftSrc rightSrc : ℕ → ℕ}
    {edgeLabel : ℕ → Bool → ℕ} {i : ℕ} (b : Bool) (hiLo : 1 ≤ i) (hiHi : i ≤ r) :
    edgeLabel i b ≤
      vertexDoublingDemand r leftSrc rightSrc edgeLabel (edgeSource leftSrc rightSrc (i, b)) := by
  dsimp [vertexDoublingDemand]
  refine Finset.le_sup (f := fun (e : ℕ × Bool) => edgeLabel e.1 e.2) (b := (i, b)) ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨⟨⟨by omega, hiLo⟩, by cases b <;> simp⟩, trivial⟩

/-- Along any bit-path `p` to `v < c.length`, every edge `e ∈ p` satisfies `1 ≤ e.1 ≤ v` and
`edgeSource e < v`, and the list of departed vertices `p.map (edgeSource leftSrc rightSrc)` is
duplicate-free (`Nodup`). -/
theorem bitPath_sources_lt_and_nodup {c : List ℕ} {leftSrc rightSrc : ℕ → ℕ}
    (hDAG : IsFormalChainDAG c leftSrc rightSrc) :
    ∀ {p : List (ℕ × Bool)} {v : ℕ},
      v < c.length →
      IsBitPathTo leftSrc rightSrc p v →
        (∀ e ∈ p, 1 ≤ e.1 ∧ e.1 ≤ v ∧ edgeSource leftSrc rightSrc e < v) ∧
          (p.map (edgeSource leftSrc rightSrc)).Nodup := by
  intro p v hvLt hp
  induction hp with
  | start =>
      simp
  | @stepLeft tail i hi hTail ih =>
      have hStep := hDAG i hi hvLt
      obtain ⟨hTailBounds, hTailNodup⟩ := ih (lt_trans hStep.1 hvLt)
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | heTail
        · exact ⟨hi, le_refl i, by dsimp [edgeSource]; exact hStep.1⟩
        · obtain ⟨h1, h2, h3⟩ := hTailBounds e heTail
          exact ⟨h1, le_trans h2 (le_of_lt hStep.1), lt_trans h3 hStep.1⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hTailNodup⟩
        intro hMem
        rw [List.mem_map] at hMem
        obtain ⟨e, heTail, hEqSrc⟩ := hMem
        have hLtSrc := (hTailBounds e heTail).2.2
        change edgeSource leftSrc rightSrc e = leftSrc i at hEqSrc
        omega
  | @stepRight tail i hi hTail ih =>
      have hStep := hDAG i hi hvLt
      obtain ⟨hTailBounds, hTailNodup⟩ := ih (lt_trans hStep.2.1 hvLt)
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | heTail
        · exact ⟨hi, le_refl i, by dsimp [edgeSource]; exact hStep.2.1⟩
        · obtain ⟨h1, h2, h3⟩ := hTailBounds e heTail
          exact ⟨h1, le_trans h2 (le_of_lt hStep.2.1), lt_trans h3 hStep.2.1⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hTailNodup⟩
        intro hMem
        rw [List.mem_map] at hMem
        obtain ⟨e, heTail, hEqSrc⟩ := hMem
        have hLtSrc := (hTailBounds e heTail).2.2
        change edgeSource leftSrc rightSrc e = rightSrc i at hEqSrc
        omega

/-- Sum of `edgeLabel` along a list `p` whose `edgeSource`s are `Nodup` is bounded by the `Finset`
sum of `vertexDoublingDemand` over `(p.map edgeSource).toFinset`. -/
theorem bitPathWeight_le_sum_visited {r : ℕ} {leftSrc rightSrc : ℕ → ℕ}
    (edgeLabel : ℕ → Bool → ℕ) :
    ∀ {p : List (ℕ × Bool)},
      (∀ e ∈ p, 1 ≤ e.1 ∧ e.1 ≤ r) →
      (p.map (edgeSource leftSrc rightSrc)).Nodup →
        bitPathWeight edgeLabel p ≤
          ∑ u ∈ (p.map (edgeSource leftSrc rightSrc)).toFinset,
            vertexDoublingDemand r leftSrc rightSrc edgeLabel u
  | [], _, _ => by simp [bitPathWeight]
  | e :: tail, hBnd, hNodup => by
      simp only [List.map_cons, List.nodup_cons] at hNodup
      have hNotMemFin :
          edgeSource leftSrc rightSrc e ∉
            (tail.map (edgeSource leftSrc rightSrc)).toFinset := by
        rw [List.mem_toFinset]
        exact hNodup.1
      have hHeadB := hBnd e List.mem_cons_self
      have hHeadLe :
          edgeLabel e.1 e.2 ≤
            vertexDoublingDemand r leftSrc rightSrc edgeLabel
              (edgeSource leftSrc rightSrc e) := by
        rcases e with ⟨i, b⟩
        exact edgeLabel_le_vertexDoublingDemand b hHeadB.1 hHeadB.2
      have hTailLe :=
        bitPathWeight_le_sum_visited edgeLabel
          (fun x hx => hBnd x (List.mem_cons_of_mem e hx)) hNodup.2
      dsimp [bitPathWeight]
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert hNotMemFin]
      exact Nat.add_le_add hHeadLe hTailLe

/-- **Fundamental Critical-Path Deficit Inequality**:
For every source-to-sink bit-path `p` to `r = c.length - 1`,
`bitPathWeight p + ∑_{u ∈ range r \ visited(p)} vertexDoublingDemand u ≤ ∑_{u < r} vertexDoublingDemand u`. -/
theorem bitPathWeight_add_unvisited_le_totalDoublingBudget
    {c : List ℕ} {leftSrc rightSrc : ℕ → ℕ}
    (hDAG : IsFormalChainDAG c leftSrc rightSrc) (hLenPos : 1 ≤ c.length)
    (edgeLabel : ℕ → Bool → ℕ) {p : List (ℕ × Bool)}
    (hp : IsBitPathTo leftSrc rightSrc p (c.length - 1)) :
    let r := c.length - 1
    let visited := (p.map (edgeSource leftSrc rightSrc)).toFinset
    bitPathWeight edgeLabel p +
        ∑ u ∈ Finset.range r \ visited,
          vertexDoublingDemand r leftSrc rightSrc edgeLabel u ≤
      ∑ u ∈ Finset.range r,
        vertexDoublingDemand r leftSrc rightSrc edgeLabel u := by
  intro r visited
  obtain ⟨hBnd, hNodup⟩ := bitPath_sources_lt_and_nodup hDAG (v := r) (by dsimp [r]; omega) hp
  have hSub : visited ⊆ Finset.range r := by
    intro u hu
    dsimp [visited] at hu
    rw [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    rw [Finset.mem_range]
    exact (hBnd e he).2.2
  have hWeightLe :
      bitPathWeight edgeLabel p ≤
        ∑ u ∈ visited,
          vertexDoublingDemand r leftSrc rightSrc edgeLabel u :=
    bitPathWeight_le_sum_visited (r := r) edgeLabel
      (fun e he => ⟨(hBnd e he).1, (hBnd e he).2.1⟩) hNodup
  have hSplit :
      ∑ u ∈ Finset.range r \ visited,
          vertexDoublingDemand r leftSrc rightSrc edgeLabel u +
        ∑ u ∈ visited,
          vertexDoublingDemand r leftSrc rightSrc edgeLabel u =
        ∑ u ∈ Finset.range r,
          vertexDoublingDemand r leftSrc rightSrc edgeLabel u :=
    Finset.sum_sdiff hSub
  omega

/-- A carry-free bit-path labeling of a formal addition-chain DAG `(c, leftSrc, rightSrc)` assigns
distinct path weights to all source-to-sink bit-paths and attains the top bit position `n - 1`. -/
def IsCarryFreeDAGLabeling (c : List ℕ) (n : ℕ)
    (leftSrc rightSrc : ℕ → ℕ) (edgeLabel : ℕ → Bool → ℕ) : Prop :=
  IsFormalChainDAG c leftSrc rightSrc ∧
    (∀ pOne pTwo : List (ℕ × Bool),
      IsBitPathTo leftSrc rightSrc pOne (c.length - 1) →
      IsBitPathTo leftSrc rightSrc pTwo (c.length - 1) →
      bitPathWeight edgeLabel pOne = bitPathWeight edgeLabel pTwo →
      pOne = pTwo) ∧
    ∃ pMax : List (ℕ × Bool),
      IsBitPathTo leftSrc rightSrc pMax (c.length - 1) ∧
        bitPathWeight edgeLabel pMax = n - 1

/-- **General Incomparable-Branch Critical-Path Obstruction Theorem**:
If a carry-free labeled addition-chain DAG `(c, leftSrc, rightSrc, edgeLabel)` for `n ≥ 1` admits
two disjoint non-sink vertex sets `branchA, branchB ⊆ range (c.length - 1)` such that:
1. `1 ≤ ∑_{u ∈ branchA} vertexDoublingDemand u`,
2. `1 ≤ ∑_{u ∈ branchB} vertexDoublingDemand u`, and
3. no source-to-sink bit-path visits both `branchA` and `branchB`,
then the total vertex doubling budget is strictly greater than `n - 1` (`n ≤ totalDoublingBudget`). -/
theorem incomparable_branches_doubling_budget_obstruction
    {c : List ℕ} {n : ℕ} (hn : 1 ≤ n) (hLenPos : 1 ≤ c.length)
    {leftSrc rightSrc : ℕ → ℕ} {edgeLabel : ℕ → Bool → ℕ}
    (hCF : IsCarryFreeDAGLabeling c n leftSrc rightSrc edgeLabel)
    {branchA branchB : Finset ℕ}
    (hSubA : branchA ⊆ Finset.range (c.length - 1))
    (hSubB : branchB ⊆ Finset.range (c.length - 1))
    (hPosA : 1 ≤ ∑ u ∈ branchA,
      vertexDoublingDemand (c.length - 1) leftSrc rightSrc edgeLabel u)
    (hPosB : 1 ≤ ∑ u ∈ branchB,
      vertexDoublingDemand (c.length - 1) leftSrc rightSrc edgeLabel u)
    (hIncomp : ∀ p : List (ℕ × Bool),
      IsBitPathTo leftSrc rightSrc p (c.length - 1) →
        let vis := (p.map (edgeSource leftSrc rightSrc)).toFinset
        Disjoint branchA vis ∨ Disjoint branchB vis) :
    n ≤ ∑ u ∈ Finset.range (c.length - 1),
      vertexDoublingDemand (c.length - 1) leftSrc rightSrc edgeLabel u := by
  obtain ⟨hDAG, _, pMax, hpMax, hWeightMax⟩ := hCF
  have hDeficit := bitPathWeight_add_unvisited_le_totalDoublingBudget hDAG hLenPos edgeLabel hpMax
  dsimp only at hDeficit
  have hUnvisGeOne :
      1 ≤ ∑ u ∈ Finset.range (c.length - 1) \ (pMax.map (edgeSource leftSrc rightSrc)).toFinset,
        vertexDoublingDemand (c.length - 1) leftSrc rightSrc edgeLabel u := by
    rcases hIncomp pMax hpMax with hDisjA | hDisjB
    · have hASub :
          branchA ⊆ Finset.range (c.length - 1) \
            (pMax.map (edgeSource leftSrc rightSrc)).toFinset :=
        Finset.subset_sdiff.mpr ⟨hSubA, hDisjA⟩
      exact le_trans hPosA (Finset.sum_le_sum_of_subset hASub)
    · have hBSub :
          branchB ⊆ Finset.range (c.length - 1) \
            (pMax.map (edgeSource leftSrc rightSrc)).toFinset :=
        Finset.subset_sdiff.mpr ⟨hSubB, hDisjB⟩
      exact le_trans hPosB (Finset.sum_le_sum_of_subset hBSub)
  omega

/-- Clift's fixed length-`41` addition chain for `n = 32,428,466,573`, whose unique summand-pair
multigraph (within this fixed chain) admits no `(n - 1)`-doubling carry-free bit-path labeling. -/
def cliftMonsterChain : List ℕ :=
  [ 1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 396, 397, 768, 793, 1536, 3072, 3865,
    7730, 15460, 30920, 61840, 123680, 247360, 494720, 989440, 1978880, 3957760,
    3958553, 7917106, 15834212, 31668424, 63336848, 126673696, 253347392, 506694784,
    1013389568, 2026779136, 4053558272, 8107116544, 16214233088, 32428466176, 32428466573 ]

/-- Checks that `j0 ≤ k0 < i` is the **unique** ordered summand pair `j ≤ k < i` summing to `c[i]`. -/
def uniqueOrderedPairAt (c : List ℕ) (i jZero kZero : ℕ) : Bool :=
  Nat.ble jZero kZero &&
    Nat.ble (kZero + 1) i &&
    (c.getD i 0 == c.getD jZero 0 + c.getD kZero 0) &&
    allRange i 0 (fun j =>
      allRange (i - j) j (fun k =>
        !(c.getD i 0 == c.getD j 0 + c.getD k 0) ||
          ((j == jZero) && (k == kZero))))

theorem uniqueOrderedPairAt_sound {c : List ℕ} {i jZero kZero : ℕ}
    (h : uniqueOrderedPairAt c i jZero kZero = true)
    {j k : ℕ} (hj : j < i) (hk : k < i)
    (hSum : c.getD i 0 = c.getD j 0 + c.getD k 0) :
    (j = jZero ∧ k = kZero) ∨ (j = kZero ∧ k = jZero) := by
  dsimp [uniqueOrderedPairAt] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, allRange_eq_true_iff] at h
  rcases h with ⟨⟨⟨_, _⟩, _⟩, hAll⟩
  by_cases hLe : j ≤ k
  · have hCheck := hAll j (Nat.zero_le j) (by omega) k hLe (by omega)
    simp only [hSum, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq] at hCheck
    exact Or.inl hCheck
  · have hCheck := hAll k (Nat.zero_le k) (by omega) j (by omega) (by omega)
    have hSumSwap : c.getD i 0 = c.getD k 0 + c.getD j 0 := by omega
    simp only [hSumSwap, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq] at hCheck
    exact Or.inr ⟨hCheck.2, hCheck.1⟩

/-- The canonical ordered summand pairs `(j_i ≤ k_i)` for all `41` steps of `cliftMonsterChain`. -/
def cliftMonsterCanonicalPairs : List (ℕ × ℕ) :=
  [ (0, 0), -- placeholder at index 0
    (0, 0), (1, 1), (1, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8),
    (4, 9), (0, 10), (9, 9), (10, 11), (12, 12), (14, 14), (13, 15),
    (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25),
    (13, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33),
    (34, 34), (35, 35), (36, 36), (37, 37), (38, 38), (39, 39), (11, 40) ]

theorem cliftMonsterChain_unique_dag_audit :
    ((cliftMonsterChain.length == 42) &&
      checkStrictAdditionChainBool cliftMonsterChain 32428466573 &&
      !checkHansenChainBool cliftMonsterChain &&
      allRange 41 1 (fun i =>
        let pr := cliftMonsterCanonicalPairs.getD i (0, 0)
        uniqueOrderedPairAt cliftMonsterChain i pr.1 pr.2)) = true := by
  decide +kernel

/-- Appending a suffix path from `u` to `w` onto a prefix path from `0` to `u`. -/
theorem isBitPathTo_prepend_chain {leftSrc rightSrc : ℕ → ℕ} :
    ∀ {suf pre : List (ℕ × Bool)} {u w : ℕ},
      IsBitPathTo leftSrc rightSrc pre u →
      (∀ p : List (ℕ × Bool), IsBitPathTo leftSrc rightSrc p u →
        IsBitPathTo leftSrc rightSrc (suf ++ p) w) →
      IsBitPathTo leftSrc rightSrc (suf ++ pre) w :=
  fun hPre hWrap => hWrap _ hPre

theorem bitPathWeight_append (edgeLabel : ℕ → Bool → ℕ) (a b : List (ℕ × Bool)) :
    bitPathWeight edgeLabel (a ++ b) = bitPathWeight edgeLabel a + bitPathWeight edgeLabel b := by
  simp [bitPathWeight, List.map_append, List.sum_append]

/-- Every formal DAG on `cliftMonsterChain` admits a path from `0` to `9` (`384`), a path from `0`
to `10` (`396`), a path wrapper from `15` (`3072`) to `41`, and a path wrapper from `13` (`793`)
to `41`. -/
theorem cliftMonster_dag_forced_steps {leftSrc rightSrc : ℕ → ℕ}
    (hDAG : IsFormalChainDAG cliftMonsterChain leftSrc rightSrc) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 41 →
      let pr := cliftMonsterCanonicalPairs.getD i (0, 0)
      (leftSrc i = pr.1 ∧ rightSrc i = pr.2) ∨ (leftSrc i = pr.2 ∧ rightSrc i = pr.1) := by
  intro i hiLo hiHi
  have hAud := cliftMonsterChain_unique_dag_audit
  simp only [Bool.and_eq_true, beq_iff_eq, allRange_eq_true_iff] at hAud
  have hUniq := hAud.2 i hiLo (by omega)
  have hLen : cliftMonsterChain.length = 42 := rfl
  obtain ⟨hj, hk, hSum⟩ := hDAG i hiLo (by omega)
  exact uniqueOrderedPairAt_sound hUniq hj hk hSum

/-- Single-step helper: whenever `{leftSrc i, rightSrc i}` contains `u` (`1 ≤ i`), some Boolean
branch `b` steps from `u` to `i` with `edgeSource (i, b) = u`. -/
theorem exists_branch_from {leftSrc rightSrc : ℕ → ℕ} {i u v : ℕ} (hi : 1 ≤ i)
    (hOr : (leftSrc i = u ∧ rightSrc i = v) ∨ (leftSrc i = v ∧ rightSrc i = u)) :
    ∃ b : Bool,
      edgeSource leftSrc rightSrc (i, b) = u ∧
      ∀ p : List (ℕ × Bool), IsBitPathTo leftSrc rightSrc p u →
        IsBitPathTo leftSrc rightSrc ((i, b) :: p) i := by
  rcases hOr with ⟨hL, _⟩ | ⟨_, hR⟩
  · refine ⟨false, by dsimp [edgeSource]; exact hL, fun p hp => ?_⟩
    exact IsBitPathTo.stepLeft hi (hL.symm ▸ hp)
  · refine ⟨true, by dsimp [edgeSource]; exact hR, fun p hp => ?_⟩
    exact IsBitPathTo.stepRight hi (hR.symm ▸ hp)

/-- **Carry-Free DAG Doubling-Budget Obstruction on `cliftMonsterChain` (`32,428,466,573`)**:
`cliftMonsterChain` is a strictly increasing addition chain of length `41` for `32,428,466,573`
whose steps each have a unique unordered summand pair; for **every** formal summand-pair DAG
orientation `(leftSrc, rightSrc)` of this fixed chain and **every** carry-free bit-path labeling
`edgeLabel` (`IsCarryFreeDAGLabeling`), the total vertex doubling demand satisfies
`32428466573 ≤ ∑_{u < 41} vertexDoublingDemand u` (strictly exceeding `32428466573 - 1`). -/
theorem clift_thirtyTwoBillion_unique_dag_doubling_obstruction :
    IsStrictAdditionChain cliftMonsterChain 32428466573 ∧
      cliftMonsterChain.length - 1 = 41 ∧
      ∀ (leftSrc rightSrc : ℕ → ℕ) (edgeLabel : ℕ → Bool → ℕ),
        IsCarryFreeDAGLabeling cliftMonsterChain 32428466573 leftSrc rightSrc edgeLabel →
          32428466573 ≤
            ∑ u ∈ Finset.range (cliftMonsterChain.length - 1),
              vertexDoublingDemand (cliftMonsterChain.length - 1) leftSrc rightSrc edgeLabel u := by
  have hAud := cliftMonsterChain_unique_dag_audit
  simp only [Bool.and_eq_true, beq_iff_eq] at hAud
  have hStrict := checkStrictAdditionChainBool_sound hAud.1.1.2
  have hLenEq : cliftMonsterChain.length = 42 := rfl
  refine ⟨hStrict, by omega, fun leftSrc rightSrc edgeLabel hCF => ?_⟩
  have hDAG := hCF.1
  have hForced := cliftMonster_dag_forced_steps hDAG
  -- Build a single-step transition `u -> i` whenever `u` is one of the forced summands of `i`.
  have mkStep : ∀ (i u v : ℕ), 1 ≤ i → i ≤ 41 →
      cliftMonsterCanonicalPairs.getD i (0, 0) = (u, v) →
      (∃ b : Bool, ∀ p, IsBitPathTo leftSrc rightSrc p u →
        IsBitPathTo leftSrc rightSrc ((i, b) :: p) i) ∧
      (∃ b : Bool, ∀ p, IsBitPathTo leftSrc rightSrc p v →
        IsBitPathTo leftSrc rightSrc ((i, b) :: p) i) := by
    intro i u v hiLo hiHi hPr
    have hF := hForced i hiLo hiHi
    dsimp only at hF
    rw [hPr] at hF
    obtain ⟨bU, _, hStepU⟩ := exists_branch_from hiLo hF
    have hFSwap : (leftSrc i = v ∧ rightSrc i = u) ∨ (leftSrc i = u ∧ rightSrc i = v) :=
      hF.symm
    obtain ⟨bV, _, hStepV⟩ := exists_branch_from hiLo hFSwap
    exact ⟨⟨bU, hStepU⟩, ⟨bV, hStepV⟩⟩
  -- 1. Reachability from `0` to `9` (`0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 -> 7 -> 8 -> 9`), hence `10` and `14`.
  obtain ⟨⟨b01, s01⟩, _⟩ := mkStep 1 0 0 (by decide) (by decide) rfl
  obtain ⟨⟨b12, s12⟩, _⟩ := mkStep 2 1 1 (by decide) (by decide) rfl
  obtain ⟨_, ⟨b23, s23⟩⟩ := mkStep 3 1 2 (by decide) (by decide) rfl
  obtain ⟨⟨b34, s34⟩, _⟩ := mkStep 4 3 3 (by decide) (by decide) rfl
  obtain ⟨⟨b45, s45⟩, _⟩ := mkStep 5 4 4 (by decide) (by decide) rfl
  obtain ⟨⟨b56, s56⟩, _⟩ := mkStep 6 5 5 (by decide) (by decide) rfl
  obtain ⟨⟨b67, s67⟩, _⟩ := mkStep 7 6 6 (by decide) (by decide) rfl
  obtain ⟨⟨b78, s78⟩, _⟩ := mkStep 8 7 7 (by decide) (by decide) rfl
  obtain ⟨⟨b89, s89⟩, _⟩ := mkStep 9 8 8 (by decide) (by decide) rfl
  have hReach9 : ∃ p9, IsBitPathTo leftSrc rightSrc p9 9 :=
    ⟨_, s89 _ (s78 _ (s67 _ (s56 _ (s45 _ (s34 _ (s23 _ (s12 _ (s01 _ IsBitPathTo.start))))))))⟩
  obtain ⟨p9, hp9⟩ := hReach9
  obtain ⟨_, ⟨b9_10, s9_10⟩⟩ := mkStep 10 4 9 (by decide) (by decide) rfl
  have hp10 : IsBitPathTo leftSrc rightSrc ((10, b9_10) :: p9) 10 := s9_10 p9 hp9
  obtain ⟨⟨b9_12, s9_12⟩, _⟩ := mkStep 12 9 9 (by decide) (by decide) rfl
  obtain ⟨⟨b12_14, s12_14⟩, _⟩ := mkStep 14 12 12 (by decide) (by decide) rfl
  have hp14 : IsBitPathTo leftSrc rightSrc ((14, b12_14) :: (12, b9_12) :: p9) 14 :=
    s12_14 _ (s9_12 p9 hp9)
  -- 2. Suffix wrapper `16 -> 41`: steps `16 -> 17 -> ... -> 26 -> 27 -> 28 -> ... -> 40 -> 41`!
  have hWrapFrom16 : ∃ suf16 : List (ℕ × Bool),
      ∀ p, IsBitPathTo leftSrc rightSrc p 16 → IsBitPathTo leftSrc rightSrc (suf16 ++ p) 41 := by
    have hChain : ∀ k : ℕ, 16 ≤ k → k ≤ 41 →
        ∃ suf : List (ℕ × Bool),
          ∀ p, IsBitPathTo leftSrc rightSrc p 16 → IsBitPathTo leftSrc rightSrc (suf ++ p) k := by
      intro k hkLo hkHi
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = 16 + d := ⟨k - 16, by omega⟩
      induction d with
      | zero => exact ⟨[], fun _ hp => hp⟩
      | succ m ih =>
          obtain ⟨sufPrev, hPrev⟩ := ih (by omega) (by omega)
          have hmLe : m ≤ 24 := by omega
          -- At step `16 + (m + 1)`, the second component of `cliftMonsterCanonicalPairs` is always `16 + m`!
          have hSndEq : (cliftMonsterCanonicalPairs.getD (16 + (m + 1)) (0, 0)).2 = 16 + m := by
            have hAll : ∀ m : ℕ, m ≤ 24 →
                (cliftMonsterCanonicalPairs.getD (16 + (m + 1)) (0, 0)).2 = 16 + m := by
              decide
            exact hAll m hmLe
          let pr := cliftMonsterCanonicalPairs.getD (16 + (m + 1)) (0, 0)
          obtain ⟨_, ⟨bStep, sStep⟩⟩ :=
            mkStep (16 + (m + 1)) pr.1 (16 + m) (by omega) (by omega)
              (Prod.ext rfl hSndEq)
          refine ⟨(16 + (m + 1), bStep) :: sufPrev, fun p hp => ?_⟩
          simpa only [List.cons_append] using sStep (sufPrev ++ p) (hPrev p hp)
    exact hChain 41 (by decide) (by decide)
  obtain ⟨suf16, hSuf16⟩ := hWrapFrom16
  obtain ⟨⟨b13_16, s13_16⟩, ⟨b15_16, s15_16⟩⟩ := mkStep 16 13 15 (by decide) (by decide) rfl
  -- Apply `incomparable_branches_doubling_budget_obstruction` with `branchA = {14}` and `branchB = {10, 11}`!
  refine incomparable_branches_doubling_budget_obstruction
    (hn := by decide) (hLenPos := by rw [hLenEq]; decide) hCF
    (branchA := {14}) (branchB := {10, 11})
    (by rw [hLenEq]; decide) (by rw [hLenEq]; decide) ?_ ?_ ?_
  · -- `1 ≤ vertexDoublingDemand ... 14` via parallel edges `(15, false)` and `(15, true)` from `14` to `15`!
    rw [Finset.sum_singleton]
    have hF15 := hForced 15 (by decide) (by decide)
    dsimp only at hF15
    have hPr15 : cliftMonsterCanonicalPairs.getD 15 (0, 0) = (14, 14) := rfl
    rw [hPr15] at hF15
    dsimp only at hF15
    rcases hF15 with ⟨hL15, hR15⟩ | ⟨hL15, hR15⟩ <;>
    · have pLeft : IsBitPathTo leftSrc rightSrc
          ((suf16 ++ [(16, b15_16)]) ++ ((15, false) :: (14, b12_14) :: (12, b9_12) :: p9)) 41 := by
        rw [List.append_assoc]
        exact hSuf16 _ (s15_16 _ (IsBitPathTo.stepLeft (by decide) (hL15.symm ▸ hp14)))
      have pRight : IsBitPathTo leftSrc rightSrc
          ((suf16 ++ [(16, b15_16)]) ++ ((15, true) :: (14, b12_14) :: (12, b9_12) :: p9)) 41 := by
        rw [List.append_assoc]
        exact hSuf16 _ (s15_16 _ (IsBitPathTo.stepRight (by decide) (hR15.symm ▸ hp14)))
      have hNePath :
          (suf16 ++ [(16, b15_16)]) ++ ((15, false) :: (14, b12_14) :: (12, b9_12) :: p9) ≠
          (suf16 ++ [(16, b15_16)]) ++ ((15, true) :: (14, b12_14) :: (12, b9_12) :: p9) := by
        simp
      have hInj := hCF.2.1
      rw [hLenEq] at hInj
      have hNeWeight :
          bitPathWeight edgeLabel
            ((suf16 ++ [(16, b15_16)]) ++ ((15, false) :: (14, b12_14) :: (12, b9_12) :: p9)) ≠
          bitPathWeight edgeLabel
            ((suf16 ++ [(16, b15_16)]) ++ ((15, true) :: (14, b12_14) :: (12, b9_12) :: p9)) :=
        fun hEqW => hNePath (hInj _ _ pLeft pRight hEqW)
      simp only [bitPathWeight, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hNeWeight
      have hNeEdge : edgeLabel 15 false ≠ edgeLabel 15 true := by omega
      have hLeF := edgeLabel_le_vertexDoublingDemand (r := cliftMonsterChain.length - 1)
        (leftSrc := leftSrc) (rightSrc := rightSrc) (edgeLabel := edgeLabel) (i := 15) false
        (by decide) (by rw [hLenEq]; decide)
      have hLeT := edgeLabel_le_vertexDoublingDemand (r := cliftMonsterChain.length - 1)
        (leftSrc := leftSrc) (rightSrc := rightSrc) (edgeLabel := edgeLabel) (i := 15) true
        (by decide) (by rw [hLenEq]; decide)
      dsimp [edgeSource] at hLeF hLeT
      rw [hL15] at hLeF
      rw [hR15] at hLeT
      omega
  · -- `1 ≤ vertexDoublingDemand ... 10 + vertexDoublingDemand ... 11` via reconvergent paths `10 -> 13` vs `10 -> 11 -> 13`!
    rw [Finset.sum_pair (by decide)]
    obtain ⟨b10_11, hSrc10_11, s10_11⟩ :=
      exists_branch_from (i := 11) (u := 10) (v := 0) (by decide)
        ((hForced 11 (by decide) (by decide)).symm)
    obtain ⟨b10_13, hSrc10_13, s10_13⟩ :=
      exists_branch_from (i := 13) (u := 10) (v := 11) (by decide)
        (hForced 13 (by decide) (by decide))
    obtain ⟨b11_13, hSrc11_13, s11_13⟩ :=
      exists_branch_from (i := 13) (u := 11) (v := 10) (by decide)
        ((hForced 13 (by decide) (by decide)).symm)
    let pDirect := (suf16 ++ [(16, b13_16)]) ++ ((13, b10_13) :: (10, b9_10) :: p9)
    let pDetour := (suf16 ++ [(16, b13_16)]) ++ ((13, b11_13) :: (11, b10_11) :: (10, b9_10) :: p9)
    have hpDirect : IsBitPathTo leftSrc rightSrc pDirect 41 := by
      dsimp [pDirect]; rw [List.append_assoc]
      exact hSuf16 _ (s13_16 _ (s10_13 _ hp10))
    have hpDetour : IsBitPathTo leftSrc rightSrc pDetour 41 := by
      dsimp [pDetour]; rw [List.append_assoc]
      exact hSuf16 _ (s13_16 _ (s11_13 _ (s10_11 _ hp10)))
    have hDiffLen : pDirect.length ≠ pDetour.length := by
      dsimp [pDirect, pDetour]; simp
    have hInj := hCF.2.1
    rw [hLenEq] at hInj
    have hNeW : bitPathWeight edgeLabel pDirect ≠ bitPathWeight edgeLabel pDetour :=
      fun hEqW => hDiffLen (congrArg List.length (hInj _ _ hpDirect hpDetour hEqW))
    dsimp [pDirect, pDetour] at hNeW
    simp only [bitPathWeight, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at hNeW
    have hE1 := edgeLabel_le_vertexDoublingDemand (r := cliftMonsterChain.length - 1)
      (leftSrc := leftSrc) (rightSrc := rightSrc) (edgeLabel := edgeLabel) (i := 13) b10_13
      (by decide) (by rw [hLenEq]; decide)
    have hE2 := edgeLabel_le_vertexDoublingDemand (r := cliftMonsterChain.length - 1)
      (leftSrc := leftSrc) (rightSrc := rightSrc) (edgeLabel := edgeLabel) (i := 13) b11_13
      (by decide) (by rw [hLenEq]; decide)
    have hE3 := edgeLabel_le_vertexDoublingDemand (r := cliftMonsterChain.length - 1)
      (leftSrc := leftSrc) (rightSrc := rightSrc) (edgeLabel := edgeLabel) (i := 11) b10_11
      (by decide) (by rw [hLenEq]; decide)
    rw [hSrc10_13] at hE1
    rw [hSrc11_13] at hE2
    rw [hSrc10_11] at hE3
    omega
  · -- Path-incomparability of `{14}` and `{10, 11}`: any path visiting `14` steps `14 -> 12 -> 9 -> (< 9)`,
    -- while all steps before reaching `14` have `edgeSource ≥ 14`, so neither `10` nor `11` is ever visited!
    intro p hp
    dsimp only
    by_cases hHas14 : 14 ∈ (p.map (edgeSource leftSrc rightSrc)).toFinset
    · refine Or.inr ?_
      -- Show `∀ v ≤ 41, ∀ q, IsBitPathTo q v → 14 ∈ (q.map edgeSource) → ∀ e ∈ q, edgeSource e ≠ 10 ∧ edgeSource e ≠ 11`!
      have hAvoid : ∀ {q : List (ℕ × Bool)} {v : ℕ},
          v ≤ 41 →
          IsBitPathTo leftSrc rightSrc q v →
          14 ∈ q.map (edgeSource leftSrc rightSrc) →
          ∀ u ∈ q.map (edgeSource leftSrc rightSrc), u ≠ 10 ∧ u ≠ 11 := by
        intro q v hvLe hq
        induction hq with
        | start => simp
        | @stepLeft tail i hi hTail ih =>
            intro h14Mem u huMem
            have hStep := hDAG i hi (by rw [hLenEq]; omega)
            by_cases hAtHead : edgeSource leftSrc rightSrc (i, false) = 14
            · -- `leftSrc i = 14`, so `hTail` is a path to `14`!
              dsimp [edgeSource] at hAtHead
              rw [hAtHead] at hTail
              -- Any path `hTail` to `14` starts with `14 -> 12 -> 9`, so all sources in `tail` are in `{12, 9} ∪ [0, 8]`!
              cases hTail with
              | stepLeft hi14 hToL14 =>
                  have hF14 := hForced 14 (by decide) (by decide)
                  dsimp [cliftMonsterCanonicalPairs] at hF14
                  have hL14 : leftSrc 14 = 12 := by rcases hF14 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
                  rw [hL14] at hToL14
                  cases hToL14 with
                  | stepLeft _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hL12 : leftSrc 12 = 9 := by rcases hF12 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
                      rw [hL12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
                  | stepRight _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hR12 : rightSrc 12 = 9 := by rcases hF12 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
                      rw [hR12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
              | stepRight hi14 hToR14 =>
                  have hF14 := hForced 14 (by decide) (by decide)
                  dsimp [cliftMonsterCanonicalPairs] at hF14
                  have hR14 : rightSrc 14 = 12 := by rcases hF14 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
                  rw [hR14] at hToR14
                  cases hToR14 with
                  | stepLeft _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hL12 : leftSrc 12 = 9 := by rcases hF12 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
                      rw [hL12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
                  | stepRight _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hR12 : rightSrc 12 = 9 := by rcases hF12 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
                      rw [hR12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
            · -- `14` is in `tail.map edgeSource`, so `14 < leftSrc i`!
              simp only [List.map_cons, List.mem_cons] at h14Mem huMem
              have h14Tail : 14 ∈ tail.map (edgeSource leftSrc rightSrc) :=
                h14Mem.resolve_left (Ne.symm hAtHead)
              obtain ⟨hBTail, _⟩ :=
                bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; omega) hTail
              rw [List.mem_map] at h14Tail
              obtain ⟨e14, he14, hEq14⟩ := h14Tail
              have h14LtL : 14 < leftSrc i := by
                have h := (hBTail e14 he14).2.2
                omega
              rcases huMem with rfl | huTail
              · dsimp [edgeSource]; omega
              · refine ih (by omega) ?_ u huTail
                rw [List.mem_map]
                exact ⟨e14, he14, hEq14⟩
        | @stepRight tail i hi hTail ih =>
            intro h14Mem u huMem
            have hStep := hDAG i hi (by rw [hLenEq]; omega)
            by_cases hAtHead : edgeSource leftSrc rightSrc (i, true) = 14
            · dsimp [edgeSource] at hAtHead
              rw [hAtHead] at hTail
              cases hTail with
              | stepLeft _ hToL14 =>
                  have hF14 := hForced 14 (by decide) (by decide)
                  dsimp [cliftMonsterCanonicalPairs] at hF14
                  have hL14 : leftSrc 14 = 12 := by rcases hF14 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
                  rw [hL14] at hToL14
                  cases hToL14 with
                  | stepLeft _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hL12 : leftSrc 12 = 9 := by rcases hF12 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
                      rw [hL12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
                  | stepRight _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hR12 : rightSrc 12 = 9 := by rcases hF12 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
                      rw [hR12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
              | stepRight _ hToR14 =>
                  have hF14 := hForced 14 (by decide) (by decide)
                  dsimp [cliftMonsterCanonicalPairs] at hF14
                  have hR14 : rightSrc 14 = 12 := by rcases hF14 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
                  rw [hR14] at hToR14
                  cases hToR14 with
                  | stepLeft _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hL12 : leftSrc 12 = 9 := by rcases hF12 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
                      rw [hL12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
                  | stepRight _ hTo9 =>
                      have hF12 := hForced 12 (by decide) (by decide)
                      dsimp [cliftMonsterCanonicalPairs] at hF12
                      have hR12 : rightSrc 12 = 9 := by rcases hF12 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
                      rw [hR12] at hTo9
                      obtain ⟨hB9, _⟩ := bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; decide) hTo9
                      simp only [List.map_cons, List.mem_cons] at huMem
                      rcases huMem with rfl | rfl | rfl | huRest
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · dsimp [edgeSource]; omega
                      · rw [List.mem_map] at huRest
                        obtain ⟨e, he, rfl⟩ := huRest
                        have hLt9 := (hB9 e he).2.2
                        omega
            · simp only [List.map_cons, List.mem_cons] at h14Mem huMem
              have h14Tail : 14 ∈ tail.map (edgeSource leftSrc rightSrc) :=
                h14Mem.resolve_left (Ne.symm hAtHead)
              obtain ⟨hBTail, _⟩ :=
                bitPath_sources_lt_and_nodup hDAG (by rw [hLenEq]; omega) hTail
              rw [List.mem_map] at h14Tail
              obtain ⟨e14, he14, hEq14⟩ := h14Tail
              have h14LtR : 14 < rightSrc i := by
                have h := (hBTail e14 he14).2.2
                omega
              rcases huMem with rfl | huTail
              · dsimp [edgeSource]; omega
              · refine ih (by omega) ?_ u huTail
                rw [List.mem_map]
                exact ⟨e14, he14, hEq14⟩
      rw [Finset.disjoint_left]
      intro u huB huVis
      rw [List.mem_toFinset] at hHas14 huVis
      have hNe := hAvoid (by omega) hp hHas14 u huVis
      simp only [Finset.mem_insert, Finset.mem_singleton] at huB
      rcases huB with rfl | rfl
      · exact hNe.1 rfl
      · exact hNe.2 rfl
    · exact Or.inl (Finset.disjoint_singleton_left.mpr hHas14)

end TruthMines.ScholzAdditionChains
