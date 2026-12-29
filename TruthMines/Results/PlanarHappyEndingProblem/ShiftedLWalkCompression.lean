module

public import TruthMines.Results.PlanarHappyEndingProblem.HereditaryCyclicCompression
public import TruthMines.Results.PlanarHappyEndingProblem.OverlappingShiftResidualBounds

/-!
# Shifted L-Walk Hereditary Cyclic Compression (`n ≥ 9`)

This module formalizes an all-`n` closed-form hereditary cyclic Ferrers compression theorem on
balanced configurations `AvoidsCapCupGon n (n - 1) (n - 1) cfg` (`C_n = C(2n - 6, n - 3)`) for
every `n ≥ 9` (`0 sorry`, `0` extra `axiom`, `0 native_decide`):

1. **Balanced Two-Sided Profile Injection (`balancedProfile`, `n ≥ 5`)**:
   - Injects any configuration `AvoidsCapCupGon n (n - 1) (n - 1) cfg` into
     `antitoneProfiles (n - 3) (n - 3)` (`C(2n - 6, n - 3)` states) with strict directed difference
     witnesses `(aLabQ cfg n u v, bLab cfg u v) ∈ [1, n - 3] × [1, n - 3]`.
2. **Shifted L-Walk Hereditary Cycles (`shiftedLWalk`, `n ≥ 9`)**:
   - For every shift profile `a ∈ antitoneProfiles (n - 7) (n - 3)`, defines an `n`-element
     hereditary convex Ferrers cycle `shiftedLWalk n hn a : Fin n → (Fin (n - 3) → Fin (n - 3 + 1))`
     inside `antitoneProfiles (n - 3) (n - 3)`.
   - Proves directly from `balancedProfile` and `cyclic_ccw_inConvexPosition` that no
     `AvoidsCapCupGon n (n - 1) (n - 1)` configuration can occupy all `n` profiles of
     `shiftedLWalk n hn a`.
3. **All-`n` Closed-Form Balanced & Total Upper Bounds (`n ≥ 9`)**:
   - Proves that every profile in `antitoneProfiles (n - 3) (n - 3)` belongs to at most `n - 6`
     shifted L-walks, yielding for every `n ≥ 9`:
     `C_n ≤ C(2n - 6, n - 3) - ⌈C(2n - 10, n - 3) / (n - 6)⌉`.
   - Combines with `residual_overlapping_shift_upper_bound` to sharpen
     `erdos_szekeres_overlapping_shift_upper_bound` for every `n ≥ 9`, including
     **`erdos_szekeres_15_le_4511665`** (`-13,997` below `4,525,662`) and
     **`erdos_szekeres_16_le_17412932`** (`-49,742` below `17,462,674`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

private lemma lwalk_orient_cyclic (p q r : Point) : orient q r p = orient p q r := by
  unfold orient; ring

private lemma lwalk_orient_swap_right (p q r : Point) : orient p r q = -orient p q r := by
  unfold orient; ring

private lemma lwalk_balancedProfile_injective {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 5 ≤ n)
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    Function.Injective (balancedProfile cfg hn hAvoid) :=
  (balancedAdmissibleSystem hn hAvoid).prof_injective

/-! ## Section 3: Shifted L-Walk Hereditary Cycles (`n ≥ 9`) -/

def shiftedLWalkVal (n : ℕ) (a : Fin (n - 3) → Fin (n - 7 + 1)) (j : Fin n) (r : Fin (n - 3)) : ℕ :=
  if j.1 < n - 3 then
    if r.1 = 0 then (a r).1 + 4
    else if r.1 ≤ j.1 then (a r).1 + 1
    else (a r).1
  else
    if r.1 = 0 then (a r).1 + (n - j.1)
    else (a r).1 + 1

def shiftedLWalk (n : ℕ) (hn : 9 ≤ n) (a : Fin (n - 3) → Fin (n - 7 + 1)) :
    Fin n → (Fin (n - 3) → Fin (n - 3 + 1)) := fun j r =>
  ⟨shiftedLWalkVal n a j r, by
    have ha : (a r).1 ≤ n - 7 := Nat.lt_succ_iff.mp (a r).2
    unfold shiftedLWalkVal
    split_ifs <;> omega⟩

lemma shiftedLWalk_mem {n : ℕ} (hn : 9 ≤ n)
    {a : Fin (n - 3) → Fin (n - 7 + 1)} (ha : a ∈ antitoneProfiles (n - 7) (n - 3))
    (j : Fin n) :
    shiftedLWalk n hn a j ∈ antitoneProfiles (n - 3) (n - 3) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro r₁ r₂ hr
  have hAnti : (a r₂).1 ≤ (a r₁).1 := (Finset.mem_filter.mp ha).2 r₁ r₂ hr
  have hrLe : r₁.1 ≤ r₂.1 := hr
  change shiftedLWalkVal n a j r₂ ≤ shiftedLWalkVal n a j r₁
  unfold shiftedLWalkVal
  split_ifs <;> omega

lemma shiftedLWalk_injective {n : ℕ} (hn : 9 ≤ n)
    (a : Fin (n - 3) → Fin (n - 7 + 1)) :
    Function.Injective (shiftedLWalk n hn a) := by
  intro j₁ j₂ hEq
  rcases lt_trichotomy j₁ j₂ with hLt | rfl | hGt
  · exfalso
    by_cases h2 : j₂.1 < n - 3
    · have h1 : j₁.1 < n - 3 := by omega
      have hRow := congrArg (fun w => (w ⟨j₂.1, h2⟩).1) hEq
      simp only [shiftedLWalk, shiftedLWalkVal, h1, h2] at hRow
      split_ifs at hRow <;> omega
    · by_cases h1 : j₁.1 < n - 3
      · have hRow := congrArg (fun w => (w ⟨0, by omega⟩).1) hEq
        have hj2N : j₂.1 < n := j₂.2
        simp only [shiftedLWalk, shiftedLWalkVal, h1, h2] at hRow
        split_ifs at hRow <;> omega
      · have hRow := congrArg (fun w => (w ⟨0, by omega⟩).1) hEq
        have hj2N : j₂.1 < n := j₂.2
        simp only [shiftedLWalk, shiftedLWalkVal, h1, h2] at hRow
        split_ifs at hRow <;> omega
  · rfl
  · exfalso
    by_cases h1 : j₁.1 < n - 3
    · have h2 : j₂.1 < n - 3 := by omega
      have hRow := congrArg (fun w => (w ⟨j₁.1, h1⟩).1) hEq
      simp only [shiftedLWalk, shiftedLWalkVal, h1, h2] at hRow
      split_ifs at hRow <;> omega
    · by_cases h2 : j₂.1 < n - 3
      · have hRow := congrArg (fun w => (w ⟨0, by omega⟩).1) hEq
        have hj1N : j₁.1 < n := j₁.2
        simp only [shiftedLWalk, shiftedLWalkVal, h1, h2] at hRow
        split_ifs at hRow <;> omega
      · have hRow := congrArg (fun w => (w ⟨0, by omega⟩).1) hEq
        have hj1N : j₁.1 < n := j₁.2
        simp only [shiftedLWalk, shiftedLWalkVal, h1, h2] at hRow
        split_ifs at hRow <;> omega

private lemma lwalk_step_diff {N n : ℕ} (hn : 9 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg)
    {u v : Fin N} (huv : u < v) :
    let r : Fin (n - 3) := ⟨bLab cfg u v - 1, by
      have := (balanced_aLabQ_bLab_props (by omega) hAvoid).1 huv; omega⟩
    (balancedProfile cfg (by omega) hAvoid u r).1 < aLabQ cfg n u v ∧
    aLabQ cfg n u v ≤ (balancedProfile cfg (by omega) hAvoid v r).1 :=
  (balancedProfile_mem_and_step cfg (by omega) hAvoid).2 huv

theorem shiftedLWalk_not_all_occupied {N n : ℕ} (hn : 9 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg)
    {a : Fin (n - 3) → Fin (n - 7 + 1)} (ha : a ∈ antitoneProfiles (n - 7) (n - 3)) :
    ¬ (∀ j : Fin n, ∃ u : Fin N, balancedProfile cfg (by omega) hAvoid u =
        shiftedLWalk n hn a j) := by
  intro hAll
  choose u hu using hAll
  have haAnti : ∀ {r₁ r₂ : Fin (n - 3)}, r₁ ≤ r₂ → (a r₂).1 ≤ (a r₁).1 :=
    fun hr => (Finset.mem_filter.mp ha).2 _ _ hr
  have hPhase1Mono : ∀ {i j : Fin n}, i < j → j.1 < n - 3 → u i < u j := by
    intro i j hij hj
    by_contra hNot
    rcases lt_or_eq_of_le (le_of_not_gt hNot) with hji | hEq
    · have hStep := lwalk_step_diff hn hAvoid hji
      set r : Fin (n - 3) := ⟨bLab cfg (u j) (u i) - 1, _⟩
      have hW1 : (balancedProfile cfg (by omega) hAvoid (u j) r).1 <
          (balancedProfile cfg (by omega) hAvoid (u i) r).1 := by omega
      rw [hu j, hu i] at hW1
      change shiftedLWalkVal n a j r < shiftedLWalkVal n a i r at hW1
      unfold shiftedLWalkVal at hW1
      have hi : i.1 < n - 3 := by omega
      simp only [hi, hj] at hW1
      split_ifs at hW1 <;> omega
    · have hEq' := congrArg (balancedProfile cfg (by omega) hAvoid) hEq
      rw [hu j, hu i] at hEq'
      have hInj := shiftedLWalk_injective hn a hEq'
      omega
  have hPhase2Anti : ∀ {i j : Fin n}, n - 3 ≤ i.1 → i < j → u j < u i := by
    intro i j hi hij
    by_contra hNot
    rcases lt_or_eq_of_le (le_of_not_gt hNot) with hij' | hEq
    · have hStep := lwalk_step_diff hn hAvoid hij'
      set r : Fin (n - 3) := ⟨bLab cfg (u i) (u j) - 1, _⟩
      have hW1 : (balancedProfile cfg (by omega) hAvoid (u i) r).1 <
          (balancedProfile cfg (by omega) hAvoid (u j) r).1 := by omega
      rw [hu i, hu j] at hW1
      change shiftedLWalkVal n a i r < shiftedLWalkVal n a j r at hW1
      unfold shiftedLWalkVal at hW1
      have hi' : ¬ (i.1 < n - 3) := by omega
      have hj' : ¬ (j.1 < n - 3) := by omega
      have hiN : i.1 < n := i.2
      have hjN : j.1 < n := j.2
      simp only [hi', hj', ↓reduceIte] at hW1
      split_ifs at hW1 <;> omega
    · have hEq' := congrArg (balancedProfile cfg (by omega) hAvoid) hEq
      rw [hu i, hu j] at hEq'
      have hInj := shiftedLWalk_injective hn a hEq'
      omega
  have hCross12 : ∀ {i j : Fin n} (hi : i.1 < n - 3), n - 3 ≤ j.1 →
      (u i < u j → i.1 + 2 ≤ bLab cfg (u i) (u j) ∧
        (∃ h : i.1 + 1 < n - 3, aLabQ cfg n (u i) (u j) ≤ (a ⟨i.1 + 1, h⟩).1 + 1) ∧
        aLabQ cfg n (u i) (u j) ≤ (a ⟨0, by omega⟩).1 + 1) ∧
      (u j < u i → bLab cfg (u j) (u i) = 1 ∧
        (a ⟨0, by omega⟩).1 + (n - j.1) + 1 ≤ aLabQ cfg n (u j) (u i)) := by
    intro i j hi hj
    have hj' : ¬ (j.1 < n - 3) := by omega
    constructor
    · intro hij
      have hStep := lwalk_step_diff hn hAvoid hij
      have hb1 := (balanced_aLabQ_bLab_props (by omega) hAvoid).1 hij
      set r : Fin (n - 3) := ⟨bLab cfg (u i) (u j) - 1, _⟩
      have hLt : (balancedProfile cfg (by omega) hAvoid (u i) r).1 <
          (balancedProfile cfg (by omega) hAvoid (u j) r).1 := by omega
      rw [hu i, hu j] at hLt
      change shiftedLWalkVal n a i r < shiftedLWalkVal n a j r at hLt
      unfold shiftedLWalkVal at hLt
      simp only [hi, hj'] at hLt
      have hrGe : i.1 + 1 ≤ r.1 := by
        by_contra hNotGe
        split_ifs at hLt <;> omega
      have hLeJ : aLabQ cfg n (u i) (u j) ≤ shiftedLWalkVal n a j r := by
        have := hStep.2
        rw [hu j] at this
        exact this
      unfold shiftedLWalkVal at hLeJ
      simp only [hj'] at hLeJ
      have hrNe0 : r.1 ≠ 0 := by omega
      simp only [hrNe0, ↓reduceIte] at hLeJ
      have hi1Lt : i.1 + 1 < n - 3 := by omega
      have hAr1 : (a r).1 ≤ (a ⟨i.1 + 1, hi1Lt⟩).1 :=
        haAnti (show (⟨i.1 + 1, hi1Lt⟩ : Fin (n - 3)) ≤ r from hrGe)
      have hAr0 : (a r).1 ≤ (a ⟨0, by omega⟩).1 := haAnti (Nat.zero_le r.1)
      have hrEq : r.1 = bLab cfg (u i) (u j) - 1 := rfl
      refine ⟨by omega, ⟨hi1Lt, by omega⟩, by omega⟩
    · intro hji
      have hStep := lwalk_step_diff hn hAvoid hji
      have hb1 := (balanced_aLabQ_bLab_props (by omega) hAvoid).1 hji
      set r : Fin (n - 3) := ⟨bLab cfg (u j) (u i) - 1, _⟩
      have hLt : (balancedProfile cfg (by omega) hAvoid (u j) r).1 <
          (balancedProfile cfg (by omega) hAvoid (u i) r).1 := by omega
      rw [hu j, hu i] at hLt
      change shiftedLWalkVal n a j r < shiftedLWalkVal n a i r at hLt
      unfold shiftedLWalkVal at hLt
      have hjN : j.1 < n := j.2
      simp only [hi, hj'] at hLt
      have hr0 : r.1 = 0 := by
        by_contra hNe0
        split_ifs at hLt <;> omega
      have hGtJ : shiftedLWalkVal n a j r < aLabQ cfg n (u j) (u i) := by
        have := hStep.1
        rw [hu j] at this
        exact this
      unfold shiftedLWalkVal at hGtJ
      simp only [hj', hr0, ↓reduceIte] at hGtJ
      have ha0Eq : a r = a ⟨0, by omega⟩ := congrArg a (Fin.ext hr0)
      rw [ha0Eq] at hGtJ
      have hrEq : r.1 = bLab cfg (u j) (u i) - 1 := rfl
      refine ⟨by omega, by omega⟩
  have hProps := balanced_aLabQ_bLab_props (by omega) hAvoid
  have hCCW : ∀ i j k : Fin n, i < j → j < k →
      0 < orient (cfg.pts (u i)) (cfg.pts (u j)) (cfg.pts (u k)) := by
    intro i j k hij hjk
    by_cases hk1 : k.1 < n - 3
    · have hj1 : j.1 < n - 3 := by omega
      have hij' := hPhase1Mono hij hj1
      have hjk' := hPhase1Mono hjk hk1
      have hStep1 := lwalk_step_diff hn hAvoid hij'
      have hStep2 := lwalk_step_diff hn hAvoid hjk'
      set r1 : Fin (n - 3) := ⟨bLab cfg (u i) (u j) - 1, _⟩
      set r2 : Fin (n - 3) := ⟨bLab cfg (u j) (u k) - 1, _⟩
      have hW1 : shiftedLWalkVal n a i r1 < shiftedLWalkVal n a j r1 := by
        have := lt_of_lt_of_le hStep1.1 hStep1.2
        rw [hu i, hu j] at this
        exact this
      have hW2 : shiftedLWalkVal n a j r2 < shiftedLWalkVal n a k r2 := by
        have := lt_of_lt_of_le hStep2.1 hStep2.2
        rw [hu j, hu k] at this
        exact this
      have hr1Le : r1.1 ≤ j.1 := by
        unfold shiftedLWalkVal at hW1
        have hi1 : i.1 < n - 3 := by omega
        simp only [hi1, hj1, ↓reduceIte] at hW1
        by_contra hGt; split_ifs at hW1 <;> omega
      have hr1Gt : i.1 < r1.1 := by
        unfold shiftedLWalkVal at hW1
        have hi1 : i.1 < n - 3 := by omega
        simp only [hi1, hj1, ↓reduceIte] at hW1
        by_contra hLe; split_ifs at hW1 <;> omega
      have hr2Le : r2.1 ≤ k.1 := by
        unfold shiftedLWalkVal at hW2
        simp only [hj1, hk1, ↓reduceIte] at hW2
        by_contra hGt; split_ifs at hW2 <;> omega
      have hr2Gt : j.1 < r2.1 := by
        unfold shiftedLWalkVal at hW2
        simp only [hj1, hk1, ↓reduceIte] at hW2
        by_contra hLe; split_ifs at hW2 <;> omega
      have hA1 : (a r1).1 < aLabQ cfg n (u i) (u j) := by
        have := hStep1.1; rw [hu i] at this
        change shiftedLWalkVal n a i r1 < _ at this
        unfold shiftedLWalkVal at this
        have hi1 : i.1 < n - 3 := by omega
        simp only [hi1, ↓reduceIte] at this; split_ifs at this <;> omega
      have hA2 : aLabQ cfg n (u j) (u k) ≤ (a r2).1 + 1 := by
        have := hStep2.2; rw [hu k] at this
        change _ ≤ shiftedLWalkVal n a k r2 at this
        unfold shiftedLWalkVal at this
        simp only [hk1, ↓reduceIte] at this; split_ifs at this <;> omega
      have hAr : (a r2).1 ≤ (a r1).1 := haAnti (show r1 ≤ r2 by change r1.1 ≤ r2.1; omega)
      rcases cfg.cupTriple_or_capTriple hij' hjk' with hCup | hCap
      · exact hCup.2.2
      · exfalso; have := hProps.2.1 hCap; omega
    · by_cases hi2 : n - 3 ≤ i.1
      · have hj2 : n - 3 ≤ j.1 := by omega
        have hkj' := hPhase2Anti hj2 hjk
        have hji' := hPhase2Anti hi2 hij
        have hb1 : bLab cfg (u k) (u j) = 1 := by
          have hStep := lwalk_step_diff hn hAvoid hkj'
          set r : Fin (n - 3) := ⟨bLab cfg (u k) (u j) - 1, _⟩
          have hW : shiftedLWalkVal n a k r < shiftedLWalkVal n a j r := by
            have := lt_of_lt_of_le hStep.1 hStep.2; rw [hu k, hu j] at this; exact this
          unfold shiftedLWalkVal at hW
          have hj' : ¬ (j.1 < n - 3) := by omega
          have hk' : ¬ (k.1 < n - 3) := by omega
          have hkN : k.1 < n := k.2
          simp only [hj', hk', ↓reduceIte] at hW
          have hr0 : r.1 = 0 := by
            by_contra h0
            simp only [h0, ↓reduceIte] at hW
            omega
          have hbPos := (hProps.1 hkj').2.2.1
          have hrEq : r.1 = bLab cfg (u k) (u j) - 1 := rfl
          rw [hrEq] at hr0
          omega
        have hb2 : bLab cfg (u j) (u i) = 1 := by
          have hStep := lwalk_step_diff hn hAvoid hji'
          set r : Fin (n - 3) := ⟨bLab cfg (u j) (u i) - 1, _⟩
          have hW : shiftedLWalkVal n a j r < shiftedLWalkVal n a i r := by
            have := lt_of_lt_of_le hStep.1 hStep.2; rw [hu j, hu i] at this; exact this
          unfold shiftedLWalkVal at hW
          have hi' : ¬ (i.1 < n - 3) := by omega
          have hj' : ¬ (j.1 < n - 3) := by omega
          have hjN : j.1 < n := j.2
          simp only [hi', hj', ↓reduceIte] at hW
          have hr0 : r.1 = 0 := by
            by_contra h0
            simp only [h0, ↓reduceIte] at hW
            omega
          have hbPos := (hProps.1 hji').2.2.1
          have hrEq : r.1 = bLab cfg (u j) (u i) - 1 := rfl
          rw [hrEq] at hr0
          omega
        rcases cfg.cupTriple_or_capTriple hkj' hji' with hCup | hCap
        · exfalso; have := hProps.2.2 hCup; omega
        · have hNeg := hCap.2.2
          have hRel : orient (cfg.pts (u i)) (cfg.pts (u j)) (cfg.pts (u k)) =
              -orient (cfg.pts (u k)) (cfg.pts (u j)) (cfg.pts (u i)) := by
            unfold orient; ring
          linarith
      · by_cases hj1 : j.1 < n - 3
        · -- i, j in Phase 1; k in Phase 2
          have hij' := hPhase1Mono hij hj1
          have hCik := hCross12 (by omega : i.1 < n - 3) (by omega : n - 3 ≤ k.1)
          have hCjk := hCross12 hj1 (by omega : n - 3 ≤ k.1)
          rcases lt_trichotomy (u k) (u i) with hki | hEq | hik
          · have hA1 : (a ⟨0, by omega⟩).1 + (n - k.1) + 1 ≤ aLabQ cfg n (u k) (u i) :=
              (hCik.2 hki).2
            have hStep := lwalk_step_diff hn hAvoid hij'
            set r : Fin (n - 3) := ⟨bLab cfg (u i) (u j) - 1, _⟩
            have hW1 : shiftedLWalkVal n a i r < shiftedLWalkVal n a j r := by
              have := lt_of_lt_of_le hStep.1 hStep.2; rw [hu i, hu j] at this; exact this
            have hrNe0 : r.1 ≠ 0 := by
              unfold shiftedLWalkVal at hW1
              have hi1 : i.1 < n - 3 := by omega
              simp only [hi1, hj1, ↓reduceIte] at hW1
              by_contra h0; split_ifs at hW1; omega
            have hLeJ : aLabQ cfg n (u i) (u j) ≤ shiftedLWalkVal n a j r := by
              have := hStep.2; rw [hu j] at this; exact this
            have hAr0 : (a r).1 ≤ (a ⟨0, by omega⟩).1 := haAnti (Nat.zero_le r.1)
            have haLt : aLabQ cfg n (u i) (u j) < aLabQ cfg n (u k) (u i) := by
              unfold shiftedLWalkVal at hLeJ
              simp only [hj1, hrNe0, ↓reduceIte] at hLeJ
              split_ifs at hLeJ <;> omega
            rcases cfg.cupTriple_or_capTriple hki hij' with hCup | hCap
            · rw [lwalk_orient_cyclic]; exact hCup.2.2
            · exfalso; have := hProps.2.1 hCap; omega
          · exfalso
            have hEq' := congrArg (balancedProfile cfg (by omega) hAvoid) hEq
            rw [hu k, hu i] at hEq'
            have := shiftedLWalk_injective hn a hEq'; omega
          · rcases lt_trichotomy (u k) (u j) with hkj | hEq | hjk'
            · have hb1 : i.1 + 2 ≤ bLab cfg (u i) (u k) := (hCik.1 hik).1
              have hb2 : bLab cfg (u k) (u j) = 1 := (hCjk.2 hkj).1
              rcases cfg.cupTriple_or_capTriple hik hkj with hCup | hCap
              · exfalso; have hLtB := hProps.2.2 hCup; omega
              · rw [lwalk_orient_swap_right]; linarith [hCap.2.2]
            · exfalso
              have hEq' := congrArg (balancedProfile cfg (by omega) hAvoid) hEq
              rw [hu k, hu j] at hEq'
              have := shiftedLWalk_injective hn a hEq'; omega
            · obtain ⟨_, hA2⟩ := (hCjk.1 hjk').2.1
              have hStep := lwalk_step_diff hn hAvoid hij'
              set r : Fin (n - 3) := ⟨bLab cfg (u i) (u j) - 1, _⟩
              have hW1 : shiftedLWalkVal n a i r < shiftedLWalkVal n a j r := by
                have := lt_of_lt_of_le hStep.1 hStep.2; rw [hu i, hu j] at this; exact this
              have hrLe : r.1 ≤ j.1 := by
                unfold shiftedLWalkVal at hW1
                have hi1 : i.1 < n - 3 := by omega
                simp only [hi1, hj1, ↓reduceIte] at hW1
                by_contra hGt; split_ifs at hW1 <;> omega
              have hrGt : i.1 < r.1 := by
                unfold shiftedLWalkVal at hW1
                have hi1 : i.1 < n - 3 := by omega
                simp only [hi1, hj1, ↓reduceIte] at hW1
                by_contra hLe; split_ifs at hW1 <;> omega
              have hA1 : (a r).1 < aLabQ cfg n (u i) (u j) := by
                have := hStep.1; rw [hu i] at this
                change shiftedLWalkVal n a i r < _ at this
                unfold shiftedLWalkVal at this
                have hi1 : i.1 < n - 3 := by omega
                have hrNe0 : r.1 ≠ 0 := by omega
                have hNotLe : ¬ (r.1 ≤ i.1) := by omega
                simp only [hi1, hrNe0, hNotLe, ↓reduceIte] at this
                exact this
              have hAr : (a ⟨j.1 + 1, by omega⟩).1 ≤ (a r).1 :=
                haAnti (show r ≤ ⟨j.1 + 1, by omega⟩ by change r.1 ≤ j.1 + 1; omega)
              rcases cfg.cupTriple_or_capTriple hij' hjk' with hCup | hCap
              · exact hCup.2.2
              · exfalso; have := hProps.2.1 hCap; omega
        · -- i in Phase 1; j, k in Phase 2
          have hkj' := hPhase2Anti (by omega : n - 3 ≤ j.1) hjk
          have hCij := hCross12 (by omega : i.1 < n - 3) (by omega : n - 3 ≤ j.1)
          have hCik := hCross12 (by omega : i.1 < n - 3) (by omega : n - 3 ≤ k.1)
          rcases lt_trichotomy (u j) (u i) with hji | hEq | hij'
          · have hki : u k < u i := lt_trans hkj' hji
            have hb1 := (hCij.2 hji).1
            have hb2 : bLab cfg (u k) (u j) = 1 := by
              have hStep := lwalk_step_diff hn hAvoid hkj'
              set r : Fin (n - 3) := ⟨bLab cfg (u k) (u j) - 1, _⟩
              have hW : shiftedLWalkVal n a k r < shiftedLWalkVal n a j r := by
                have := lt_of_lt_of_le hStep.1 hStep.2; rw [hu k, hu j] at this; exact this
              unfold shiftedLWalkVal at hW
              have hj' : ¬ (j.1 < n - 3) := by omega
              have hk' : ¬ (k.1 < n - 3) := by omega
              have hkN : k.1 < n := k.2
              simp only [hj', hk', ↓reduceIte] at hW
              have hr0 : r.1 = 0 := by
                by_contra h0
                simp only [h0, ↓reduceIte] at hW
                omega
              have hbPos := (hProps.1 hkj').2.2.1
              have hrEq : r.1 = bLab cfg (u k) (u j) - 1 := rfl
              rw [hrEq] at hr0
              omega
            have ha2 : aLabQ cfg n (u k) (u j) ≤ (a ⟨0, by omega⟩).1 + (n - j.1) := by
              have hStep := lwalk_step_diff hn hAvoid hkj'
              have hLe := hStep.2
              rw [hu j] at hLe
              change aLabQ cfg n (u k) (u j) ≤
                shiftedLWalkVal n a j ⟨bLab cfg (u k) (u j) - 1, _⟩ at hLe
              unfold shiftedLWalkVal at hLe
              have hj' : ¬ (j.1 < n - 3) := by omega
              have hb0 : (⟨bLab cfg (u k) (u j) - 1,
                  by have := (hProps.1 hkj').2.2; omega⟩ : Fin (n - 3)).1 = 0 := by
                dsimp; omega
              have hb0' : bLab cfg (u k) (u j) - 1 = 0 := by omega
              simp only [hj', hb0', ↓reduceIte] at hLe
              exact hLe
            rcases cfg.cupTriple_or_capTriple hkj' hji with hCup | hCap
            · exfalso; have := hProps.2.2 hCup; omega
            · have hRel : orient (cfg.pts (u i)) (cfg.pts (u j)) (cfg.pts (u k)) =
                  -orient (cfg.pts (u k)) (cfg.pts (u j)) (cfg.pts (u i)) := by
                unfold orient; ring
              linarith [hCap.2.2]
          · exfalso
            have hEq' := congrArg (balancedProfile cfg (by omega) hAvoid) hEq
            rw [hu j, hu i] at hEq'
            have := shiftedLWalk_injective hn a hEq'; omega
          · rcases lt_trichotomy (u k) (u i) with hki | hEq | hik
            · have hA1 := (hCik.2 hki).2
              have hA2 := (hCij.1 hij').2.2
              rcases cfg.cupTriple_or_capTriple hki hij' with hCup | hCap
              · rw [lwalk_orient_cyclic]; exact hCup.2.2
              · exfalso; have := hProps.2.1 hCap; omega
            · exfalso
              have hEq' := congrArg (balancedProfile cfg (by omega) hAvoid) hEq
              rw [hu k, hu i] at hEq'
              have := shiftedLWalk_injective hn a hEq'; omega
            · have hb1 := (hCik.1 hik).1
              have hb2 : bLab cfg (u k) (u j) = 1 := by
                have hStep := lwalk_step_diff hn hAvoid hkj'
                set r : Fin (n - 3) := ⟨bLab cfg (u k) (u j) - 1, _⟩
                have hW : shiftedLWalkVal n a k r < shiftedLWalkVal n a j r := by
                  have := lt_of_lt_of_le hStep.1 hStep.2; rw [hu k, hu j] at this; exact this
                unfold shiftedLWalkVal at hW
                have hj' : ¬ (j.1 < n - 3) := by omega
                have hk' : ¬ (k.1 < n - 3) := by omega
                have hkN : k.1 < n := k.2
                simp only [hj', hk', ↓reduceIte] at hW
                have hr0 : r.1 = 0 := by
                  by_contra h0
                  simp only [h0, ↓reduceIte] at hW
                  omega
                have hbPos := (hProps.1 hkj').2.2.1
                have hrEq : r.1 = bLab cfg (u k) (u j) - 1 := rfl
                rw [hrEq] at hr0
                omega
              rcases cfg.cupTriple_or_capTriple hik hkj' with hCup | hCap
              · exfalso; have := hProps.2.2 hCup; omega
              · rw [lwalk_orient_swap_right]; linarith [hCap.2.2]
  have ⟨hInjF, hConv⟩ := cyclic_ccw_inConvexPosition (by omega) (fun j => cfg.pts (u j)) hCCW
  have hCard : (Finset.univ.image (fun j : Fin n => cfg.pts (u j))).card = n := by
    rw [Finset.card_image_of_injective _ hInjF, Finset.card_fin]
  have hSub : Finset.univ.image (fun j : Fin n => cfg.pts (u j)) ⊆ Finset.univ.image cfg.pts := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact Finset.mem_image.mpr ⟨u j, Finset.mem_univ _, rfl⟩
  exact hAvoid.2.2 ⟨_, hSub, hCard, hConv⟩

/-! ## Section 4: Pointwise Overlap Upper Bound (`≤ n - 6`) -/

private lemma antitone_strict_drop_card {m : ℕ} (f : Fin m → ℕ)
    (hf : ∀ i j : Fin m, i ≤ j → f j ≤ f i)
    (lo hi : ℕ) (hBds : ∀ i : Fin m, lo ≤ f i ∧ f i ≤ hi)
    (S : Finset (Fin m))
    (hDrop : ∀ i ∈ S, ∃ h : i.1 + 1 < m, f ⟨i.1 + 1, h⟩ < f i) :
    S.card ≤ hi - lo := by
  have hInj : Set.InjOn (fun i : Fin m => f i) (S : Set (Fin m)) := by
    intro i hiS j hjS hEq
    dsimp only at hEq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      obtain ⟨hLt, hDropI⟩ := hDrop i hiS
      have hLe : f j ≤ f ⟨i.1 + 1, hLt⟩ := hf ⟨i.1 + 1, hLt⟩ j (show (⟨i.1 + 1, hLt⟩ : Fin m) ≤ j from hij)
      omega
    · rfl
    · exfalso
      obtain ⟨hLt, hDropJ⟩ := hDrop j hjS
      have hLe : f i ≤ f ⟨j.1 + 1, hLt⟩ := hf ⟨j.1 + 1, hLt⟩ i (show (⟨j.1 + 1, hLt⟩ : Fin m) ≤ i from hji)
      omega
  have hSub : S.image f ⊆ Finset.Ioc lo hi := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hiS, rfl⟩
    obtain ⟨hLt, hDropI⟩ := hDrop i hiS
    have hLo := (hBds ⟨i.1 + 1, hLt⟩).1
    have hHi := (hBds i).2
    exact Finset.mem_Ioc.mpr ⟨by omega, hHi⟩
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (Finset.Ioc lo hi).card := Finset.card_le_card hSub
    _ = hi - lo := Nat.card_Ioc lo hi

lemma lwalk_cover_card_le {n : ℕ} (hn : 9 ≤ n)
    (w : Fin (n - 3) → Fin (n - 3 + 1)) (hw : w ∈ antitoneProfiles (n - 3) (n - 3)) :
    ((antitoneProfiles (n - 7) (n - 3)).attach.filter
      (fun a => ∃ j : Fin n, shiftedLWalk n hn a.1 j = w)).card ≤ n - 6 := by
  let Cov := (antitoneProfiles (n - 7) (n - 3)).attach.filter
    (fun a => ∃ j : Fin n, shiftedLWalk n hn a.1 j = w)
  let J : Finset (Fin n) := Finset.univ.filter
    (fun j => ∃ a ∈ antitoneProfiles (n - 7) (n - 3), shiftedLWalk n hn a j = w)
  have hCardLe : Cov.card ≤ J.card := by
    have hSub : Cov ⊆ J.biUnion (fun j =>
        (antitoneProfiles (n - 7) (n - 3)).attach.filter (fun a => shiftedLWalk n hn a.1 j = w)) := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1, a.2, hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    calc
      Cov.card ≤ (J.biUnion (fun j => (antitoneProfiles (n - 7) (n - 3)).attach.filter
          (fun a => shiftedLWalk n hn a.1 j = w))).card := Finset.card_le_card hSub
      _ ≤ ∑ j ∈ J, ((antitoneProfiles (n - 7) (n - 3)).attach.filter
          (fun a => shiftedLWalk n hn a.1 j = w)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, 1 := by
          refine Finset.sum_le_sum (fun j _ => Finset.card_le_one.mpr (fun a₁ ha₁ a₂ ha₂ => ?_))
          have h1 := (Finset.mem_filter.mp ha₁).2
          have h2 := (Finset.mem_filter.mp ha₂).2
          ext r
          have hr1 := congrArg (fun p => (p r).1) h1
          have hr2 := congrArg (fun p => (p r).1) h2
          simp only [shiftedLWalk, shiftedLWalkVal] at hr1 hr2
          split_ifs at hr1 hr2 <;> omega
      _ = J.card := by simp
  let J0 := J.filter (fun j : Fin n => j.1 = 0)
  let Jmid := J.filter (fun j : Fin n => 1 ≤ j.1 ∧ j.1 < n - 4)
  let Jlast := J.filter (fun j : Fin n => j.1 = n - 4)
  let Jp2 := J.filter (fun j : Fin n => n - 3 ≤ j.1)
  have hJSub : J ⊆ J0 ∪ (Jmid ∪ (Jlast ∪ Jp2)) := by
    intro j hj
    rcases Nat.lt_trichotomy j.1 0 with hLt0 | hEq0 | hGt0
    · omega
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hEq0⟩)
    · by_cases hMid : j.1 < n - 4
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hj, by omega, hMid⟩))
      · by_cases hLast : j.1 = n - 4
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hLast⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega⟩)))
  have hJLeSum : J.card ≤ J0.card + Jmid.card + Jlast.card + Jp2.card := by
    have h1 := Finset.card_le_card hJSub
    have h2 := Finset.card_union_le J0 (Jmid ∪ (Jlast ∪ Jp2))
    have h3 := Finset.card_union_le Jmid (Jlast ∪ Jp2)
    have h4 := Finset.card_union_le Jlast Jp2
    omega
  have hwAnti : ∀ r₁ r₂ : Fin (n - 3), r₁ ≤ r₂ → (w r₂).1 ≤ (w r₁).1 :=
    (Finset.mem_filter.mp hw).2
  have hw0B : (w ⟨0, by omega⟩).1 ≤ n - 3 := Nat.lt_succ_iff.mp (w ⟨0, by omega⟩).2
  have hw1Le0 : (w ⟨1, by omega⟩).1 ≤ (w ⟨0, by omega⟩).1 :=
    hwAnti ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 ≤ 1; omega)
  have hwLastLe1 : (w ⟨n - 4, by omega⟩).1 ≤ (w ⟨1, by omega⟩).1 :=
    hwAnti ⟨1, by omega⟩ ⟨n - 4, by omega⟩ (by change 1 ≤ n - 4; omega)
  have hJ0Le : J0.card ≤ if (w ⟨1, by omega⟩).1 + 4 ≤ (w ⟨0, by omega⟩).1 then 1 else 0 := by
    split_ifs with hCond
    · exact Finset.card_le_one.mpr (fun x hx y hy => Fin.ext (by
        have hx0 := (Finset.mem_filter.mp hx).2
        have hy0 := (Finset.mem_filter.mp hy).2
        omega))
    · suffices hZero : J0.card = 0 by omega
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjJ, hj0⟩ := Finset.mem_filter.mp hj
      obtain ⟨a, ha, haEq⟩ := (Finset.mem_filter.mp hjJ).2
      have haAnti : (a ⟨1, by omega⟩).1 ≤ (a ⟨0, by omega⟩).1 :=
        (Finset.mem_filter.mp ha).2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 ≤ 1; omega)
      have h0 := congrArg (fun p => (p ⟨0, by omega⟩).1) haEq
      have h1 := congrArg (fun p => (p ⟨1, by omega⟩).1) haEq
      change shiftedLWalkVal n a j ⟨0, by omega⟩ = (w ⟨0, by omega⟩).1 at h0
      change shiftedLWalkVal n a j ⟨1, by omega⟩ = (w ⟨1, by omega⟩).1 at h1
      unfold shiftedLWalkVal at h0 h1
      have h0Lt : j.1 < n - 3 := by omega
      simp only [hj0, ↓reduceIte] at h0 h1
      split_ifs at h0 h1 <;> omega
  have hJmidLe : Jmid.card ≤
      if (w ⟨1, by omega⟩).1 + 3 ≤ (w ⟨0, by omega⟩).1 then
        (w ⟨1, by omega⟩).1 - (w ⟨n - 4, by omega⟩).1
      else 0 := by
    split_ifs with hCond
    · let S : Finset (Fin (n - 3)) := Finset.univ.filter (fun r : Fin (n - 3) =>
        1 ≤ r.1 ∧ r.1 < n - 4 ∧ ∃ h : r.1 + 1 < n - 3, (w ⟨r.1 + 1, h⟩).1 < (w r).1)
      have hJToS : Jmid.card ≤ S.card := by
        have hSub : Jmid ⊆ S.image (fun r : Fin (n - 3) => (⟨r.1, by omega⟩ : Fin n)) := by
          intro j hj
          have hjJ := (Finset.mem_filter.mp hj).1
          obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
          obtain ⟨a, ha, haEq⟩ := (Finset.mem_filter.mp hjJ).2
          have haAnti : (a ⟨j.1 + 1, by omega⟩).1 ≤ (a ⟨j.1, by omega⟩).1 :=
            (Finset.mem_filter.mp ha).2 ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
              (by change j.1 ≤ j.1 + 1; omega)
          have hr1 := congrArg (fun p => (p ⟨j.1, by omega⟩).1) haEq
          have hr2 := congrArg (fun p => (p ⟨j.1 + 1, by omega⟩).1) haEq
          change shiftedLWalkVal n a j ⟨j.1, by omega⟩ = (w ⟨j.1, by omega⟩).1 at hr1
          change shiftedLWalkVal n a j ⟨j.1 + 1, by omega⟩ = (w ⟨j.1 + 1, by omega⟩).1 at hr2
          unfold shiftedLWalkVal at hr1 hr2
          dsimp only at hr1 hr2
          have hjLt : j.1 < n - 3 := by omega
          have h0Ne : j.1 ≠ 0 := by omega
          have h1Ne : j.1 + 1 ≠ 0 := by omega
          have hLeJ : j.1 ≤ j.1 := le_rfl
          have hNotLe : ¬ (j.1 + 1 ≤ j.1) := by omega
          simp only [hjLt, h0Ne, h1Ne, hLeJ, hNotLe, ↓reduceIte] at hr1 hr2
          have hDrop : (w ⟨j.1 + 1, by omega⟩).1 < (w ⟨j.1, by omega⟩).1 := by omega
          have hjLt' : (⟨j.1, hjLt⟩ : Fin (n - 3)).1 + 1 < n - 3 := by dsimp; omega
          refine Finset.mem_image.mpr ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj1, hj2, ⟨hjLt', hDrop⟩⟩, Fin.ext rfl⟩
        calc
          Jmid.card ≤ (S.image (fun r : Fin (n - 3) => (⟨r.1, by omega⟩ : Fin n))).card :=
            Finset.card_le_card hSub
          _ ≤ S.card := Finset.card_image_le
      have hSClean : S.card ≤ (w ⟨1, by omega⟩).1 - (w ⟨n - 4, by omega⟩).1 := by
        refine antitone_strict_drop_card
          (fun r : Fin (n - 3) => if r.1 = 0 then (w ⟨1, by omega⟩).1 else (w r).1)
          (fun r₁ r₂ hr => by
            split_ifs with h2 h1
            · exact le_rfl
            · exfalso; have : r₁.1 ≤ r₂.1 := hr; omega
            · exact hwAnti ⟨1, by omega⟩ r₂ (by change 1 ≤ r₂.1; omega)
            · exact hwAnti r₁ r₂ hr)
          (w ⟨n - 4, by omega⟩).1 (w ⟨1, by omega⟩).1
          (fun r => by
            split_ifs with h0
            · exact ⟨hwLastLe1, le_rfl⟩
            · exact ⟨hwAnti r ⟨n - 4, by omega⟩ (by change r.1 ≤ n - 4; omega),
                     hwAnti ⟨1, by omega⟩ r (by change 1 ≤ r.1; omega)⟩)
          S (fun r hr => by
            obtain ⟨_, hr1, _, ⟨hLt, hDr⟩⟩ := Finset.mem_filter.mp hr
            refine ⟨hLt, ?_⟩
            have hne0 : r.1 ≠ 0 := by omega
            have hne1 : r.1 + 1 ≠ 0 := by omega
            simpa [hne0, hne1] using hDr)
      omega
    · suffices hZero : Jmid.card = 0 by omega
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjJ, hj1, hj2⟩ := Finset.mem_filter.mp hj
      obtain ⟨a, ha, haEq⟩ := (Finset.mem_filter.mp hjJ).2
      have haAnti : (a ⟨1, by omega⟩).1 ≤ (a ⟨0, by omega⟩).1 :=
        (Finset.mem_filter.mp ha).2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 ≤ 1; omega)
      have h0 := congrArg (fun p => (p ⟨0, by omega⟩).1) haEq
      have h1 := congrArg (fun p => (p ⟨1, by omega⟩).1) haEq
      change shiftedLWalkVal n a j ⟨0, by omega⟩ = (w ⟨0, by omega⟩).1 at h0
      change shiftedLWalkVal n a j ⟨1, by omega⟩ = (w ⟨1, by omega⟩).1 at h1
      unfold shiftedLWalkVal at h0 h1
      dsimp only at h0 h1
      have hjLt : j.1 < n - 3 := by omega
      have h1Ne : (1 : ℕ) ≠ 0 := by omega
      have h1Le : 1 ≤ j.1 := hj1
      simp only [hjLt, h1Ne, h1Le, ↓reduceIte] at h0 h1
      omega
  have hJlastLe : Jlast.card ≤
      if (w ⟨1, by omega⟩).1 + 3 ≤ (w ⟨0, by omega⟩).1 ∧ 1 ≤ (w ⟨n - 4, by omega⟩).1 then 1 else 0 := by
    split_ifs with hCond
    · exact Finset.card_le_one.mpr (fun x hx y hy => Fin.ext (by
        have hx0 := (Finset.mem_filter.mp hx).2
        have hy0 := (Finset.mem_filter.mp hy).2
        omega))
    · suffices hZero : Jlast.card = 0 by omega
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjJ, hjLast⟩ := Finset.mem_filter.mp hj
      obtain ⟨a, ha, haEq⟩ := (Finset.mem_filter.mp hjJ).2
      have haAnti : (a ⟨1, by omega⟩).1 ≤ (a ⟨0, by omega⟩).1 :=
        (Finset.mem_filter.mp ha).2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 ≤ 1; omega)
      have h0 := congrArg (fun p => (p ⟨0, by omega⟩).1) haEq
      have h1 := congrArg (fun p => (p ⟨1, by omega⟩).1) haEq
      have hL := congrArg (fun p => (p ⟨n - 4, by omega⟩).1) haEq
      change shiftedLWalkVal n a j ⟨0, by omega⟩ = (w ⟨0, by omega⟩).1 at h0
      change shiftedLWalkVal n a j ⟨1, by omega⟩ = (w ⟨1, by omega⟩).1 at h1
      change shiftedLWalkVal n a j ⟨n - 4, by omega⟩ = (w ⟨n - 4, by omega⟩).1 at hL
      unfold shiftedLWalkVal at h0 h1 hL
      dsimp only at h0 h1 hL
      rw [hjLast] at h0 h1 hL
      split_ifs at h0 h1 hL <;> omega
  have hJp2Le : Jp2.card ≤
      if (w ⟨n - 4, by omega⟩).1 = 0 then 0
      else if (w ⟨0, by omega⟩).1 = n - 3 then 0
      else if (w ⟨0, by omega⟩).1 = n - 4 then 1
      else if (w ⟨0, by omega⟩).1 = n - 5 then 2
      else 3 := by
    have hJp2Sub : Jp2 ⊆ Finset.univ.filter (fun j : Fin n =>
        n - 3 ≤ j.1 ∧ 1 ≤ (w ⟨n - 4, by omega⟩).1 ∧
        (w ⟨0, by omega⟩).1 ≤ (n - 7) + (n - j.1)) := by
      intro j hj
      obtain ⟨hjJ, hjGe⟩ := Finset.mem_filter.mp hj
      obtain ⟨a, ha, haEq⟩ := (Finset.mem_filter.mp hjJ).2
      have ha0B : (a ⟨0, by omega⟩).1 ≤ n - 7 := Nat.lt_succ_iff.mp (a ⟨0, by omega⟩).2
      have h0 := congrArg (fun p => (p ⟨0, by omega⟩).1) haEq
      have hL := congrArg (fun p => (p ⟨n - 4, by omega⟩).1) haEq
      change shiftedLWalkVal n a j ⟨0, by omega⟩ = (w ⟨0, by omega⟩).1 at h0
      change shiftedLWalkVal n a j ⟨n - 4, by omega⟩ = (w ⟨n - 4, by omega⟩).1 at hL
      unfold shiftedLWalkVal at h0 hL
      dsimp only at h0 hL
      have hjNot : ¬ (j.1 < n - 3) := by omega
      have hLNe : (⟨n - 4, by omega⟩ : Fin (n - 3)).1 ≠ 0 := by simp; omega
      simp only [hjNot, hLNe, ↓reduceIte] at h0 hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjGe, by omega, by omega⟩
    have hSub3 : Jp2 ⊆ {⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
      intro j hj
      have hjGe := (Finset.mem_filter.mp hj).2
      have hjN : j.1 < n := j.2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    split_ifs with hW0 h0A h0B h0C
    · suffices hZero : Jp2.card = 0 by omega
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; have := (Finset.mem_filter.mp (hJp2Sub hj)).2.2.1; omega
    · suffices hZero : Jp2.card = 0 by omega
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have h1 := (Finset.mem_filter.mp (hJp2Sub hj)).2.1
      have h2 := (Finset.mem_filter.mp (hJp2Sub hj)).2.2.2
      omega
    · refine Finset.card_le_one.mpr (fun x hx y hy => Fin.ext (by
        have hx1 := (Finset.mem_filter.mp (hJp2Sub hx)).2.1
        have hx2 := (Finset.mem_filter.mp (hJp2Sub hx)).2.2.2
        have hy1 := (Finset.mem_filter.mp (hJp2Sub hy)).2.1
        have hy2 := (Finset.mem_filter.mp (hJp2Sub hy)).2.2.2
        omega))
    · have hSub2 : Jp2 ⊆ {⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩} := by
        intro j hj
        have h1 := (Finset.mem_filter.mp (hJp2Sub hj)).2.1
        have h2 := (Finset.mem_filter.mp (hJp2Sub hj)).2.2.2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      calc
        Jp2.card ≤ ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩} : Finset (Fin n)).card :=
          Finset.card_le_card hSub2
        _ ≤ 2 := Finset.card_le_two
    · calc
        Jp2.card ≤ ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).card :=
          Finset.card_le_card hSub3
        _ ≤ 3 := Finset.card_le_three
  have hJTotal : J.card ≤ n - 6 := by
    split_ifs at hJ0Le hJmidLe hJlastLe hJp2Le <;> omega
  exact le_trans hCardLe hJTotal

/-! ## Section 5: All-`n` Closed-Form Balanced and Total Upper Bounds (`n ≥ 9`) -/

theorem balanced_lwalk_upper_bound {N n : ℕ} (hn : 9 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    N ≤ (2 * n - 6).choose (n - 3) -
      (((2 * n - 10).choose (n - 3) + (n - 7)) / (n - 6)) := by
  let U := antitoneProfiles (n - 3) (n - 3)
  let Occ : Finset (Fin (n - 3) → Fin (n - 3 + 1)) :=
    Finset.univ.image (balancedProfile cfg (by omega) hAvoid)
  have hOccSub : Occ ⊆ U := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
    exact (balancedProfile_mem_and_step cfg (by omega) hAvoid).1 v
  let Miss := U \ Occ
  have hOccCard : Occ.card = N := by
    rw [Finset.card_image_of_injective _ (lwalk_balancedProfile_injective cfg (by omega) hAvoid),
      Finset.card_fin]
  have hUCard : U.card = (2 * n - 6).choose (n - 3) := by
    dsimp [U]
    rw [card_antitoneProfiles]
    congr 1; omega
  have hSplit : N + Miss.card = (2 * n - 6).choose (n - 3) := by
    rw [← hOccCard, ← hUCard]
    have hUnion : Occ ∪ Miss = U := Finset.union_sdiff_of_subset hOccSub
    have hDisj : Disjoint Occ Miss := disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  let A := antitoneProfiles (n - 7) (n - 3)
  have hACard : A.card = (2 * n - 10).choose (n - 3) := by
    dsimp [A]
    rw [card_antitoneProfiles]
    congr 1; omega
  have hEachMiss : ∀ a ∈ A, ∃ w ∈ Miss, ∃ j : Fin n, shiftedLWalk n hn a j = w := by
    intro a ha
    by_contra hNone
    have hAllOcc : ∀ j : Fin n, ∃ u : Fin N,
        balancedProfile cfg (by omega) hAvoid u = shiftedLWalk n hn a j := by
      intro j
      have hMemU : shiftedLWalk n hn a j ∈ U := shiftedLWalk_mem hn ha j
      have hNotMiss : shiftedLWalk n hn a j ∉ Miss := fun hm => hNone ⟨_, hm, j, rfl⟩
      have hMemOcc : shiftedLWalk n hn a j ∈ Occ := by
        by_contra hNotOcc
        exact hNotMiss (Finset.mem_sdiff.mpr ⟨hMemU, hNotOcc⟩)
      rcases Finset.mem_image.mp hMemOcc with ⟨u, _, hu⟩
      exact ⟨u, hu⟩
    exact shiftedLWalk_not_all_occupied hn hAvoid ha hAllOcc
  have hDouble : A.card ≤ Miss.card * (n - 6) := by
    calc
      A.card = ∑ _a ∈ A.attach, 1 := by simp
      _ ≤ ∑ a ∈ A.attach, (Miss.filter (fun w => ∃ j : Fin n, shiftedLWalk n hn a.1 j = w)).card := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          obtain ⟨w, hwMiss, j, hj⟩ := hEachMiss a.1 a.2
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwMiss, j, hj⟩⟩
      _ = ∑ w ∈ Miss, (A.attach.filter (fun a => ∃ j : Fin n, shiftedLWalk n hn a.1 j = w)).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
      _ ≤ ∑ _w ∈ Miss, (n - 6) := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          exact lwalk_cover_card_le hn w (Finset.mem_sdiff.mp hw).1
      _ = Miss.card * (n - 6) := by simp
  have hDiv : ((2 * n - 10).choose (n - 3) + (n - 7)) / (n - 6) ≤ Miss.card := by
    rw [← hACard]
    have hPos : 0 < n - 6 := by omega
    have h1 : A.card + (n - 7) < (Miss.card + 1) * (n - 6) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (A.card + (n - 7)) / (n - 6) < Miss.card + 1 := (Nat.div_lt_iff_lt_mul hPos).mpr h1
    omega
  omega

/-- **All-`n` Closed-Form L-Walk + Overlapping Shift-Block Upper Bound (`n ≥ 9`)**:
Strictly sharpens `erdos_szekeres_overlapping_shift_upper_bound` for every integer `n ≥ 9` by
simultaneously compressing `C_n` via shifted L-walk hereditary cycles and `D_n` via overlapping
`4`-cap shift blocks. -/
theorem erdos_szekeres_lwalk_overlapping_upper_bound {n : ℕ} (hn : 9 ≤ n) :
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2 -
        ((2 * n - 10).choose (n - 3) + (n - 7)) / (n - 6)) := by
  let S_C := ((2 * n - 10).choose (n - 3) + (n - 7)) / (n - 6)
  let S_D := ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2
  let C_bnd := (2 * n - 6).choose (n - 3) - S_C
  let D_bnd := ((2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5)) - S_D
  have hS_C_le : S_C ≤ (2 * n - 6).choose (n - 3) := by
    have hC1 : (2 * n - 10).choose (n - 3) ≤ (2 * n - 6).choose (n - 3) := by
      have h1 : (2 * n - 10).choose (n - 3) ≤ (2 * n - 9).choose (n - 3) :=
        Nat.choose_le_choose (n - 3) (by omega)
      have h2 : (2 * n - 9).choose (n - 3) ≤ (2 * n - 8).choose (n - 3) :=
        Nat.choose_le_choose (n - 3) (by omega)
      have h3 : (2 * n - 8).choose (n - 3) ≤ (2 * n - 7).choose (n - 3) :=
        Nat.choose_le_choose (n - 3) (by omega)
      have h4 : (2 * n - 7).choose (n - 3) ≤ (2 * n - 6).choose (n - 3) :=
        Nat.choose_le_choose (n - 3) (by omega)
      omega
    have hC2 : 1 ≤ (2 * n - 6).choose (n - 3) := Nat.choose_pos (by omega)
    have hMul : S_C * (n - 6) ≤ (2 * n - 10).choose (n - 3) + (n - 7) := by
      dsimp [S_C]; exact Nat.div_mul_le_self _ _
    have h3 : 3 ≤ n - 6 := by omega
    have hLt1 : (2 * n - 6).choose (n - 3) + (n - 7) <
        (2 * n - 6).choose (n - 3) * (n - 6) + (n - 6) := by
      have hProd : (2 * n - 6).choose (n - 3) * 3 ≤ (2 * n - 6).choose (n - 3) * (n - 6) :=
        Nat.mul_le_mul_left _ h3
      omega
    have hLt : S_C * (n - 6) < ((2 * n - 6).choose (n - 3) + 1) * (n - 6) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hLt)
  have hS_D_le : S_D ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) := by
    let U := allowedResidualProfiles n
    let ASet := antitoneProfiles (n - 8) (n - 2)
    have hBPos : 0 < (n - 6).choose 2 := Nat.choose_pos (by omega)
    have hASetCard : ASet.card = (2 * n - 10).choose (n - 2) := by
      have hC := card_antitoneProfiles (n - 8) (n - 2)
      have hSum : (n - 8) + (n - 2) = 2 * n - 10 := by omega
      rw [hSum] at hC; exact hC
    have h1 : n - 2 ≤ n.choose 2 := by
      have hStep : n.choose 2 = (n - 1).choose 1 + (n - 1).choose 2 := by
        rw [show n = (n - 1).succ by omega]
        exact Nat.choose_succ_succ (n - 1) 1
      rw [Nat.choose_one_right] at hStep
      omega
    have hDC_U : (n - 2) * (2 * n - 10).choose (n - 2) ≤ U.card * (n - 6).choose 2 := by
      calc (n - 2) * (2 * n - 10).choose (n - 2)
          = ASet.attach.card * (n - 2) := by rw [Finset.card_attach, hASetCard, Nat.mul_comm]
        _ ≤ ASet.attach.card * n.choose 2 := Nat.mul_le_mul_left _ h1
        _ = ∑ _a ∈ ASet.attach, n.choose 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ a ∈ ASet.attach,
              (U ∩ genBlockImage (resShiftBlock n (by omega) a.1 a.2)).card := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have hSub := genBlockImage_subset_allowed (by omega) (resShiftBlock n (by omega) a.1 a.2)
            rw [Finset.inter_eq_right.mpr hSub, card_genBlockImage (by omega)]
        _ = ∑ w ∈ U,
              (ASet.attach.filter
                (fun a => w ∈ genBlockImage (resShiftBlock n (by omega) a.1 a.2))).card := by
            trans (∑ a ∈ ASet.attach, ∑ w ∈ U,
              (if w ∈ genBlockImage (resShiftBlock n (by omega) a.1 a.2) then 1 else 0))
            · refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [← Finset.sum_filter]
              have hF : U.filter (fun w => w ∈ genBlockImage (resShiftBlock n (by omega) a.1 a.2)) =
                  U ∩ genBlockImage (resShiftBlock n (by omega) a.1 a.2) := by ext w; simp
              rw [hF, Finset.sum_const, smul_eq_mul, Nat.mul_one]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
        _ ≤ ∑ _w ∈ U, (n - 6).choose 2 :=
            Finset.sum_le_sum (fun w _ => resShift_cover_card_le_choose (by omega) w)
        _ = U.card * (n - 6).choose 2 := by simp
    have hUCard : U.card = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
      card_allowedResidualProfiles n (by omega)
    rw [hUCard] at hDC_U
    dsimp [S_D]
    have hMul : ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) <
        ((2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) + 1) * (n - 6).choose 2 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hDiv := (Nat.div_lt_iff_lt_mul hBPos).mpr hMul
    omega
  have hC : ∀ cfg : OrderedPlanarConfig (C_bnd + 1),
      ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg := by
    intro cfg hAv
    have := balanced_lwalk_upper_bound hn hAv
    dsimp [C_bnd, S_C] at *
    omega
  have hD : ∀ cfg : OrderedPlanarConfig (D_bnd + 1),
      ¬ AvoidsResidualJunction n cfg := by
    intro cfg hAv
    have := residual_overlapping_shift_upper_bound (by omega : 8 ≤ n) hAv
    dsimp [D_bnd, S_D] at *
    omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two (by omega : 6 ≤ n) hC hD
  have hId := binomial_nmv_identity n (by omega)
  have hChooseLe : (2 * n - 8).choose (n - 5) ≤ (2 * n - 6).choose (n - 4) := by
    have hStep1 : (2 * n - 7).choose (n - 5) ≤ (2 * n - 6).choose (n - 4) := by
      rw [show 2 * n - 6 = (2 * n - 7) + 1 by omega,
        show n - 4 = (n - 5) + 1 by omega, Nat.choose_succ_succ]
      omega
    have hStep2 : (2 * n - 8).choose (n - 5) ≤ (2 * n - 7).choose (n - 5) :=
      Nat.choose_le_choose (n - 5) (by omega)
    omega
  have hEq : C_bnd + D_bnd + 2 =
      (2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 - S_D - S_C := by
    dsimp [C_bnd, D_bnd]
    omega
  rwa [hEq] at hMain

/-- Sharpened `15`-gon bound `ES(15) ≤ 4,511,665` (`-13,997` below `4,525,662`). -/
theorem erdos_szekeres_15_le_4511665 : ErdosSzekeresForcing 15 4511665 := by
  have h := erdos_szekeres_lwalk_overlapping_upper_bound (n := 15) (by omega)
  have hVal : (2 * 15 - 5).choose (15 - 2) - (2 * 15 - 8).choose (15 - 3) + 2 -
      ((15 - 2) * (2 * 15 - 10).choose (15 - 2) + (15 - 6).choose 2 - 1) / (15 - 6).choose 2 -
      ((2 * 15 - 10).choose (15 - 3) + (15 - 7)) / (15 - 6) = 4511665 := by decide
  rwa [hVal] at h

/-- Sharpened `16`-gon bound `ES(16) ≤ 17,412,932` (`-49,742` below `17,462,674`). -/
theorem erdos_szekeres_16_le_17412932 : ErdosSzekeresForcing 16 17412932 := by
  have h := erdos_szekeres_lwalk_overlapping_upper_bound (n := 16) (by omega)
  have hVal : (2 * 16 - 5).choose (16 - 2) - (2 * 16 - 8).choose (16 - 3) + 2 -
      ((16 - 2) * (2 * 16 - 10).choose (16 - 2) + (16 - 6).choose 2 - 1) / (16 - 6).choose 2 -
      ((2 * 16 - 10).choose (16 - 3) + (16 - 7)) / (16 - 6) = 17412932 := by decide
  rwa [hVal] at h

end TruthMines.Results.PlanarHappyEndingProblem
