import TruthMines.LychrelPalindromeBarriers.Defs
import TruthMines.LychrelPalindromeBarriers.TrajectoryData
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

/-!
# Pure-Kernel Base-10 Trajectory & World-Record Delayed Palindrome Certification

Implements a carry-propagating LSB-first base-10 digit-list step `stepDigitsTen`
and proves `ofDigits 10 (stepDigitsTen ds) = reverseAdd 10 (ofDigits 10 ds)` whenever
`ds` is a valid non-empty base-10 digit list with nonzero leading (MSB) digit.
Uses pure kernel reduction (`by rfl`) to certify:
- `89` reaches `8813200023188` in `24` steps.
- `10911` reaches a `28`-digit palindrome in `55` steps.
- World-record `1186060307891929990` reaches a `119`-digit palindrome in `261` steps.
- `196` remains non-palindromic through its first `100` reverse-and-add steps.
-/

namespace TruthMines.LychrelPalindromeBarriers

/-- Adds two equal-length LSB-first base-10 digit lists with carry `c`. -/
def addDigitsTenCarry : List ℕ → List ℕ → ℕ → List ℕ
  | [], [], c => if c = 0 then [] else [c]
  | a :: as, b :: bs, c =>
      let s := a + b + c
      (s % 10) :: addDigitsTenCarry as bs (s / 10)
  | _, _, _ => []

/-- One reverse-and-add step directly on an LSB-first base-10 digit list. -/
def stepDigitsTen (ds : List ℕ) : List ℕ :=
  addDigitsTenCarry ds ds.reverse 0

/-- Iterates `stepDigitsTen` `k` times (tail-recursive accumulator for `O(k)` kernel reduction). -/
def orbitDigitsTen : List ℕ → ℕ → List ℕ
  | ds, 0 => ds
  | ds, k + 1 => orbitDigitsTen (stepDigitsTen ds) k

/-- Checks that `ds` is a valid canonical base-10 digit list (`< 10` and MSB `≠ 0`). -/
def isCanonicalDigitsTen (ds : List ℕ) : Bool :=
  ds != [] && ds.all (· < 10) && ds.getLastD 0 != 0

/-- Checks that `orbitDigitsTen ds j` stays non-palindromic for all `1 ≤ j ≤ k` in `O(k)` steps. -/
def checkNonPalStepsTen : List ℕ → ℕ → Bool
  | _, 0 => true
  | ds, k + 1 =>
      let nxt := stepDigitsTen ds
      (nxt.reverse != nxt) && checkNonPalStepsTen nxt k

private theorem addDigitsTenCarry_eval :
    ∀ (as bs : List ℕ) (c : ℕ),
      as.length = bs.length →
      fromDigitsLSB 10 (addDigitsTenCarry as bs c) =
        fromDigitsLSB 10 as + fromDigitsLSB 10 bs + c
  | [], [], c, _ => by
      unfold addDigitsTenCarry
      split
      · simp [fromDigitsLSB, *]
      · simp [fromDigitsLSB]
  | a :: as, b :: bs, c, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [addDigitsTenCarry, fromDigitsLSB]
      rw [addDigitsTenCarry_eval as bs _ hlen]
      have hdiv := Nat.div_add_mod (a + b + c) 10
      omega
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

private theorem addDigitsTenCarry_valid :
    ∀ (as bs : List ℕ) (c : ℕ),
      c ≤ 1 →
      (∀ d ∈ as, d < 10) →
      (∀ d ∈ bs, d < 10) →
      ∀ d ∈ addDigitsTenCarry as bs c, d < 10
  | [], [], c, hc, _, _, d, hd => by
      unfold addDigitsTenCarry at hd
      split at hd
      · simp at hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
  | a :: as, b :: bs, c, hc, ha, hb, d, hd => by
      simp only [addDigitsTenCarry, List.mem_cons] at hd
      rcases hd with rfl | hrest
      · exact Nat.mod_lt _ (by omega)
      · have ha0 : a < 10 := ha a (List.mem_cons_self)
        have hb0 : b < 10 := hb b (List.mem_cons_self)
        have hc' : (a + b + c) / 10 ≤ 1 := by omega
        exact addDigitsTenCarry_valid as bs _ hc'
          (fun x hx => ha x (List.mem_cons_of_mem a hx))
          (fun x hx => hb x (List.mem_cons_of_mem b hx)) d hrest
  | [], _ :: _, _, _, _, _, _, hd => by simp [addDigitsTenCarry] at hd
  | _ :: _, [], _, _, _, _, _, hd => by simp [addDigitsTenCarry] at hd

private theorem addDigitsTenCarry_last_ne_zero :
    ∀ (as bs : List ℕ) (c : ℕ),
      as.length = bs.length →
      as ≠ [] →
      (∀ d ∈ as, d < 10) →
      (∀ d ∈ bs, d < 10) →
      as.getLastD 0 ≠ 0 →
      (addDigitsTenCarry as bs c).getLastD 0 ≠ 0
  | [], [], _, _, hne, _, _, _ => absurd rfl hne
  | [a], [b], c, _, _, ha, hb, hlast => by
      simp only [List.getLastD_cons, List.getLastD_nil] at hlast
      simp only [addDigitsTenCarry]
      by_cases hsum : (a + b + c) / 10 = 0
      · simp [hsum]
        have ha0 : a < 10 := ha a (by simp)
        have hb0 : b < 10 := hb b (by simp)
        omega
      · simp [hsum]
  | a :: a2 :: as, b :: b2 :: bs, c, hlen, _, ha, hb, hlast => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [addDigitsTenCarry]
      have hne' : a2 :: as ≠ [] := List.cons_ne_nil a2 as
      have hlast' : (a2 :: as).getLastD 0 ≠ 0 := by
        simpa [List.getLastD_cons] using hlast
      have hrec := addDigitsTenCarry_last_ne_zero (a2 :: as) (b2 :: bs) ((a + b + c) / 10)
        (by simp [hlen]) hne'
        (fun x hx => ha x (List.mem_cons_of_mem a hx))
        (fun x hx => hb x (List.mem_cons_of_mem b hx))
        hlast'
      simp only [addDigitsTenCarry] at hrec ⊢
      simpa [List.getLastD_cons] using hrec
  | [_], [], _, hlen, _, _, _, _ => by simp at hlen
  | [], [_], _, hlen, _, _, _, _ => by simp at hlen
  | [_], _ :: _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, [_], _, hlen, _, _, _, _ => by simp at hlen

private theorem getLast_ne_zero_of_getLastD {ds : List ℕ} (hne : ds ≠ [])
    (h : ds.getLastD 0 ≠ 0) : ds.getLast hne ≠ 0 := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil => simpa using h
      | cons y ys =>
          rw [List.getLast_cons (List.cons_ne_nil y ys)]
          apply ih
          simpa [List.getLastD_cons] using h

private theorem stepDigitsTen_eq (ds : List ℕ) (hcan : isCanonicalDigitsTen ds = true) :
    Nat.digits 10 (reverseAdd 10 (fromDigitsLSB 10 ds)) = stepDigitsTen ds ∧
    isCanonicalDigitsTen (stepDigitsTen ds) = true := by
  simp only [isCanonicalDigitsTen, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hcan
  rcases hcan with ⟨⟨hne, hdig⟩, hlast⟩
  have hdigits : Nat.digits 10 (fromDigitsLSB 10 ds) = ds := by
    rw [fromDigitsLSB_eq_ofDigits]
    exact Nat.digits_ofDigits 10 (by omega) ds hdig (fun _ => getLast_ne_zero_of_getLastD hne hlast)
  have heval : reverseAdd 10 (fromDigitsLSB 10 ds) = fromDigitsLSB 10 (stepDigitsTen ds) := by
    unfold reverseAdd digitReverse stepDigitsTen
    rw [hdigits, ← fromDigitsLSB_eq_ofDigits, addDigitsTenCarry_eval ds ds.reverse 0 (by simp)]
    omega
  have hdig_step : ∀ d ∈ stepDigitsTen ds, d < 10 :=
    addDigitsTenCarry_valid ds ds.reverse 0 (by omega) hdig
      (fun d hd => hdig d (List.mem_reverse.mp hd))
  have hlast_step : (stepDigitsTen ds).getLastD 0 ≠ 0 :=
    addDigitsTenCarry_last_ne_zero ds ds.reverse 0 (by simp) hne hdig
      (fun d hd => hdig d (List.mem_reverse.mp hd)) hlast
  have hne_step : stepDigitsTen ds ≠ [] := by
    cases hst : stepDigitsTen ds with
    | nil => simp [hst] at hlast_step
    | cons _ _ => exact List.cons_ne_nil _ _
  have hdigits_step : Nat.digits 10 (fromDigitsLSB 10 (stepDigitsTen ds)) = stepDigitsTen ds := by
    rw [fromDigitsLSB_eq_ofDigits]
    exact Nat.digits_ofDigits 10 (by omega) (stepDigitsTen ds) hdig_step
      (fun _ => getLast_ne_zero_of_getLastD hne_step hlast_step)
  refine ⟨?_, ?_⟩
  · rw [heval, hdigits_step]
  · simp only [isCanonicalDigitsTen, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨hne_step, hdig_step⟩, hlast_step⟩

private theorem orbitDigitsTen_succ_right (ds : List ℕ) :
    ∀ k : ℕ, orbitDigitsTen ds (k + 1) = stepDigitsTen (orbitDigitsTen ds k)
  | 0 => rfl
  | k + 1 => by
      simp only [orbitDigitsTen]
      exact orbitDigitsTen_succ_right (stepDigitsTen ds) k

theorem orbitDigitsTen_eq (ds : List ℕ) (hcan : isCanonicalDigitsTen ds = true) :
    ∀ k : ℕ,
      Nat.digits 10 (lychrelOrbit 10 (fromDigitsLSB 10 ds) k) = orbitDigitsTen ds k ∧
      isCanonicalDigitsTen (orbitDigitsTen ds k) = true
  | 0 => by
      simp only [lychrelOrbit, orbitDigitsTen]
      simp only [isCanonicalDigitsTen, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
        decide_eq_true_eq] at hcan
      rcases hcan with ⟨⟨hne, hdig⟩, hlast⟩
      refine ⟨?_, ?_⟩
      · rw [fromDigitsLSB_eq_ofDigits]
        exact Nat.digits_ofDigits 10 (by omega) ds hdig
          (fun _ => getLast_ne_zero_of_getLastD hne hlast)
      · simp only [isCanonicalDigitsTen, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨hne, hdig⟩, hlast⟩
  | k + 1 => by
      rcases orbitDigitsTen_eq ds hcan k with ⟨hk_dig, hk_can⟩
      have hval : lychrelOrbit 10 (fromDigitsLSB 10 ds) k =
          fromDigitsLSB 10 (orbitDigitsTen ds k) := by
        rw [← Nat.ofDigits_digits 10 (lychrelOrbit 10 (fromDigitsLSB 10 ds) k),
          hk_dig, ← fromDigitsLSB_eq_ofDigits]
      simp only [lychrelOrbit]
      rw [hval, orbitDigitsTen_succ_right]
      exact stepDigitsTen_eq (orbitDigitsTen ds k) hk_can

theorem isPalindrome_of_orbitDigitsTen_pal (ds : List ℕ) (hcan : isCanonicalDigitsTen ds = true)
    (k : ℕ) (hpal : ((orbitDigitsTen ds k).reverse == orbitDigitsTen ds k) = true) :
    IsPalindrome 10 (lychrelOrbit 10 (fromDigitsLSB 10 ds) k) := by
  unfold IsPalindrome
  rw [(orbitDigitsTen_eq ds hcan k).1]
  simpa using hpal

private theorem checkNonPalStepsTen_spec :
    ∀ (k : ℕ) (ds : List ℕ),
      checkNonPalStepsTen ds k = true →
      ∀ j : ℕ, j < k → (orbitDigitsTen ds (j + 1)).reverse ≠ orbitDigitsTen ds (j + 1)
  | 0, _, _, j, hj => by omega
  | k + 1, ds, hchk, j, hj => by
      simp only [checkNonPalStepsTen, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
      cases j with
      | zero => exact hchk.1
      | succ j' =>
          simp only [orbitDigitsTen]
          exact checkNonPalStepsTen_spec k (stepDigitsTen ds) hchk.2 j' (by omega)

theorem not_isPalindrome_of_checkNonPalStepsTen (ds : List ℕ)
    (hcan : isCanonicalDigitsTen ds = true)
    (k : ℕ) (hchk : checkNonPalStepsTen ds k = true) :
    ∀ j : ℕ, j < k → ¬IsPalindrome 10 (lychrelOrbit 10 (fromDigitsLSB 10 ds) (j + 1)) := by
  intro j hj
  unfold IsPalindrome
  rw [(orbitDigitsTen_eq ds hcan (j + 1)).1]
  exact checkNonPalStepsTen_spec k ds hchk j hj

/-- Checks that `tr` is a valid non-palindromic reverse-and-add chain starting at `cur`,
returning the final digit list `orbitDigitsTen cur tr.length` without call-by-name blowup. -/
def checkTraceSteps (cur : List ℕ) : List (List ℕ) → Option (List ℕ)
  | [] => some cur
  | nxt :: rest =>
      if nxt == stepDigitsTen cur && (nxt.reverse != nxt) then
        checkTraceSteps nxt rest
      else
        none

private theorem checkTraceSteps_spec :
    ∀ (tr : List (List ℕ)) (cur final : List ℕ),
      checkTraceSteps cur tr = some final →
      orbitDigitsTen cur tr.length = final ∧
      ∀ j : ℕ, j < tr.length → (orbitDigitsTen cur (j + 1)).reverse ≠ orbitDigitsTen cur (j + 1)
  | [], cur, final, h => by
      simp only [checkTraceSteps, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun j hj => by simp at hj⟩
  | nxt :: rest, cur, final, h => by
      simp only [checkTraceSteps] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
        rcases hcond with ⟨hstep, hnon⟩
        rcases checkTraceSteps_spec rest nxt final h with ⟨hfin, hrest⟩
        refine ⟨?_, ?_⟩
        · simpa [orbitDigitsTen, List.length_cons, ← hstep] using hfin
        · intro j hj
          cases j with
          | zero =>
              simpa [orbitDigitsTen, ← hstep] using hnon
          | succ j' =>
              simp only [List.length_cons] at hj
              simpa [orbitDigitsTen, ← hstep] using hrest j' (by omega)
      · cases h

theorem isPalindrome_of_checkTraceSteps_next (ds : List ℕ) (hcan : isCanonicalDigitsTen ds = true)
    (tr : List (List ℕ)) (final : List ℕ)
    (htr : checkTraceSteps ds tr = some final)
    (hpal : ((stepDigitsTen final).reverse == stepDigitsTen final) = true) :
    IsPalindrome 10 (lychrelOrbit 10 (fromDigitsLSB 10 ds) (tr.length + 1)) := by
  have hfin := (checkTraceSteps_spec tr ds final htr).1
  unfold IsPalindrome
  rw [(orbitDigitsTen_eq ds hcan (tr.length + 1)).1, orbitDigitsTen_succ_right, hfin]
  simpa using hpal

theorem length_of_checkTraceSteps_next (ds : List ℕ) (hcan : isCanonicalDigitsTen ds = true)
    (tr : List (List ℕ)) (final : List ℕ)
    (htr : checkTraceSteps ds tr = some final) :
    (Nat.digits 10 (lychrelOrbit 10 (fromDigitsLSB 10 ds) (tr.length + 1))).length =
      (stepDigitsTen final).length := by
  have hfin := (checkTraceSteps_spec tr ds final htr).1
  rw [(orbitDigitsTen_eq ds hcan (tr.length + 1)).1, orbitDigitsTen_succ_right, hfin]

theorem not_isPalindrome_of_checkTraceSteps (ds : List ℕ) (hcan : isCanonicalDigitsTen ds = true)
    (tr : List (List ℕ)) (final : List ℕ)
    (htr : checkTraceSteps ds tr = some final) :
    ∀ j : ℕ, j < tr.length → ¬IsPalindrome 10 (lychrelOrbit 10 (fromDigitsLSB 10 ds) (j + 1)) := by
  intro j hj
  unfold IsPalindrome
  rw [(orbitDigitsTen_eq ds hcan (j + 1)).1]
  exact (checkTraceSteps_spec tr ds final htr).2 j hj

/-- Checks `nxt == stepDigitsTen cur` along `tr` without requiring non-palindromicity. -/
def checkTraceChain (cur : List ℕ) : List (List ℕ) → Option (List ℕ)
  | [] => some cur
  | nxt :: rest =>
      if nxt == stepDigitsTen cur then
        checkTraceChain nxt rest
      else
        none

private theorem checkTraceChain_spec :
    ∀ (tr : List (List ℕ)) (cur final : List ℕ),
      checkTraceChain cur tr = some final →
      orbitDigitsTen cur tr.length = final
  | [], cur, final, h => by
      simp only [checkTraceChain, Option.some.injEq] at h
      simpa [orbitDigitsTen] using h
  | nxt :: rest, cur, final, h => by
      simp only [checkTraceChain] at h
      split at h
      · rename_i hstep
        simp only [beq_iff_eq] at hstep
        simpa [orbitDigitsTen, List.length_cons, ← hstep] using
          checkTraceChain_spec rest nxt final h
      · cases h

/-- `89` reaches the 13-digit palindrome `8813200023188` in `24` steps. -/
theorem eighty_nine_hits_pal_at_twenty_four :
    lychrelOrbit 10 89 24 = 8813200023188 ∧ IsPalindrome 10 8813200023188 := by
  have hcan : isCanonicalDigitsTen [9, 8] = true := by rfl
  have htr : checkTraceChain [9, 8] traceEightyNine =
      some [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] := by rfl
  have hlen_tr : traceEightyNine.length = 24 := by rfl
  have hst : orbitDigitsTen [9, 8] 24 = [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] := by
    rw [← hlen_tr]
    exact checkTraceChain_spec traceEightyNine [9, 8] _ htr
  have horb := (orbitDigitsTen_eq [9, 8] hcan 24).1
  rw [show fromDigitsLSB 10 [9, 8] = 89 by rfl, hst] at horb
  have heq : lychrelOrbit 10 89 24 = 8813200023188 := by
    rw [← Nat.ofDigits_digits 10 (lychrelOrbit 10 89 24), horb]
    rfl
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact isPalindrome_of_orbitDigitsTen_pal [9, 8] hcan 24 (by rw [hst]; rfl)

/-- `10911` reaches a `28`-digit palindrome at step `55` (and stays non-palindromic before). -/
theorem ten_nine_eleven_delayed_fifty_five :
    (∀ j < 54, ¬IsPalindrome 10 (lychrelOrbit 10 10911 (j + 1))) ∧
    IsPalindrome 10 (lychrelOrbit 10 10911 55) ∧
    (Nat.digits 10 (lychrelOrbit 10 10911 55)).length = 28 := by
  have hcan : isCanonicalDigitsTen [1, 1, 9, 0, 1] = true := by rfl
  have htr : checkTraceSteps [1, 1, 9, 0, 1] traceTenNineEleven =
      some tenNineElevenFinal := by rfl
  have hlen_tr : traceTenNineEleven.length = 54 := by rfl
  have hpal : ((stepDigitsTen tenNineElevenFinal).reverse ==
      stepDigitsTen tenNineElevenFinal) = true := by rfl
  have hlen : (stepDigitsTen tenNineElevenFinal).length = 28 := by rfl
  have hval : fromDigitsLSB 10 [1, 1, 9, 0, 1] = 10911 := by rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [hval, hlen_tr] using
      not_isPalindrome_of_checkTraceSteps [1, 1, 9, 0, 1] hcan traceTenNineEleven
        tenNineElevenFinal htr
  · simpa [hval, hlen_tr] using
      isPalindrome_of_checkTraceSteps_next [1, 1, 9, 0, 1] hcan traceTenNineEleven
        tenNineElevenFinal htr hpal
  · rw [← hval, show (55 : ℕ) = traceTenNineEleven.length + 1 by rfl,
      length_of_checkTraceSteps_next [1, 1, 9, 0, 1] hcan traceTenNineEleven
        tenNineElevenFinal htr, hlen]

section
set_option maxRecDepth 4096

/-- World-record base-10 delayed palindrome `1186060307891929990`:
stays non-palindromic through steps `1 .. 260` and reaches a `119`-digit palindrome
at step `261`. -/
theorem world_record_delayed_palindrome_two_sixty_one :
    (∀ j < 260, ¬IsPalindrome 10 (lychrelOrbit 10 1186060307891929990 (j + 1))) ∧
    IsPalindrome 10 (lychrelOrbit 10 1186060307891929990 261) ∧
    (Nat.digits 10 (lychrelOrbit 10 1186060307891929990 261)).length = 119 := by
  let ds : List ℕ := [0, 9, 9, 9, 2, 9, 1, 9, 8, 7, 0, 3, 0, 6, 0, 6, 8, 1, 1]
  have hcan : isCanonicalDigitsTen ds = true := by rfl
  have htr : checkTraceSteps ds traceWorldRecord = some worldRecordFinal := by rfl
  have hlen_tr : traceWorldRecord.length = 260 := by rfl
  have hpal : ((stepDigitsTen worldRecordFinal).reverse ==
      stepDigitsTen worldRecordFinal) = true := by rfl
  have hlen : (stepDigitsTen worldRecordFinal).length = 119 := by rfl
  have hval : fromDigitsLSB 10 ds = 1186060307891929990 := by rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [hval, hlen_tr] using
      not_isPalindrome_of_checkTraceSteps ds hcan traceWorldRecord worldRecordFinal htr
  · simpa [hval, hlen_tr] using
      isPalindrome_of_checkTraceSteps_next ds hcan traceWorldRecord worldRecordFinal htr hpal
  · rw [← hval, show (261 : ℕ) = traceWorldRecord.length + 1 by rfl,
      length_of_checkTraceSteps_next ds hcan traceWorldRecord worldRecordFinal htr, hlen]

/-- `196` remains non-palindromic across its first `100` reverse-and-add steps. -/
theorem one_ninety_six_nonpal_hundred_steps :
    ∀ j < 100, ¬IsPalindrome 10 (lychrelOrbit 10 196 (j + 1)) := by
  have hcan : isCanonicalDigitsTen [6, 9, 1] = true := by rfl
  have htr : checkTraceSteps [6, 9, 1] traceOneNinetySix = some oneNinetySixFinal := by rfl
  have hlen_tr : traceOneNinetySix.length = 100 := by rfl
  have hval : fromDigitsLSB 10 [6, 9, 1] = 196 := by rfl
  simpa [hval, hlen_tr] using
    not_isPalindrome_of_checkTraceSteps [6, 9, 1] hcan traceOneNinetySix oneNinetySixFinal htr

end

end TruthMines.LychrelPalindromeBarriers
