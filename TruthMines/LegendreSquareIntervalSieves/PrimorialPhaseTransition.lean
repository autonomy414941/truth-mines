import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Filter.AtTopBot.Basic
import TruthMines.LegendreSquareIntervalSieves.Defs
import TruthMines.LegendreSquareIntervalSieves.PrimorialCoveringCerts
import TruthMines.LegendreSquareIntervalSieves.PrimorialPoolCerts

/-!
# Exact Phase Transition of Translation-Invariant Primorial Sifting for Legendre Intervals

Unconditional pure-kernel characterization of the translation-invariant primorial covering
predicate `PrimorialCoversLength n` (`j(P(n)) > 2n`):

1. **Exact Low-Range Non-Covering (`not_primorialCoversLength_of_le_42`)**:
   For every `1 ≤ n ≤ 42`, `¬ PrimorialCoversLength n`, yielding a pure primorial-sieve proof of
   `LegendreConjectureAt n` for `1 ≤ n ≤ 42` (`legendreConjectureAt_of_primorialSieve_le_42`) and
   pinpointing **`n = 43`** (`j(P(43)) = 90 > 86`) as the **exact first integer** where
   translation-invariant primorial sifting fails (`exact_first_primorial_covering`).
2. **Analytic Asymptotic Covering (`primorialCoversLength_of_ge_262144`)**:
   For every `n ≥ 262,144 = 2^18`, central-binomial prime-factorization lower bounds on
   `reservePrimeSet n` combined with `7`-smooth lattice-simplex upper bounds on `sevenSmoothSet n`
   establish `16 * (sevenSmoothSet n).card ≤ 19 * (reservePrimeSet n).card`, and hence
   `PrimorialCoversLength n` via `primorialCoversLength_of_sevenSmooth_le_reserve`.
3. **Complete Threshold Beyond `n = 67` (`primorialCoversLength_of_ge_67`)**:
   Combining `primorialCoversLength_of_ge_67_le_5806`, `primorialCoversLength_of_ge_5807_le_262144`,
   and `primorialCoversLength_of_ge_262144` proves unconditionally that `PrimorialCoversLength n`
   holds for **every** integer `n ≥ 67` (as well as the sporadic covering values
   `n ∈ {43, 44, 47, 48, 49, 61, 62, 63, 64, 65}`).
-/

set_option autoImplicit false

namespace TruthMines.LegendreSquareIntervalSieves

open scoped BigOperators

/-! ## Section 1: Pure-kernel branch-and-bound refutation for `1 ≤ n ≤ 42` -/

/-- Within any prime gap (where every prime `≤ n` is already `≤ m`), `PrimorialCoversLength n`
implies `PrimorialCoversLength m`. -/
theorem primorialCoversLength_of_prime_gap {m n : ℕ} (hmn : m ≤ n)
    (hgap : ∀ p : ℕ, p.Prime → p ≤ n → p ≤ m) (hcov : PrimorialCoversLength n) :
    PrimorialCoversLength m := by
  rcases hcov with ⟨M, hM⟩
  refine ⟨M, fun j hj => ?_⟩
  rw [Finset.mem_Icc] at hj
  rcases hM j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩) with ⟨p, hp, hpn, hdvd⟩
  exact ⟨p, hp, hgap p hp hpn, hdvd⟩

private lemma nat_beq_refl (a : ℕ) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

private def oddListAux : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc => oddListAux k ((2 * k + 1) :: acc)

private lemma mem_oddListAux_iff (k : ℕ) (acc : List ℕ) (x : ℕ) :
    x ∈ oddListAux k acc ↔ x ∈ acc ∨ ∃ i < k, x = 2 * i + 1 := by
  induction k generalizing acc with
  | zero => simp [oddListAux]
  | succ k ih =>
      rw [oddListAux, ih]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | hacc) | ⟨i, hi, rfl⟩)
        · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rintro (hacc | ⟨i, hi, rfl⟩)
        · exact Or.inl (Or.inr hacc)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inr ⟨i, hlt, rfl⟩
          · exact Or.inl (Or.inl rfl)

private def dropMod (q t : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if Nat.beq (x % q) t then dropMod q t xs else x :: dropMod q t xs

private def incFreq (r : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(r, 1)]
  | (k, c) :: fs => if Nat.beq r k then (k, c + 1) :: fs else (k, c) :: incFreq r fs

private def buildFreqs (q : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], fs => fs
  | x :: xs, fs => buildFreqs q xs (incFreq (x % q) fs)

private def maxFreq : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | (_, c) :: fs, m => maxFreq fs (if Nat.ble (m + 1) c then c else m)

private def maxHitOnList (q : ℕ) (U : List ℕ) : ℕ :=
  maxFreq (buildFreqs q U []) 0

private def sumMaxHits (U : List ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => maxHitOnList q U + sumMaxHits U qs

private def filterGeFreq (need : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (t, c) :: fs => if Nat.ble need c then t :: filterGeFreq need fs else filterGeFreq need fs

private def allBranchesUncoverable (step : List ℕ → Bool) (q : ℕ) (U : List ℕ) :
    List ℕ → Bool
  | [] => true
  | t :: ts => if step (dropMod q t U) then allBranchesUncoverable step q U ts else false

private def cascadeUncoverable : List ℕ → List ℕ → Bool
  | [], U => Nat.ble 1 U.length
  | q :: qs, U =>
      let freqs := buildFreqs q U []
      let mh := maxFreq freqs 0
      let restCap := sumMaxHits U qs
      if Nat.ble (mh + restCap + 1) U.length then true
      else
        let need := U.length - restCap
        let zeroOk := if Nat.beq need 0 then cascadeUncoverable qs U else true
        if !zeroOk then false
        else
          let req := if Nat.beq need 0 then 1 else need
          let cands := filterGeFreq req freqs
          allBranchesUncoverable (cascadeUncoverable qs) q U cands

private def primesOddUpTo42 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private def filterLe (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs => if Nat.ble q n then q :: filterLe n qs else filterLe n qs

private def checkUncoverableN (n : ℕ) : Bool :=
  if Nat.ble n 1 then true
  else cascadeUncoverable (filterLe n primesOddUpTo42) (oddListAux n [])

private theorem uncov_anchors_le_42_ok :
    ([1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].all checkUncoverableN) = true := by
  decide +kernel

private def countMod (q t : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if Nat.beq (x % q) t then 1 else 0) + countMod q t xs

private def lookupFreq (r : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, c) :: fs => if Nat.beq r k then c else lookupFreq r fs

private def KeysNodup : List (ℕ × ℕ) → Prop
  | [] => True
  | (k, _) :: fs => (∀ pr ∈ fs, pr.1 ≠ k) ∧ KeysNodup fs

private lemma lookupFreq_incFreq (s r : ℕ) (fs : List (ℕ × ℕ)) :
    lookupFreq s (incFreq r fs) = (if Nat.beq r s then 1 else 0) + lookupFreq s fs := by
  induction fs with
  | nil =>
      simp only [incFreq, lookupFreq]
      by_cases h : Nat.beq s r = true
      · have heq : s = r := Nat.eq_of_beq_eq_true h
        subst heq; simp
      · have hf : Nat.beq s r = false := Bool.eq_false_iff.mpr h
        have hrf : Nat.beq r s = false := by
          rw [Bool.eq_false_iff]
          intro hrs
          have heq : r = s := Nat.eq_of_beq_eq_true hrs
          subst heq
          exact h (nat_beq_refl r)
        simp [hf, hrf]
  | cons hd fs ih =>
      rcases hd with ⟨k, c⟩
      simp only [incFreq]
      by_cases hrk : Nat.beq r k = true
      · rw [hrk]; simp only [↓reduceIte, lookupFreq]
        have heq_rk : r = k := Nat.eq_of_beq_eq_true hrk
        subst heq_rk
        by_cases hsr : Nat.beq s r = true
        · have heq_sr : s = r := Nat.eq_of_beq_eq_true hsr
          subst heq_sr; simp; omega
        · have hsrf : Nat.beq s r = false := Bool.eq_false_iff.mpr hsr
          have hrsf : Nat.beq r s = false := by
            rw [Bool.eq_false_iff]; intro hrs
            exact hsr (Nat.eq_of_beq_eq_true hrs ▸ nat_beq_refl r)
          simp [hsrf, hrsf]
      · have hrkf : Nat.beq r k = false := Bool.eq_false_iff.mpr hrk
        rw [hrkf]; simp only [Bool.false_eq_true, ↓reduceIte, lookupFreq]
        by_cases hsk : Nat.beq s k = true
        · rw [hsk]; simp only [↓reduceIte]
          have heq_sk : s = k := Nat.eq_of_beq_eq_true hsk
          subst heq_sk; simp [hrkf]
        · have hskf : Nat.beq s k = false := Bool.eq_false_iff.mpr hsk
          rw [hskf]; simp only [Bool.false_eq_true, ↓reduceIte, ih]

private lemma lookupFreq_buildFreqs (q s : ℕ) (U : List ℕ) (fs : List (ℕ × ℕ)) :
    lookupFreq s (buildFreqs q U fs) = countMod q s U + lookupFreq s fs := by
  induction U generalizing fs with
  | nil => simp [buildFreqs, countMod]
  | cons x xs ih =>
      simp only [buildFreqs, countMod, ih, lookupFreq_incFreq]
      omega

private lemma mem_incFreq_fst {r : ℕ} {fs : List (ℕ × ℕ)} {pr : ℕ × ℕ}
    (h : pr ∈ incFreq r fs) : pr.1 = r ∨ pr ∈ fs := by
  induction fs with
  | nil =>
      simp only [incFreq, List.mem_singleton] at h
      rw [h]; exact Or.inl rfl
  | cons hd fs ih =>
      rcases hd with ⟨k, c⟩
      simp only [incFreq] at h
      by_cases hrk : Nat.beq r k = true
      · rw [hrk] at h
        simp only [↓reduceIte, List.mem_cons] at h
        rcases h with rfl | hmem
        · exact Or.inl (Nat.eq_of_beq_eq_true hrk).symm
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · have hrkf : Nat.beq r k = false := Bool.eq_false_iff.mpr hrk
        rw [hrkf] at h
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · rcases ih hmem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)

private lemma keysNodup_incFreq (r : ℕ) {fs : List (ℕ × ℕ)} (hnd : KeysNodup fs) :
    KeysNodup (incFreq r fs) := by
  induction fs with
  | nil => simp [incFreq, KeysNodup]
  | cons hd fs ih =>
      rcases hd with ⟨k, c⟩
      rcases hnd with ⟨hnot, hfs⟩
      simp only [incFreq]
      by_cases hrk : Nat.beq r k = true
      · rw [hrk]; exact ⟨hnot, hfs⟩
      · have hrkf : Nat.beq r k = false := Bool.eq_false_iff.mpr hrk
        rw [hrkf]; simp only [Bool.false_eq_true, ↓reduceIte, KeysNodup]
        refine ⟨fun pr hpr => ?_, ih hfs⟩
        rcases mem_incFreq_fst hpr with heq | hmem
        · intro hk; apply hrk; rw [← heq, hk]; exact nat_beq_refl k
        · exact hnot pr hmem

private lemma keysNodup_buildFreqs (q : ℕ) (U : List ℕ) {fs : List (ℕ × ℕ)}
    (hnd : KeysNodup fs) : KeysNodup (buildFreqs q U fs) := by
  induction U generalizing fs with
  | nil => exact hnd
  | cons x xs ih => exact ih (keysNodup_incFreq (x % q) hnd)

private lemma eq_lookupFreq_of_mem {fs : List (ℕ × ℕ)} (hnd : KeysNodup fs)
    {k c : ℕ} (hmem : (k, c) ∈ fs) : c = lookupFreq k fs := by
  induction fs with
  | nil => simp at hmem
  | cons hd fs ih =>
      rcases hd with ⟨k₀, c₀⟩
      rcases hnd with ⟨hnot, hfs⟩
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      simp only [lookupFreq]
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · simp
      · have hne : k ≠ k₀ := hnot (k, c) htail
        have hbf : Nat.beq k k₀ = false := by
          rw [Bool.eq_false_iff]; intro h; exact hne (Nat.eq_of_beq_eq_true h)
        rw [hbf]; exact ih hfs htail

private lemma le_maxFreq (fs : List (ℕ × ℕ)) (m : ℕ) : m ≤ maxFreq fs m := by
  induction fs generalizing m with
  | nil => exact le_refl m
  | cons hd fs ih =>
      rcases hd with ⟨_, c⟩
      simp only [maxFreq]
      refine le_trans ?_ (ih _)
      split_ifs with h
      · have hb := Nat.ble_eq.mp h; omega
      · exact le_refl m

private lemma lookupFreq_le_maxFreq (t : ℕ) (fs : List (ℕ × ℕ)) (m : ℕ) :
    lookupFreq t fs ≤ maxFreq fs m := by
  induction fs generalizing m with
  | nil => simp [lookupFreq, maxFreq]
  | cons hd fs ih =>
      rcases hd with ⟨k, c⟩
      simp only [lookupFreq, maxFreq]
      by_cases htk : Nat.beq t k = true
      · rw [htk]; simp only [↓reduceIte]
        refine le_trans ?_ (le_maxFreq fs _)
        split_ifs with h
        · exact le_refl c
        · have hgt : ¬ m + 1 ≤ c := fun hle => h (Nat.ble_eq.mpr hle)
          omega
      · have htkf : Nat.beq t k = false := Bool.eq_false_iff.mpr htk
        rw [htkf]; exact ih _

private lemma maxFreq_le_of_all_le {fs : List (ℕ × ℕ)} {B m : ℕ}
    (hm : m ≤ B) (hall : ∀ pr ∈ fs, pr.2 ≤ B) : maxFreq fs m ≤ B := by
  induction fs generalizing m with
  | nil => exact hm
  | cons hd fs ih =>
      rcases hd with ⟨k, c⟩
      simp only [maxFreq]
      refine ih ?_ (fun pr hpr => hall pr (List.mem_cons_of_mem _ hpr))
      have hc : c ≤ B := hall (k, c) List.mem_cons_self
      split_ifs <;> omega

private lemma mem_filterGeFreq_of_le_lookupFreq {req t : ℕ} {fs : List (ℕ × ℕ)}
    (hreq_pos : 1 ≤ req) (hle : req ≤ lookupFreq t fs) :
    t ∈ filterGeFreq req fs := by
  induction fs with
  | nil => simp [lookupFreq] at hle; omega
  | cons hd fs ih =>
      rcases hd with ⟨k, c⟩
      simp only [lookupFreq] at hle
      simp only [filterGeFreq]
      by_cases htk : Nat.beq t k = true
      · rw [htk] at hle; simp only [↓reduceIte] at hle
        have heq : t = k := Nat.eq_of_beq_eq_true htk
        subst heq
        have hble : Nat.ble req c = true := Nat.ble_eq.mpr hle
        rw [hble]; simp
      · have htkf : Nat.beq t k = false := Bool.eq_false_iff.mpr htk
        rw [htkf] at hle; simp only [Bool.false_eq_true, ↓reduceIte] at hle
        have hmem := ih hle
        split_ifs
        · exact List.mem_cons_of_mem _ hmem
        · exact hmem

private def ListCoverable (ps U : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, ∀ x ∈ U, ∃ q ∈ ps, x % q = f q

private lemma length_eq_countMod_add_dropMod (q t : ℕ) (U : List ℕ) :
    U.length = countMod q t U + (dropMod q t U).length := by
  induction U with
  | nil => simp [countMod, dropMod]
  | cons x xs ih =>
      simp only [countMod, dropMod]
      cases Nat.beq (x % q) t <;> simp [ih] <;> omega

private lemma mem_dropMod_iff (q t x : ℕ) (U : List ℕ) :
    x ∈ dropMod q t U ↔ x ∈ U ∧ x % q ≠ t := by
  induction U with
  | nil => simp [dropMod]
  | cons y ys ih =>
      simp only [dropMod]
      by_cases h : Nat.beq (y % q) t = true
      · rw [h]; simp only [↓reduceIte, ih, List.mem_cons]
        have heq : y % q = t := Nat.eq_of_beq_eq_true h
        constructor
        · rintro ⟨hmem, hne⟩; exact ⟨Or.inr hmem, hne⟩
        · rintro ⟨rfl | hmem, hne⟩
          · exact False.elim (hne heq)
          · exact ⟨hmem, hne⟩
      · have hf : Nat.beq (y % q) t = false := Bool.eq_false_iff.mpr h
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        have hne_y : y % q ≠ t := fun heq => h (heq ▸ nat_beq_refl (y % q))
        constructor
        · rintro (rfl | ⟨hmem, hne⟩)
          · exact ⟨Or.inl rfl, hne_y⟩
          · exact ⟨Or.inr hmem, hne⟩
        · rintro ⟨rfl | hmem, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hmem, hne⟩

private lemma dropMod_eq_self_of_countMod_zero {q t : ℕ} {U : List ℕ}
    (hz : countMod q t U = 0) : dropMod q t U = U := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
      simp only [countMod] at hz
      by_cases h : Nat.beq (x % q) t = true
      · rw [h] at hz; simp at hz
      · have hf : Nat.beq (x % q) t = false := Bool.eq_false_iff.mpr h
        rw [hf] at hz
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hz
        simp only [dropMod, hf, Bool.false_eq_true, ↓reduceIte, ih hz]

private lemma countMod_dropMod_le (r s q t : ℕ) (U : List ℕ) :
    countMod r s (dropMod q t U) ≤ countMod r s U := by
  induction U with
  | nil => simp [dropMod, countMod]
  | cons x xs ih =>
      simp only [dropMod, countMod]
      cases Nat.beq (x % q) t
      · simp only [Bool.false_eq_true, ↓reduceIte, countMod]; omega
      · simp only [↓reduceIte]; omega

private lemma countMod_le_maxHitOnList (q t : ℕ) (U : List ℕ) :
    countMod q t U ≤ maxHitOnList q U := by
  have h1 : lookupFreq t (buildFreqs q U []) = countMod q t U := by
    simp [lookupFreq_buildFreqs, lookupFreq]
  unfold maxHitOnList
  rw [← h1]
  exact lookupFreq_le_maxFreq t (buildFreqs q U []) 0

private lemma maxHitOnList_dropMod_le (r q t : ℕ) (U : List ℕ) :
    maxHitOnList r (dropMod q t U) ≤ maxHitOnList r U := by
  unfold maxHitOnList
  refine maxFreq_le_of_all_le (Nat.zero_le _) fun pr hpr => ?_
  rcases pr with ⟨k, c⟩
  have hnd : KeysNodup (buildFreqs r (dropMod q t U) []) :=
    keysNodup_buildFreqs r (dropMod q t U) trivial
  have hc_eq : c = lookupFreq k (buildFreqs r (dropMod q t U) []) :=
    eq_lookupFreq_of_mem hnd hpr
  rw [hc_eq, lookupFreq_buildFreqs]
  simp only [lookupFreq, add_zero]
  exact le_trans (countMod_dropMod_le r k q t U) (countMod_le_maxHitOnList r k U)

private lemma sumMaxHits_dropMod_le (q t : ℕ) (U : List ℕ) (rs : List ℕ) :
    sumMaxHits (dropMod q t U) rs ≤ sumMaxHits U rs := by
  induction rs with
  | nil => simp [sumMaxHits]
  | cons r rs ih =>
      simp only [sumMaxHits]
      have h1 := maxHitOnList_dropMod_le r q t U
      omega

private lemma length_le_sumMaxHits_of_coverable {ps U : List ℕ}
    (hcov : ListCoverable ps U) : U.length ≤ sumMaxHits U ps := by
  induction ps generalizing U with
  | nil =>
      rcases hcov with ⟨_, hU⟩
      cases U with
      | nil => simp [sumMaxHits]
      | cons x _ =>
          rcases hU x List.mem_cons_self with ⟨_, hmem, _⟩
          simp at hmem
  | cons q qs ih =>
      rcases hcov with ⟨f, hU⟩
      set t := f q
      have hcov_sub : ListCoverable qs (dropMod q t U) := by
        refine ⟨f, fun y hy => ?_⟩
        rw [mem_dropMod_iff] at hy
        rcases hU y hy.1 with ⟨r, hr_mem, hr_eq⟩
        rcases List.mem_cons.mp hr_mem with rfl | hr_qs
        · exact False.elim (hy.2 hr_eq)
        · exact ⟨r, hr_qs, hr_eq⟩
      have hlen_eq := length_eq_countMod_add_dropMod q t U
      have h1 := countMod_le_maxHitOnList q t U
      have h2 := ih hcov_sub
      have h3 := sumMaxHits_dropMod_le q t U qs
      simp only [sumMaxHits]
      omega

private lemma allBranchesUncoverable_sound {step : List ℕ → Bool} {q : ℕ} {U cands : List ℕ}
    (hok : allBranchesUncoverable step q U cands = true) {t : ℕ} (ht : t ∈ cands) :
    step (dropMod q t U) = true := by
  induction cands with
  | nil => simp at ht
  | cons c cs ih =>
      simp only [allBranchesUncoverable] at hok
      by_cases hc : step (dropMod q c U) = true
      · rw [hc] at hok; simp only [↓reduceIte] at hok
        rcases List.mem_cons.mp ht with rfl | htail
        · exact hc
        · exact ih hok htail
      · have hcf : step (dropMod q c U) = false := Bool.eq_false_iff.mpr hc
        rw [hcf] at hok; simp at hok

private lemma cascadeUncoverable_sound {ps U : List ℕ}
    (hok : cascadeUncoverable ps U = true) : ¬ ListCoverable ps U := by
  induction ps generalizing U with
  | nil =>
      simp only [cascadeUncoverable, Nat.ble_eq] at hok
      rintro ⟨_, hU⟩
      cases U with
      | nil => simp at hok
      | cons x _ =>
          rcases hU x List.mem_cons_self with ⟨_, hmem, _⟩
          simp at hmem
  | cons q qs ih =>
      rintro ⟨f, hU⟩
      set t := f q
      have hcov_sub : ListCoverable qs (dropMod q t U) := by
        refine ⟨f, fun y hy => ?_⟩
        rw [mem_dropMod_iff] at hy
        rcases hU y hy.1 with ⟨r, hr_mem, hr_eq⟩
        rcases List.mem_cons.mp hr_mem with rfl | hr_qs
        · exact False.elim (hy.2 hr_eq)
        · exact ⟨r, hr_qs, hr_eq⟩
      have hlen_eq := length_eq_countMod_add_dropMod q t U
      have hsub_le := le_trans (length_le_sumMaxHits_of_coverable hcov_sub)
        (sumMaxHits_dropMod_le q t U qs)
      have hhit_le : countMod q t U ≤ maxFreq (buildFreqs q U []) 0 :=
        countMod_le_maxHitOnList q t U
      dsimp only [cascadeUncoverable] at hok
      by_cases hprune :
          Nat.ble (maxFreq (buildFreqs q U []) 0 + sumMaxHits U qs + 1) U.length = true
      · have hp := Nat.ble_eq.mp hprune
        omega
      · have hprunef :
            Nat.ble (maxFreq (buildFreqs q U []) 0 + sumMaxHits U qs + 1) U.length = false :=
          Bool.eq_false_iff.mpr hprune
        rw [hprunef] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        set restCap := sumMaxHits U qs
        set need := U.length - restCap
        have hneed_le : need ≤ countMod q t U := by omega
        by_cases hcz : countMod q t U = 0
        · have hneed0 : need = 0 := by omega
          have hbeq : Nat.beq need 0 = true := hneed0 ▸ nat_beq_refl 0
          have hzeroOk : cascadeUncoverable qs U = true := by
            by_contra hzf
            have hzff : cascadeUncoverable qs U = false := Bool.eq_false_iff.mpr hzf
            simp [hbeq, hzff] at hok
          have hdrop_eq : dropMod q t U = U := dropMod_eq_self_of_countMod_zero hcz
          rw [hdrop_eq] at hcov_sub
          exact ih hzeroOk hcov_sub
        · have hc_pos : 1 ≤ countMod q t U := by omega
          set req := if Nat.beq need 0 then 1 else need
          have hreq_pos : 1 ≤ req := by
            dsimp only [req]
            by_cases h0 : Nat.beq need 0 = true
            · rw [h0]; simp
            · have h0f : Nat.beq need 0 = false := Bool.eq_false_iff.mpr h0
              rw [h0f]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hne0 : need ≠ 0 := fun hz => h0 (hz ▸ nat_beq_refl 0)
              exact Nat.pos_of_ne_zero hne0
          have hreq_le : req ≤ countMod q t U := by
            dsimp only [req]
            cases Nat.beq need 0
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hneed_le
            · simp only [↓reduceIte]; exact hc_pos
          have hall_ok :
              allBranchesUncoverable (cascadeUncoverable qs) q U
                (filterGeFreq req (buildFreqs q U [])) = true := by
            by_cases hz : (!if Nat.beq need 0 then cascadeUncoverable qs U else true) = true
            · rw [hz] at hok; simp at hok
            · have hzf : (!if Nat.beq need 0 then cascadeUncoverable qs U else true) = false :=
                Bool.eq_false_iff.mpr hz
              rw [hzf] at hok
              simpa [req] using hok
          have hlookup_eq : lookupFreq t (buildFreqs q U []) = countMod q t U := by
            simp [lookupFreq_buildFreqs, lookupFreq]
          have ht_mem : t ∈ filterGeFreq req (buildFreqs q U []) :=
            mem_filterGeFreq_of_le_lookupFreq hreq_pos (by rw [hlookup_eq]; exact hreq_le)
          have hstep := allBranchesUncoverable_sound hall_ok ht_mem
          exact ih hstep hcov_sub

private lemma mem_filterLe_iff (n x : ℕ) (xs : List ℕ) :
    x ∈ filterLe n xs ↔ x ∈ xs ∧ x ≤ n := by
  induction xs with
  | nil => simp [filterLe]
  | cons y ys ih =>
      simp only [filterLe]
      by_cases h : Nat.ble y n = true
      · rw [h]
        have hle : y ≤ n := Nat.ble_eq.mp h
        simp only [↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hm, hx⟩)
          · exact ⟨Or.inl rfl, hle⟩
          · exact ⟨Or.inr hm, hx⟩
        · rintro ⟨rfl | hm, hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hm, hx⟩
      · have hf : Nat.ble y n = false := Bool.eq_false_iff.mpr h
        rw [hf]
        have hgt : ¬ y ≤ n := fun hle => h (Nat.ble_eq.mpr hle)
        simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro ⟨hm, hx⟩; exact ⟨Or.inr hm, hx⟩
        · rintro ⟨rfl | hm, hx⟩
          · exact False.elim (hgt hx)
          · exact ⟨hm, hx⟩

private lemma odd_prime_mem_filterLe_primesOddUpTo42 {n p : ℕ} (hn : n ≤ 42)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpn : p ≤ n) :
    p ∈ filterLe n primesOddUpTo42 := by
  have hp42 : p ≤ 42 := le_trans hpn hn
  have hmem_base : p ∈ primesOddUpTo42 := by
    have hall : ∀ q ∈ List.range 43, 3 ≤ q → q.Prime → q ∈ primesOddUpTo42 := by decide
    exact hall p (List.mem_range.mpr (by omega)) hp3 hp
  exact (mem_filterLe_iff n p primesOddUpTo42).mpr ⟨hmem_base, hpn⟩

private lemma mod_eq_neg_mod_of_dvd {M x q : ℕ} (hq : 0 < q) (hdvd : q ∣ M + x) :
    x % q = (q - M % q) % q := by
  have hM_lt : M % q < q := Nat.mod_lt M hq
  have hx_lt : x % q < q := Nat.mod_lt x hq
  have hsum : (M % q + x % q) % q = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hdvd
  by_cases hMz : M % q = 0
  · rw [hMz] at hsum ⊢
    simp only [zero_add, Nat.mod_mod, Nat.sub_zero, Nat.mod_self] at hsum ⊢
    exact hsum
  · rcases Nat.dvd_of_mod_eq_zero hsum with ⟨c, hc⟩
    have hc1 : c = 1 := by
      rcases c with _ | _ | c'
      · omega
      · rfl
      · nlinarith
    rw [hc1, mul_one] at hc
    have hsub : q - M % q = x % q := by omega
    rw [hsub, Nat.mod_eq_of_lt hx_lt]

private lemma not_primorialCoversLength_of_checkUncoverableN {n : ℕ}
    (_hn1 : 1 ≤ n) (hn42 : n ≤ 42) (hok : checkUncoverableN n = true) :
    ¬ PrimorialCoversLength n := by
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    rintro ⟨M, hM⟩
    rcases hM 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨p, hp, hp1, _⟩
    have := hp.two_le
    omega
  · unfold checkUncoverableN at hok
    have hble : Nat.ble n 1 = false := by
      rw [Bool.eq_false_iff]; intro h; have hle := Nat.ble_eq.mp h; omega
    rw [hble] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    intro hcov
    apply cascadeUncoverable_sound hok
    rcases hcov with ⟨M, hM⟩
    set M₀ := if M % 2 = 0 then M else M + 1
    have hM₀_even : M₀ % 2 = 0 := by dsimp only [M₀]; split_ifs <;> omega
    refine ⟨fun q => (q - M₀ % q) % q, fun x hx => ?_⟩
    rw [mem_oddListAux_iff] at hx
    rcases hx with hnil | ⟨i, hi, rfl⟩
    · simp at hnil
    · have hj_exists : ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ p ∣ M₀ + (2 * i + 1) := by
        dsimp only [M₀]
        split_ifs with _hMeven
        · exact hM (2 * i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · rcases hM (2 * i + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨p, hp, hpn, hdvd⟩
          have heq : M + (2 * i + 2) = M + 1 + (2 * i + 1) := by omega
          rw [heq] at hdvd
          exact ⟨p, hp, hpn, hdvd⟩
      rcases hj_exists with ⟨p, hp, hpn, hdvd⟩
      have hp_ne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hdvd
        have hodd : (M₀ + (2 * i + 1)) % 2 = 1 := by omega
        have heven : (M₀ + (2 * i + 1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
        omega
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      exact ⟨p, odd_prime_mem_filterLe_primesOddUpTo42 hn42 hp hp3 hpn,
        mod_eq_neg_mod_of_dvd hp.pos hdvd⟩

/-- **Exact Low-Range Non-Covering Theorem (`1 ≤ n ≤ 42`)**:
For every integer `1 ≤ n ≤ 42`, translation-invariant primorial covering of length `2n` is
impossible (`j(P(n)) ≤ 2n`). -/
theorem not_primorialCoversLength_of_le_42 {n : ℕ} (hn1 : 1 ≤ n) (hn42 : n ≤ 42) :
    ¬ PrimorialCoversLength n := by
  have hanchor : ∀ k ∈ List.range 43, 1 ≤ k →
      ∃ m ∈ ([1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ),
        m ≤ k ∧ ∀ p ∈ List.range 43, p.Prime → p ≤ k → p ≤ m := by decide
  rcases hanchor n (List.mem_range.mpr (by omega)) hn1 with ⟨m, hm_mem, hmn, hgap⟩
  have hm_bounds : 1 ≤ m ∧ m ≤ 42 := by
    have hall : ∀ x ∈ ([1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ),
        1 ≤ x ∧ x ≤ 42 := by decide
    exact hall m hm_mem
  have hm_ok : checkUncoverableN m = true :=
    (List.all_eq_true.mp uncov_anchors_le_42_ok) m hm_mem
  have hm_not := not_primorialCoversLength_of_checkUncoverableN hm_bounds.1 hm_bounds.2 hm_ok
  intro hcov_n
  refine hm_not (primorialCoversLength_of_prime_gap hmn (fun p hp hpn => ?_) hcov_n)
  exact hgap p (List.mem_range.mpr (by omega)) hp hpn

/-- Pure translation-invariant primorial-sieve proof of `LegendreConjectureAt n` for `1 ≤ n ≤ 42`. -/
theorem legendreConjectureAt_of_primorialSieve_le_42 {n : ℕ} (hn1 : 1 ≤ n) (hn42 : n ≤ 42) :
    LegendreConjectureAt n :=
  legendreConjectureAt_of_not_primorialCoversLength hn1
    (not_primorialCoversLength_of_le_42 hn1 hn42)

/-- **Exact First Primorial Covering (`n = 43`)**:
`n = 43` (`j(P(43)) = 90 > 2 * 43 = 86`) is the smallest positive integer `n` for which primes
`p ≤ n` can cover an interval of `2n` consecutive integers. -/
theorem exact_first_primorial_covering :
    PrimorialCoversLength 43 ∧ ∀ m : ℕ, 1 ≤ m → m < 43 → ¬ PrimorialCoversLength m :=
  ⟨primorialCoversLength_of_sporadic (Or.inl rfl),
   fun _ hm1 hmlt => not_primorialCoversLength_of_le_42 hm1 (by omega)⟩

/-! ## Section 2: Analytic asymptotic covering for `n ≥ 262,144 = 2^18` -/

private def smoothTuples (K : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (K / 2 + 1)).biUnion fun c =>
    (Finset.range ((K - 2 * c) / 2 + 1)).biUnion fun d =>
      (Finset.range (K - 2 * c - 2 * d + 1)).biUnion fun b =>
        (Finset.range (K - b - 2 * c - 2 * d + 1)).image fun a => (a, b, c, d)

private lemma mem_smoothTuples_of_le {K a b c d : ℕ} (h : a + b + 2 * c + 2 * d ≤ K) :
    (a, b, c, d) ∈ smoothTuples K := by
  simp only [smoothTuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  refine ⟨c, by omega, d, by omega, b, by omega, a, by omega, rfl⟩

private lemma sevenSmoothSet_card_le_smoothTuples {n K : ℕ} (hn_lt : n < 2 ^ (K + 1)) :
    (sevenSmoothSet n).card ≤ (smoothTuples K).card := by
  have hsub : sevenSmoothSet n ⊆
      (smoothTuples K).image (fun t => 2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2.1 * 7 ^ t.2.2.2) := by
    intro k hk
    rw [mem_sevenSmoothSet_iff] at hk
    rcases exists_pow_rep_of_sevenSmooth k hk.1 hk.2.2 with ⟨a, b, c, d, rfl⟩
    rw [Finset.mem_image]
    refine ⟨(a, b, c, d), mem_smoothTuples_of_le ?_, rfl⟩
    have hpow_le : 2 ^ (a + b + 2 * c + 2 * d) ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
      have hb : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
      have hc : 2 ^ (2 * c) ≤ 5 ^ c := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) c
      have hd : 2 ^ (2 * d) ≤ 7 ^ d := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) d
      calc 2 ^ (a + b + 2 * c + 2 * d)
          = 2 ^ a * 2 ^ b * 2 ^ (2 * c) * 2 ^ (2 * d) := by
              simp only [pow_add, mul_assoc]
        _ ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ a) hb) hc) hd
    have hlt2 : 2 ^ (a + b + 2 * c + 2 * d) < 2 ^ (K + 1) := lt_of_le_of_lt hpow_le
      (lt_of_le_of_lt hk.2.1 hn_lt)
    have hlt_exp : a + b + 2 * c + 2 * d < K + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private def sumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, g => sumRange m g + g m

private lemma sum_range_eq_sumRange (m : ℕ) (g : ℕ → ℕ) :
    (∑ x ∈ Finset.range m, g x) = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ih]; rfl

private def smoothTupleBound (K : ℕ) : ℕ :=
  sumRange (K / 2 + 1) fun c =>
    sumRange ((K - 2 * c) / 2 + 1) fun d =>
      sumRange (K - 2 * c - 2 * d + 1) fun b =>
        K - b - 2 * c - 2 * d + 1

private lemma smoothTuples_card_le_smoothTupleBound (K : ℕ) :
    (smoothTuples K).card ≤ smoothTupleBound K := by
  unfold smoothTuples smoothTupleBound
  refine le_trans Finset.card_biUnion_le ?_
  rw [← sum_range_eq_sumRange]
  refine Finset.sum_le_sum fun c _ => ?_
  refine le_trans Finset.card_biUnion_le ?_
  rw [← sum_range_eq_sumRange]
  refine Finset.sum_le_sum fun d _ => ?_
  refine le_trans Finset.card_biUnion_le ?_
  rw [← sum_range_eq_sumRange]
  refine Finset.sum_le_sum fun b _ => ?_
  exact le_trans Finset.card_image_le (by simp)

private lemma sixteen_mul_smoothTuples_card_le_four_pow (K : ℕ) :
    16 * (smoothTuples K).card ≤ 4 * (K + 2) ^ 4 := by
  have hsub : smoothTuples K ⊆
      Finset.range (K + 1) ×ˢ
        (Finset.range (K + 1) ×ˢ (Finset.range (K / 2 + 1) ×ˢ Finset.range (K / 2 + 1))) := by
    rintro ⟨a, b, c, d⟩ hmem
    simp only [smoothTuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨c', hc', d', hd', b', hb', a', ha', rfl, rfl, rfl, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hcard : (smoothTuples K).card ≤ (K + 1) * ((K + 1) * ((K / 2 + 1) * (K / 2 + 1))) := by
    calc (smoothTuples K).card
        ≤ (Finset.range (K + 1) ×ˢ
            (Finset.range (K + 1) ×ˢ (Finset.range (K / 2 + 1) ×ˢ Finset.range (K / 2 + 1)))).card :=
          Finset.card_le_card hsub
      _ = (K + 1) * ((K + 1) * ((K / 2 + 1) * (K / 2 + 1))) := by
          simp [Finset.card_product]
  have hhalf : 2 * (K / 2 + 1) ≤ K + 2 := by omega
  have h1 : K + 1 ≤ K + 2 := by omega
  calc 16 * (smoothTuples K).card
      ≤ 16 * ((K + 1) * ((K + 1) * ((K / 2 + 1) * (K / 2 + 1)))) :=
        Nat.mul_le_mul_left 16 hcard
    _ = 4 * ((K + 1) * (K + 1) * (2 * (K / 2 + 1)) * (2 * (K / 2 + 1))) := by ring
    _ ≤ 4 * ((K + 2) * (K + 2) * (K + 2) * (K + 2)) := by
        refine Nat.mul_le_mul_left 4 ?_
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) hhalf) hhalf
    _ = 4 * (K + 2) ^ 4 := by ring

/-- Central-binomial prime-factorization upper bound separating reserve primes `(m, 2m] ⊆ (n/2, n]`. -/
private lemma centralBinom_le_mul_reservePrimeSet {n : ℕ} (hn : 262144 ≤ n) :
    Nat.centralBinom (n / 2) ≤
      (2 * (n / 2)) ^ Nat.sqrt (2 * (n / 2)) *
        4 ^ ((2 * (n / 2)) / 3) *
        (2 * (n / 2)) ^ (reservePrimeSet n).card := by
  set m := n / 2
  have hm_ge : 131072 ≤ m := by dsimp only [m]; omega
  have h2m_pos : 0 < 2 * m := by omega
  rw [← Nat.prod_pow_factorization_centralBinom m]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * m + 1)) (fun p => p ≤ m)]
  refine Nat.mul_le_mul ?_ ?_
  · set A := (Finset.range (2 * m + 1)).filter (fun p => p ≤ m)
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun p => p ≤ (2 * m) / 3)]
    have hgap_one : ∏ p ∈ A.filter (fun p => ¬ p ≤ (2 * m) / 3),
        p ^ (Nat.centralBinom m).factorization p = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      simp only [A, Finset.mem_filter] at hp
      have hfac0 : (Nat.centralBinom m).factorization p = 0 :=
        Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hp.1.2 (by omega)
      rw [hfac0, pow_zero]
    rw [hgap_one, mul_one]
    set B := A.filter (fun p => p ≤ (2 * m) / 3)
    rw [← Finset.prod_filter_mul_prod_filter_not B (fun p => p ≤ Nat.sqrt (2 * m))]
    refine Nat.mul_le_mul ?_ ?_
    · set B1 := (B.filter (fun p => p ≤ Nat.sqrt (2 * m))).filter
        (fun p => (Nat.centralBinom m).factorization p ≠ 0)
      have hB1_eq : ∏ p ∈ B.filter (fun p => p ≤ Nat.sqrt (2 * m)),
          p ^ (Nat.centralBinom m).factorization p =
          ∏ p ∈ B1, p ^ (Nat.centralBinom m).factorization p := by
        dsimp only [B1]
        rw [← Finset.prod_filter_mul_prod_filter_not
          (B.filter (fun p => p ≤ Nat.sqrt (2 * m)))
          (fun p => (Nat.centralBinom m).factorization p ≠ 0)]
        have htriv : ∏ p ∈ (B.filter (fun p => p ≤ Nat.sqrt (2 * m))).filter
            (fun p => ¬ (Nat.centralBinom m).factorization p ≠ 0),
            p ^ (Nat.centralBinom m).factorization p = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          simp only [Finset.mem_filter, not_not] at hp
          rw [hp.2, pow_zero]
        rw [htriv, mul_one]
      rw [hB1_eq]
      have hB1_sub : B1 ⊆ Finset.Icc 1 (Nat.sqrt (2 * m)) := by
        intro p hp
        simp only [B1, B, A, Finset.mem_filter] at hp
        have hp_prime : p.Prime := by
          by_contra hnp
          exact hp.2 (Nat.factorization_eq_zero_of_not_prime _ hnp)
        exact Finset.mem_Icc.mpr ⟨hp_prime.pos, hp.1.2⟩
      calc ∏ p ∈ B1, p ^ (Nat.centralBinom m).factorization p
          ≤ ∏ _p ∈ B1, (2 * m) := by
              refine Finset.prod_le_prod fun p _ => ?_
              rw [Nat.centralBinom_eq_two_mul_choose]
              exact Nat.pow_factorization_choose_le h2m_pos
        _ = (2 * m) ^ B1.card := Finset.prod_const (2 * m)
        _ ≤ (2 * m) ^ (Finset.Icc 1 (Nat.sqrt (2 * m))).card :=
              Nat.pow_le_pow_right h2m_pos (Finset.card_le_card hB1_sub)
        _ = (2 * m) ^ Nat.sqrt (2 * m) := by simp
    · set B2 := (B.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m))).filter
        (fun p => (Nat.centralBinom m).factorization p ≠ 0)
      have hB2_eq : ∏ p ∈ B.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m)),
          p ^ (Nat.centralBinom m).factorization p =
          ∏ p ∈ B2, p ^ (Nat.centralBinom m).factorization p := by
        dsimp only [B2]
        rw [← Finset.prod_filter_mul_prod_filter_not
          (B.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m)))
          (fun p => (Nat.centralBinom m).factorization p ≠ 0)]
        have htriv : ∏ p ∈ (B.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m))).filter
            (fun p => ¬ (Nat.centralBinom m).factorization p ≠ 0),
            p ^ (Nat.centralBinom m).factorization p = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          simp only [Finset.mem_filter, not_not] at hp
          rw [hp.2, pow_zero]
        rw [htriv, mul_one]
      rw [hB2_eq]
      have hB2_sub : B2 ⊆ Nat.primesLE ((2 * m) / 3) := by
        intro p hp
        simp only [B2, B, A, Finset.mem_filter] at hp
        have hp_prime : p.Prime := by
          by_contra hnp
          exact hp.2 (Nat.factorization_eq_zero_of_not_prime _ hnp)
        exact Nat.mem_primesLE.mpr ⟨hp.1.1.2, hp_prime⟩
      calc ∏ p ∈ B2, p ^ (Nat.centralBinom m).factorization p
          ≤ ∏ p ∈ B2, p := by
              refine Finset.prod_le_prod fun p hp => ?_
              simp only [B2, B, A, Finset.mem_filter] at hp
              have hp_gt : Nat.sqrt (2 * m) + 1 ≤ p := by omega
              have hlt_sq : 2 * m < p ^ 2 := by
                have hs := Nat.lt_succ_sqrt (2 * m)
                have hpsq : (Nat.sqrt (2 * m) + 1) * (Nat.sqrt (2 * m) + 1) ≤ p * p :=
                  Nat.mul_le_mul hp_gt hp_gt
                nlinarith
              have hf1 : (Nat.centralBinom m).factorization p ≤ 1 := by
                rw [Nat.centralBinom_eq_two_mul_choose]
                exact Nat.factorization_choose_le_one hlt_sq
              calc p ^ (Nat.centralBinom m).factorization p ≤ p ^ 1 :=
                    Nat.pow_le_pow_right (by omega) hf1
                _ = p := pow_one p
        _ ≤ ∏ p ∈ Nat.primesLE ((2 * m) / 3), p := by
              refine Finset.prod_le_prod_of_subset_of_one_le hB2_sub (fun p hp _ => ?_)
              exact (Nat.prime_of_mem_primesLE hp).pos
        _ = primorial ((2 * m) / 3) := (primorial_eq_prod_primesLE ((2 * m) / 3)).symm
        _ ≤ 4 ^ ((2 * m) / 3) := primorial_le_four_pow ((2 * m) / 3)
  · set C := ((Finset.range (2 * m + 1)).filter (fun p => ¬ p ≤ m)).filter
      (fun p => (Nat.centralBinom m).factorization p ≠ 0)
    have hC_eq : ∏ p ∈ (Finset.range (2 * m + 1)).filter (fun p => ¬ p ≤ m),
        p ^ (Nat.centralBinom m).factorization p =
        ∏ p ∈ C, p ^ (Nat.centralBinom m).factorization p := by
      dsimp only [C]
      rw [← Finset.prod_filter_mul_prod_filter_not
        ((Finset.range (2 * m + 1)).filter (fun p => ¬ p ≤ m))
        (fun p => (Nat.centralBinom m).factorization p ≠ 0)]
      have htriv : ∏ p ∈ ((Finset.range (2 * m + 1)).filter (fun p => ¬ p ≤ m)).filter
          (fun p => ¬ (Nat.centralBinom m).factorization p ≠ 0),
          p ^ (Nat.centralBinom m).factorization p = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        simp only [Finset.mem_filter, not_not] at hp
        rw [hp.2, pow_zero]
      rw [htriv, mul_one]
    rw [hC_eq]
    have hC_sub : C ⊆ reservePrimeSet n := by
      intro p hp
      simp only [C, Finset.mem_filter, Finset.mem_range] at hp
      have hp_prime : p.Prime := by
        by_contra hnp
        exact hp.2 (Nat.factorization_eq_zero_of_not_prime _ hnp)
      simp only [reservePrimeSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by dsimp only [m] at hp; omega, by dsimp only [m] at hp; omega⟩, hp_prime⟩
    calc ∏ p ∈ C, p ^ (Nat.centralBinom m).factorization p
        ≤ ∏ _p ∈ C, (2 * m) := by
            refine Finset.prod_le_prod fun p hp => ?_
            simp only [C, Finset.mem_filter, Finset.mem_range] at hp
            have hlt_sq : 2 * m < p ^ 2 := by nlinarith
            have hf1 : (Nat.centralBinom m).factorization p ≤ 1 := by
              rw [Nat.centralBinom_eq_two_mul_choose]
              exact Nat.factorization_choose_le_one hlt_sq
            calc p ^ (Nat.centralBinom m).factorization p ≤ p ^ 1 :=
                  Nat.pow_le_pow_right (by omega) hf1
              _ = p := pow_one p
              _ ≤ 2 * m := by omega
      _ = (2 * m) ^ C.card := Finset.prod_const (2 * m)
      _ ≤ (2 * m) ^ (reservePrimeSet n).card :=
            Nat.pow_le_pow_right h2m_pos (Finset.card_le_card hC_sub)

private lemma pow_two_combine (A B S R : ℕ) :
    2 ^ A * (2 ^ B * (2 ^ B) ^ S * (2 ^ B) ^ R) = 2 ^ (A + B * (1 + S + R)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

private lemma two_pow_log_le_reserve_bound {n : ℕ} (hn : 262144 ≤ n) :
    2 ^ Nat.log 2 n ≤
      3 * (Nat.log 2 n + 1) * (2 ^ ((Nat.log 2 n + 2) / 2) + (reservePrimeSet n).card) := by
  set K := Nat.log 2 n
  set m := n / 2
  set R := (reservePrimeSet n).card
  have hK_ge : 18 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2K_le_n : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2K_le_2m : 2 ^ K ≤ 2 * m := by
    have hsplit : 2 ^ K = 2 * 2 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 from by omega, pow_succ']
    dsimp only [m]
    omega
  have h2m_lt : 2 * m < 2 ^ (K + 1) := by dsimp only [m]; omega
  have h2m1_le : 2 * m + 1 ≤ 2 ^ (K + 1) := by omega
  have h2m_le : 2 * m ≤ 2 ^ (K + 1) := by omega
  have hcb_lb := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  have hcb_ub := centralBinom_le_mul_reservePrimeSet hn
  have h4m : 2 ^ (2 * m) = 4 ^ m := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  have h4div : 4 ^ ((2 * m) / 3) = 2 ^ (2 * ((2 * m) / 3)) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  have hpow_chain : 2 ^ (2 * m) ≤
      2 ^ (2 * ((2 * m) / 3) + (K + 1) * (1 + Nat.sqrt (2 * m) + R)) := by
    calc 2 ^ (2 * m)
        = 4 ^ m := h4m
      _ ≤ (2 * m + 1) * Nat.centralBinom m := hcb_lb
      _ ≤ (2 * m + 1) * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ ((2 * m) / 3) * (2 * m) ^ R) :=
            Nat.mul_le_mul_left _ hcb_ub
      _ ≤ 2 ^ (K + 1) * ((2 ^ (K + 1)) ^ Nat.sqrt (2 * m) *
            2 ^ (2 * ((2 * m) / 3)) * (2 ^ (K + 1)) ^ R) := by
            rw [h4div]
            refine Nat.mul_le_mul h2m1_le ?_
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left h2m_le R)
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2m_le _)
      _ = 2 ^ (2 * ((2 * m) / 3)) *
            (2 ^ (K + 1) * (2 ^ (K + 1)) ^ Nat.sqrt (2 * m) * (2 ^ (K + 1)) ^ R) := by ring
      _ = 2 ^ (2 * ((2 * m) / 3) + (K + 1) * (1 + Nat.sqrt (2 * m) + R)) :=
            pow_two_combine (2 * ((2 * m) / 3)) (K + 1) (Nat.sqrt (2 * m)) R
  have hexp_le : 2 * m ≤ 2 * ((2 * m) / 3) + (K + 1) * (1 + Nat.sqrt (2 * m) + R) :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_chain
  have hsqrt_le : 1 + Nat.sqrt (2 * m) ≤ 2 ^ ((K + 2) / 2) := by
    have hpow2 : 2 * m < (2 ^ ((K + 2) / 2)) ^ 2 := by
      rw [← pow_mul]
      have hexp : K + 1 ≤ (K + 2) / 2 * 2 := by omega
      exact lt_of_lt_of_le h2m_lt (Nat.pow_le_pow_right (by norm_num) hexp)
    by_contra hgt
    have hge : 2 ^ ((K + 2) / 2) ≤ Nat.sqrt (2 * m) := by omega
    have hsq1 : (2 ^ ((K + 2) / 2)) ^ 2 ≤ Nat.sqrt (2 * m) * Nat.sqrt (2 * m) := by
      rw [sq]; exact Nat.mul_le_mul hge hge
    have hsq2 := Nat.sqrt_le (2 * m)
    omega
  have hstep1 : (K + 1) * (1 + Nat.sqrt (2 * m) + R) ≤
      (K + 1) * (2 ^ ((K + 2) / 2) + R) :=
    Nat.mul_le_mul_left (K + 1) (by omega)
  have hsub_le : 2 * m - 2 * ((2 * m) / 3) ≤ (K + 1) * (1 + Nat.sqrt (2 * m) + R) := by omega
  calc 2 ^ K ≤ 2 * m := h2K_le_2m
    _ ≤ 3 * (2 * m - 2 * ((2 * m) / 3)) := by omega
    _ ≤ 3 * ((K + 1) * (1 + Nat.sqrt (2 * m) + R)) := Nat.mul_le_mul_left 3 hsub_le
    _ ≤ 3 * ((K + 1) * (2 ^ ((K + 2) / 2) + R)) := Nat.mul_le_mul_left 3 hstep1
    _ = 3 * (K + 1) * (2 ^ ((K + 2) / 2) + R) := by ring

private theorem low_log_reserve_sep_ok :
    ([18, 19, 20, 21, 22].all fun K =>
      Nat.ble (3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 16 * smoothTupleBound K) + 1)
        (19 * 2 ^ K)) = true := by
  decide +kernel

private lemma box_reserve_sep_aux (d : ℕ) :
    3 * (d + 24) * (19 * 2 ^ ((d + 25) / 2) + 4 * (d + 25) ^ 4) < 19 * 2 ^ (d + 23) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
      rcases d with _ | _ | d'
      · norm_num
      · norm_num
      · have hprev := ih d' (by omega)
        have hdiv : (d' + 2 + 25) / 2 = (d' + 25) / 2 + 1 := by omega
        have hpow_half : 2 ^ ((d' + 2 + 25) / 2) = 2 * 2 ^ ((d' + 25) / 2) := by
          rw [hdiv, pow_succ']
        have hpow_full : 2 ^ (d' + 2 + 23) = 4 * 2 ^ (d' + 23) := by
          have heq : d' + 2 + 23 = (d' + 23) + 2 := by omega
          rw [heq, pow_add]; ring
        have hpoly : (d' + 2 + 25) ^ 4 ≤ 2 * (d' + 25) ^ 4 := by
          have hid : 2 * (d' + 25) ^ 4 =
              (d' + 2 + 25) ^ 4 +
                (d' ^ 4 + 92 * d' ^ 3 + 3126 * d' ^ 2 + 46268 * d' + 249809) := by ring
          omega
        have hlin : d' + 2 + 24 ≤ 2 * (d' + 24) := by omega
        set P := 2 ^ ((d' + 25) / 2)
        set Q := (d' + 25) ^ 4
        have hinner : 19 * (2 * P) + 4 * (d' + 2 + 25) ^ 4 ≤ 2 * (19 * P + 4 * Q) := by
          dsimp only [Q]; omega
        calc 3 * (d' + 2 + 24) * (19 * 2 ^ ((d' + 2 + 25) / 2) + 4 * (d' + 2 + 25) ^ 4)
            = 3 * (d' + 2 + 24) * (19 * (2 * P) + 4 * (d' + 2 + 25) ^ 4) := by
                rw [hpow_half]
          _ ≤ 3 * (2 * (d' + 24)) * (2 * (19 * P + 4 * Q)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 3 hlin) hinner
          _ = 4 * (3 * (d' + 24) * (19 * P + 4 * Q)) := by ring
          _ < 4 * (19 * 2 ^ (d' + 23)) := Nat.mul_lt_mul_of_pos_left hprev (by norm_num)
          _ = 19 * 2 ^ (d' + 2 + 23) := by rw [hpow_full]; ring

private lemma box_reserve_sep_of_ge_23 {K : ℕ} (hK : 23 ≤ K) :
    3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 4 * (K + 2) ^ 4) < 19 * 2 ^ K := by
  have h := box_reserve_sep_aux (K - 23)
  have heq1 : K - 23 + 24 = K + 1 := by omega
  have heq2 : K - 23 + 25 = K + 2 := by omega
  have heq3 : K - 23 + 23 = K := by omega
  rwa [heq1, heq2, heq3] at h

/-- **Analytic Asymptotic Primorial Covering (`n ≥ 262,144`)**:
Every integer `n ≥ 262,144 = 2^18` satisfies `16 * |S_7(n)| ≤ 19 * |Q(n)|` and therefore
`PrimorialCoversLength n`. -/
theorem primorialCoversLength_of_ge_262144 {n : ℕ} (hn : 262144 ≤ n) :
    PrimorialCoversLength n := by
  refine primorialCoversLength_of_sevenSmooth_le_reserve (by omega) ?_
  set K := Nat.log 2 n
  set S := (sevenSmoothSet n).card
  set R := (reservePrimeSet n).card
  have hK_ge : 18 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hS_le_st : S ≤ (smoothTuples K).card := sevenSmoothSet_card_le_smoothTuples hn_lt
  have hres_lb : 19 * 2 ^ K ≤
      3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 19 * R) := by
    have h1 := Nat.mul_le_mul_left 19 (two_pow_log_le_reserve_bound hn)
    dsimp only [K, R] at h1 ⊢
    linarith
  by_cases hK22 : K ≤ 22
  · have hmem : K ∈ ([18, 19, 20, 21, 22] : List ℕ) := by
      have hcases : K = 18 ∨ K = 19 ∨ K = 20 ∨ K = 21 ∨ K = 22 := by omega
      rcases hcases with hK | hK | hK | hK | hK <;> simp [hK]
    have hsep_ble := (List.all_eq_true.mp low_log_reserve_sep_ok) K hmem
    have hsep : 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 16 * smoothTupleBound K) <
        19 * 2 ^ K := by
      have hb := Nat.ble_eq.mp hsep_ble
      omega
    have hS_ub : 16 * S ≤ 16 * smoothTupleBound K :=
      Nat.mul_le_mul_left 16 (le_trans hS_le_st (smoothTuples_card_le_smoothTupleBound K))
    have hlt_mul : 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 16 * S) <
        3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 19 * R) := by
      calc 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 16 * S)
          ≤ 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 16 * smoothTupleBound K) :=
            Nat.mul_le_mul_left _ (by omega)
        _ < 19 * 2 ^ K := hsep
        _ ≤ 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 19 * R) := hres_lb
    have hlt_inner : 19 * 2 ^ ((K + 2) / 2) + 16 * S <
        19 * 2 ^ ((K + 2) / 2) + 19 * R :=
      lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
    omega
  · have hK23 : 23 ≤ K := by omega
    have hsep := box_reserve_sep_of_ge_23 hK23
    have hS_ub : 16 * S ≤ 4 * (K + 2) ^ 4 :=
      le_trans (Nat.mul_le_mul_left 16 hS_le_st) (sixteen_mul_smoothTuples_card_le_four_pow K)
    have hlt_mul : 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 16 * S) <
        3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 19 * R) := by
      calc 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 16 * S)
          ≤ 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 4 * (K + 2) ^ 4) :=
            Nat.mul_le_mul_left _ (by omega)
        _ < 19 * 2 ^ K := hsep
        _ ≤ 3 * (K + 1) * (19 * 2 ^ ((K + 2) / 2) + 19 * R) := hres_lb
    have hlt_inner : 19 * 2 ^ ((K + 2) / 2) + 16 * S <
        19 * 2 ^ ((K + 2) / 2) + 19 * R :=
      lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
    omega

/-! ## Section 3: Consolidated Primorial Covering Threshold Theorems -/

/-- **Unconditional Primorial Covering Above `n = 67`**:
For **every** integer `n ≥ 67`, there exists an interval of `2n` consecutive integers covered
entirely by primes `p ≤ n` (`j(P(n)) > 2n`), so translation-invariant sifting by primes `p ≤ n`
cannot certify a prime in `(n^2, (n + 1)^2)`. -/
theorem primorialCoversLength_of_ge_67 {n : ℕ} (hn : 67 ≤ n) :
    PrimorialCoversLength n := by
  by_cases h1 : n ≤ 5806
  · exact primorialCoversLength_of_ge_67_le_5806 hn h1
  · by_cases h2 : n ≤ 262144
    · exact primorialCoversLength_of_ge_5807_le_262144 (by omega) h2
    · exact primorialCoversLength_of_ge_262144 (by omega)

/-- **Combined Sporadic and Asymptotic Primorial Covering**:
`PrimorialCoversLength n` holds for `n ∈ {43, 44, 47, 48, 49, 61, 62, 63, 64, 65}` and every
`n ≥ 67`. -/
theorem primorialCoversLength_of_sporadic_or_ge_67 {n : ℕ}
    (h : (n = 43 ∨ n = 44 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ (61 ≤ n ∧ n ≤ 65)) ∨ 67 ≤ n) :
    PrimorialCoversLength n := by
  rcases h with hspor | hge
  · exact primorialCoversLength_of_sporadic hspor
  · exact primorialCoversLength_of_ge_67 hge

/-- `PrimorialCoversLength n` holds eventually along `Filter.atTop`. -/
theorem eventually_primorialCoversLength :
    ∀ᶠ n in Filter.atTop, PrimorialCoversLength n :=
  Filter.eventually_atTop.mpr ⟨67, fun _ hn => primorialCoversLength_of_ge_67 hn⟩

end TruthMines.LegendreSquareIntervalSieves
