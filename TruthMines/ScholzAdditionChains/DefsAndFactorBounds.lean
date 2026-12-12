import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Addition Chains, Star and Hansen Hierarchies, Factor Bounds, and Popcount Potentials

This module establishes the pure-kernel foundations for **Arnold Scholz's Conjecture on Addition
Chains** (*Jahresber. Deutsch. Math.-Verein.* 47 (1937), Abt. II, 41–42) and the classical hierarchy
of Alfred Brauer (*Bull. Amer. Math. Soc.* 45 (1939), 736–739), Walter Hansen (*J. Reine Angew.
Math.* 202 (1959), 129–136), Donald Knuth (*The Art of Computer Programming*, Vol. 2, §4.6.3),
Kenneth Stolarsky (*Canad. J. Math.* 21 (1969), 675–683), and Arnold Schönhage (*Theoret. Comput.
Sci.* 1 (1975), 1–12):

1. **Addition Chains, Star (Brauer) Chains, and Hansen Underlined (`l^0`) Chains**:
   - `IsAdditionChain`, `IsStarChain`, `IsHansenUnderlinedChain`, together with minimal-length
     functions `chainLength` (`ℓ(n)`), `hansenChainLength` (`ℓ⁰(n)`), and `starChainLength` (`ℓ*(n)`).
   - Fundamental hierarchy `chainLength n ≤ hansenChainLength n ∧ hansenChainLength n ≤ starChainLength n`
     for every `n ≥ 1`.
2. **Scholz's First Two Problems (Brauer 1939)**:
   - Exponential growth ceiling `c[i] ≤ 2^i`, logarithmic lower bound `2^m < n → m + 1 ≤ chainLength n`,
     and exact evaluation `chainLength (2^m) = m` and `starChainLength (2^m) = m`.
   - Factor-method multiplicative subadditivity `chainLength (a * b) ≤ chainLength a + chainLength b`
     and `starChainLength (a * b) ≤ starChainLength a + starChainLength b` for all `a, b ≥ 1`.
3. **Binary Popcount Small-Step Bound and Schönhage's Integer Potential**:
   - Structural binary popcount `binaryPopcount` (`popcount (2 * x) = popcount x`,
     `popcount (x + y) ≤ popcount x + popcount y`, `popcount (2^n - 1) = n`).
   - Small-step popcount ceiling: in any strictly increasing addition chain for `m` with `s`
     non-max-doubling steps (`c[i] < 2 * c[i - 1]`), `binaryPopcount m ≤ 2^s`.
   - Integer Schönhage potential bound: in any strictly increasing addition chain of length `r ≥ 1`
     for `m` with `s` non-max-doubling steps, `4 * m * 6^s ≤ 5 * 2^r * 5^s`.
-/

set_option autoImplicit false

namespace TruthMines.ScholzAdditionChains

/-! ## Section A: Addition Chains, Star Chains, and Hansen Underlined Chains -/

/-- An addition chain for `n` is a nonempty list `c` starting at `1`, ending at `n`, where every
entry at index `1 ≤ i < c.length` is the sum of two earlier entries `j, k < i`. Its length is
`c.length - 1`. -/
def IsAdditionChain (c : List ℕ) (n : ℕ) : Prop :=
  1 ≤ c.length ∧
    c.getD 0 0 = 1 ∧
    c.getD (c.length - 1) 0 = n ∧
    ∀ i : ℕ, 1 ≤ i → i < c.length →
      ∃ j k : ℕ, j < i ∧ k < i ∧ c.getD i 0 = c.getD j 0 + c.getD k 0

/-- A strictly increasing addition chain for `n`. -/
def IsStrictAdditionChain (c : List ℕ) (n : ℕ) : Prop :=
  IsAdditionChain c n ∧
    ∀ i : ℕ, 1 ≤ i → i < c.length → c.getD (i - 1) 0 < c.getD i 0

/-- A Brauer (star) addition chain for `n` requires every step `1 ≤ i < c.length` to use the
immediately preceding entry `c[i - 1]` plus some earlier entry `c[j]` (`j < i`). -/
def IsStarChain (c : List ℕ) (n : ℕ) : Prop :=
  1 ≤ c.length ∧
    c.getD 0 0 = 1 ∧
    c.getD (c.length - 1) 0 = n ∧
    ∀ i : ℕ, 1 ≤ i → i < c.length →
      ∃ j : ℕ, j < i ∧ c.getD i 0 = c.getD (i - 1) 0 + c.getD j 0

/-- Largest index `< m` marked `true` in a Boolean underlining mask `u` (defaulting to `0`). -/
def maxUnderlinedBefore (u : List Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if u.getD m false then m else maxUnderlinedBefore u m

theorem maxUnderlinedBefore_lt {u : List Bool} :
    ∀ {i : ℕ}, 1 ≤ i → maxUnderlinedBefore u i < i
  | 0, hi => by omega
  | 1, _ => by
      dsimp [maxUnderlinedBefore]
      split <;> omega
  | m + 2, _ => by
      change (if u.getD (m + 1) false then m + 1 else maxUnderlinedBefore u (m + 1)) < m + 2
      cases u.getD (m + 1) false
      · dsimp
        have ih := maxUnderlinedBefore_lt (u := u) (i := m + 1) (by omega)
        omega
      · dsimp
        omega

theorem maxUnderlinedBefore_marked {u : List Bool} (hZero : u.getD 0 false = true) :
    ∀ {i : ℕ}, 1 ≤ i → u.getD (maxUnderlinedBefore u i) false = true
  | 0, hi => by omega
  | 1, _ => by
      dsimp [maxUnderlinedBefore]
      rw [hZero]
      dsimp
      exact hZero
  | m + 2, _ => by
      dsimp [maxUnderlinedBefore]
      cases hEq : u.getD (m + 1) false
      · dsimp
        exact maxUnderlinedBefore_marked hZero (i := m + 1) (by omega)
      · dsimp
        exact hEq

theorem not_marked_between_maxUnderlinedBefore {u : List Bool} :
    ∀ {i t : ℕ}, maxUnderlinedBefore u i < t → t < i → u.getD t false = false
  | 0, _, _, ht => by omega
  | m + 1, t, hGt, hLt => by
      dsimp [maxUnderlinedBefore] at hGt
      by_cases hEq : t = m
      · subst hEq
        cases hMark : u.getD t false
        · rfl
        · rw [hMark] at hGt
          simp at hGt
      · cases hMark : u.getD m false
        · rw [hMark] at hGt
          simp at hGt
          exact not_marked_between_maxUnderlinedBefore hGt (by omega)
        · rw [hMark] at hGt
          simp at hGt
          omega

/-- **Hansen's `l^0` Underlined Addition Chain (Hansen 1959; Knuth TAOCP Vol. 2, §4.6.3)**:
A strictly increasing chain `c` for `n` together with a Boolean underlining mask `u` (`u[0] = true`,
`u[r] = true`) such that every step `1 ≤ i < c.length` writes `c[i] = c[u_*] + c[k]` using the
largest underlined index `u_* = maxUnderlinedBefore u i < i` and some index `k < i`. -/
def IsHansenUnderlinedChain (c : List ℕ) (u : List Bool) (n : ℕ) : Prop :=
  1 ≤ c.length ∧
    u.length = c.length ∧
    c.getD 0 0 = 1 ∧
    c.getD (c.length - 1) 0 = n ∧
    (∀ i : ℕ, 1 ≤ i → i < c.length → c.getD (i - 1) 0 < c.getD i 0) ∧
    u.getD 0 false = true ∧
    u.getD (c.length - 1) false = true ∧
    ∀ i : ℕ, 1 ≤ i → i < c.length →
      ∃ k : ℕ, k < i ∧ c.getD i 0 = c.getD (maxUnderlinedBefore u i) 0 + c.getD k 0

/-- Every entry in an addition chain is strictly positive (`≥ 1`). -/
theorem additionChain_entry_pos {c : List ℕ} {n : ℕ} (hc : IsAdditionChain c n) :
    ∀ {i : ℕ}, i < c.length → 1 ≤ c.getD i 0
  | 0, _ => by rw [hc.2.1]
  | i + 1, hi => by
      obtain ⟨j, k, hj, hk, hEq⟩ := hc.2.2.2 (i + 1) (by omega) hi
      have hjPos := additionChain_entry_pos hc (lt_trans hj hi)
      have hkPos := additionChain_entry_pos hc (lt_trans hk hi)
      omega

/-- Target `n` of any addition chain satisfies `1 ≤ n`. -/
theorem additionChain_target_pos {c : List ℕ} {n : ℕ} (hc : IsAdditionChain c n) :
    1 ≤ n := by
  have hLenC : 1 ≤ c.length := hc.1
  have hLastLt : c.length - 1 < c.length := by omega
  have hPos := additionChain_entry_pos hc hLastLt
  rwa [hc.2.2.1] at hPos

/-- Every star chain is an addition chain. -/
theorem IsStarChain.isAdditionChain {c : List ℕ} {n : ℕ} (hc : IsStarChain c n) :
    IsAdditionChain c n := by
  refine ⟨hc.1, hc.2.1, hc.2.2.1, fun i hiLo hiHi => ?_⟩
  obtain ⟨j, hj, hEq⟩ := hc.2.2.2 i hiLo hiHi
  exact ⟨i - 1, j, by omega, hj, hEq⟩

/-- Every star chain is automatically strictly increasing. -/
theorem IsStarChain.isStrictAdditionChain {c : List ℕ} {n : ℕ} (hc : IsStarChain c n) :
    IsStrictAdditionChain c n := by
  have hAdd := hc.isAdditionChain
  refine ⟨hAdd, fun i hiLo hiHi => ?_⟩
  obtain ⟨j, hj, hEq⟩ := hc.2.2.2 i hiLo hiHi
  have hjPos := additionChain_entry_pos hAdd (lt_trans hj hiHi)
  omega

/-- Helper: `getD` on `List.replicate len true` is `true` for all `idx < len`. -/
theorem getD_replicate_true {len idx : ℕ} (h : idx < len) :
    (List.replicate len true).getD idx false = true := by
  induction len generalizing idx with
  | zero => omega
  | succ m ih =>
      cases idx with
      | zero => rfl
      | succ k =>
          change (List.replicate m true).getD k false = true
          exact ih (by omega)

theorem maxUnderlinedBefore_replicate_true {len i : ℕ} (hiLo : 1 ≤ i) (hiHi : i ≤ len) :
    maxUnderlinedBefore (List.replicate len true) i = i - 1 := by
  cases i with
  | zero => omega
  | succ m =>
      dsimp [maxUnderlinedBefore]
      rw [getD_replicate_true (by omega : m < len)]
      simp

/-- Every star chain is a Hansen underlined chain (with all indices underlined). -/
theorem IsStarChain.isHansenUnderlinedChain {c : List ℕ} {n : ℕ} (hc : IsStarChain c n) :
    IsHansenUnderlinedChain c (List.replicate c.length true) n := by
  have hLenC : 1 ≤ c.length := hc.1
  have hStrict := hc.isStrictAdditionChain
  refine ⟨hc.1, List.length_replicate, hc.2.1, hc.2.2.1, hStrict.2,
    getD_replicate_true (by omega), getD_replicate_true (by omega), fun i hiLo hiHi => ?_⟩
  obtain ⟨j, hj, hEq⟩ := hc.2.2.2 i hiLo hiHi
  refine ⟨j, hj, ?_⟩
  rw [maxUnderlinedBefore_replicate_true hiLo (le_of_lt hiHi)]
  exact hEq

/-- Every Hansen underlined chain is a strictly increasing addition chain. -/
theorem IsHansenUnderlinedChain.isStrictAdditionChain
    {c : List ℕ} {u : List Bool} {n : ℕ} (hc : IsHansenUnderlinedChain c u n) :
    IsStrictAdditionChain c n := by
  refine ⟨⟨hc.1, hc.2.2.1, hc.2.2.2.1, fun i hiLo hiHi => ?_⟩, hc.2.2.2.2.1⟩
  obtain ⟨k, hk, hEq⟩ := hc.2.2.2.2.2.2.2 i hiLo hiHi
  exact ⟨maxUnderlinedBefore u i, k, maxUnderlinedBefore_lt hiLo, hk, hEq⟩

theorem IsHansenUnderlinedChain.isAdditionChain
    {c : List ℕ} {u : List Bool} {n : ℕ} (hc : IsHansenUnderlinedChain c u n) :
    IsAdditionChain c n :=
  hc.isStrictAdditionChain.1

/-! ## Section B: Minimal Lengths, Hierarchy, Exponential Growth, and Factor Subadditivity -/

/-- Appending a new element `x` to a non-empty list `c`: convenient `getD` indexing lemmas. -/
theorem getD_append_left {α : Type*} (l r : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_right {α : Type*} (l r : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    (l ++ r).getD i d = r.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- Appending `c[j] + c[k]` (`j, k < c.length`) to an addition chain `c` produces an addition chain
for `c[j] + c[k]` of length `c.length`. -/
theorem isAdditionChain_snoc_sum {c : List ℕ} {m j k : ℕ}
    (hc : IsAdditionChain c m) (hj : j < c.length) (hk : k < c.length) :
    IsAdditionChain (c ++ [c.getD j 0 + c.getD k 0]) (c.getD j 0 + c.getD k 0) := by
  have hLen : (c ++ [c.getD j 0 + c.getD k 0]).length = c.length + 1 := by simp
  have hLenC : 1 ≤ c.length := hc.1
  refine ⟨by omega, ?_, ?_, fun i hiLo hiHi => ?_⟩
  · rw [getD_append_left c _ 0 (by omega)]
    exact hc.2.1
  · rw [hLen, Nat.add_sub_cancel, getD_append_right c _ 0 (le_refl _), Nat.sub_self]
    rfl
  · rw [hLen] at hiHi
    by_cases hOld : i < c.length
    · obtain ⟨jZ, kZ, hjZ, hkZ, hEqZ⟩ := hc.2.2.2 i hiLo hOld
      refine ⟨jZ, kZ, hjZ, hkZ, ?_⟩
      rw [getD_append_left c _ 0 hOld,
          getD_append_left c _ 0 (lt_trans hjZ hOld),
          getD_append_left c _ 0 (lt_trans hkZ hOld)]
      exact hEqZ
    · have hiEq : i = c.length := by omega
      subst hiEq
      refine ⟨j, k, hj, hk, ?_⟩
      rw [getD_append_right c _ 0 (le_refl _), Nat.sub_self,
          getD_append_left c _ 0 hj, getD_append_left c _ 0 hk]
      rfl

/-- Appending `c[c.length - 1] + c[j]` (`j < c.length`) to a star chain `c` produces a star chain. -/
theorem isStarChain_snoc_sum {c : List ℕ} {m j : ℕ}
    (hc : IsStarChain c m) (hj : j < c.length) :
    IsStarChain (c ++ [c.getD (c.length - 1) 0 + c.getD j 0])
      (c.getD (c.length - 1) 0 + c.getD j 0) := by
  have hLen : (c ++ [c.getD (c.length - 1) 0 + c.getD j 0]).length = c.length + 1 := by simp
  have hLenC : 1 ≤ c.length := hc.1
  refine ⟨by omega, ?_, ?_, fun i hiLo hiHi => ?_⟩
  · rw [getD_append_left c _ 0 (by omega)]
    exact hc.2.1
  · rw [hLen, Nat.add_sub_cancel, getD_append_right c _ 0 (le_refl _), Nat.sub_self]
    rfl
  · rw [hLen] at hiHi
    by_cases hOld : i < c.length
    · obtain ⟨jZ, hjZ, hEqZ⟩ := hc.2.2.2 i hiLo hOld
      refine ⟨jZ, hjZ, ?_⟩
      rw [getD_append_left c _ 0 hOld,
          getD_append_left c _ 0 (by omega : i - 1 < c.length),
          getD_append_left c _ 0 (lt_trans hjZ hOld)]
      exact hEqZ
    · have hiEq : i = c.length := by omega
      subst hiEq
      refine ⟨j, hj, ?_⟩
      rw [getD_append_right c _ 0 (le_refl _), Nat.sub_self,
          getD_append_left c _ 0 (by omega : c.length - 1 < c.length),
          getD_append_left c _ 0 hj]
      rfl

/-- Every positive integer `n ≥ 1` admits a star chain `[1, 2, ..., n]` of length `n - 1`. -/
theorem exists_starChain_of_pos :
    ∀ {n : ℕ}, 1 ≤ n → ∃ c : List ℕ, IsStarChain c n ∧ c.length - 1 = n - 1
  | 0, hn => by omega
  | 1, _ =>
      ⟨[1], ⟨by decide, rfl, rfl, fun i hiLo hiHi => by simp at hiHi; omega⟩, rfl⟩
  | m + 2, _ => by
      obtain ⟨c, hc, hLen⟩ := exists_starChain_of_pos (n := m + 1) (by omega)
      have hLenC : 1 ≤ c.length := hc.1
      have hStep := isStarChain_snoc_sum hc (j := 0) (by omega)
      rw [hc.2.2.1, hc.2.1] at hStep
      refine ⟨c ++ [m + 1 + 1], hStep, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega

theorem exists_starChain_len {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ, ∃ c : List ℕ, IsStarChain c n ∧ c.length - 1 = r := by
  obtain ⟨c, hc, _⟩ := exists_starChain_of_pos hn
  exact ⟨c.length - 1, c, hc, rfl⟩

theorem exists_hansenChain_len {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ, ∃ c : List ℕ, ∃ u : List Bool, IsHansenUnderlinedChain c u n ∧ c.length - 1 = r := by
  obtain ⟨c, hc, _⟩ := exists_starChain_of_pos hn
  exact ⟨c.length - 1, c, List.replicate c.length true, hc.isHansenUnderlinedChain, rfl⟩

theorem exists_additionChain_len {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ, ∃ c : List ℕ, IsAdditionChain c n ∧ c.length - 1 = r := by
  obtain ⟨c, hc, _⟩ := exists_starChain_of_pos hn
  exact ⟨c.length - 1, c, hc.isAdditionChain, rfl⟩

open Classical in
/-- Minimal addition-chain length `ℓ(n)` (OEIS A003313; `0` for `n = 0`). -/
noncomputable def chainLength (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then Nat.find (exists_additionChain_len hn) else 0

open Classical in
/-- Minimal Hansen underlined (`l^0`) chain length `ℓ⁰(n)` (Hansen 1959; `0` for `n = 0`). -/
noncomputable def hansenChainLength (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then Nat.find (exists_hansenChain_len hn) else 0

open Classical in
/-- Minimal Brauer (star) addition-chain length `ℓ*(n)` (Brauer 1939; `0` for `n = 0`). -/
noncomputable def starChainLength (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then Nat.find (exists_starChain_len hn) else 0

/-- **Scholz's Conjecture on Addition Chains (1937)**:
`ℓ(2^n - 1) ≤ n - 1 + ℓ(n)` for every integer `n ≥ 1`. -/
def ScholzAdditionChainConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → chainLength (2 ^ n - 1) ≤ n - 1 + chainLength n

theorem chainLength_le_of_isAdditionChain {c : List ℕ} {n : ℕ} (hc : IsAdditionChain c n) :
    chainLength n ≤ c.length - 1 := by
  classical
  have hn : 1 ≤ n := additionChain_target_pos hc
  simp only [chainLength, hn, ↓reduceDIte]
  exact Nat.find_min' (exists_additionChain_len hn) ⟨c, hc, rfl⟩

theorem exists_optimal_additionChain {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : List ℕ, IsAdditionChain c n ∧ c.length - 1 = chainLength n := by
  classical
  simp only [chainLength, hn, ↓reduceDIte]
  exact Nat.find_spec (exists_additionChain_len hn)

theorem hansenChainLength_le_of_isHansen {c : List ℕ} {u : List Bool} {n : ℕ}
    (hc : IsHansenUnderlinedChain c u n) :
    hansenChainLength n ≤ c.length - 1 := by
  classical
  have hn : 1 ≤ n := additionChain_target_pos hc.isAdditionChain
  simp only [hansenChainLength, hn, ↓reduceDIte]
  exact Nat.find_min' (exists_hansenChain_len hn) ⟨c, u, hc, rfl⟩

theorem exists_optimal_hansenChain {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : List ℕ, ∃ u : List Bool,
      IsHansenUnderlinedChain c u n ∧ c.length - 1 = hansenChainLength n := by
  classical
  simp only [hansenChainLength, hn, ↓reduceDIte]
  exact Nat.find_spec (exists_hansenChain_len hn)

theorem starChainLength_le_of_isStar {c : List ℕ} {n : ℕ} (hc : IsStarChain c n) :
    starChainLength n ≤ c.length - 1 := by
  classical
  have hn : 1 ≤ n := additionChain_target_pos hc.isAdditionChain
  simp only [starChainLength, hn, ↓reduceDIte]
  exact Nat.find_min' (exists_starChain_len hn) ⟨c, hc, rfl⟩

theorem exists_optimal_starChain {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : List ℕ, IsStarChain c n ∧ c.length - 1 = starChainLength n := by
  classical
  simp only [starChainLength, hn, ↓reduceDIte]
  exact Nat.find_spec (exists_starChain_len hn)

/-- **Fundamental Addition-Chain Length Hierarchy**:
`ℓ(n) ≤ ℓ⁰(n) ≤ ℓ*(n)` for every positive integer `n ≥ 1`. -/
theorem chainLength_le_hansenChainLength_le_starChainLength {n : ℕ} (hn : 1 ≤ n) :
    chainLength n ≤ hansenChainLength n ∧ hansenChainLength n ≤ starChainLength n := by
  obtain ⟨cH, uH, hcH, hLenH⟩ := exists_optimal_hansenChain hn
  obtain ⟨cS, hcS, hLenS⟩ := exists_optimal_starChain hn
  refine ⟨?_, ?_⟩
  · rw [← hLenH]
    exact chainLength_le_of_isAdditionChain hcH.isAdditionChain
  · rw [← hLenS]
    exact hansenChainLength_le_of_isHansen hcS.isHansenUnderlinedChain

/-- **Exponential Ceiling on Addition-Chain Entries**:
In any addition chain `c`, `c[i] ≤ 2^i` for every `i < c.length`. -/
theorem additionChain_entry_le_two_pow {c : List ℕ} {n : ℕ} (hc : IsAdditionChain c n) :
    ∀ {i : ℕ}, i < c.length → c.getD i 0 ≤ 2 ^ i
  | 0, _ => by rw [hc.2.1]; decide
  | i + 1, hi => by
      obtain ⟨j, k, hj, hk, hEq⟩ := hc.2.2.2 (i + 1) (by omega) hi
      have hjB := additionChain_entry_le_two_pow hc (lt_trans hj hi)
      have hkB := additionChain_entry_le_two_pow hc (lt_trans hk hi)
      have hjPow : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hkPow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hEq, Nat.pow_succ]
      omega

/-- **Scholz–Brauer Logarithmic Lower Bound**:
If `2^m < n`, then `m + 1 ≤ ℓ(n)`. -/
theorem succ_le_chainLength_of_two_pow_lt {m n : ℕ} (hgt : 2 ^ m < n) :
    m + 1 ≤ chainLength n := by
  have hn : 1 ≤ n := by
    have hPos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  obtain ⟨c, hc, hLen⟩ := exists_optimal_additionChain hn
  have hLenC : 1 ≤ c.length := hc.1
  have hBnd := additionChain_entry_le_two_pow hc (i := c.length - 1) (by omega)
  rw [hc.2.2.1, hLen] at hBnd
  by_contra hLt
  have hPowLe : 2 ^ chainLength n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Pure doubling star chain `[1, 2, 4, ..., 2^m]` of length `m`. -/
def powerOfTwoChain : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => powerOfTwoChain m ++ [2 ^ (m + 1)]

theorem powerOfTwoChain_isStar :
    ∀ m : ℕ, IsStarChain (powerOfTwoChain m) (2 ^ m) ∧ (powerOfTwoChain m).length = m + 1
  | 0 => ⟨⟨by decide, rfl, rfl, fun i hiLo hiHi => by simp [powerOfTwoChain] at hiHi; omega⟩, rfl⟩
  | m + 1 => by
      obtain ⟨hc, hLen⟩ := powerOfTwoChain_isStar m
      have hStep := isStarChain_snoc_sum hc (j := (powerOfTwoChain m).length - 1) (by omega)
      rw [hc.2.2.1] at hStep
      have hTwo : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring
      rw [hTwo] at hStep
      exact ⟨hStep, by simp [powerOfTwoChain, hLen]⟩

/-- Exact addition-chain, Hansen-chain, and star-chain lengths of powers of two:
`ℓ(2^m) = ℓ⁰(2^m) = ℓ*(2^m) = m`. -/
theorem chainLength_two_pow (m : ℕ) :
    chainLength (2 ^ m) = m ∧ hansenChainLength (2 ^ m) = m ∧ starChainLength (2 ^ m) = m := by
  have hPos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨hCH, hHS⟩ := chainLength_le_hansenChainLength_le_starChainLength hPos
  obtain ⟨hcS, hLenS⟩ := powerOfTwoChain_isStar m
  have hStarLe : starChainLength (2 ^ m) ≤ m := by
    have h := starChainLength_le_of_isStar hcS
    omega
  cases m with
  | zero =>
      omega
  | succ k =>
      have hLo : k + 1 ≤ chainLength (2 ^ (k + 1)) := by
        refine succ_le_chainLength_of_two_pow_lt (m := k) ?_
        have hPk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      omega

/-- **Factor Method Product Chain Construction (Scholz 1937; Brauer 1939)**:
Concatenating an addition chain `cA` for `a` with `a • cB.tail` produces an addition chain for
`a * b` of length `(cA.length - 1) + (cB.length - 1)`. -/
theorem isAdditionChain_factor_product {cA cB : List ℕ} {a b : ℕ}
    (hcA : IsAdditionChain cA a) (hcB : IsAdditionChain cB b) :
    let prodChain := cA ++ (cB.drop 1).map (fun y => a * y)
    IsAdditionChain prodChain (a * b) ∧
      prodChain.length - 1 = (cA.length - 1) + (cB.length - 1) := by
  intro prodChain
  have hLenA : 1 ≤ cA.length := hcA.1
  have hLenB : 1 ≤ cB.length := hcB.1
  have hLenDrop : ((cB.drop 1).map (fun y => a * y)).length = cB.length - 1 := by simp
  have hLen : prodChain.length = cA.length + (cB.length - 1) := by
    dsimp [prodChain]
    rw [List.length_append, hLenDrop]
  have hGetDrop : ∀ t : ℕ, 1 ≤ t → t < cB.length →
      ((cB.drop 1).map (fun y => a * y)).getD (t - 1) 0 = a * cB.getD t 0 := by
    intro t htLo htHi
    have htDrop : t - 1 < (cB.drop 1).length := by simp; omega
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_eq_getElem htDrop]
    simp only [Option.map_some, Option.getD_some, List.getElem_drop]
    have hIdx : 1 + (t - 1) = t := by omega
    simp only [hIdx, List.getElem?_eq_getElem htHi, Option.getD_some]
  have hMapIdx : ∀ s : ℕ, s < cB.length →
      let idx := cA.length - 1 + s
      idx < prodChain.length ∧ prodChain.getD idx 0 = a * cB.getD s 0 := by
    intro s hs
    dsimp only
    refine ⟨by omega, ?_⟩
    by_cases hsZero : s = 0
    · subst hsZero
      rw [Nat.add_zero, getD_append_left cA _ 0 (by omega), hcA.2.2.1, hcB.2.1, Nat.mul_one]
    · rw [getD_append_right cA _ 0 (by omega)]
      have hSub : cA.length - 1 + s - cA.length = s - 1 := by omega
      rw [hSub, hGetDrop s (by omega) hs]
  refine ⟨⟨by omega, ?_, ?_, fun i hiLo hiHi => ?_⟩, by omega⟩
  · rw [getD_append_left cA _ 0 (by omega)]
    exact hcA.2.1
  · have hLastEq : prodChain.length - 1 = cA.length - 1 + (cB.length - 1) := by omega
    rw [hLastEq, (hMapIdx (cB.length - 1) (by omega)).2, hcB.2.2.1]
  · by_cases hInA : i < cA.length
    · obtain ⟨j, k, hj, hk, hEq⟩ := hcA.2.2.2 i hiLo hInA
      refine ⟨j, k, hj, hk, ?_⟩
      rw [getD_append_left cA _ 0 hInA,
          getD_append_left cA _ 0 (lt_trans hj hInA),
          getD_append_left cA _ 0 (lt_trans hk hInA)]
      exact hEq
    · let t : ℕ := i - (cA.length - 1)
      have htLo : 1 ≤ t := by dsimp [t]; omega
      have htHi : t < cB.length := by dsimp [t]; omega
      have hiRew : i = cA.length - 1 + t := by dsimp [t]; omega
      obtain ⟨jB, kB, hjB, hkB, hEqB⟩ := hcB.2.2.2 t htLo htHi
      refine ⟨cA.length - 1 + jB, cA.length - 1 + kB, by omega, by omega, ?_⟩
      rw [hiRew, (hMapIdx t htHi).2,
          (hMapIdx jB (lt_trans hjB htHi)).2,
          (hMapIdx kB (lt_trans hkB htHi)).2, hEqB, Nat.mul_add]

/-- **Scholz–Brauer Multiplicative Subadditivity (`ℓ(a b) ≤ ℓ(a) + ℓ(b)`)**. -/
theorem chainLength_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    chainLength (a * b) ≤ chainLength a + chainLength b := by
  obtain ⟨cA, hcA, hLA⟩ := exists_optimal_additionChain ha
  obtain ⟨cB, hcB, hLB⟩ := exists_optimal_additionChain hb
  obtain ⟨hProd, hLenP⟩ := isAdditionChain_factor_product hcA hcB
  have hLe := chainLength_le_of_isAdditionChain hProd
  omega

/-- Star-chain multiplicative subadditivity (`ℓ*(a b) ≤ ℓ*(a) + ℓ*(b)`). -/
theorem isStarChain_factor_product {cA cB : List ℕ} {a b : ℕ}
    (hcA : IsStarChain cA a) (hcB : IsStarChain cB b) :
    let prodChain := cA ++ (cB.drop 1).map (fun y => a * y)
    IsStarChain prodChain (a * b) ∧
      prodChain.length - 1 = (cA.length - 1) + (cB.length - 1) := by
  intro prodChain
  have hLenA : 1 ≤ cA.length := hcA.1
  have hLenB : 1 ≤ cB.length := hcB.1
  obtain ⟨hAdd, hLenDiff⟩ := isAdditionChain_factor_product hcA.isAdditionChain hcB.isAdditionChain
  have hLen : prodChain.length = cA.length + (cB.length - 1) := by
    dsimp [prodChain]; simp
  have hGetDrop : ∀ t : ℕ, 1 ≤ t → t < cB.length →
      ((cB.drop 1).map (fun y => a * y)).getD (t - 1) 0 = a * cB.getD t 0 := by
    intro t htLo htHi
    have htDrop : t - 1 < (cB.drop 1).length := by simp; omega
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_eq_getElem htDrop]
    simp only [Option.map_some, Option.getD_some, List.getElem_drop]
    have hIdx : 1 + (t - 1) = t := by omega
    simp only [hIdx, List.getElem?_eq_getElem htHi, Option.getD_some]
  have hMapIdx : ∀ s : ℕ, s < cB.length →
      prodChain.getD (cA.length - 1 + s) 0 = a * cB.getD s 0 := by
    intro s hs
    by_cases hsZero : s = 0
    · subst hsZero
      rw [Nat.add_zero, getD_append_left cA _ 0 (by omega), hcA.2.2.1, hcB.2.1, Nat.mul_one]
    · rw [getD_append_right cA _ 0 (by omega)]
      have hSub : cA.length - 1 + s - cA.length = s - 1 := by omega
      rw [hSub, hGetDrop s (by omega) hs]
  refine ⟨⟨hAdd.1, hAdd.2.1, hAdd.2.2.1, fun i hiLo hiHi => ?_⟩, hLenDiff⟩
  by_cases hInA : i < cA.length
  · obtain ⟨j, hj, hEq⟩ := hcA.2.2.2 i hiLo hInA
    refine ⟨j, hj, ?_⟩
    rw [getD_append_left cA _ 0 hInA,
        getD_append_left cA _ 0 (by omega : i - 1 < cA.length),
        getD_append_left cA _ 0 (lt_trans hj hInA)]
    exact hEq
  · let t : ℕ := i - (cA.length - 1)
    have htLo : 1 ≤ t := by dsimp [t]; omega
    have htHi : t < cB.length := by dsimp [t]; omega
    have hiRew : i = cA.length - 1 + t := by dsimp [t]; omega
    have hiPredRew : i - 1 = cA.length - 1 + (t - 1) := by dsimp [t]; omega
    obtain ⟨jB, hjB, hEqB⟩ := hcB.2.2.2 t htLo htHi
    refine ⟨cA.length - 1 + jB, by omega, ?_⟩
    rw [hiPredRew, hiRew, hMapIdx t htHi, hMapIdx (t - 1) (by omega),
        hMapIdx jB (lt_trans hjB htHi), hEqB, Nat.mul_add]

theorem starChainLength_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    starChainLength (a * b) ≤ starChainLength a + starChainLength b := by
  obtain ⟨cA, hcA, hLA⟩ := exists_optimal_starChain ha
  obtain ⟨cB, hcB, hLB⟩ := exists_optimal_starChain hb
  obtain ⟨hProd, hLenP⟩ := isStarChain_factor_product hcA hcB
  have hLe := starChainLength_le_of_isStar hProd
  omega

/-! ## Section C: Binary Popcount Small-Step Ceiling and Schönhage's Integer Potential -/

/-- Structural binary digit-sum (Hamming weight / popcount) `ν(x)`. -/
def binaryPopcount (x : ℕ) : ℕ :=
  if x = 0 then 0 else (x % 2) + binaryPopcount (x / 2)
termination_by x
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹x ≠ 0›) (by decide)

theorem binaryPopcount_zero : binaryPopcount 0 = 0 := by
  unfold binaryPopcount; rfl

theorem binaryPopcount_one : binaryPopcount 1 = 1 := by
  unfold binaryPopcount
  simp [binaryPopcount_zero]

theorem binaryPopcount_of_pos {x : ℕ} (hx : 0 < x) :
    binaryPopcount x = (x % 2) + binaryPopcount (x / 2) := by
  conv_lhs => unfold binaryPopcount
  have hNe : x ≠ 0 := by omega
  simp [hNe]

theorem binaryPopcount_two_mul (x : ℕ) :
    binaryPopcount (2 * x) = binaryPopcount x := by
  by_cases hx : x = 0
  · subst hx; simp [binaryPopcount_zero]
  · rw [binaryPopcount_of_pos (by omega : 0 < 2 * x)]
    simp

theorem binaryPopcount_succ_le (z : ℕ) :
    binaryPopcount (z + 1) ≤ binaryPopcount z + 1 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
      by_cases hz : z = 0
      · subst hz
        rw [binaryPopcount_one, binaryPopcount_zero]
      · rw [binaryPopcount_of_pos (by omega : 0 < z + 1),
            binaryPopcount_of_pos (by omega : 0 < z)]
        by_cases hEven : z % 2 = 0
        · have hMod : (z + 1) % 2 = 1 := by omega
          have hDiv : (z + 1) / 2 = z / 2 := by omega
          rw [hEven, hMod, hDiv]
          omega
        · have hOdd : z % 2 = 1 := by omega
          have hMod : (z + 1) % 2 = 0 := by omega
          have hDiv : (z + 1) / 2 = z / 2 + 1 := by omega
          rw [hOdd, hMod, hDiv]
          have hSub := ih (z / 2) (Nat.div_lt_self (by omega) (by decide))
          omega

/-- **Subadditivity of Binary Popcount (`ν(x + y) ≤ ν(x) + ν(y)`)**:
Binary carries never increase total Hamming weight. -/
theorem binaryPopcount_add_le (x y : ℕ) :
    binaryPopcount (x + y) ≤ binaryPopcount x + binaryPopcount y := by
  suffices hAll : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      binaryPopcount (a + b) ≤ binaryPopcount a + binaryPopcount b from
    hAll (x + y) x y rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro a b hab
      by_cases ha : a = 0
      · subst ha; simp [binaryPopcount_zero]
      · by_cases hb : b = 0
        · subst hb; simp [binaryPopcount_zero]
        · rw [binaryPopcount_of_pos (by omega : 0 < a + b),
              binaryPopcount_of_pos (by omega : 0 < a),
              binaryPopcount_of_pos (by omega : 0 < b)]
          by_cases hCarry : a % 2 + b % 2 < 2
          · have hMod : (a + b) % 2 = a % 2 + b % 2 := by omega
            have hDiv : (a + b) / 2 = a / 2 + b / 2 := by omega
            rw [hMod, hDiv]
            have hRec := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
            omega
          · have hA1 : a % 2 = 1 := by omega
            have hB1 : b % 2 = 1 := by omega
            have hMod : (a + b) % 2 = 0 := by omega
            have hDiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
            rw [hA1, hB1, hMod, hDiv]
            have hSucc := binaryPopcount_succ_le (a / 2 + b / 2)
            have hRec := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
            omega

/-- Exact binary popcount of Mersenne numbers: `ν(2^n - 1) = n`. -/
theorem binaryPopcount_two_pow_sub_one :
    ∀ n : ℕ, binaryPopcount (2 ^ n - 1) = n
  | 0 => binaryPopcount_zero
  | n + 1 => by
      have hPosPow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [binaryPopcount_of_pos (by rw [Nat.pow_succ]; omega : 0 < 2 ^ (n + 1) - 1)]
      have hMod : (2 ^ (n + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]; omega
      have hDiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
        rw [Nat.pow_succ]; omega
      rw [hMod, hDiv, binaryPopcount_two_pow_sub_one n]
      omega

/-- Monotonicity of entries in a strictly increasing addition chain (`j ≤ i → c[j] ≤ c[i]`). -/
theorem strictAdditionChain_mono {c : List ℕ} {m : ℕ} (hc : IsStrictAdditionChain c m) :
    ∀ {j i : ℕ}, j ≤ i → i < c.length → c.getD j 0 ≤ c.getD i 0 := by
  intro j i hji hi
  induction hji with
  | refl => exact le_refl _
  | @step t hjt ih =>
      have hStep : c.getD t 0 < c.getD (t + 1) 0 := hc.2 (t + 1) (by omega) hi
      have hPrev : c.getD j 0 ≤ c.getD t 0 := ih (by omega)
      exact le_trans hPrev (le_of_lt hStep)

/-- Number of non-max-doubling (small) steps `c[t] ≠ 2 * c[t - 1]` among `1 ≤ t ≤ i`. -/
def smallStepCount (c : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
      smallStepCount c i + (if c.getD (i + 1) 0 = 2 * c.getD i 0 then 0 else 1)

/-- Maximum binary popcount across prefix indices `0..i` of `c`. -/
def maxPopPrefix (c : List ℕ) : ℕ → ℕ
  | 0 => binaryPopcount (c.getD 0 0)
  | i + 1 => max (maxPopPrefix c i) (binaryPopcount (c.getD (i + 1) 0))

theorem binaryPopcount_le_maxPopPrefix (c : List ℕ) :
    ∀ {j i : ℕ}, j ≤ i → binaryPopcount (c.getD j 0) ≤ maxPopPrefix c i := by
  intro j i hji
  induction hji with
  | refl =>
      cases j with
      | zero => exact le_refl _
      | succ t => exact le_max_right _ _
  | @step t _ ih =>
      exact le_trans ih (le_max_left _ _)

/-- **Small-Step Binary Popcount Ceiling (Stolarsky 1969; Schönhage 1975)**:
In any addition chain `c` for `m`, `binaryPopcount (c[i]) ≤ 2 ^ (smallStepCount c i)` for every
`i < c.length`. -/
theorem maxPopPrefix_le_two_pow_smallStepCount {c : List ℕ} {m : ℕ} (hc : IsAdditionChain c m) :
    ∀ {i : ℕ}, i < c.length → maxPopPrefix c i ≤ 2 ^ smallStepCount c i
  | 0, _ => by
      dsimp [maxPopPrefix, smallStepCount]
      rw [hc.2.1, binaryPopcount_one]
  | i + 1, hi => by
      have ih := maxPopPrefix_le_two_pow_smallStepCount hc (by omega : i < c.length)
      dsimp [maxPopPrefix, smallStepCount]
      by_cases hDbl : c.getD (i + 1) 0 = 2 * c.getD i 0
      · simp only [hDbl, ↓reduceIte, Nat.add_zero, binaryPopcount_two_mul]
        have hPrev : binaryPopcount (c.getD i 0) ≤ maxPopPrefix c i :=
          binaryPopcount_le_maxPopPrefix c (le_refl i)
        exact max_le ih (le_trans hPrev ih)
      · simp only [hDbl, ↓reduceIte, Nat.pow_succ]
        obtain ⟨j, k, hj, hk, hEq⟩ := hc.2.2.2 (i + 1) (by omega) hi
        have hPopSum :
            binaryPopcount (c.getD (i + 1) 0) ≤ 2 * maxPopPrefix c i := by
          rw [hEq]
          have hSub := binaryPopcount_add_le (c.getD j 0) (c.getD k 0)
          have hJ := binaryPopcount_le_maxPopPrefix c (by omega : j ≤ i)
          have hK := binaryPopcount_le_maxPopPrefix c (by omega : k ≤ i)
          omega
        have hTwoPow : 2 * maxPopPrefix c i ≤ 2 ^ smallStepCount c i * 2 := by omega
        exact max_le (by omega) (le_trans hPopSum hTwoPow)

theorem binaryPopcount_target_le_two_pow_smallSteps {c : List ℕ} {m : ℕ}
    (hc : IsAdditionChain c m) :
    binaryPopcount m ≤ 2 ^ smallStepCount c (c.length - 1) := by
  have hLenC : 1 ≤ c.length := hc.1
  have hLast : c.length - 1 < c.length := by omega
  have hOne := binaryPopcount_le_maxPopPrefix c (le_refl (c.length - 1))
  have hTwo := maxPopPrefix_le_two_pow_smallStepCount hc hLast
  rw [hc.2.2.1] at hOne
  exact le_trans hOne hTwo

/-- **Schönhage Integer Potential Bound (`4 * m * 6^s < 5 * 2^r * 5^s`)**:
In any strictly increasing addition chain `c` of length `r = c.length - 1 ≥ 1` for `m` with
`s = smallStepCount c r` non-max-doubling steps, `2 * c[i] + c[i - 1]` satisfies
`2 * 6^(smallStepCount c i) * (2 * c[i] + c[i - 1]) ≤ 5 * 2^i * 5^(smallStepCount c i)` for all
`1 ≤ i < c.length`, and hence `4 * m * 6^s < 5 * 2^r * 5^s`. -/
theorem schonhage_potential_prefix_bound {c : List ℕ} {m : ℕ}
    (hc : IsStrictAdditionChain c m) :
    ∀ {i : ℕ}, 1 ≤ i → i < c.length →
      2 * 6 ^ smallStepCount c i * (2 * c.getD i 0 + c.getD (i - 1) 0) ≤
        5 * 2 ^ i * 5 ^ smallStepCount c i := by
  intro i hiLo hiHi
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
  induction k with
  | zero =>
      obtain ⟨j, l, hj, hl, hEq⟩ := hc.1.2.2.2 1 (by decide) hiHi
      have hjZ : j = 0 := by omega
      have hlZ : l = 0 := by omega
      subst hjZ; subst hlZ
      have hC0 : c.getD 0 0 = 1 := hc.1.2.1
      have hC1 : c.getD 1 0 = 2 := by rw [hEq, hC0]
      have hS1 : smallStepCount c 1 = 0 := by
        dsimp [smallStepCount]
        rw [hC1, hC0]
        rfl
      change 2 * 6 ^ smallStepCount c 1 * (2 * c.getD 1 0 + c.getD 0 0) ≤
        5 * 2 ^ 1 * 5 ^ smallStepCount c 1
      rw [hS1, hC1, hC0]
      decide
  | succ t ih =>
      have ihPrev := ih (by omega) (by omega)
      have hPrevStep : c.getD (t + 1) 0 ≤ 2 * c.getD t 0 := by
        obtain ⟨j, l, hj, hl, hEq⟩ := hc.1.2.2.2 (t + 1) (by omega) (by omega)
        have hJ := strictAdditionChain_mono hc (by omega : j ≤ t) (by omega)
        have hL := strictAdditionChain_mono hc (by omega : l ≤ t) (by omega)
        omega
      dsimp [smallStepCount]
      by_cases hDbl : c.getD (t + 2) 0 = 2 * c.getD (t + 1) 0
      · simp only [hDbl, ↓reduceIte, Nat.add_zero]
        have hPotLe :
            2 * (2 * c.getD (t + 1) 0) + c.getD (t + 1) 0 ≤
              2 * (2 * c.getD (t + 1) 0 + c.getD t 0) := by
          omega
        calc
          2 * 6 ^ smallStepCount c (t + 1) * (2 * (2 * c.getD (t + 1) 0) + c.getD (t + 1) 0)
              ≤ 2 * 6 ^ smallStepCount c (t + 1) *
                  (2 * (2 * c.getD (t + 1) 0 + c.getD t 0)) :=
                Nat.mul_le_mul_left _ hPotLe
          _ = 2 * (2 * 6 ^ smallStepCount c (t + 1) *
                  (2 * c.getD (t + 1) 0 + c.getD t 0)) := by ring
          _ ≤ 2 * (5 * 2 ^ (t + 1) * 5 ^ smallStepCount c (t + 1)) :=
                Nat.mul_le_mul_left 2 ihPrev
          _ = 5 * 2 ^ (t + 2) * 5 ^ smallStepCount c (t + 1) := by
                rw [Nat.pow_succ 2 (t + 1)]; ring
      · simp only [hDbl, ↓reduceIte]
        obtain ⟨j, l, hj, hl, hEq⟩ := hc.1.2.2.2 (t + 2) (by omega) hiHi
        have hNotBothTop : ¬ (j = t + 1 ∧ l = t + 1) := by
          rintro ⟨rfl, rfl⟩
          exact hDbl (by omega)
        have hSmallStep : c.getD (t + 2) 0 ≤ c.getD (t + 1) 0 + c.getD t 0 := by
          by_cases hjTop : j = t + 1
          · have hlLe : l ≤ t := by omega
            have hL := strictAdditionChain_mono hc hlLe (by omega)
            subst hjTop; omega
          · have hjLe : j ≤ t := by omega
            have hJ := strictAdditionChain_mono hc hjLe (by omega)
            have hL := strictAdditionChain_mono hc (by omega : l ≤ t + 1) (by omega)
            omega
        have hStrictPrev : c.getD t 0 < c.getD (t + 1) 0 :=
          hc.2 (t + 1) (by omega) (by omega)
        have hThreeFive :
            3 * (2 * c.getD (t + 2) 0 + c.getD (t + 1) 0) ≤
              5 * (2 * c.getD (t + 1) 0 + c.getD t 0) := by
          omega
        calc
          2 * 6 ^ (smallStepCount c (t + 1) + 1) *
              (2 * c.getD (t + 2) 0 + c.getD (t + 1) 0)
              = 2 * (2 * 6 ^ smallStepCount c (t + 1) *
                  (3 * (2 * c.getD (t + 2) 0 + c.getD (t + 1) 0))) := by
                rw [Nat.pow_succ]; ring
          _ ≤ 2 * (2 * 6 ^ smallStepCount c (t + 1) *
                  (5 * (2 * c.getD (t + 1) 0 + c.getD t 0))) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hThreeFive)
          _ = 10 * (2 * 6 ^ smallStepCount c (t + 1) *
                  (2 * c.getD (t + 1) 0 + c.getD t 0)) := by ring
          _ ≤ 10 * (5 * 2 ^ (t + 1) * 5 ^ smallStepCount c (t + 1)) :=
                Nat.mul_le_mul_left 10 ihPrev
          _ = 5 * 2 ^ (t + 2) * 5 ^ (smallStepCount c (t + 1) + 1) := by
                rw [Nat.pow_succ 2 (t + 1), Nat.pow_succ 5]; ring

theorem schonhage_strict_integer_lower_bound {c : List ℕ} {m : ℕ}
    (hc : IsStrictAdditionChain c m) (hLenTwo : 2 ≤ c.length) :
    let r := c.length - 1
    let s := smallStepCount c r
    4 * m * 6 ^ s < 5 * 2 ^ r * 5 ^ s := by
  intro r s
  have hPot := schonhage_potential_prefix_bound hc (i := r) (by dsimp [r]; omega) (by dsimp [r]; omega)
  have hPredPos : 1 ≤ c.getD (r - 1) 0 :=
    additionChain_entry_pos hc.1 (by dsimp [r]; omega)
  have hSixPos : 1 ≤ 6 ^ s := Nat.one_le_pow s 6 (by decide)
  rw [hc.1.2.2.1] at hPot
  have hStrict :
      4 * m * 6 ^ s < 2 * 6 ^ s * (2 * m + c.getD (r - 1) 0) := by
    have hInner : 2 * m < 2 * m + c.getD (r - 1) 0 := by omega
    calc
      4 * m * 6 ^ s = 2 * 6 ^ s * (2 * m) := by ring
      _ < 2 * 6 ^ s * (2 * m + c.getD (r - 1) 0) :=
          Nat.mul_lt_mul_of_pos_left hInner (by omega)
  exact lt_of_lt_of_le hStrict hPot

end TruthMines.ScholzAdditionChains
