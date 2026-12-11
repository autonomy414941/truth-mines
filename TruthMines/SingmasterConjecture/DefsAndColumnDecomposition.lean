import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singmaster's Conjecture: Pascal Multiplicity, Parity Law, and Boundary-Strip Reductions

Establishes the foundational combinatorics and non-weakening structural reductions for
**Singmaster's Conjecture** (1971) on the multiplicity `N(t)` of entries `t ≥ 2` in Pascal's
triangle:

1. **Exact Finite Solution Set and Row/Central Uniqueness**:
   Defines `pascalSolutionSet t` and `pascalMultiplicity t`, proving `(n, k) ∈ pascalSolutionSet t ↔
   1 ≤ k ∧ k < n ∧ Nat.choose n k = t`, strict row monotonicity in each fixed column `k ≥ 1`, and
   strict monotonicity of central binomial coefficients `m ↦ Nat.choose (2 * m) m`.
2. **Reflection Decomposition and Exact Parity Characterization**:
   Decomposes `pascalMultiplicity t = 2 * (strictLeftSolutionSet t).card + (centralSolutionSet t).card`
   with `(centralSolutionSet t).card ≤ 1`, proving that `pascalMultiplicity t` is odd if and only if
   `t` is a central binomial coefficient `Nat.choose (2 * m) m` (`m ≥ 1`).
3. **Non-Weakening Boundary-Strip Equivalence and de Weger Eventual Ceiling**:
   For any boundary-width profile `W : ℕ → ℕ`, partitions `pascalSolutionSet t` (`t ≥ 3`) into the
   two trivial `k ∈ {1, n - 1}` edge hits, `nontrivialBoundaryStripSet W t` (`2 ≤ min k (n - k) < W n`),
   and `interiorRegionSolutionSet W t` (`W n ≤ k ≤ n - W n`). Proves that under any eventual interior
   bound (such as the `B_int = 4` theorem of Matomäki–Radziwiłł–Shao–Tao–Teräväinen,
   `arXiv:2106.03335`), full `SingmasterConjecture` is strictly equivalent (`↔`) to bounded
   multiplicity on the boundary strip `2 ≤ k < W n`, and single-hit boundary uniqueness yields
   `pascalMultiplicity t ≤ 8` for all sufficiently large `t`.
-/

set_option autoImplicit false

namespace TruthMines.SingmasterConjecture

/-- Every interior Pascal entry `Nat.choose n k` (`1 ≤ k < n`) is at least `n`. -/
theorem row_le_choose_of_pos_of_lt :
    ∀ {n k : ℕ}, 1 ≤ k → k < n → n ≤ Nat.choose n k
  | 0, _, _, hlt => by omega
  | 1, _, hk, hlt => by omega
  | n + 2, k, hk, hlt => by
      by_cases hkOne : k = 1
      · subst hkOne
        simp
      · by_cases hkTop : k = n + 1
        · subst hkTop
          rw [Nat.choose_succ_self_right]
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
          have hmPos : 1 ≤ m := by omega
          have hmLt : m < n + 1 := by omega
          have hSuccLt : m + 1 < n + 1 := by omega
          have ihLeft : n + 1 ≤ Nat.choose (n + 1) m :=
            row_le_choose_of_pos_of_lt hmPos hmLt
          have ihRight : n + 1 ≤ Nat.choose (n + 1) (m + 1) :=
            row_le_choose_of_pos_of_lt (by omega) hSuccLt
          rw [Nat.choose_succ_succ (n + 1) m]
          change n + 2 ≤ Nat.choose (n + 1) m + Nat.choose (n + 1) (m + 1)
          omega

/-- Finite set of all non-one Pascal coordinates `(n, k)` (`1 ≤ k < n`) realizing `Nat.choose n k = t`. -/
def pascalSolutionSet (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t)).filter
    (fun p => 1 ≤ p.2 ∧ p.2 < p.1 ∧ Nat.choose p.1 p.2 = t)

/-- Multiplicity `N(t)` of `t` inside Pascal's triangle excluding the outer boundary of ones. -/
def pascalMultiplicity (t : ℕ) : ℕ :=
  (pascalSolutionSet t).card

/-- **Singmaster's Conjecture (1971)**: there exists a uniform finite bound `B` on the number of
times any integer `t ≥ 2` occurs in Pascal's triangle. -/
def SingmasterBoundedMultiplicity : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, 2 ≤ t → pascalMultiplicity t ≤ B

/-- **Singmaster's Strong Multiplicity-Eight Conjecture**: no integer `t ≥ 2` appears more than
eight times in Pascal's triangle (attained at `t = 3003`). -/
def SingmasterEightCeiling : Prop :=
  ∀ t : ℕ, 2 ≤ t → pascalMultiplicity t ≤ 8

/-- Exact membership characterization for `pascalSolutionSet t` without artificial row bounds. -/
theorem mem_pascalSolutionSet_iff {t n k : ℕ} :
    (n, k) ∈ pascalSolutionSet t ↔ 1 ≤ k ∧ k < n ∧ Nat.choose n k = t := by
  simp only [pascalSolutionSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hk, hlt, hch⟩
    exact ⟨hk, hlt, hch⟩
  · rintro ⟨hk, hlt, hch⟩
    have hnLe : n ≤ t := hch ▸ row_le_choose_of_pos_of_lt hk hlt
    exact ⟨⟨⟨by omega, hnLe⟩, ⟨hk, by omega⟩⟩, hk, hlt, hch⟩

/-- For `t < 2`, `pascalSolutionSet t` is empty (`N(0) = N(1) = 0` on `1 ≤ k < n`). -/
theorem pascalMultiplicity_eq_zero_of_lt_two {t : ℕ} (ht : t < 2) :
    pascalMultiplicity t = 0 := by
  rw [pascalMultiplicity, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨n, k⟩ hmem
  rw [mem_pascalSolutionSet_iff] at hmem
  have hle : n ≤ t := hmem.2.2 ▸ row_le_choose_of_pos_of_lt hmem.1 hmem.2.1
  omega

/-- Single-step strict row monotonicity in column `k ≥ 1`: `C(n, k) < C(n + 1, k)` for `k ≤ n`. -/
theorem choose_lt_choose_succ_of_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.choose n k < Nat.choose (n + 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ n m]
  change Nat.choose n (m + 1) < Nat.choose n m + Nat.choose n (m + 1)
  have hpos : 0 < Nat.choose n m := Nat.choose_pos (by omega)
  omega

/-- Strict row monotonicity in any fixed column `k ≥ 1`: `C(n₁, k) < C(n₂, k)` for `k ≤ n₁ < n₂`. -/
theorem choose_strictMono_row {k nLeft nRight : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ nLeft) (hlt : nLeft < nRight) :
    Nat.choose nLeft k < Nat.choose nRight k := by
  induction hlt with
  | refl => exact choose_lt_choose_succ_of_pos hk hkn
  | @step m hlt ih =>
      exact lt_trans ih (choose_lt_choose_succ_of_pos hk (le_trans hkn (Nat.le_of_lt hlt)))

/-- Row injectivity in any fixed column `k ≥ 1`: `C(n₁, k) = C(n₂, k)` with `k ≤ n₁, n₂` forces `n₁ = n₂`. -/
theorem choose_row_inj {k nLeft nRight : ℕ}
    (hk : 1 ≤ k) (hLeft : k ≤ nLeft) (hRight : k ≤ nRight)
    (heq : Nat.choose nLeft k = Nat.choose nRight k) :
    nLeft = nRight := by
  rcases lt_trichotomy nLeft nRight with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (choose_strictMono_row hk hLeft hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (choose_strictMono_row hk hRight hgt))

/-- Single-step strict monotonicity of the central binomial column `m ↦ C(2m, m)`. -/
theorem centralChoose_lt_succ (m : ℕ) :
    Nat.choose (2 * m) m < Nat.choose (2 * (m + 1)) (m + 1) := by
  cases m with
  | zero => decide
  | succ r =>
      have hStepOne : Nat.choose (2 * (r + 1)) (r + 1) < Nat.choose (2 * (r + 1) + 1) (r + 1) :=
        choose_lt_choose_succ_of_pos (by omega) (by omega)
      have hEq : 2 * (r + 2) = (2 * (r + 1) + 1) + 1 := by omega
      rw [hEq, Nat.choose_succ_succ (2 * (r + 1) + 1) (r + 1)]
      change Nat.choose (2 * (r + 1)) (r + 1) <
        Nat.choose (2 * (r + 1) + 1) (r + 1) + Nat.choose (2 * (r + 1) + 1) (r + 2)
      have hPos : 0 < Nat.choose (2 * (r + 1) + 1) (r + 2) := Nat.choose_pos (by omega)
      omega

/-- Strict monotonicity of `m ↦ C(2m, m)` across all `m₁ < m₂`. -/
theorem centralChoose_strictMono {mLeft mRight : ℕ} (hlt : mLeft < mRight) :
    Nat.choose (2 * mLeft) mLeft < Nat.choose (2 * mRight) mRight := by
  induction hlt with
  | refl => exact centralChoose_lt_succ mLeft
  | step _ ih => exact lt_trans ih (centralChoose_lt_succ _)

/-- Injectivity of `m ↦ C(2m, m)`. -/
theorem centralChoose_inj {mLeft mRight : ℕ}
    (heq : Nat.choose (2 * mLeft) mLeft = Nat.choose (2 * mRight) mRight) :
    mLeft = mRight := by
  rcases lt_trichotomy mLeft mRight with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (centralChoose_strictMono hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (centralChoose_strictMono hgt))

/-! ## Reflection Decomposition and Exact Parity Characterization -/

/-- Strict left-half Pascal solutions (`2 * k < n`). -/
def strictLeftSolutionSet (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter (fun p => 2 * p.2 < p.1)

/-- Strict right-half Pascal solutions (`n < 2 * k`). -/
def strictRightSolutionSet (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter (fun p => p.1 < 2 * p.2)

/-- Central-column Pascal solutions (`n = 2 * k`). -/
def centralSolutionSet (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter (fun p => p.1 = 2 * p.2)

/-- Weak left-half Pascal solutions (`2 * k ≤ n`). -/
def leftHalfSolutionSet (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter (fun p => 2 * p.2 ≤ p.1)

/-- Column projection `(n, k) ↦ k` is injective on `leftHalfSolutionSet t`. -/
theorem leftHalf_col_inj {t : ℕ} {pLeft pRight : ℕ × ℕ}
    (hLeft : pLeft ∈ leftHalfSolutionSet t) (hRight : pRight ∈ leftHalfSolutionSet t)
    (hCol : pLeft.2 = pRight.2) :
    pLeft = pRight := by
  rcases pLeft with ⟨nL, kL⟩
  rcases pRight with ⟨nR, kR⟩
  dsimp at hCol
  subst hCol
  simp only [leftHalfSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff] at hLeft hRight
  have hRow : nL = nR :=
    choose_row_inj hLeft.1.1 (by omega) (by omega) (hLeft.1.2.2.trans hRight.1.2.2.symm)
  subst hRow
  rfl

/-- Pascal reflection `(n, k) ↦ (n, n - k)` preserves `pascalSolutionSet t`. -/
theorem reflect_mem_pascalSolutionSet {t n k : ℕ}
    (hmem : (n, k) ∈ pascalSolutionSet t) :
    (n, n - k) ∈ pascalSolutionSet t := by
  rw [mem_pascalSolutionSet_iff] at hmem ⊢
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.choose_symm (by omega)]
  exact hmem.2.2

/-- Exact cardinality equality between strict right-half and strict left-half Pascal solutions. -/
theorem card_strictRightSolutionSet_eq (t : ℕ) :
    (strictRightSolutionSet t).card = (strictLeftSolutionSet t).card := by
  symm
  refine Finset.card_bij (fun p _ => (p.1, p.1 - p.2)) ?_ ?_ ?_
  · rintro ⟨n, k⟩ hp
    simp only [strictLeftSolutionSet, strictRightSolutionSet, Finset.mem_filter] at hp ⊢
    exact ⟨reflect_mem_pascalSolutionSet hp.1, by omega⟩
  · rintro ⟨nL, kL⟩ hpL ⟨nR, kR⟩ hpR hEq
    simp only [strictLeftSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff] at hpL hpR
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hSub⟩
    ext
    · rfl
    · omega
  · rintro ⟨n, k⟩ hp
    simp only [strictRightSolutionSet, strictLeftSolutionSet, Finset.mem_filter] at hp ⊢
    have hbase := mem_pascalSolutionSet_iff.mp hp.1
    refine ⟨(n, n - k), ⟨reflect_mem_pascalSolutionSet hp.1, by omega⟩, ?_⟩
    ext
    · rfl
    · dsimp
      omega

/-- **Reflection Decomposition of `pascalMultiplicity`**:
`N(t) = 2 * |strictLeftSolutionSet t| + |centralSolutionSet t|`. -/
theorem pascalMultiplicity_eq_two_mul_strictLeft_add_central (t : ℕ) :
    pascalMultiplicity t = 2 * (strictLeftSolutionSet t).card + (centralSolutionSet t).card := by
  have hDisjLR : Disjoint (strictLeftSolutionSet t) (strictRightSolutionSet t) := by
    rw [Finset.disjoint_left]
    rintro ⟨n, k⟩ hL hR
    simp only [strictLeftSolutionSet, strictRightSolutionSet, Finset.mem_filter] at hL hR
    omega
  have hDisjC : Disjoint (strictLeftSolutionSet t ∪ strictRightSolutionSet t) (centralSolutionSet t) := by
    rw [Finset.disjoint_left]
    rintro ⟨n, k⟩ hLR hC
    simp only [Finset.mem_union, strictLeftSolutionSet, strictRightSolutionSet, centralSolutionSet,
      Finset.mem_filter] at hLR hC
    rcases hLR with hL | hR <;> omega
  have hUnion : pascalSolutionSet t =
      (strictLeftSolutionSet t ∪ strictRightSolutionSet t) ∪ centralSolutionSet t := by
    ext ⟨n, k⟩
    simp only [Finset.mem_union, strictLeftSolutionSet, strictRightSolutionSet, centralSolutionSet,
      Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy (2 * k) n with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq.symm⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  rw [pascalMultiplicity, hUnion, Finset.card_union_of_disjoint hDisjC,
    Finset.card_union_of_disjoint hDisjLR, card_strictRightSolutionSet_eq]
  ring

/-- At most one central binomial coefficient can equal `t`. -/
theorem card_centralSolutionSet_le_one (t : ℕ) :
    (centralSolutionSet t).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨nL, kL⟩ hL ⟨nR, kR⟩ hR
  simp only [centralSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff] at hL hR
  have hEqL : nL = 2 * kL := hL.2
  have hEqR : nR = 2 * kR := hR.2
  have hChEq : Nat.choose (2 * kL) kL = Nat.choose (2 * kR) kR := by
    rw [← hEqL, ← hEqR, hL.1.2.2, hR.1.2.2]
  have hkEq : kL = kR := centralChoose_inj hChEq
  subst hkEq
  rw [hEqL, hEqR]

/-- `(centralSolutionSet t).card = 1` iff `t = C(2m, m)` for some `m ≥ 1`. -/
theorem card_centralSolutionSet_eq_one_iff (t : ℕ) :
    (centralSolutionSet t).card = 1 ↔ ∃ m : ℕ, 1 ≤ m ∧ Nat.choose (2 * m) m = t := by
  constructor
  · intro hcard
    have hne : (centralSolutionSet t).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨⟨n, m⟩, hm⟩
    simp only [centralSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff] at hm
    refine ⟨m, hm.1.1, ?_⟩
    rw [← hm.2, hm.1.2.2]
  · rintro ⟨m, hmPos, hmEq⟩
    have hmem : (2 * m, m) ∈ centralSolutionSet t := by
      simp only [centralSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff]
      exact ⟨⟨hmPos, by omega, hmEq⟩, trivial⟩
    have hpos : 1 ≤ (centralSolutionSet t).card := Finset.card_pos.mpr ⟨(2 * m, m), hmem⟩
    have hle := card_centralSolutionSet_le_one t
    omega

/-- **Exact Parity Characterization of Pascal Multiplicity**:
`N(t)` is odd if and only if `t` is a central binomial coefficient `C(2m, m)` (`m ≥ 1`). -/
theorem odd_pascalMultiplicity_iff_exists_centralChoose (t : ℕ) :
    Odd (pascalMultiplicity t) ↔ ∃ m : ℕ, 1 ≤ m ∧ Nat.choose (2 * m) m = t := by
  rw [pascalMultiplicity_eq_two_mul_strictLeft_add_central, ← card_centralSolutionSet_eq_one_iff]
  have hle := card_centralSolutionSet_le_one t
  constructor
  · rintro ⟨q, hq⟩
    omega
  · intro hOne
    exact ⟨(strictLeftSolutionSet t).card, by omega⟩

/-! ## Non-Weakening Boundary-Strip Equivalence and de Weger Eventual Ceiling -/

/-- Trivial outer-column Pascal solutions (`k = 1` or `k + 1 = n`). -/
def edgeColumnSolutionSet (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter (fun p => p.2 = 1 ∨ p.2 + 1 = p.1)

/-- Non-trivial boundary-strip solutions (`2 ≤ k ≤ n - 2` and `min(k, n - k) < W(n)`). -/
def nontrivialBoundaryStripSet (W : ℕ → ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter
    (fun p => 2 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧ (p.2 < W p.1 ∨ p.1 < p.2 + W p.1))

/-- Interior-region solutions (`2 ≤ k ≤ n - 2` and `W(n) ≤ k ≤ n - W(n)`). -/
def interiorRegionSolutionSet (W : ℕ → ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter
    (fun p => 2 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧ W p.1 ≤ p.2 ∧ p.2 + W p.1 ≤ p.1)

/-- For every `t ≥ 3`, `edgeColumnSolutionSet t` consists of the exact doubleton `{(t, 1), (t, t - 1)}`. -/
theorem card_edgeColumnSolutionSet_of_ge_three {t : ℕ} (ht : 3 ≤ t) :
    (edgeColumnSolutionSet t).card = 2 := by
  have hEq : edgeColumnSolutionSet t = {(t, 1), (t, t - 1)} := by
    ext ⟨n, k⟩
    simp only [edgeColumnSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hk, hlt, hch⟩, rfl | htop⟩
      · simp only [Nat.choose_one_right] at hch
        exact Or.inl ⟨hch, rfl⟩
      · have hnEq : n = k + 1 := by omega
        subst hnEq
        rw [Nat.choose_succ_self_right] at hch
        exact Or.inr ⟨hch, by omega⟩
    · rintro (⟨hEqN, rfl⟩ | ⟨hEqN, hEqK⟩)
      · subst hEqN
        exact ⟨⟨by omega, by omega, Nat.choose_one_right n⟩, Or.inl rfl⟩
      · subst hEqN
        subst hEqK
        refine ⟨⟨by omega, by omega, ?_⟩, Or.inr (by omega)⟩
        have hSub : n = (n - 1) + 1 := by omega
        calc
          Nat.choose n (n - 1) = Nat.choose ((n - 1) + 1) (n - 1) := by
            conv_lhs => arg 1; rw [hSub]
          _ = (n - 1) + 1 := Nat.choose_succ_self_right (n - 1)
          _ = n := hSub.symm
  rw [hEq, Finset.card_pair]
  intro hPairEq
  simp only [Prod.mk.injEq] at hPairEq
  omega

/-- Exact three-way decomposition of `pascalMultiplicity t` (`t ≥ 3`) for any boundary profile `W`. -/
theorem pascalMultiplicity_eq_two_add_boundary_add_interior (W : ℕ → ℕ) {t : ℕ} (ht : 3 ≤ t) :
    pascalMultiplicity t =
      2 + (nontrivialBoundaryStripSet W t).card + (interiorRegionSolutionSet W t).card := by
  have hDisjEB : Disjoint (edgeColumnSolutionSet t) (nontrivialBoundaryStripSet W t) := by
    rw [Finset.disjoint_left]
    rintro ⟨n, k⟩ hE hB
    simp only [edgeColumnSolutionSet, nontrivialBoundaryStripSet, Finset.mem_filter] at hE hB
    omega
  have hDisjI : Disjoint (edgeColumnSolutionSet t ∪ nontrivialBoundaryStripSet W t)
      (interiorRegionSolutionSet W t) := by
    rw [Finset.disjoint_left]
    rintro ⟨n, k⟩ hEB hI
    simp only [Finset.mem_union, edgeColumnSolutionSet, nontrivialBoundaryStripSet,
      interiorRegionSolutionSet, Finset.mem_filter] at hEB hI
    rcases hEB with hE | hB <;> omega
  have hUnion : pascalSolutionSet t =
      (edgeColumnSolutionSet t ∪ nontrivialBoundaryStripSet W t) ∪ interiorRegionSolutionSet W t := by
    ext ⟨n, k⟩
    simp only [Finset.mem_union, edgeColumnSolutionSet, nontrivialBoundaryStripSet,
      interiorRegionSolutionSet, Finset.mem_filter]
    constructor
    · intro h
      have hbase := mem_pascalSolutionSet_iff.mp h
      by_cases hEdge : k = 1 ∨ k + 1 = n
      · exact Or.inl (Or.inl ⟨h, hEdge⟩)
      · have hkTwo : 2 ≤ k := by omega
        have hnTwo : k + 2 ≤ n := by omega
        by_cases hIn : W n ≤ k ∧ k + W n ≤ n
        · exact Or.inr ⟨h, hkTwo, hnTwo, hIn.1, hIn.2⟩
        · exact Or.inl (Or.inr ⟨h, hkTwo, hnTwo, by omega⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  rw [pascalMultiplicity, hUnion, Finset.card_union_of_disjoint hDisjI,
    Finset.card_union_of_disjoint hDisjEB, card_edgeColumnSolutionSet_of_ge_three ht]

/-- **Strict Non-Weakening Boundary-Strip Equivalence (MRSTT Reduction)**:
Given any eventual bound `B_int` on `interiorRegionSolutionSet W t` for `t ≥ T_int` (established
with `B_int = 4` for `W(n) = ⌈exp((log n)^(2/3 + ε))⌉` by Matomäki–Radziwiłł–Shao–Tao–Teräväinen,
`arXiv:2106.03335`), full `SingmasterConjecture` is strictly equivalent (`↔`) to bounded
multiplicity on `nontrivialBoundaryStripSet W t`. -/
theorem singmasterBoundedMultiplicity_iff_boundaryStrip_of_interiorBound
    (W : ℕ → ℕ) {bInt tInt : ℕ}
    (hInt : ∀ t : ℕ, tInt ≤ t → (interiorRegionSolutionSet W t).card ≤ bInt) :
    SingmasterBoundedMultiplicity ↔
      ∃ bBd : ℕ, ∀ t : ℕ, 2 ≤ t → (nontrivialBoundaryStripSet W t).card ≤ bBd := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun t ht => ?_⟩
    have hSub : nontrivialBoundaryStripSet W t ⊆ pascalSolutionSet t := Finset.filter_subset _ _
    exact le_trans (Finset.card_le_card hSub) (hB t ht)
  · rintro ⟨bBd, hBd⟩
    let cutoff : ℕ := max 3 tInt
    let prefixSup : ℕ := (Finset.Ico 2 cutoff).sup pascalMultiplicity
    refine ⟨max prefixSup (2 + bBd + bInt), fun t ht => ?_⟩
    by_cases hLt : t < cutoff
    · have hMem : t ∈ Finset.Ico 2 cutoff := Finset.mem_Ico.mpr ⟨ht, hLt⟩
      exact le_trans (Finset.le_sup hMem) (le_max_left _ _)
    · have hGeThree : 3 ≤ t := le_trans (le_max_left 3 tInt) (not_lt.mp hLt)
      have hGeInt : tInt ≤ t := le_trans (le_max_right 3 tInt) (not_lt.mp hLt)
      have hDecomp := pascalMultiplicity_eq_two_add_boundary_add_interior W hGeThree
      have hBoundBd := hBd t ht
      have hBoundInt := hInt t hGeInt
      exact le_trans (by omega : pascalMultiplicity t ≤ 2 + bBd + bInt) (le_max_right _ _)

/-- **De Weger + MRSTT Eventual Multiplicity-Eight Reduction**:
If MRSTT's interior `≤ 4` bound holds for `t ≥ tInt` and boundary collisions `2 ≤ k₁ < k₂ ≤ n₂ / 2`
terminate above `tBd` (so `(nontrivialBoundaryStripSet W t).card ≤ 2` for `t ≥ tBd`), then
`pascalMultiplicity t ≤ 8` for every `t ≥ max 3 (max tInt tBd)`. -/
theorem eventual_pascalMultiplicity_le_eight_of_single_boundary_and_mrstt
    (W : ℕ → ℕ) {tInt tBd : ℕ}
    (hInt : ∀ t : ℕ, tInt ≤ t → (interiorRegionSolutionSet W t).card ≤ 4)
    (hBd : ∀ t : ℕ, tBd ≤ t → (nontrivialBoundaryStripSet W t).card ≤ 2)
    {t : ℕ} (ht : max 3 (max tInt tBd) ≤ t) :
    pascalMultiplicity t ≤ 8 := by
  have hThree : 3 ≤ t := le_trans (le_max_left _ _) ht
  have hGeInt : tInt ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hGeBd : tBd ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hDecomp := pascalMultiplicity_eq_two_add_boundary_add_interior W hThree
  have hI := hInt t hGeInt
  have hB := hBd t hGeBd
  omega

end TruthMines.SingmasterConjecture
