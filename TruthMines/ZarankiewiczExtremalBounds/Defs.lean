import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Foundational Definitions and Double-Counting Identities for Zarankiewicz's Problem

Defines `n × n` Boolean matrices, rectangle-freeness (`K_{2,2}`-freeness), `3 × 3`-freeness
(`K_{3,3}`-freeness), row and column supports and degrees, total weight (`totalOnes`), and
proves the division-free submatrix ordered-pair capacity inequality, row/column global pair
capacities, and single-row neighborhood degree-load inequality.
-/

namespace TruthMines.ZarankiewiczExtremalBounds

open Finset

/-- An `n × n` binary (`0`-`1`) matrix represented as a Boolean predicate on `Fin n × Fin n`. -/
abbrev BinaryMatrix (n : ℕ) : Type := Fin n → Fin n → Bool

/-- Matrix transpose swapping row and column indices. -/
def transposeMatrix {n : ℕ} (M : BinaryMatrix n) : BinaryMatrix n :=
  fun r c => M c r

/-- A binary matrix is rectangle-free (`K_{2,2}`-free) if no two distinct rows share `true` entries
in two distinct columns. -/
def RectangleFree {n : ℕ} (M : BinaryMatrix n) : Prop :=
  ∀ rA rB : Fin n, rA ≠ rB →
    ∀ cA cB : Fin n, cA ≠ cB →
      ¬(M rA cA = true ∧ M rA cB = true ∧ M rB cA = true ∧ M rB cB = true)

/-- A binary matrix is `K_{3,3}`-free if no three rows and three columns form an all-`true`
`3 × 3` submatrix. -/
def ThreeByThreeFree {n : ℕ} (M : BinaryMatrix n) : Prop :=
  ¬∃ (R C : Finset (Fin n)), R.card = 3 ∧ C.card = 3 ∧
    ∀ r ∈ R, ∀ c ∈ C, M r c = true

/-- Support of row `r`: the set of columns `c` with `M r c = true`. -/
def rowSupport {n : ℕ} (M : BinaryMatrix n) (r : Fin n) : Finset (Fin n) :=
  univ.filter (fun c => M r c = true)

/-- Support of column `c`: the set of rows `r` with `M r c = true`. -/
def colSupport {n : ℕ} (M : BinaryMatrix n) (c : Fin n) : Finset (Fin n) :=
  univ.filter (fun r => M r c = true)

/-- Number of `true` entries in row `r`. -/
def rowDeg {n : ℕ} (M : BinaryMatrix n) (r : Fin n) : ℕ :=
  (rowSupport M r).card

/-- Number of `true` entries in column `c`. -/
def colDeg {n : ℕ} (M : BinaryMatrix n) (c : Fin n) : ℕ :=
  (colSupport M c).card

/-- Total number of `true` entries in `M`. -/
def totalOnes {n : ℕ} (M : BinaryMatrix n) : ℕ :=
  (univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)).card

/-- Proposition asserting `z(n; 2) ≤ B`: every rectangle-free `n × n` binary matrix has at most
`B` ones. -/
def ZarankiewiczRectangleFreeUpper (n B : ℕ) : Prop :=
  ∀ M : BinaryMatrix n, RectangleFree M → totalOnes M ≤ B

/-- Proposition asserting `z(n; 2) ≥ B`: there exists a rectangle-free `n × n` binary matrix with
at least `B` ones. -/
def ZarankiewiczRectangleFreeLower (n B : ℕ) : Prop :=
  ∃ M : BinaryMatrix n, RectangleFree M ∧ B ≤ totalOnes M

/-- Restricted support of column `c` inside a row subset `R`. -/
def restrictedColSupport {n : ℕ} (M : BinaryMatrix n) (R : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  R.filter (fun r => M r c = true)

/-- Restricted degree of column `c` inside a row subset `R`. -/
def restrictedColDeg {n : ℕ} (M : BinaryMatrix n) (R : Finset (Fin n)) (c : Fin n) : ℕ :=
  (restrictedColSupport M R c).card

/-- Number of `true` entries of `M` inside a submatrix `R × C`. -/
def submatrixOnes {n : ℕ} (M : BinaryMatrix n) (R C : Finset (Fin n)) : ℕ :=
  ((R ×ˢ C).filter (fun p => M p.1 p.2 = true)).card

theorem transposeMatrix_rectangleFree {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M) :
    RectangleFree (transposeMatrix M) := by
  intro rA rB hr cA cB hc h
  rcases h with ⟨hAA, hAB, hBA, hBB⟩
  exact hM cA cB hc rA rB hr ⟨hAA, hBA, hAB, hBB⟩

theorem rowSupport_transposeMatrix {n : ℕ} (M : BinaryMatrix n) (c : Fin n) :
    rowSupport (transposeMatrix M) c = colSupport M c := rfl

theorem colSupport_transposeMatrix {n : ℕ} (M : BinaryMatrix n) (r : Fin n) :
    colSupport (transposeMatrix M) r = rowSupport M r := rfl

theorem rowDeg_transposeMatrix {n : ℕ} (M : BinaryMatrix n) (c : Fin n) :
    rowDeg (transposeMatrix M) c = colDeg M c := rfl

theorem colDeg_transposeMatrix {n : ℕ} (M : BinaryMatrix n) (r : Fin n) :
    colDeg (transposeMatrix M) r = rowDeg M r := rfl

theorem rowDeg_le {n : ℕ} (M : BinaryMatrix n) (r : Fin n) : rowDeg M r ≤ n := by
  simpa [rowDeg, rowSupport] using card_filter_le (univ : Finset (Fin n)) (fun c => M r c = true)

theorem colDeg_le {n : ℕ} (M : BinaryMatrix n) (c : Fin n) : colDeg M c ≤ n := by
  simpa [colDeg, colSupport] using card_filter_le (univ : Finset (Fin n)) (fun r => M r c = true)

theorem submatrixOnes_eq_sum_restrictedColDeg {n : ℕ} (M : BinaryMatrix n)
    (R C : Finset (Fin n)) :
    submatrixOnes M R C = ∑ c ∈ C, restrictedColDeg M R c := by
  unfold submatrixOnes restrictedColDeg restrictedColSupport
  rw [card_eq_sum_ones, sum_filter, sum_product_right]
  refine sum_congr rfl (fun c _ => ?_)
  rw [card_eq_sum_ones, sum_filter]

theorem sum_rowDeg_eq_totalOnes {n : ℕ} (M : BinaryMatrix n) :
    ∑ r : Fin n, rowDeg M r = totalOnes M := by
  unfold rowDeg rowSupport totalOnes
  have hprod : (univ : Finset (Fin n × Fin n)) = (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) := by
    ext p
    simp
  rw [hprod, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl (fun r _ => ?_)
  rw [card_eq_sum_ones, sum_filter]

theorem sum_colDeg_eq_totalOnes {n : ℕ} (M : BinaryMatrix n) :
    ∑ c : Fin n, colDeg M c = totalOnes M := by
  unfold colDeg colSupport totalOnes
  have hprod : (univ : Finset (Fin n × Fin n)) = (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) := by
    ext p
    simp
  rw [hprod, card_eq_sum_ones, sum_filter, sum_product_right]
  refine sum_congr rfl (fun c _ => ?_)
  rw [card_eq_sum_ones, sum_filter]

theorem totalOnes_transposeMatrix {n : ℕ} (M : BinaryMatrix n) :
    totalOnes (transposeMatrix M) = totalOnes M := by
  rw [← sum_rowDeg_eq_totalOnes (transposeMatrix M)]
  simp only [rowDeg_transposeMatrix]
  exact sum_colDeg_eq_totalOnes M

/-- Ordered distinct pairs of elements of a finset `S`. -/
def offDiagPairs {α : Type*} [DecidableEq α] (S : Finset α) : Finset (α × α) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2)

theorem card_offDiagPairs {α : Type*} [DecidableEq α] (S : Finset α) :
    (offDiagPairs S).card = S.card * (S.card - 1) := by
  unfold offDiagPairs
  have hpart :
      ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card +
      ((S ×ˢ S).filter (fun p => ¬p.1 ≠ p.2)).card = (S ×ˢ S).card :=
    card_filter_add_card_filter_not (fun p : α × α => p.1 ≠ p.2)
  have hdiag : ((S ×ˢ S).filter (fun p => ¬p.1 ≠ p.2)) = S.image (fun x => (x, x)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, not_not, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩
      exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨hx, hx⟩, rfl⟩
  have hinj : Set.InjOn (fun x : α => (x, x)) (S : Set α) := by
    intro x _ y _ hxy
    exact (Prod.mk.inj hxy).1
  rw [hdiag, card_image_of_injOn hinj, card_product] at hpart
  rcases hS : S.card with _ | m
  · rw [hS] at hpart
    omega
  · rw [hS] at hpart
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

/-- **Universal Submatrix Ordered-Pair Capacity**: in any rectangle-free matrix `M`, for any
row subset `R` and column subset `C`, the sum of `d'(c) * (d'(c) - 1)` over `c ∈ C` (where
`d'(c)` is the degree of column `c` restricted to `R`) is at most `|R| * (|R| - 1)`. -/
theorem submatrix_ordered_pair_bound {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (R C : Finset (Fin n)) :
    ∑ c ∈ C, restrictedColDeg M R c * (restrictedColDeg M R c - 1) ≤
      R.card * (R.card - 1) := by
  have hdisj : (C : Set (Fin n)).PairwiseDisjoint
      (fun c => offDiagPairs (restrictedColSupport M R c)) := by
    intro cA _ cB _ hcne
    rw [Function.onFun, disjoint_left]
    intro ⟨rA, rB⟩ hA hB
    simp only [offDiagPairs, mem_filter, mem_product, restrictedColSupport] at hA hB
    exact hM rA rB hA.2 cA cB hcne ⟨hA.1.1.2, hB.1.1.2, hA.1.2.2, hB.1.2.2⟩
  have hsub : C.biUnion (fun c => offDiagPairs (restrictedColSupport M R c)) ⊆ offDiagPairs R := by
    intro ⟨rA, rB⟩ hp
    rw [mem_biUnion] at hp
    rcases hp with ⟨c, _, hpc⟩
    simp only [offDiagPairs, mem_filter, mem_product, restrictedColSupport] at hpc ⊢
    exact ⟨⟨hpc.1.1.1, hpc.1.2.1⟩, hpc.2⟩
  calc
    ∑ c ∈ C, restrictedColDeg M R c * (restrictedColDeg M R c - 1)
        = ∑ c ∈ C, (offDiagPairs (restrictedColSupport M R c)).card := by
            refine sum_congr rfl (fun c _ => ?_)
            rw [card_offDiagPairs, restrictedColDeg]
    _ = (C.biUnion (fun c => offDiagPairs (restrictedColSupport M R c))).card :=
          (card_biUnion hdisj).symm
    _ ≤ (offDiagPairs R).card := card_le_card hsub
    _ = R.card * (R.card - 1) := card_offDiagPairs R

theorem col_ordered_pair_bound {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M) :
    ∑ c : Fin n, colDeg M c * (colDeg M c - 1) ≤ n * (n - 1) := by
  have h := submatrix_ordered_pair_bound hM univ univ
  have heq : ∀ c : Fin n, restrictedColDeg M univ c = colDeg M c := by
    intro c
    simp [restrictedColDeg, restrictedColSupport, colDeg, colSupport]
  simpa [heq] using h

theorem row_ordered_pair_bound {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M) :
    ∑ r : Fin n, rowDeg M r * (rowDeg M r - 1) ≤ n * (n - 1) := by
  have h := col_ordered_pair_bound (transposeMatrix_rectangleFree hM)
  simpa [colDeg_transposeMatrix] using h

/-- **Discrete Tangent Inequality (Division-Free Form)**: for all `d, p : ℕ`,
`2 * p * d ≤ d * (d - 1) + p * (p + 1)`. -/
theorem two_mul_tangent_le (d p : ℕ) :
    2 * p * d ≤ d * (d - 1) + p * (p + 1) := by
  rcases d with _ | d'
  · omega
  · simp only [Nat.add_sub_cancel]
    have hsq : (0 : ℤ) ≤ ((d' + 1 : ℤ) - (p : ℤ)) * ((d' + 1 : ℤ) - (p : ℤ) - 1) := by
      rcases le_or_gt ((d' + 1 : ℤ) - (p : ℤ)) 0 with hle | hgt
      · have hneg : (d' + 1 : ℤ) - (p : ℤ) - 1 ≤ 0 := by omega
        exact mul_nonneg_of_nonpos_of_nonpos hle hneg
      · have hnonneg : (0 : ℤ) ≤ (d' + 1 : ℤ) - (p : ℤ) - 1 := by omega
        exact mul_nonneg (by omega) hnonneg
    have hid : ((d' + 1 : ℤ) * (d' : ℤ) + (p : ℤ) * ((p : ℤ) + 1)) - 2 * (p : ℤ) * (d' + 1 : ℤ) =
        ((d' + 1 : ℤ) - (p : ℤ)) * ((d' + 1 : ℤ) - (p : ℤ) - 1) := by ring
    have hz : 2 * (p : ℤ) * (d' + 1 : ℤ) ≤ (d' + 1 : ℤ) * (d' : ℤ) + (p : ℤ) * ((p : ℤ) + 1) := by
      linarith
    exact_mod_cast hz

/-- **Submatrix Roman Tangent Inequality (Division-Free Form)**: for any rectangle-free matrix `M`,
any row subset `R`, any column subset `C`, and any tangent parameter `p : ℕ`,
`2 * p * submatrixOnes M R C ≤ R.card * (R.card - 1) + p * (p + 1) * C.card`. -/
theorem submatrix_roman_tangent_bound {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (R C : Finset (Fin n)) (p : ℕ) :
    2 * p * submatrixOnes M R C ≤ R.card * (R.card - 1) + p * (p + 1) * C.card := by
  rw [submatrixOnes_eq_sum_restrictedColDeg, mul_sum]
  calc
    ∑ c ∈ C, 2 * p * restrictedColDeg M R c
        ≤ ∑ c ∈ C, (restrictedColDeg M R c * (restrictedColDeg M R c - 1) + p * (p + 1)) :=
          sum_le_sum (fun c _ => two_mul_tangent_le (restrictedColDeg M R c) p)
    _ = (∑ c ∈ C, restrictedColDeg M R c * (restrictedColDeg M R c - 1)) + p * (p + 1) * C.card := by
          simp [sum_add_distrib, mul_comm, mul_left_comm]
    _ ≤ R.card * (R.card - 1) + p * (p + 1) * C.card :=
          Nat.add_le_add_right (submatrix_ordered_pair_bound hM R C) _

theorem submatrixOnes_le_card_mul_card {n : ℕ} (M : BinaryMatrix n) (R C : Finset (Fin n)) :
    submatrixOnes M R C ≤ R.card * C.card := by
  unfold submatrixOnes
  calc
    ((R ×ˢ C).filter (fun p => M p.1 p.2 = true)).card ≤ (R ×ˢ C).card := card_filter_le _ _
    _ = R.card * C.card := card_product R C

/-- **Single-Row Neighborhood Degree-Load Bound**: in any rectangle-free `n × n` matrix `M`, for
every row `r`, the sum of column degrees across `rowSupport M r` is at most
`(n - 1) + rowDeg M r`. -/
theorem row_neighborhood_degree_sum_le {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (r : Fin n) :
    ∑ c ∈ rowSupport M r, colDeg M c ≤ (n - 1) + rowDeg M r := by
  let others : Finset (Fin n) := univ.erase r
  have hothers_card : others.card = n - 1 := by
    simp [others, card_erase_of_mem]
  have hinter_le : ∀ r' ∈ others, ((rowSupport M r).filter (fun c => M r' c = true)).card ≤ 1 := by
    intro r' hr'
    have hrne : r ≠ r' := (mem_erase.mp hr').1.symm
    rw [card_le_one_iff]
    intro cA cB hcA hcB
    by_contra hcne
    simp only [mem_filter, rowSupport] at hcA hcB
    exact hM r r' hrne cA cB hcne ⟨hcA.1.2, hcB.1.2, hcA.2, hcB.2⟩
  have hsum_others :
      ∑ r' ∈ others, ((rowSupport M r).filter (fun c => M r' c = true)).card ≤ n - 1 := by
    calc
      ∑ r' ∈ others, ((rowSupport M r).filter (fun c => M r' c = true)).card
          ≤ ∑ _r' ∈ others, 1 := sum_le_sum hinter_le
      _ = others.card := by simp
      _ = n - 1 := hothers_card
  have hswap :
      ∑ r' ∈ others, ((rowSupport M r).filter (fun c => M r' c = true)).card =
        ∑ c ∈ rowSupport M r, (others.filter (fun r' => M r' c = true)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hcol_split : ∀ c ∈ rowSupport M r,
      (others.filter (fun r' => M r' c = true)).card + 1 = colDeg M c := by
    intro c hc
    have hrc : M r c = true := (mem_filter.mp hc).2
    have hmem : r ∈ colSupport M c := mem_filter.mpr ⟨mem_univ r, hrc⟩
    have her : others.filter (fun r' => M r' c = true) = (colSupport M c).erase r := by
      ext r'
      simp [others, colSupport, and_comm]
    rw [her, card_erase_add_one hmem]
    rfl
  calc
    ∑ c ∈ rowSupport M r, colDeg M c
        = ∑ c ∈ rowSupport M r, ((others.filter (fun r' => M r' c = true)).card + 1) :=
            sum_congr rfl (fun c hc => (hcol_split c hc).symm)
    _ = (∑ c ∈ rowSupport M r, (others.filter (fun r' => M r' c = true)).card) + rowDeg M r := by
          simp [sum_add_distrib, rowDeg]
    _ ≤ (n - 1) + rowDeg M r := by
          rw [← hswap]
          exact Nat.add_le_add_right hsum_others (rowDeg M r)

/-- **Slack Quadratic Degree Exclusion**: if `(d - k) * (d - k - 1)` exceeds the global slack
`n * (n - 1) + k * (k + 1) * n - 2 * k * totalOnes M`, then no row of a rectangle-free matrix `M`
can have degree `d`. -/
theorem rowDeg_ne_of_slack_gt {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (k d : ℕ)
    (hgt : (n : ℤ) * ((n : ℤ) - 1) + (k : ℤ) * ((k : ℤ) + 1) * (n : ℤ) -
        2 * (k : ℤ) * (totalOnes M : ℤ) < ((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) - 1)) :
    ∀ r : Fin n, rowDeg M r ≠ d := by
  intro r hrd
  have hslack_nonneg : ∀ x : ℕ, (0 : ℤ) ≤ ((x : ℤ) - (k : ℤ)) * ((x : ℤ) - (k : ℤ) - 1) := by
    intro x
    have ht := two_mul_tangent_le x k
    rcases x with _ | x'
    · have : (0 : ℤ) ≤ (-(k : ℤ)) * (-(k : ℤ) - 1) := by
        have hring : (-(k : ℤ)) * (-(k : ℤ) - 1) = (k : ℤ) * ((k : ℤ) + 1) := by ring
        rw [hring]
        positivity
      simpa using this
    · simp only [Nat.add_sub_cancel] at ht
      have htz : 2 * (k : ℤ) * ((x' : ℤ) + 1) ≤
          ((x' : ℤ) + 1) * (x' : ℤ) + (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast ht
      have hid : (((x' : ℤ) + 1) - (k : ℤ)) * (((x' : ℤ) + 1) - (k : ℤ) - 1) =
          (((x' : ℤ) + 1) * (x' : ℤ) + (k : ℤ) * ((k : ℤ) + 1)) - 2 * (k : ℤ) * ((x' : ℤ) + 1) := by
        ring
      push_cast
      linarith
  have hterm : ∀ x : ℕ, ((x : ℤ) - (k : ℤ)) * ((x : ℤ) - (k : ℤ) - 1) =
      ((x * (x - 1) : ℕ) : ℤ) + (k : ℤ) * ((k : ℤ) + 1) - 2 * (k : ℤ) * (x : ℤ) := by
    intro x
    rcases x with _ | x'
    · simp; ring
    · simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hsingle :
      ((rowDeg M r : ℤ) - (k : ℤ)) * ((rowDeg M r : ℤ) - (k : ℤ) - 1) ≤
        ∑ r' : Fin n, (((rowDeg M r' : ℤ) - (k : ℤ)) * ((rowDeg M r' : ℤ) - (k : ℤ) - 1)) :=
    single_le_sum (fun r' _ => hslack_nonneg (rowDeg M r')) (mem_univ r)
  have hpair := row_ordered_pair_bound hM
  have hpairz : (∑ r' : Fin n, ((rowDeg M r' * (rowDeg M r' - 1) : ℕ) : ℤ)) ≤
      (n : ℤ) * ((n : ℤ) - 1) := by
    rcases n with _ | n'
    · exact Fin.elim0 r
    · simp only [Nat.add_sub_cancel] at hpair
      have hcast : (∑ r' : Fin (n' + 1), ((rowDeg M r' * (rowDeg M r' - 1) : ℕ) : ℤ)) ≤
          (((n' + 1) * n' : ℕ) : ℤ) := by exact_mod_cast hpair
      have hrhs : (((n' + 1) * n' : ℕ) : ℤ) = ((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1) := by
        push_cast; ring
      rwa [hrhs] at hcast
  have honesz : (∑ r' : Fin n, (rowDeg M r' : ℤ)) = (totalOnes M : ℤ) := by
    have h := sum_rowDeg_eq_totalOnes M
    exact_mod_cast h
  have hmul_ones :
      (∑ r' : Fin n, 2 * (k : ℤ) * (rowDeg M r' : ℤ)) = 2 * (k : ℤ) * (totalOnes M : ℤ) := by
    rw [← mul_sum, honesz]
  have hsum_eq :
      ∑ r' : Fin n, (((rowDeg M r' : ℤ) - (k : ℤ)) * ((rowDeg M r' : ℤ) - (k : ℤ) - 1)) =
        (∑ r' : Fin n, ((rowDeg M r' * (rowDeg M r' - 1) : ℕ) : ℤ)) +
          (k : ℤ) * ((k : ℤ) + 1) * (n : ℤ) - 2 * (k : ℤ) * (totalOnes M : ℤ) := by
    calc
      ∑ r' : Fin n, (((rowDeg M r' : ℤ) - (k : ℤ)) * ((rowDeg M r' : ℤ) - (k : ℤ) - 1))
          = ∑ r' : Fin n, (((rowDeg M r' * (rowDeg M r' - 1) : ℕ) : ℤ) +
              (k : ℤ) * ((k : ℤ) + 1) - 2 * (k : ℤ) * (rowDeg M r' : ℤ)) :=
            sum_congr rfl (fun r' _ => hterm (rowDeg M r'))
      _ = (∑ r' : Fin n, ((rowDeg M r' * (rowDeg M r' - 1) : ℕ) : ℤ)) +
            (∑ _r' : Fin n, (k : ℤ) * ((k : ℤ) + 1)) -
            (∑ r' : Fin n, 2 * (k : ℤ) * (rowDeg M r' : ℤ)) := by
          rw [sum_sub_distrib, sum_add_distrib]
      _ = (∑ r' : Fin n, ((rowDeg M r' * (rowDeg M r' - 1) : ℕ) : ℤ)) +
            (k : ℤ) * ((k : ℤ) + 1) * (n : ℤ) - 2 * (k : ℤ) * (totalOnes M : ℤ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hmul_ones]
          ring
  rw [hrd] at hsingle
  linarith

end TruthMines.ZarankiewiczExtremalBounds
