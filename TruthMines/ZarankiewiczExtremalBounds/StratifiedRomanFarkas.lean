import TruthMines.ZarankiewiczExtremalBounds.Defs

set_option autoImplicit false

/-!
# Degree-Stratified Second-Order Submatrix Roman–Farkas Engine

Formalizes the degree-histogram and degree-pair incidence flow system `(rowCount, colCount,
degIncidence)` of a rectangle-free `n × n` binary matrix, proves all division-free conservation
laws, neighborhood degree-load bounds, slack exclusions, and submatrix Roman tangent cuts over
`ℤ`, and proves the pure-kernel soundness theorem `zarankiewicz_upper_of_stratified_farkas`
certifying `z(n; 2) ≤ T - 1` from a verified list of integer Farkas dual certificates across all
split cardinalities `0 ≤ mA ≤ n`.
-/

namespace TruthMines.ZarankiewiczExtremalBounds

open Finset

/-! ## Section 1: Monotone Weight Reduction to Exact Target Weight -/

/-- Flipping a single `true` entry `(p.1, p.2)` of a rectangle-free matrix to `false` preserves
rectangle-freeness and reduces `totalOnes` by `1`. -/
theorem exists_rectangleFree_exact_ones {n : ℕ} :
    ∀ (d : ℕ) {M : BinaryMatrix n} (_hM : RectangleFree M) {T : ℕ}
      (_hT : T ≤ totalOnes M) (_hd : totalOnes M - T = d),
      ∃ M' : BinaryMatrix n, RectangleFree M' ∧ totalOnes M' = T
  | 0, M, hM, T, hT, hd => ⟨M, hM, by omega⟩
  | d + 1, M, hM, T, hT, hd => by
      have hpos : 0 < totalOnes M := by omega
      unfold totalOnes at hpos
      obtain ⟨p₀, hp₀⟩ := card_pos.mp hpos
      have hp₀_true : M p₀.1 p₀.2 = true := (mem_filter.mp hp₀).2
      let M₁ : BinaryMatrix n := fun r c => if (r, c) = p₀ then false else M r c
      have hM₁ : RectangleFree M₁ := by
        intro rA rB hr cA cB hc ⟨hAA, hAB, hBA, hBB⟩
        have imp_true : ∀ r c, M₁ r c = true → M r c = true := by
          intro r c h
          dsimp [M₁] at h
          split_ifs at h with heq
          exact h
        exact hM rA rB hr cA cB hc
          ⟨imp_true _ _ hAA, imp_true _ _ hAB, imp_true _ _ hBA, imp_true _ _ hBB⟩
      have hfilter :
          univ.filter (fun p : Fin n × Fin n => M₁ p.1 p.2 = true) =
            (univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)).erase p₀ := by
        ext p
        simp only [M₁, mem_filter, mem_univ, true_and, mem_erase]
        by_cases hp : p = p₀
        · subst hp
          simp
        · simp [hp]
      have hcard₁ : totalOnes M₁ + 1 = totalOnes M := by
        unfold totalOnes
        rw [hfilter]
        exact card_erase_add_one hp₀
      exact exists_rectangleFree_exact_ones d hM₁ (by omega) (by omega)

/-! ## Section 2: Degree Histograms and Degree-Pair Incidence Flows -/

/-- Number of rows of `M` having degree `i`. -/
def rowCount {n : ℕ} (M : BinaryMatrix n) (i : ℕ) : ℕ :=
  (univ.filter (fun r : Fin n => rowDeg M r = i)).card

/-- Number of columns of `M` having degree `j`. -/
def colCount {n : ℕ} (M : BinaryMatrix n) (j : ℕ) : ℕ :=
  (univ.filter (fun c : Fin n => colDeg M c = j)).card

/-- Number of `true` entries `(r, c)` of `M` with `rowDeg M r = i` and `colDeg M c = j`. -/
def degIncidence {n : ℕ} (M : BinaryMatrix n) (i j : ℕ) : ℕ :=
  (univ.filter (fun p : Fin n × Fin n =>
    M p.1 p.2 = true ∧ rowDeg M p.1 = i ∧ colDeg M p.2 = j)).card

theorem colCount_eq_rowCount_transpose {n : ℕ} (M : BinaryMatrix n) (j : ℕ) :
    colCount M j = rowCount (transposeMatrix M) j := rfl

theorem degIncidence_transpose {n : ℕ} (M : BinaryMatrix n) (i j : ℕ) :
    degIncidence (transposeMatrix M) j i = degIncidence M i j := by
  unfold degIncidence
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨c, r⟩ hp
    rw [mem_filter] at hp ⊢
    rcases hp with ⟨_, hMcr, hrj, hci⟩
    exact ⟨mem_univ _, hMcr, hci, hrj⟩
  · intro ⟨cA, rA⟩ _ ⟨cB, rB⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl
  · intro ⟨r, c⟩ hp
    rw [mem_filter] at hp
    rcases hp with ⟨_, hMrc, hri, hcj⟩
    refine ⟨(c, r), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact ⟨hMrc, hcj, hri⟩

/-- Fiberwise summation over `range K` for any finset `S` whose elements satisfy `f x < K`. -/
theorem sum_range_fiber {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (f : α → ℕ) (g : α → β) (K : ℕ) (hK : ∀ x ∈ S, f x < K) :
    ∑ i ∈ range K, (∑ x ∈ S.filter (fun x => f x = i), g x) = ∑ x ∈ S, g x := by
  apply sum_fiberwise_of_maps_to
  intro x hx
  exact mem_range.mpr (hK x hx)

theorem card_range_fiber {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (K : ℕ) (hK : ∀ x ∈ S, f x < K) :
    ∑ i ∈ range K, (S.filter (fun x => f x = i)).card = S.card := by
  have h := sum_range_fiber S f (fun _ => (1 : ℕ)) K hK
  simpa using h

theorem sum_rowCount_le_split {n : ℕ} (M : BinaryMatrix n) (kr K : ℕ)
    (hK : ∀ r : Fin n, rowDeg M r < K) :
    ∑ i ∈ range K, (if i ≤ kr then rowCount M i else 0) =
      (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card := by
  let S := univ.filter (fun r : Fin n => rowDeg M r ≤ kr)
  rw [← card_range_fiber S (rowDeg M) K (fun r _ => hK r)]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ≤ kr
  · simp only [hi, ↓reduceIte, rowCount]
    congr 1
    ext r
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hi, h⟩, fun h => h.2⟩
  · simp only [hi, ↓reduceIte]
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    intro r hr hEq
    have hle : rowDeg M r ≤ kr := (mem_filter.mp hr).2
    omega

theorem sum_rowCount_gt_split {n : ℕ} (M : BinaryMatrix n) (kr K : ℕ)
    (hK : ∀ r : Fin n, rowDeg M r < K) :
    ∑ i ∈ range K, (if kr < i then rowCount M i else 0) =
      n - (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card := by
  let S := univ.filter (fun r : Fin n => ¬rowDeg M r ≤ kr)
  have hpart : (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card + S.card = n := by
    simpa [S] using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun r : Fin n => rowDeg M r ≤ kr)
  have hS : S.card = n - (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card := by omega
  rw [← hS, ← card_range_fiber S (rowDeg M) K (fun r _ => hK r)]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : kr < i
  · simp only [hi, ↓reduceIte, rowCount]
    congr 1
    ext r
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · simp only [hi, ↓reduceIte]
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    intro r hr hEq
    have hgt : ¬rowDeg M r ≤ kr := (mem_filter.mp hr).2
    omega

theorem sum_colCount_eq {n : ℕ} (M : BinaryMatrix n) (K : ℕ)
    (hK : ∀ c : Fin n, colDeg M c < K) :
    ∑ j ∈ range K, colCount M j = n := by
  simpa [colCount] using card_range_fiber (univ : Finset (Fin n)) (colDeg M) K (fun c _ => hK c)

theorem sum_mul_rowCount_eq_totalOnes {n : ℕ} (M : BinaryMatrix n) (K : ℕ)
    (hK : ∀ r : Fin n, rowDeg M r < K) :
    ∑ i ∈ range K, i * rowCount M i = totalOnes M := by
  rw [← sum_rowDeg_eq_totalOnes M,
      ← sum_range_fiber (univ : Finset (Fin n)) (rowDeg M) (rowDeg M) K (fun r _ => hK r)]
  refine sum_congr rfl (fun i _ => ?_)
  have hconst : ∑ r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), rowDeg M r =
      ∑ _r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), i :=
    sum_congr rfl (fun r hr => (mem_filter.mp hr).2)
  rw [hconst]
  simp [mul_comm, rowCount]

theorem sum_mul_colCount_eq_totalOnes {n : ℕ} (M : BinaryMatrix n) (K : ℕ)
    (hK : ∀ c : Fin n, colDeg M c < K) :
    ∑ j ∈ range K, j * colCount M j = totalOnes M := by
  simpa [colCount_eq_rowCount_transpose, totalOnes_transposeMatrix] using
    sum_mul_rowCount_eq_totalOnes (transposeMatrix M) K hK

theorem sum_pair_rowCount_le {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M) (K : ℕ)
    (hK : ∀ r : Fin n, rowDeg M r < K) :
    ∑ i ∈ range K, i * (i - 1) * rowCount M i ≤ n * (n - 1) := by
  have heq : ∑ i ∈ range K, i * (i - 1) * rowCount M i =
      ∑ r : Fin n, rowDeg M r * (rowDeg M r - 1) := by
    rw [← sum_range_fiber (univ : Finset (Fin n)) (rowDeg M)
      (fun r => rowDeg M r * (rowDeg M r - 1)) K (fun r _ => hK r)]
    refine sum_congr rfl (fun i _ => ?_)
    have hconst : ∑ r ∈ univ.filter (fun r : Fin n => rowDeg M r = i),
        rowDeg M r * (rowDeg M r - 1) =
        ∑ _r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), i * (i - 1) :=
      sum_congr rfl (fun r hr => by rw [(mem_filter.mp hr).2])
    rw [hconst]
    simp [mul_comm, rowCount]
  rw [heq]
  exact row_ordered_pair_bound hM

theorem sum_pair_colCount_le {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M) (K : ℕ)
    (hK : ∀ c : Fin n, colDeg M c < K) :
    ∑ j ∈ range K, j * (j - 1) * colCount M j ≤ n * (n - 1) := by
  simpa [colCount_eq_rowCount_transpose] using
    sum_pair_rowCount_le (transposeMatrix_rectangleFree hM) K hK

theorem sum_degIncidence_row {n : ℕ} (M : BinaryMatrix n) (K : ℕ)
    (hKc : ∀ c : Fin n, colDeg M c < K) (i : ℕ) :
    ∑ j ∈ range K, degIncidence M i j = i * rowCount M i := by
  let S := univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true ∧ rowDeg M p.1 = i)
  have hfib : ∑ j ∈ range K, degIncidence M i j = S.card := by
    rw [← card_range_fiber S (fun p => colDeg M p.2) K (fun p _ => hKc p.2)]
    refine sum_congr rfl (fun j _ => ?_)
    unfold degIncidence
    congr 1
    ext p
    simp [S, and_assoc]
  rw [hfib]
  have hprod : (univ : Finset (Fin n × Fin n)) = (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) := by
    ext p; simp
  have hScard : S.card = ∑ r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), rowDeg M r := by
    dsimp [S]
    rw [hprod, card_eq_sum_ones, sum_filter, sum_product, sum_filter]
    refine sum_congr rfl (fun r _ => ?_)
    by_cases hri : rowDeg M r = i
    · simp only [hri, and_true, ↓reduceIte, ← sum_filter, ← card_eq_sum_ones]
      exact hri
    · simp [hri]
  rw [hScard]
  have hconst : ∑ r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), rowDeg M r =
      ∑ _r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), i :=
    sum_congr rfl (fun r hr => (mem_filter.mp hr).2)
  rw [hconst]
  simp [mul_comm, rowCount]

theorem sum_degIncidence_col {n : ℕ} (M : BinaryMatrix n) (K : ℕ)
    (hKr : ∀ r : Fin n, rowDeg M r < K) (j : ℕ) :
    ∑ i ∈ range K, degIncidence M i j = j * colCount M j := by
  have h := sum_degIncidence_row (transposeMatrix M) K hKr j
  simpa [degIncidence_transpose, colCount_eq_rowCount_transpose] using h

theorem sum_nbhd_degIncidence_row_le {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (K : ℕ) (hKc : ∀ c : Fin n, colDeg M c < K) (i : ℕ) :
    ∑ j ∈ range K, j * degIncidence M i j ≤ ((n - 1) + i) * rowCount M i := by
  let S := univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true ∧ rowDeg M p.1 = i)
  have hfib : ∑ j ∈ range K, j * degIncidence M i j = ∑ p ∈ S, colDeg M p.2 := by
    rw [← sum_range_fiber S (fun p => colDeg M p.2) (fun p => colDeg M p.2) K (fun p _ => hKc p.2)]
    refine sum_congr rfl (fun j _ => ?_)
    have hconst : ∑ p ∈ S.filter (fun p => colDeg M p.2 = j), colDeg M p.2 =
        ∑ _p ∈ S.filter (fun p => colDeg M p.2 = j), j :=
      sum_congr rfl (fun p hp => (mem_filter.mp hp).2)
    have hcard_eq : (S.filter (fun p => colDeg M p.2 = j)).card = degIncidence M i j := by
      unfold degIncidence
      congr 1
      ext p
      simp [S, and_assoc]
    rw [hconst, sum_const, hcard_eq]
    simp [mul_comm]
  rw [hfib]
  have hprod : (univ : Finset (Fin n × Fin n)) = (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) := by
    ext p; simp
  have hsplit : ∑ p ∈ S, colDeg M p.2 =
      ∑ r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), ∑ c ∈ rowSupport M r, colDeg M c := by
    dsimp [S]
    rw [hprod, sum_filter, sum_product, sum_filter]
    refine sum_congr rfl (fun r _ => ?_)
    by_cases hri : rowDeg M r = i
    · simp [hri, rowSupport, sum_filter]
    · simp [hri]
  rw [hsplit]
  calc
    ∑ r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), ∑ c ∈ rowSupport M r, colDeg M c
        ≤ ∑ _r ∈ univ.filter (fun r : Fin n => rowDeg M r = i), ((n - 1) + i) := by
          refine sum_le_sum (fun r hr => ?_)
          have hri : rowDeg M r = i := (mem_filter.mp hr).2
          simpa [hri] using row_neighborhood_degree_sum_le hM r
    _ = ((n - 1) + i) * rowCount M i := by
          simp [mul_comm, rowCount]

theorem sum_nbhd_degIncidence_col_le {n : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (K : ℕ) (hKr : ∀ r : Fin n, rowDeg M r < K) (j : ℕ) :
    ∑ i ∈ range K, i * degIncidence M i j ≤ ((n - 1) + j) * colCount M j := by
  have h := sum_nbhd_degIncidence_row_le (transposeMatrix_rectangleFree hM) K hKr j
  simpa [degIncidence_transpose, colCount_eq_rowCount_transpose] using h

/-! ## Section 3: Slack Exclusions and Submatrix Degree-Class Sums -/

/-- Boolean check that degree `d` is excluded at `(n, T)` by the tangent-`5`, tangent-`6`, or
tangent-`7` quadratic slack bound. -/
def isSlackExcludedDeg (n T d : ℕ) : Bool :=
  let nz : ℤ := (n : ℤ)
  let Tz : ℤ := (T : ℤ)
  let dz : ℤ := (d : ℤ)
  let sFive : ℤ := nz * (nz - 1) + 30 * nz - 10 * Tz
  let sSix  : ℤ := nz * (nz - 1) + 42 * nz - 12 * Tz
  let sSev  : ℤ := nz * (nz - 1) + 56 * nz - 14 * Tz
  decide (sFive < (dz - 5) * (dz - 6)) ||
    decide (sSix < (dz - 6) * (dz - 7)) ||
    decide (sSev < (dz - 7) * (dz - 8))

theorem rowDeg_ne_of_isSlackExcludedDeg {n T d : ℕ} {M : BinaryMatrix n}
    (hM : RectangleFree M) (hT : totalOnes M = T) (hex : isSlackExcludedDeg n T d = true) :
    ∀ r : Fin n, rowDeg M r ≠ d := by
  unfold isSlackExcludedDeg at hex
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hex
  rcases hex with (h5 | h6) | h7
  · apply rowDeg_ne_of_slack_gt hM 5 d
    rw [hT]; norm_num; linarith
  · apply rowDeg_ne_of_slack_gt hM 6 d
    rw [hT]; norm_num; linarith
  · apply rowDeg_ne_of_slack_gt hM 7 d
    rw [hT]; norm_num; linarith

theorem rowCount_eq_zero_of_isSlackExcludedDeg {n T d : ℕ} {M : BinaryMatrix n}
    (hM : RectangleFree M) (hT : totalOnes M = T) (hex : isSlackExcludedDeg n T d = true) :
    rowCount M d = 0 := by
  unfold rowCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro r _
  exact rowDeg_ne_of_isSlackExcludedDeg hM hT hex r

theorem colCount_eq_zero_of_isSlackExcludedDeg {n T d : ℕ} {M : BinaryMatrix n}
    (hM : RectangleFree M) (hT : totalOnes M = T) (hex : isSlackExcludedDeg n T d = true) :
    colCount M d = 0 := by
  rw [colCount_eq_rowCount_transpose]
  exact rowCount_eq_zero_of_isSlackExcludedDeg (transposeMatrix_rectangleFree hM)
    (by rw [totalOnes_transposeMatrix, hT]) hex

/-- Verifies that every degree `d ∈ [K, n]` is slack-excluded, guaranteeing `rowDeg M r < K` and
`colDeg M c < K` for every row and column. -/
def checkDegreeCapLoop (n T : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, d => isSlackExcludedDeg n T d && checkDegreeCapLoop n T steps (d + 1)

def checkDegreeCap (n T K : ℕ) : Bool :=
  checkDegreeCapLoop n T (n + 1 - K) K

theorem checkDegreeCapLoop_sound {n T : ℕ} :
    ∀ (steps start d : ℕ), checkDegreeCapLoop n T steps start = true →
      start ≤ d → d < start + steps → isSlackExcludedDeg n T d = true
  | 0, _, _, _, hlo, hhi => by omega
  | steps + 1, start, d, hloop, hlo, hhi => by
      simp only [checkDegreeCapLoop, Bool.and_eq_true] at hloop
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact hloop.1
      · exact checkDegreeCapLoop_sound steps (start + 1) d hloop.2 (by omega) (by omega)

theorem rowDeg_lt_of_checkDegreeCap {n T K : ℕ} {M : BinaryMatrix n}
    (hM : RectangleFree M) (hT : totalOnes M = T) (hcap : checkDegreeCap n T K = true) :
    ∀ r : Fin n, rowDeg M r < K := by
  intro r
  by_contra hge
  have hK : K ≤ rowDeg M r := by omega
  have hle : rowDeg M r ≤ n := rowDeg_le M r
  have hex : isSlackExcludedDeg n T (rowDeg M r) = true :=
    checkDegreeCapLoop_sound (n + 1 - K) K (rowDeg M r) hcap hK (by omega)
  exact rowDeg_ne_of_isSlackExcludedDeg hM hT hex r rfl

theorem colDeg_lt_of_checkDegreeCap {n T K : ℕ} {M : BinaryMatrix n}
    (hM : RectangleFree M) (hT : totalOnes M = T) (hcap : checkDegreeCap n T K = true) :
    ∀ c : Fin n, colDeg M c < K := by
  intro c
  exact rowDeg_lt_of_checkDegreeCap (transposeMatrix_rectangleFree hM)
    (by rw [totalOnes_transposeMatrix, hT]) hcap c

/-- Row-block membership predicate for threshold `kr`. -/
def inRowBlock (kr : ℕ) (isUp : Bool) (i : ℕ) : Bool :=
  if isUp then decide (kr < i) else decide (i ≤ kr)

/-- Column-block membership predicate for threshold `cThr`. -/
def inColBlock (isGe : Bool) (cThr j : ℕ) : Bool :=
  if isGe then decide (cThr ≤ j) else decide (j ≤ cThr)

/-- Cardinality of the selected row block when `mA = #{r | rowDeg M r ≤ kr}`. -/
def splitRowCard (n mA : ℕ) (isUp : Bool) : ℕ :=
  if isUp then n - mA else mA

theorem card_filter_inRowBlock {n : ℕ} (M : BinaryMatrix n) (kr : ℕ) (isUp : Bool) :
    (univ.filter (fun r : Fin n => inRowBlock kr isUp (rowDeg M r) = true)).card =
      splitRowCard n (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card isUp := by
  cases isUp
  · simp [inRowBlock, splitRowCard]
  · dsimp [inRowBlock, splitRowCard]
    simp only [decide_eq_true_eq]
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun r : Fin n => rowDeg M r ≤ kr)
    have hnot : univ.filter (fun r : Fin n => kr < rowDeg M r) =
        univ.filter (fun r : Fin n => ¬rowDeg M r ≤ kr) := by
      ext r; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hnot]
    simp only [card_univ, Fintype.card_fin] at hpart
    omega

theorem card_filter_inColBlock {n : ℕ} (M : BinaryMatrix n) (K : ℕ)
    (hKc : ∀ c : Fin n, colDeg M c < K) (isGe : Bool) (cThr : ℕ) :
    (univ.filter (fun c : Fin n => inColBlock isGe cThr (colDeg M c) = true)).card =
      ∑ j ∈ range K, (if inColBlock isGe cThr j = true then colCount M j else 0) := by
  let C := univ.filter (fun c : Fin n => inColBlock isGe cThr (colDeg M c) = true)
  rw [← card_range_fiber C (colDeg M) K (fun c _ => hKc c)]
  refine sum_congr rfl (fun j _ => ?_)
  cases hj : inColBlock isGe cThr j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hEq
    have hmem : inColBlock isGe cThr (colDeg M c) = true := (mem_filter.mp hc).2
    rw [hEq, hj] at hmem
    cases hmem
  · simp only [↓reduceIte, colCount]
    congr 1
    ext c
    simp only [C, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hj, h⟩⟩

theorem submatrixOnes_inBlocks {n : ℕ} (M : BinaryMatrix n) (kr K : ℕ)
    (hKr : ∀ r : Fin n, rowDeg M r < K) (hKc : ∀ c : Fin n, colDeg M c < K)
    (isUp isGe : Bool) (cThr : ℕ) :
    submatrixOnes M
      (univ.filter (fun r : Fin n => inRowBlock kr isUp (rowDeg M r) = true))
      (univ.filter (fun c : Fin n => inColBlock isGe cThr (colDeg M c) = true)) =
    ∑ i ∈ range K, ∑ j ∈ range K,
      (if (inRowBlock kr isUp i && inColBlock isGe cThr j) = true
       then degIncidence M i j else 0) := by
  let R := univ.filter (fun r : Fin n => inRowBlock kr isUp (rowDeg M r) = true)
  let C := univ.filter (fun c : Fin n => inColBlock isGe cThr (colDeg M c) = true)
  let S := (R ×ˢ C).filter (fun p => M p.1 p.2 = true)
  change S.card = _
  rw [← card_range_fiber S (fun p => rowDeg M p.1) K (fun p _ => hKr p.1)]
  refine sum_congr rfl (fun i _ => ?_)
  let Si := S.filter (fun p => rowDeg M p.1 = i)
  change Si.card = _
  rw [← card_range_fiber Si (fun p => colDeg M p.2) K (fun p _ => hKc p.2)]
  refine sum_congr rfl (fun j _ => ?_)
  cases hij : (inRowBlock kr isUp i && inColBlock isGe cThr j)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro ⟨r, c⟩ hrc hcj
    simp only [Si, S, R, C, mem_filter, mem_product, mem_univ, true_and] at hrc
    have hboth : (inRowBlock kr isUp i && inColBlock isGe cThr j) = true := by
      rw [← hrc.2, ← hcj, Bool.and_eq_true]
      exact ⟨hrc.1.1.1, hrc.1.1.2⟩
    rw [hij] at hboth
    cases hboth
  · simp only [↓reduceIte, degIncidence]
    have hij' : inRowBlock kr isUp i = true ∧ inColBlock isGe cThr j = true :=
      Bool.and_eq_true_iff.mp hij
    congr 1
    ext ⟨r, c⟩
    simp only [Si, S, R, C, mem_filter, mem_product, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨_, hMrc⟩, hri⟩, hcj⟩
      exact ⟨hMrc, hri, hcj⟩
    · rintro ⟨hMrc, hri, hcj⟩
      rw [hri, hcj]
      exact ⟨⟨⟨⟨hij'.1, hij'.2⟩, hMrc⟩, rfl⟩, rfl⟩

/-! ## Section 4: Pure-Kernel Stratified Farkas Dual Verifier and Soundness -/

/-- Submatrix Roman or trivial cut term in a dual certificate (`p = 0` denotes the trivial
submatrix bound `|E(R, C)| ≤ |R| |C|`; `p ≥ 1` denotes the division-free Roman tangent
`2 p |E(R, C)| - p (p + 1) |C| ≤ |R| (|R| - 1)`). -/
structure SubCut where
  isUp : Bool
  isGe : Bool
  cThr : ℕ
  p    : ℕ
  w    : ℕ

/-- Integer Farkas dual certificate refuting a single split cardinality `mA`. -/
structure SplitDualCert where
  wMA     : ℤ
  wMAc    : ℤ
  wNcSum  : ℤ
  wNrOnes : ℤ
  wNcOnes : ℤ
  wPairR  : ℕ
  wPairC  : ℕ
  flowR   : List ℤ
  flowC   : List ℤ
  zeroR   : List ℤ
  zeroC   : List ℤ
  nbhdR   : List ℕ
  nbhdC   : List ℕ
  cuts    : List SubCut

/-- Total lookup into a `List ℤ` with default `0`. -/
def listGetInt : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetInt xs k

/-- Total lookup into a `List ℕ` with default `0`. -/
def listGetNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetNat xs k

def cutCoeffNc (n mA : ℕ) (c : SubCut) (j : ℕ) : ℤ :=
  if inColBlock c.isGe c.cThr j then
    if c.p == 0 then -((c.w : ℤ) * (splitRowCard n mA c.isUp : ℤ))
    else -((c.w : ℤ) * ((c.p * (c.p + 1) : ℕ) : ℤ))
  else 0

def cutCoeffE (kr : ℕ) (c : SubCut) (i j : ℕ) : ℤ :=
  if inRowBlock kr c.isUp i && inColBlock c.isGe c.cThr j then
    if c.p == 0 then (c.w : ℤ)
    else (c.w : ℤ) * ((2 * c.p : ℕ) : ℤ)
  else 0

def cutRhs (n mA : ℕ) (c : SubCut) : ℤ :=
  if c.p == 0 then 0
  else
    let ms := splitRowCard n mA c.isUp
    (c.w : ℤ) * ((ms * (ms - 1) : ℕ) : ℤ)

def cutsCoeffNc (n mA : ℕ) : List SubCut → ℕ → ℤ
  | [], _ => 0
  | c :: cs, j => cutCoeffNc n mA c j + cutsCoeffNc n mA cs j

def cutsCoeffE (kr : ℕ) : List SubCut → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | c :: cs, i, j => cutCoeffE kr c i j + cutsCoeffE kr cs i j

def cutsRhs (n mA : ℕ) : List SubCut → ℤ
  | [] => 0
  | c :: cs => cutRhs n mA c + cutsRhs n mA cs

def certCoeffNr (n kr : ℕ) (sc : SplitDualCert) (i : ℕ) : ℤ :=
  (if i ≤ kr then sc.wMA else sc.wMAc) +
    sc.wNrOnes * (i : ℤ) -
    (listGetInt sc.flowR i) * (i : ℤ) +
    (listGetInt sc.zeroR i) +
    (sc.wPairR : ℤ) * ((i * (i - 1) : ℕ) : ℤ) -
    (listGetNat sc.nbhdR i : ℤ) * (((n - 1) + i : ℕ) : ℤ)

def certCoeffNc (n mA : ℕ) (sc : SplitDualCert) (j : ℕ) : ℤ :=
  sc.wNcSum +
    sc.wNcOnes * (j : ℤ) -
    (listGetInt sc.flowC j) * (j : ℤ) +
    (listGetInt sc.zeroC j) +
    (sc.wPairC : ℤ) * ((j * (j - 1) : ℕ) : ℤ) -
    (listGetNat sc.nbhdC j : ℤ) * (((n - 1) + j : ℕ) : ℤ) +
    cutsCoeffNc n mA sc.cuts j

def certCoeffE (kr : ℕ) (sc : SplitDualCert) (i j : ℕ) : ℤ :=
  listGetInt sc.flowR i +
    listGetInt sc.flowC j +
    (listGetNat sc.nbhdR i : ℤ) * (j : ℤ) +
    (listGetNat sc.nbhdC j : ℤ) * (i : ℤ) +
    cutsCoeffE kr sc.cuts i j

def certRhs (n T mA : ℕ) (sc : SplitDualCert) : ℤ :=
  sc.wMA * (mA : ℤ) +
    sc.wMAc * ((n - mA : ℕ) : ℤ) +
    sc.wNcSum * (n : ℤ) +
    (sc.wNrOnes + sc.wNcOnes) * (T : ℤ) +
    ((sc.wPairR + sc.wPairC : ℕ) : ℤ) * ((n * (n - 1) : ℕ) : ℤ) +
    cutsRhs n mA sc.cuts

/-- Computable kernel verifier for a single split cardinality `mA`. -/
def evalSplitCert (n T kr K mA : ℕ) (sc : SplitDualCert) : Bool :=
  let ks := List.range K
  let zeroValid := ks.all fun d =>
    (if decide (listGetInt sc.zeroR d = 0) then true else isSlackExcludedDeg n T d) &&
    (if decide (listGetInt sc.zeroC d = 0) then true else isSlackExcludedDeg n T d)
  if !zeroValid then false
  else if !(decide (certRhs n T mA sc < 0)) then false
  else
    ks.all (fun i => decide (0 ≤ certCoeffNr n kr sc i)) &&
    ks.all (fun j => decide (0 ≤ certCoeffNc n mA sc j)) &&
    ks.all (fun i => ks.all (fun j => decide (0 ≤ certCoeffE kr sc i j)))

/-- Recursive verifier checking `evalSplitCert` across all split cardinalities `mA = start .. n`. -/
def checkSplitsFrom (n T kr K : ℕ) : ℕ → List SplitDualCert → Bool
  | mA, [] => decide (n < mA)
  | mA, sc :: rest => evalSplitCert n T kr K mA sc && checkSplitsFrom n T kr K (mA + 1) rest

/-- Full pure-kernel certificate checker for `z(n; 2) ≤ T - 1`. -/
def checkAllSplits (n T kr K : ℕ) (certs : List SplitDualCert) : Bool :=
  decide (1 ≤ T) && checkDegreeCap n T K && checkSplitsFrom n T kr K 0 certs

theorem single_subCut_ineq {n kr K : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (hKr : ∀ r : Fin n, rowDeg M r < K) (hKc : ∀ c : Fin n, colDeg M c < K)
    (c : SubCut) :
    let mA := (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card
    (∑ j ∈ range K, cutCoeffNc n mA c j * (colCount M j : ℤ)) +
      (∑ i ∈ range K, ∑ j ∈ range K, cutCoeffE kr c i j * (degIncidence M i j : ℤ)) ≤
      cutRhs n mA c := by
  intro mA
  let R := univ.filter (fun r : Fin n => inRowBlock kr c.isUp (rowDeg M r) = true)
  let C := univ.filter (fun col : Fin n => inColBlock c.isGe c.cThr (colDeg M col) = true)
  have hR : R.card = splitRowCard n mA c.isUp := card_filter_inRowBlock M kr c.isUp
  have hC : (C.card : ℤ) =
      ∑ j ∈ range K, (if inColBlock c.isGe c.cThr j = true then (colCount M j : ℤ) else 0) := by
    have hnat := card_filter_inColBlock M K hKc c.isGe c.cThr
    have hcast : (C.card : ℤ) =
        ((∑ j ∈ range K, if inColBlock c.isGe c.cThr j = true then colCount M j else 0 : ℕ) : ℤ) :=
      by exact_mod_cast hnat
    rw [hcast, Nat.cast_sum]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hj : inColBlock c.isGe c.cThr j = true <;> simp [hj]
  have hE : (submatrixOnes M R C : ℤ) =
      ∑ i ∈ range K, ∑ j ∈ range K,
        (if (inRowBlock kr c.isUp i && inColBlock c.isGe c.cThr j) = true
         then (degIncidence M i j : ℤ) else 0) := by
    have hnat := submatrixOnes_inBlocks M kr K hKr hKc c.isUp c.isGe c.cThr
    have hcast : (submatrixOnes M R C : ℤ) =
        ((∑ i ∈ range K, ∑ j ∈ range K,
          if (inRowBlock kr c.isUp i && inColBlock c.isGe c.cThr j) = true
          then degIncidence M i j else 0 : ℕ) : ℤ) :=
      by exact_mod_cast hnat
    rw [hcast, Nat.cast_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_sum]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hij : (inRowBlock kr c.isUp i && inColBlock c.isGe c.cThr j) = true <;> simp [hij]
  by_cases hp : c.p = 0
  · have htriv := submatrixOnes_le_card_mul_card M R C
    rw [hR] at htriv
    have htrivz : (submatrixOnes M R C : ℤ) ≤
        (splitRowCard n mA c.isUp : ℤ) * (C.card : ℤ) := by exact_mod_cast htriv
    have hmul : (c.w : ℤ) * (submatrixOnes M R C : ℤ) -
        (c.w : ℤ) * (splitRowCard n mA c.isUp : ℤ) * (C.card : ℤ) ≤ 0 := by
      have hw : (0 : ℤ) ≤ (c.w : ℤ) := Nat.cast_nonneg c.w
      have hdiff : (submatrixOnes M R C : ℤ) -
          (splitRowCard n mA c.isUp : ℤ) * (C.card : ℤ) ≤ 0 := by linarith
      have hprod := mul_nonpos_of_nonneg_of_nonpos hw hdiff
      linarith
    have hnc_eq : ∑ j ∈ range K, cutCoeffNc n mA c j * (colCount M j : ℤ) =
        -((c.w : ℤ) * (splitRowCard n mA c.isUp : ℤ) * (C.card : ℤ)) := by
      rw [hC, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      unfold cutCoeffNc
      by_cases hj : inColBlock c.isGe c.cThr j = true <;> simp [hj, hp, mul_assoc]
    have he_eq : ∑ i ∈ range K, ∑ j ∈ range K, cutCoeffE kr c i j * (degIncidence M i j : ℤ) =
        (c.w : ℤ) * (submatrixOnes M R C : ℤ) := by
      rw [hE, mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      unfold cutCoeffE
      by_cases hij : (inRowBlock kr c.isUp i && inColBlock c.isGe c.cThr j) = true <;>
        simp [hij, hp]
    have hrhs_eq : cutRhs n mA c = 0 := by simp [cutRhs, hp]
    rw [hnc_eq, he_eq, hrhs_eq]
    linarith
  · have hrom := submatrix_roman_tangent_bound hM R C c.p
    rw [hR] at hrom
    have hromz : ((2 * c.p : ℕ) : ℤ) * (submatrixOnes M R C : ℤ) ≤
        ((splitRowCard n mA c.isUp * (splitRowCard n mA c.isUp - 1) : ℕ) : ℤ) +
          ((c.p * (c.p + 1) : ℕ) : ℤ) * (C.card : ℤ) := by
      have hc1 : (((2 * c.p) * submatrixOnes M R C : ℕ) : ℤ) ≤
          ((splitRowCard n mA c.isUp * (splitRowCard n mA c.isUp - 1) +
            c.p * (c.p + 1) * C.card : ℕ) : ℤ) := by exact_mod_cast hrom
      simpa [Nat.cast_add, Nat.cast_mul, mul_assoc] using hc1
    have hmul : (c.w : ℤ) * (((2 * c.p : ℕ) : ℤ) * (submatrixOnes M R C : ℤ) -
        ((c.p * (c.p + 1) : ℕ) : ℤ) * (C.card : ℤ)) ≤
        (c.w : ℤ) * ((splitRowCard n mA c.isUp * (splitRowCard n mA c.isUp - 1) : ℕ) : ℤ) := by
      have hw : (0 : ℤ) ≤ (c.w : ℤ) := Nat.cast_nonneg c.w
      exact mul_le_mul_of_nonneg_left (by linarith) hw
    have hnc_eq : ∑ j ∈ range K, cutCoeffNc n mA c j * (colCount M j : ℤ) =
        -((c.w : ℤ) * ((c.p * (c.p + 1) : ℕ) : ℤ) * (C.card : ℤ)) := by
      rw [hC, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      unfold cutCoeffNc
      by_cases hj : inColBlock c.isGe c.cThr j = true <;> simp [hj, hp, mul_assoc]
    have he_eq : ∑ i ∈ range K, ∑ j ∈ range K, cutCoeffE kr c i j * (degIncidence M i j : ℤ) =
        (c.w : ℤ) * ((2 * c.p : ℕ) : ℤ) * (submatrixOnes M R C : ℤ) := by
      rw [hE, mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      unfold cutCoeffE
      by_cases hij : (inRowBlock kr c.isUp i && inColBlock c.isGe c.cThr j) = true <;>
        simp [hij, hp, mul_assoc]
    have hrhs_eq : cutRhs n mA c =
        (c.w : ℤ) * ((splitRowCard n mA c.isUp * (splitRowCard n mA c.isUp - 1) : ℕ) : ℤ) := by
      simp [cutRhs, hp]
    rw [hnc_eq, he_eq, hrhs_eq]
    linarith

theorem list_subCuts_ineq {n kr K : ℕ} {M : BinaryMatrix n} (hM : RectangleFree M)
    (hKr : ∀ r : Fin n, rowDeg M r < K) (hKc : ∀ c : Fin n, colDeg M c < K) :
    ∀ (cs : List SubCut),
      let mA := (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card
      (∑ j ∈ range K, cutsCoeffNc n mA cs j * (colCount M j : ℤ)) +
        (∑ i ∈ range K, ∑ j ∈ range K, cutsCoeffE kr cs i j * (degIncidence M i j : ℤ)) ≤
        cutsRhs n mA cs
  | [] => by simp [cutsCoeffNc, cutsCoeffE, cutsRhs]
  | c :: cs => by
      intro mA
      have hhead := single_subCut_ineq (kr := kr) hM hKr hKc c
      have htail := list_subCuts_ineq (kr := kr) hM hKr hKc cs
      dsimp only at hhead htail
      have hnc : ∑ j ∈ range K, cutsCoeffNc n mA (c :: cs) j * (colCount M j : ℤ) =
          (∑ j ∈ range K, cutCoeffNc n mA c j * (colCount M j : ℤ)) +
            (∑ j ∈ range K, cutsCoeffNc n mA cs j * (colCount M j : ℤ)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        simp [cutsCoeffNc, add_mul]
      have he : ∑ i ∈ range K, ∑ j ∈ range K, cutsCoeffE kr (c :: cs) i j * (degIncidence M i j : ℤ) =
          (∑ i ∈ range K, ∑ j ∈ range K, cutCoeffE kr c i j * (degIncidence M i j : ℤ)) +
            (∑ i ∈ range K, ∑ j ∈ range K, cutsCoeffE kr cs i j * (degIncidence M i j : ℤ)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun i _ => ?_)
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        simp [cutsCoeffE, add_mul]
      rw [hnc, he]
      dsimp [cutsRhs]
      linarith

theorem evalSplitCert_refutes {n T kr K : ℕ} {M : BinaryMatrix n}
    (hM : RectangleFree M) (hT : totalOnes M = T)
    (hKr : ∀ r : Fin n, rowDeg M r < K) (hKc : ∀ c : Fin n, colDeg M c < K)
    (sc : SplitDualCert)
    (heval : evalSplitCert n T kr K (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card sc = true) :
    False := by
  set mA := (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card
  unfold evalSplitCert at heval
  dsimp only at heval
  by_cases hzero : ((List.range K).all fun d =>
      (if decide (listGetInt sc.zeroR d = 0) then true else isSlackExcludedDeg n T d) &&
      (if decide (listGetInt sc.zeroC d = 0) then true else isSlackExcludedDeg n T d)) = true
  · simp only [hzero, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hrhs : decide (certRhs n T mA sc < 0) = true
    · simp only [hrhs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at heval
      rcases heval with ⟨⟨hnr_pos, hnc_pos⟩, he_pos⟩
      have hrhs_lt : certRhs n T mA sc < 0 := of_decide_eq_true hrhs
      have hnr_ge : ∀ i ∈ range K, 0 ≤ certCoeffNr n kr sc i := by
        intro i hi
        have hmem : i ∈ List.range K := List.mem_range.mpr (mem_range.mp hi)
        exact of_decide_eq_true (List.all_eq_true.mp hnr_pos i hmem)
      have hnc_ge : ∀ j ∈ range K, 0 ≤ certCoeffNc n mA sc j := by
        intro j hj
        have hmem : j ∈ List.range K := List.mem_range.mpr (mem_range.mp hj)
        exact of_decide_eq_true (List.all_eq_true.mp hnc_pos j hmem)
      have he_ge : ∀ i ∈ range K, ∀ j ∈ range K, 0 ≤ certCoeffE kr sc i j := by
        intro i hi j hj
        have hmi : i ∈ List.range K := List.mem_range.mpr (mem_range.mp hi)
        have hmj : j ∈ List.range K := List.mem_range.mpr (mem_range.mp hj)
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp he_pos i hmi) j hmj)
      have hlhs_nonneg :
          0 ≤ (∑ i ∈ range K, certCoeffNr n kr sc i * (rowCount M i : ℤ)) +
              (∑ j ∈ range K, certCoeffNc n mA sc j * (colCount M j : ℤ)) +
              (∑ i ∈ range K, ∑ j ∈ range K, certCoeffE kr sc i j * (degIncidence M i j : ℤ)) := by
        have h1 : 0 ≤ ∑ i ∈ range K, certCoeffNr n kr sc i * (rowCount M i : ℤ) :=
          sum_nonneg (fun i hi => mul_nonneg (hnr_ge i hi) (Nat.cast_nonneg _))
        have h2 : 0 ≤ ∑ j ∈ range K, certCoeffNc n mA sc j * (colCount M j : ℤ) :=
          sum_nonneg (fun j hj => mul_nonneg (hnc_ge j hj) (Nat.cast_nonneg _))
        have h3 : 0 ≤ ∑ i ∈ range K, ∑ j ∈ range K, certCoeffE kr sc i j * (degIncidence M i j : ℤ) :=
          sum_nonneg (fun i hi => sum_nonneg (fun j hj => mul_nonneg (he_ge i hi j hj) (Nat.cast_nonneg _)))
        linarith
      -- Establish the individual primal equalities and bounds over ℤ:
      have hmA_eq : ∑ i ∈ range K, (if i ≤ kr then sc.wMA else sc.wMAc) * (rowCount M i : ℤ) =
          sc.wMA * (mA : ℤ) + sc.wMAc * ((n - mA : ℕ) : ℤ) := by
        have hsplit : ∀ i : ℕ, (if i ≤ kr then sc.wMA else sc.wMAc) * (rowCount M i : ℤ) =
            sc.wMA * ((if i ≤ kr then rowCount M i else 0 : ℕ) : ℤ) +
              sc.wMAc * ((if kr < i then rowCount M i else 0 : ℕ) : ℤ) := by
          intro i
          by_cases hi : i ≤ kr
          · have hnot : ¬kr < i := by omega
            simp [hi, hnot]
          · have hgt : kr < i := by omega
            simp [hi, hgt]
        simp_rw [hsplit, sum_add_distrib, ← mul_sum, ← Nat.cast_sum,
          sum_rowCount_le_split M kr K hKr, sum_rowCount_gt_split M kr K hKr]
        rfl
      have hnc_sum_eq : ∑ j ∈ range K, sc.wNcSum * (colCount M j : ℤ) = sc.wNcSum * (n : ℤ) := by
        rw [← mul_sum, ← Nat.cast_sum, sum_colCount_eq M K hKc]
      have hnr_ones_eq : ∑ i ∈ range K, (sc.wNrOnes * (i : ℤ)) * (rowCount M i : ℤ) =
          sc.wNrOnes * (T : ℤ) := by
        have h := sum_mul_rowCount_eq_totalOnes M K hKr
        rw [hT] at h
        calc
          ∑ i ∈ range K, (sc.wNrOnes * (i : ℤ)) * (rowCount M i : ℤ)
              = sc.wNrOnes * ∑ i ∈ range K, ((i * rowCount M i : ℕ) : ℤ) := by
                  rw [mul_sum]; refine sum_congr rfl (fun i _ => by push_cast; ring)
          _ = sc.wNrOnes * (T : ℤ) := by rw [← Nat.cast_sum, h]
      have hnc_ones_eq : ∑ j ∈ range K, (sc.wNcOnes * (j : ℤ)) * (colCount M j : ℤ) =
          sc.wNcOnes * (T : ℤ) := by
        have h := sum_mul_colCount_eq_totalOnes M K hKc
        rw [hT] at h
        calc
          ∑ j ∈ range K, (sc.wNcOnes * (j : ℤ)) * (colCount M j : ℤ)
              = sc.wNcOnes * ∑ j ∈ range K, ((j * colCount M j : ℕ) : ℤ) := by
                  rw [mul_sum]; refine sum_congr rfl (fun j _ => by push_cast; ring)
          _ = sc.wNcOnes * (T : ℤ) := by rw [← Nat.cast_sum, h]
      have hzero_r_eq : ∑ i ∈ range K, listGetInt sc.zeroR i * (rowCount M i : ℤ) = 0 := by
        refine sum_eq_zero (fun i hi => ?_)
        by_cases hz : listGetInt sc.zeroR i = 0
        · simp [hz]
        · have hmem : i ∈ List.range K := List.mem_range.mpr (mem_range.mp hi)
          have hchk := List.all_eq_true.mp hzero i hmem
          simp only [Bool.and_eq_true] at hchk
          have hdec : decide (listGetInt sc.zeroR i = 0) = false := decide_eq_false hz
          rw [hdec] at hchk
          have hex : isSlackExcludedDeg n T i = true := hchk.1
          rw [rowCount_eq_zero_of_isSlackExcludedDeg hM hT hex]
          simp
      have hzero_c_eq : ∑ j ∈ range K, listGetInt sc.zeroC j * (colCount M j : ℤ) = 0 := by
        refine sum_eq_zero (fun j hj => ?_)
        by_cases hz : listGetInt sc.zeroC j = 0
        · simp [hz]
        · have hmem : j ∈ List.range K := List.mem_range.mpr (mem_range.mp hj)
          have hchk := List.all_eq_true.mp hzero j hmem
          simp only [Bool.and_eq_true] at hchk
          have hdec : decide (listGetInt sc.zeroC j = 0) = false := decide_eq_false hz
          rw [hdec] at hchk
          have hex : isSlackExcludedDeg n T j = true := hchk.2
          rw [colCount_eq_zero_of_isSlackExcludedDeg hM hT hex]
          simp
      have hflow_r_eq :
          ∑ i ∈ range K, (∑ j ∈ range K, listGetInt sc.flowR i * (degIncidence M i j : ℤ)) -
            ∑ i ∈ range K, (listGetInt sc.flowR i * (i : ℤ)) * (rowCount M i : ℤ) = 0 := by
        rw [← sum_sub_distrib]
        refine sum_eq_zero (fun i _ => ?_)
        rw [← mul_sum, ← Nat.cast_sum, sum_degIncidence_row M K hKc i]
        push_cast; ring
      have hflow_c_eq :
          ∑ i ∈ range K, (∑ j ∈ range K, listGetInt sc.flowC j * (degIncidence M i j : ℤ)) -
            ∑ j ∈ range K, (listGetInt sc.flowC j * (j : ℤ)) * (colCount M j : ℤ) = 0 := by
        rw [sum_comm, ← sum_sub_distrib]
        refine sum_eq_zero (fun j _ => ?_)
        rw [← mul_sum, ← Nat.cast_sum, sum_degIncidence_col M K hKr j]
        push_cast; ring
      have hpair_r_le :
          ∑ i ∈ range K, ((sc.wPairR : ℤ) * ((i * (i - 1) : ℕ) : ℤ)) * (rowCount M i : ℤ) ≤
            (sc.wPairR : ℤ) * ((n * (n - 1) : ℕ) : ℤ) := by
        have hp : ((∑ i ∈ range K, i * (i - 1) * rowCount M i : ℕ) : ℤ) ≤ ((n * (n - 1) : ℕ) : ℤ) :=
          by exact_mod_cast sum_pair_rowCount_le hM K hKr
        have heq : ∑ i ∈ range K, ((sc.wPairR : ℤ) * ((i * (i - 1) : ℕ) : ℤ)) * (rowCount M i : ℤ) =
            (sc.wPairR : ℤ) * ((∑ i ∈ range K, i * (i - 1) * rowCount M i : ℕ) : ℤ) := by
          rw [Nat.cast_sum, mul_sum]
          refine sum_congr rfl (fun i _ => by push_cast; ring)
        rw [heq]
        exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      have hpair_c_le :
          ∑ j ∈ range K, ((sc.wPairC : ℤ) * ((j * (j - 1) : ℕ) : ℤ)) * (colCount M j : ℤ) ≤
            (sc.wPairC : ℤ) * ((n * (n - 1) : ℕ) : ℤ) := by
        have hp : ((∑ j ∈ range K, j * (j - 1) * colCount M j : ℕ) : ℤ) ≤ ((n * (n - 1) : ℕ) : ℤ) :=
          by exact_mod_cast sum_pair_colCount_le hM K hKc
        have heq : ∑ j ∈ range K, ((sc.wPairC : ℤ) * ((j * (j - 1) : ℕ) : ℤ)) * (colCount M j : ℤ) =
            (sc.wPairC : ℤ) * ((∑ j ∈ range K, j * (j - 1) * colCount M j : ℕ) : ℤ) := by
          rw [Nat.cast_sum, mul_sum]
          refine sum_congr rfl (fun j _ => by push_cast; ring)
        rw [heq]
        exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      have hnbhd_r_le :
          ∑ i ∈ range K, (∑ j ∈ range K, ((listGetNat sc.nbhdR i : ℤ) * (j : ℤ)) * (degIncidence M i j : ℤ)) -
            ∑ i ∈ range K, ((listGetNat sc.nbhdR i : ℤ) * (((n - 1) + i : ℕ) : ℤ)) * (rowCount M i : ℤ) ≤ 0 := by
        rw [← sum_sub_distrib]
        refine sum_nonpos (fun i _ => ?_)
        have hnb : ((∑ j ∈ range K, j * degIncidence M i j : ℕ) : ℤ) ≤
            ((((n - 1) + i) * rowCount M i : ℕ) : ℤ) :=
          by exact_mod_cast sum_nbhd_degIncidence_row_le hM K hKc i
        have hrew : (∑ j ∈ range K, ((listGetNat sc.nbhdR i : ℤ) * (j : ℤ)) * (degIncidence M i j : ℤ)) -
            ((listGetNat sc.nbhdR i : ℤ) * (((n - 1) + i : ℕ) : ℤ)) * (rowCount M i : ℤ) =
            (listGetNat sc.nbhdR i : ℤ) * (((∑ j ∈ range K, j * degIncidence M i j : ℕ) : ℤ) -
              ((((n - 1) + i) * rowCount M i : ℕ) : ℤ)) := by
          rw [Nat.cast_sum]
          simp only [Nat.cast_mul]
          rw [mul_sub, mul_sum]
          congr 1
          · refine sum_congr rfl (fun j _ => by ring)
          · ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      have hnbhd_c_le :
          ∑ i ∈ range K, (∑ j ∈ range K, ((listGetNat sc.nbhdC j : ℤ) * (i : ℤ)) * (degIncidence M i j : ℤ)) -
            ∑ j ∈ range K, ((listGetNat sc.nbhdC j : ℤ) * (((n - 1) + j : ℕ) : ℤ)) * (colCount M j : ℤ) ≤ 0 := by
        rw [sum_comm, ← sum_sub_distrib]
        refine sum_nonpos (fun j _ => ?_)
        have hnb : ((∑ i ∈ range K, i * degIncidence M i j : ℕ) : ℤ) ≤
            ((((n - 1) + j) * colCount M j : ℕ) : ℤ) :=
          by exact_mod_cast sum_nbhd_degIncidence_col_le hM K hKr j
        have hrew : (∑ i ∈ range K, ((listGetNat sc.nbhdC j : ℤ) * (i : ℤ)) * (degIncidence M i j : ℤ)) -
            ((listGetNat sc.nbhdC j : ℤ) * (((n - 1) + j : ℕ) : ℤ)) * (colCount M j : ℤ) =
            (listGetNat sc.nbhdC j : ℤ) * (((∑ i ∈ range K, i * degIncidence M i j : ℕ) : ℤ) -
              ((((n - 1) + j) * colCount M j : ℕ) : ℤ)) := by
          rw [Nat.cast_sum]
          simp only [Nat.cast_mul]
          rw [mul_sub, mul_sum]
          congr 1
          · refine sum_congr rfl (fun i _ => by ring)
          · ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      have hcuts_le := list_subCuts_ineq (kr := kr) hM hKr hKc sc.cuts
      dsimp only at hcuts_le
      -- Expand the three sums of certCoeffNr, certCoeffNc, certCoeffE:
      have hexp_nr :
          ∑ i ∈ range K, certCoeffNr n kr sc i * (rowCount M i : ℤ) =
            (∑ i ∈ range K, (if i ≤ kr then sc.wMA else sc.wMAc) * (rowCount M i : ℤ)) +
            (∑ i ∈ range K, (sc.wNrOnes * (i : ℤ)) * (rowCount M i : ℤ)) -
            (∑ i ∈ range K, (listGetInt sc.flowR i * (i : ℤ)) * (rowCount M i : ℤ)) +
            (∑ i ∈ range K, listGetInt sc.zeroR i * (rowCount M i : ℤ)) +
            (∑ i ∈ range K, ((sc.wPairR : ℤ) * ((i * (i - 1) : ℕ) : ℤ)) * (rowCount M i : ℤ)) -
            (∑ i ∈ range K, ((listGetNat sc.nbhdR i : ℤ) * (((n - 1) + i : ℕ) : ℤ)) * (rowCount M i : ℤ)) := by
        simp only [certCoeffNr, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
      have hexp_nc :
          ∑ j ∈ range K, certCoeffNc n mA sc j * (colCount M j : ℤ) =
            (∑ j ∈ range K, sc.wNcSum * (colCount M j : ℤ)) +
            (∑ j ∈ range K, (sc.wNcOnes * (j : ℤ)) * (colCount M j : ℤ)) -
            (∑ j ∈ range K, (listGetInt sc.flowC j * (j : ℤ)) * (colCount M j : ℤ)) +
            (∑ j ∈ range K, listGetInt sc.zeroC j * (colCount M j : ℤ)) +
            (∑ j ∈ range K, ((sc.wPairC : ℤ) * ((j * (j - 1) : ℕ) : ℤ)) * (colCount M j : ℤ)) -
            (∑ j ∈ range K, ((listGetNat sc.nbhdC j : ℤ) * (((n - 1) + j : ℕ) : ℤ)) * (colCount M j : ℤ)) +
            (∑ j ∈ range K, cutsCoeffNc n mA sc.cuts j * (colCount M j : ℤ)) := by
        simp only [certCoeffNc, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
      have hexp_e :
          ∑ i ∈ range K, ∑ j ∈ range K, certCoeffE kr sc i j * (degIncidence M i j : ℤ) =
            (∑ i ∈ range K, ∑ j ∈ range K, listGetInt sc.flowR i * (degIncidence M i j : ℤ)) +
            (∑ i ∈ range K, ∑ j ∈ range K, listGetInt sc.flowC j * (degIncidence M i j : ℤ)) +
            (∑ i ∈ range K, ∑ j ∈ range K, ((listGetNat sc.nbhdR i : ℤ) * (j : ℤ)) * (degIncidence M i j : ℤ)) +
            (∑ i ∈ range K, ∑ j ∈ range K, ((listGetNat sc.nbhdC j : ℤ) * (i : ℤ)) * (degIncidence M i j : ℤ)) +
            (∑ i ∈ range K, ∑ j ∈ range K, cutsCoeffE kr sc.cuts i j * (degIncidence M i j : ℤ)) := by
        simp only [certCoeffE, add_mul, sum_add_distrib]
      have hrhs_def : certRhs n T mA sc =
          sc.wMA * (mA : ℤ) + sc.wMAc * ((n - mA : ℕ) : ℤ) + sc.wNcSum * (n : ℤ) +
            (sc.wNrOnes + sc.wNcOnes) * (T : ℤ) +
            ((sc.wPairR : ℤ) + (sc.wPairC : ℤ)) * ((n * (n - 1) : ℕ) : ℤ) +
            cutsRhs n mA sc.cuts := by
        unfold certRhs
        push_cast
        ring
      rw [hexp_nr, hexp_nc, hexp_e] at hlhs_nonneg
      linarith
    · rw [Bool.eq_false_iff.mpr hrhs] at heval
      simp at heval
  · rw [Bool.eq_false_iff.mpr hzero] at heval
    simp at heval

theorem checkSplitsFrom_lookup {n T kr K : ℕ} :
    ∀ (certs : List SplitDualCert) (start mA : ℕ),
      checkSplitsFrom n T kr K start certs = true →
      start ≤ mA → mA ≤ n →
      ∃ sc : SplitDualCert, evalSplitCert n T kr K mA sc = true
  | [], start, mA, hchk, hlo, hhi => by
      simp only [checkSplitsFrom, decide_eq_true_eq] at hchk
      omega
  | sc :: rest, start, mA, hchk, hlo, hhi => by
      simp only [checkSplitsFrom, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact ⟨sc, hchk.1⟩
      · exact checkSplitsFrom_lookup rest (start + 1) mA hchk.2 (by omega) hhi

/-- **Master Soundness Theorem of the Stratified Submatrix Roman–Farkas Engine**:
if `checkAllSplits n T kr K certs = true`, then every rectangle-free `n × n` binary matrix has at
most `T - 1` ones (`ZarankiewiczRectangleFreeUpper n (T - 1)`). -/
theorem zarankiewicz_upper_of_stratified_farkas {n T kr K : ℕ} (certs : List SplitDualCert)
    (hvalid : checkAllSplits n T kr K certs = true) :
    ZarankiewiczRectangleFreeUpper n (T - 1) := by
  unfold checkAllSplits at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨hTpos, hcap⟩, hsplits⟩
  intro M₀ hM₀
  by_contra hgt
  have hge : T ≤ totalOnes M₀ := by omega
  obtain ⟨M, hM, hT⟩ := exists_rectangleFree_exact_ones (totalOnes M₀ - T) hM₀ hge rfl
  have hKr : ∀ r : Fin n, rowDeg M r < K := rowDeg_lt_of_checkDegreeCap hM hT hcap
  have hKc : ∀ c : Fin n, colDeg M c < K := colDeg_lt_of_checkDegreeCap hM hT hcap
  let mA := (univ.filter (fun r : Fin n => rowDeg M r ≤ kr)).card
  have hmA_le : mA ≤ n := by
    simpa [mA] using card_filter_le (univ : Finset (Fin n)) (fun r => rowDeg M r ≤ kr)
  obtain ⟨sc, hsc⟩ := checkSplitsFrom_lookup certs 0 mA hsplits (Nat.zero_le mA) hmA_le
  exact evalSplitCert_refutes hM hT hKr hKc sc hsc

end TruthMines.ZarankiewiczExtremalBounds
