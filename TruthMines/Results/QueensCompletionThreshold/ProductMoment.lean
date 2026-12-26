module

public import TruthMines.Results.QueensCompletionThreshold.PolyaProductQueens


/-!
# The moment of a Pólya product

The centered maximum is the sum of the distances from the two main diagonals.
Within a block away from a main diagonal the corresponding absolute value is
affine, so its sum scales exactly by the square of the block size. Each main
diagonal meets at most one occupied block. This makes the entire correction
independent of the template whenever both main diagonals are occupied.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.QueensCompletionThreshold

open Finset

private def diff (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - p.1
private def anti (n : ℕ) (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) + p.2 - (n - 1 : ℤ)

private theorem moment_diagonals (n : ℕ) (T : Finset (ℕ × ℕ)) :
    queensLinfMoment n T = ∑ p ∈ T, (|diff p| + |anti n p|) := by
  apply sum_congr rfl
  intro p _
  simp only [diff, anti, abs_eq_max_neg, max_def]
  split_ifs <;> omega

private theorem abs_block_sum (k : ℕ) (d : ℤ) (e : ℕ → ℤ)
    (hbound : ∀ i ∈ range k, -(k : ℤ) ≤ e i ∧ e i ≤ k)
    (hmean : ∑ i ∈ range k, e i = 0) :
    ∑ i ∈ range k, |d * k + e i| =
      (k : ℤ) ^ 2 * |d| + if 0 = d then ∑ i ∈ range k, |e i| else 0 := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have hs : ∀ i ∈ range k, |d * k + e i| = -(d * k + e i) := by
      intro i hi
      apply abs_of_nonpos
      have h := mul_le_mul_of_nonneg_right (show d ≤ -1 by omega)
        (show (0 : ℤ) ≤ k by omega)
      linarith [(hbound i hi).2]
    rw [sum_congr rfl hs, sum_neg_distrib, sum_add_distrib, hmean, sum_const,
      card_range, nsmul_eq_mul, ite_eq_right (by omega), abs_of_neg hd]
    ring
  · simp
  · have hs : ∀ i ∈ range k, |d * k + e i| = d * k + e i := by
      intro i hi
      apply abs_of_nonneg
      have h := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega)
        (show (0 : ℤ) ≤ k by omega)
      linarith [(hbound i hi).1]
    rw [sum_congr rfl hs, sum_add_distrib, hmean, sum_const, card_range,
      nsmul_eq_mul, ite_eq_right (by omega), abs_of_pos hd]
    ring

private def knight (k i : ℕ) : ℕ × ℕ := (i, (2 * i) % k)

private theorem knight_balance (q : ℕ) :
    let k := 6 * q + 1
    (∑ i ∈ range k, diff (knight k i)) = 0 ∧
    (∑ i ∈ range k, anti k (knight k i)) = 0 := by
  intro k
  have hc : ∑ i ∈ range k, (((2 * i) % k : ℕ) : ℤ) = ∑ i ∈ range k, (i : ℤ) := by
    have hi : Set.InjOn (fun i => (2 * i) % k) (↑(range k) : Set ℕ) :=
      fun _ h _ h' he => two_mul_mod_inj (mem_range.mp h) (mem_range.mp h') he
    rw [← sum_image (f := fun i : ℕ => (i : ℤ)) hi, two_mul_mod_image_range q]
  simp only [knight, diff, anti, sum_sub_distrib, sum_add_distrib, hc, sum_const,
    card_range, nsmul_eq_mul]
  constructor <;> linarith [two_mul_sum_range_int k]

private def correction (k : ℕ) (f : ℕ × ℕ → ℤ) : ℤ :=
  ∑ i ∈ range k, |f (knight k i)|

private theorem slice_moment (q n : ℕ) (p : ℕ × ℕ) :
    let k := 6 * q + 1
    (∑ x ∈ polyaBlockSlice k p, (|diff x| + |anti (n*k) x|)) =
      (k : ℤ) ^ 2 * (|diff p| + |anti n p|) +
      (if 0 = diff p then correction k diff else 0) +
      (if 0 = anti n p then correction k (anti k) else 0) := by
  intro k
  have hd : ∀ i ∈ range k, -(k : ℤ) ≤ diff (knight k i) ∧ diff (knight k i) ≤ k := by
    intro i hi
    have hi' := mem_range.mp hi
    have hc : (2 * i) % k < k := two_mul_mod_lt q i
    dsimp only [diff, knight]
    omega
  have ha : ∀ i ∈ range k, -(k : ℤ) ≤ anti k (knight k i) ∧ anti k (knight k i) ≤ k := by
    intro i hi
    have hi' := mem_range.mp hi
    have hc : (2 * i) % k < k := two_mul_mod_lt q i
    dsimp only [anti, knight]
    omega
  unfold polyaBlockSlice
  rw [sum_image (by
    intro i _ j _ he
    have he' : p.1 * k + i = p.1 * k + j := congrArg Prod.fst he
    omega)]
  calc
    _ = ∑ i ∈ range k, (|diff p * k + diff (knight k i)| +
        |anti n p * k + anti k (knight k i)|) := by
      apply sum_congr rfl
      intro i _
      dsimp only [diff, anti, knight]
      push_cast
      congr 2 <;> ring
    _ = _ := by
      rw [sum_add_distrib, abs_block_sum k (diff p) _ hd (knight_balance q).1,
        abs_block_sum k (anti n p) _ ha (knight_balance q).2]
      unfold correction
      ring

private theorem product_moment {n : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : IsPartialQueensConfig n T) (q : ℕ) :
    let k := 6 * q + 1
    queensLinfMoment (n * k) (polyaProductQueens k T) =
      (k : ℤ) ^ 2 * queensLinfMoment n T +
      (if 0 ∈ T.image diff then correction k diff else 0) +
      (if 0 ∈ T.image (anti n) then correction k (anti k) else 0) := by
  intro k
  have hd : Set.InjOn diff (↑T : Set (ℕ × ℕ)) := by
    intro p hp p' hp' he
    by_contra hn
    exact hT.2 p hp p' hp' hn (.inr (.inr (.inl he)))
  have ha : Set.InjOn (anti n) (↑T : Set (ℕ × ℕ)) := by
    intro p hp p' hp' he
    by_contra hn
    unfold anti at he
    exact hT.2 p hp p' hp' hn (.inr (.inr (.inr (by omega))))
  rw [moment_diagonals, moment_diagonals, polyaProductQueens,
    sum_biUnion (pairwiseDisjoint_polyaBlockSlice hT q)]
  rw [sum_congr rfl (fun p _ => slice_moment q n p)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← sum_image (f := fun z => if 0 = z then correction k diff else 0) hd,
    ← sum_image (f := fun z => if 0 = z then correction k (anti k) else 0) ha,
    sum_ite_eq, sum_ite_eq]

-- Read off the universal correction from the already evaluated 13-block product.
private theorem total_correction (q : ℕ) :
    let k := 6 * q + 1
    3 * (correction k diff + correction k (anti k)) = 2 * ((k : ℤ) ^ 2 - 1) := by
  intro k
  have h := three_mul_queensLinfMoment_polya13 q
  have hd : 0 ∈ concentric13Template.image diff :=
    mem_image.mpr ⟨(0, 0), by decide, by decide⟩
  have ha : 0 ∈ concentric13Template.image (anti 13) :=
    mem_image.mpr ⟨(1, 11), by decide, by decide⟩
  have hbase : queensLinfMoment 13 concentric13Template = 106 := by decide
  rw [product_moment isFullQueensConfig_concentric13Template.1 q,
    ite_eq_left hd, ite_eq_left ha, hbase] at h
  dsimp only [k]
  linarith

/-- A uniform moment estimate for every nonattacking template, including partial ones. -/
theorem queensLinfMoment_polyaProduct_le_proof {n : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : IsPartialQueensConfig n T) (q : ℕ) :
    let k := 6 * q + 1
    3 * queensLinfMoment (n * k) (polyaProductQueens k T) ≤
      (3 * queensLinfMoment n T + 2) * (k : ℤ) ^ 2 - 2 := by
  intro k
  have hnonneg (f : ℕ × ℕ → ℤ) : 0 ≤ correction k f :=
    sum_nonneg fun _ _ => abs_nonneg _
  have h := total_correction q
  rw [product_moment hT q]
  split_ifs <;> linarith [hnonneg diff, hnonneg (anti k)]

end TruthMines.Results.QueensCompletionThreshold
