module

public import TruthMines.Results.QueensCompletionThreshold.AsymptoticUpperBound
public import TruthMines.Results.QueensCompletionThreshold.ProductMoment


/-!
# An upper bound for the queens completion threshold from a low-moment template

The normalized moment of the product is at most 6572 / 10443. Using the
slope 33 / 10 line weighting gives qc(n) < (921 / 4349) n + 356 for
n ≥ 4100, hence qc(n) < 0.21178 n for n ≥ 50000000.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.QueensCompletionThreshold

/-- A square in each row, specified in increasing order of the row index. -/
def lowMomentList : List (ℕ × ℕ) :=
  [(0, 3), (1, 56), (2, 52), (3, 49), (4, 9), (5, 0), (6, 53),
   (7, 1), (8, 50), (9, 2), (10, 25), (11, 33), (12, 24), (13, 38),
   (14, 34), (15, 22), (16, 37), (17, 26), (18, 29), (19, 20), (20, 11),
   (21, 17), (22, 19), (23, 47), (24, 41), (25, 43), (26, 14), (27, 46),
   (28, 44), (29, 42), (30, 16), (31, 45), (32, 10), (33, 12), (34, 40),
   (35, 15), (36, 13), (37, 18), (38, 48), (39, 28), (40, 39), (41, 23),
   (42, 27), (43, 35), (44, 31), (45, 21), (46, 36), (47, 30), (48, 32),
   (49, 7), (50, 58), (51, 51), (52, 54), (53, 57), (54, 8), (55, 6),
   (56, 4), (57, 55), (58, 5)]

def lowMomentTemplate := lowMomentList.toFinset

private theorem rows_nodup : (lowMomentList.map Prod.fst).Nodup := by decide

private theorem template_nodup : lowMomentList.Nodup := List.Nodup.of_map _ rows_nodup

theorem lowMomentTemplate_full : IsFullQueensConfig 59 lowMomentTemplate := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hb : ∀ p ∈ lowMomentList, p.1 < 59 ∧ p.2 < 59 := by decide
    simpa only [lowMomentTemplate, List.mem_toFinset] using hb
  · have hc : (lowMomentList.map Prod.snd).Nodup := by decide
    have hd : (lowMomentList.map fun p => (p.2 : ℤ) - p.1).Nodup := by decide
    have ha : (lowMomentList.map fun p => p.1 + p.2).Nodup := by decide
    intro x hx y hy hne h
    have hx' := List.mem_toFinset.mp hx
    have hy' := List.mem_toFinset.mp hy
    apply hne
    rcases h with hr | hcol | hdiff | hsum
    · exact List.inj_on_of_nodup_map rows_nodup hx' hy' hr
    · exact List.inj_on_of_nodup_map hc hx' hy' hcol
    · exact List.inj_on_of_nodup_map hd hx' hy' hdiff
    · exact List.inj_on_of_nodup_map ha hx' hy' hsum
  · exact List.toFinset_card_of_nodup template_nodup

theorem lowMomentTemplate_moment : queensLinfMoment 59 lowMomentTemplate = 2190 := by
  rw [queensLinfMoment, lowMomentTemplate, List.sum_toFinset _ template_nodup]
  decide

theorem lowMomentTemplate_product_bound (q : ℕ) :
    let k := 6 * q + 1
    let m := 59 * k
    10443 * queensLinfMoment m (polyaProductQueens k lowMomentTemplate) ≤
      6572 * (m : ℤ) ^ 2 - 6962 := by
  intro k m
  have h := queensLinfMoment_polyaProduct_le_proof lowMomentTemplate_full.1 q
  rw [lowMomentTemplate_moment] at h
  dsimp only [m, k]
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h]

-- Interpolate the quadratic in m between the lower and upper size constraints.
private theorem lowMoment_gap (D m s M : ℤ) (hD : 10 ≤ D)
    (hs : 2 * s = D + 1 - m)
    (hlo : 921 * D + 2 * 4349 ≤ 4349 * m) (hhi : 10 * m ≤ 3 * D)
    (hmom : 10443 * M ≤ 6572 * m ^ 2 - 6962) :
    2178 * (s ^ 2 + M) + 400 * D ^ 2 + 1088 < 660 * D * (D + m) := by
  have hs' : 4 * s ^ 2 = (D + 1 - m) ^ 2 := by rw [← hs]; ring
  have h : 0 ≤ 4349 * m - (921 * D + 2 * 4349) := by omega
  linarith only [hs', hmom, hD, hhi, sq_nonneg D,
    mul_nonneg h (show 0 ≤ 3 * D - 10 * m by omega),
    mul_nonneg h (show 0 ≤ D by omega)]

private theorem choose_size (n : ℕ) :
    ∃ q : ℕ, let m := 59 * (6 * q + 1)
             921 * n + 4349 * 2 ≤ 4349 * m ∧ 4349 * m < 921 * n + 4349 * 356 := by
  let a := 921 * n + 4349 * 297 - 1
  refine ⟨a / (4349 * 354), ?_⟩
  have he := Nat.mod_add_div a (4349 * 354)
  have hl := Nat.mod_lt a (show 0 < 4349 * 354 by decide)
  omega

/-- Explicit affine bound, including the cost of rounding up to the next product size. -/
theorem queensCompletionThreshold_affine_proof (n : ℕ) (hn : 4100 ≤ n) :
    4349 * queensCompletionThreshold n < 921 * n + 4349 * 356 := by
  obtain ⟨q, hlo, hhi⟩ := choose_size n
  let m := 59 * (6 * q + 1)
  let s := (n - m) / 2
  have hfit : n = 2 * s + m ∨ n = 2 * s + m + 1 := by omega
  have hfull := isFullQueensConfig_polyaProduct_proof lowMomentTemplate_full q
  have hqc : queensCompletionThreshold n < m := by
    refine queensCompletionThreshold_lt_of_central_moment_proof hfull (by omega) hfit (by omega) ?_
    apply lowMoment_gap _ _ _ _ _ _ _ _ (lowMomentTemplate_product_bound q) <;> omega
  omega

/-- The sub-0.21178 bound for both parities of the board size. -/
theorem queensCompletionThreshold_lt_of_lowMomentTemplate_proof (n : ℕ) (hn : 50000000 ≤ n) :
    100000 * queensCompletionThreshold n < 21178 * n := by
  have h := queensCompletionThreshold_affine_proof n (by omega)
  omega

theorem eventually_queensCompletionThreshold_lt_of_lowMomentTemplate_proof :
    ∀ᶠ n : ℕ in Filter.atTop,
      (queensCompletionThreshold n : ℝ) < (21178 / 100000 : ℝ) * n := by
  rw [Filter.eventually_atTop]
  refine ⟨50000000, fun n hn => ?_⟩
  have h : (100000 : ℝ) * queensCompletionThreshold n < (21178 : ℝ) * n := by
    exact_mod_cast queensCompletionThreshold_lt_of_lowMomentTemplate_proof n hn
  linarith

end TruthMines.Results.QueensCompletionThreshold
