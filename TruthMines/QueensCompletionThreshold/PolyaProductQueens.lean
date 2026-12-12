import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.QueensCompletionThreshold.LineWeighting

/-!
# Pólya's Modular-Knight Product for Queens and the Thirteen-Queens `L∞`-Minimizer

This module constructs an infinite family of central `m`-queens configurations achieving an
asymptotic normalized `L∞` moment `κ = 320 / 507 ≈ 0.6311637` (strictly below Glock and Nielsen's
2-segment knight moment `2 / 3 ≈ 0.6666667`, and within `0.0062` of the universal `5 / 8 = 0.625`
barrier proved in `LineWeighting.lean`):

1. **Pólya Lexicographic Product Theorem** (`isFullQueensConfig_polyaProduct`):
   for *any* full `L`-queens configuration `T` and *any* `q : ℕ` (`k = 6 * q + 1`), replacing each
   queen `(A, B) ∈ T` by the modular knight block `{(A * k + r, B * k + (2 * r) % k) : 0 ≤ r < k}`
   yields a valid full `(L * k)`-queens configuration `polyaProductQueens k T`.
2. **Optimal Thirteen-Queens Template** (`concentricThirteenTemplate`):
   the `13`-queens configuration
   `[(0, 0), (1, 11), (2, 8), (3, 6), (4, 3), (5, 9), (6, 2), (7, 4), (8, 10), (9, 7), (10, 5), (11, 12), (12, 1)]`
   attains `queensLinfMoment 13 = 106` (one integer unit above the universal lower bound `105` from
   `five_eighths_linf_moment_lower_bound`).
3. **Exact Polynomial `L∞`-Moment Evaluation** (`queensLinfMoment_polyaThirteen`):
   for every `q : ℕ` (`k = 6 * q + 1`, `m = 13 * k`),
   `queensLinfMoment (13 * k) (polyaProductQueens k concentricThirteenTemplate) = 3840 * q² + 1280 * q + 106`,
   satisfying `3 * queensLinfMoment (13 * k) (...) = 320 * k² - 2`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.QueensCompletionThreshold

/-! ### Piecewise linear characterization of `(2 * r) % (6 * q + 1)` -/

theorem two_mul_mod_six_mul_add_one_of_le {q r : ℕ} (hle : r ≤ 3 * q) :
    (2 * r) % (6 * q + 1) = 2 * r :=
  Nat.mod_eq_of_lt (by omega)

theorem two_mul_mod_six_mul_add_one_of_gt {q r : ℕ} (hgt : 3 * q < r) (hr : r < 6 * q + 1) :
    (2 * r) % (6 * q + 1) = 2 * r - (6 * q + 1) := by
  have hdecomp : 2 * r = (2 * r - (6 * q + 1)) + (6 * q + 1) := by omega
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem two_mul_mod_lt (q r : ℕ) : (2 * r) % (6 * q + 1) < 6 * q + 1 :=
  Nat.mod_lt _ (by omega)

theorem two_mul_mod_inj {q r r' : ℕ} (hr : r < 6 * q + 1) (hr' : r' < 6 * q + 1)
    (heq : (2 * r) % (6 * q + 1) = (2 * r') % (6 * q + 1)) : r = r' := by
  by_cases hle : r ≤ 3 * q <;> by_cases hle' : r' ≤ 3 * q
  · rw [two_mul_mod_six_mul_add_one_of_le hle, two_mul_mod_six_mul_add_one_of_le hle'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_le hle,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_le hle'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at heq
    omega

theorem two_mul_mod_image_range (q : ℕ) :
    (Finset.range (6 * q + 1)).image (fun r => (2 * r) % (6 * q + 1)) =
      Finset.range (6 * q + 1) := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩
    exact Finset.mem_range.mpr (two_mul_mod_lt q r)
  · rw [Finset.card_image_of_injOn]
    intro r hr r' hr' heq
    exact two_mul_mod_inj (Finset.mem_range.mp hr) (Finset.mem_range.mp hr') heq

private theorem mod_sub_self_bounds {q r : ℕ} (hr : r < 6 * q + 1) :
    -(3 * (q : ℤ)) ≤ (((2 * r) % (6 * q + 1) : ℕ) : ℤ) - (r : ℤ) ∧
      (((2 * r) % (6 * q + 1) : ℕ) : ℤ) - (r : ℤ) ≤ 3 * (q : ℤ) := by
  by_cases hle : r ≤ 3 * q
  · rw [two_mul_mod_six_mul_add_one_of_le hle]; omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr]; omega

private theorem mod_sub_self_inj {q r r' : ℕ} (hr : r < 6 * q + 1) (hr' : r' < 6 * q + 1)
    (heq : (((2 * r) % (6 * q + 1) : ℕ) : ℤ) - (r : ℤ) =
      (((2 * r') % (6 * q + 1) : ℕ) : ℤ) - (r' : ℤ)) : r = r' := by
  by_cases hle : r ≤ 3 * q <;> by_cases hle' : r' ≤ 3 * q
  · rw [two_mul_mod_six_mul_add_one_of_le hle, two_mul_mod_six_mul_add_one_of_le hle'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_le hle,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_le hle'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at heq
    omega

private theorem mod_add_self_no_step {q r r' : ℕ} (hr : r < 6 * q + 1) (hr' : r' < 6 * q + 1) :
    r + (2 * r) % (6 * q + 1) ≠ (6 * q + 1) + (r' + (2 * r') % (6 * q + 1)) := by
  intro hu
  by_cases hle : r ≤ 3 * q <;> by_cases hle' : r' ≤ 3 * q
  · rw [two_mul_mod_six_mul_add_one_of_le hle, two_mul_mod_six_mul_add_one_of_le hle'] at hu
    omega
  · rw [two_mul_mod_six_mul_add_one_of_le hle,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at hu
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_le hle'] at hu
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at hu
    omega

private theorem mod_add_self_inj {q r r' : ℕ} (hr : r < 6 * q + 1) (hr' : r' < 6 * q + 1)
    (heq : r + (2 * r) % (6 * q + 1) = r' + (2 * r') % (6 * q + 1)) : r = r' := by
  by_cases hle : r ≤ 3 * q <;> by_cases hle' : r' ≤ 3 * q
  · rw [two_mul_mod_six_mul_add_one_of_le hle, two_mul_mod_six_mul_add_one_of_le hle'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_le hle,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_le hle'] at heq
    omega
  · rw [two_mul_mod_six_mul_add_one_of_gt (by omega) hr,
      two_mul_mod_six_mul_add_one_of_gt (by omega) hr'] at heq
    omega

/-! ### Pólya's Lexicographic Product with Modular Knight Blocks -/

/-- The modular knight block seeded at super-cell `p = (A, B)` of scale `k`. -/
def polyaBlockSlice (k : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).image (fun r => (p.1 * k + r, p.2 * k + (2 * r) % k))

/-- Pólya's lexicographic product `T ⊗ S_k` replacing every queen `(A, B) ∈ T` by a `k × k`
modular knight block `{(A * k + r, B * k + (2 * r) % k) : 0 ≤ r < k}`. -/
def polyaProductQueens (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.biUnion (polyaBlockSlice k)

theorem card_polyaBlockSlice (q : ℕ) (p : ℕ × ℕ) :
    (polyaBlockSlice (6 * q + 1) p).card = 6 * q + 1 := by
  unfold polyaBlockSlice
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro r _ r' _ heq
  have hfst : p.1 * (6 * q + 1) + r = p.1 * (6 * q + 1) + r' := congrArg Prod.fst heq
  omega

private theorem mul_add_unique {k a b r r' : ℕ} (hr : r < k) (hr' : r' < k)
    (heq : a * k + r = b * k + r') : a = b ∧ r = r' := by
  have hk : 0 < k := by omega
  have hdiv : (k * a + r) / k = (k * b + r') / k := by
    have hcomm : k * a + r = k * b + r' := by linarith
    exact congrArg (· / k) hcomm
  rw [Nat.mul_add_div hk, Nat.mul_add_div hk,
      Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr', Nat.add_zero, Nat.add_zero] at hdiv
  subst hdiv
  exact ⟨rfl, by omega⟩

theorem pairwiseDisjoint_polyaBlockSlice {L : ℕ} {T : Finset (ℕ × ℕ)}
    (hpart : IsPartialQueensConfig L T) (q : ℕ) :
    (T : Set (ℕ × ℕ)).PairwiseDisjoint (polyaBlockSlice (6 * q + 1)) := by
  intro p hp p' hp' hne
  change Disjoint (polyaBlockSlice (6 * q + 1) p) (polyaBlockSlice (6 * q + 1) p')
  rw [Finset.disjoint_left]
  intro x hx hx'
  unfold polyaBlockSlice at hx hx'
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  rcases Finset.mem_image.mp hx' with ⟨r', hr', heq⟩
  rw [Finset.mem_range] at hr hr'
  have hfst : p.1 * (6 * q + 1) + r = p'.1 * (6 * q + 1) + r' :=
    (congrArg Prod.fst heq).symm
  have hp_fst : p.1 = p'.1 := (mul_add_unique hr hr' hfst).1
  exact hpart.2 p hp p' hp' hne (Or.inl hp_fst)

/-- **Pólya Lexicographic Product Theorem for Queens**:
For every full `L`-queens configuration `T` and every `q : ℕ` (`k = 6 * q + 1`),
`polyaProductQueens (6 * q + 1) T` is a full `(L * (6 * q + 1))`-queens configuration. -/
theorem isFullQueensConfig_polyaProduct {L : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : IsFullQueensConfig L T) (q : ℕ) :
    IsFullQueensConfig (L * (6 * q + 1)) (polyaProductQueens (6 * q + 1) T) := by
  rcases hT with ⟨hpartT, hcardT⟩
  set k := 6 * q + 1 with hk_def
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    unfold polyaProductQueens polyaBlockSlice at hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, hpT, hxSlice⟩
    rcases Finset.mem_image.mp hxSlice with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    have hp := hpartT.1 p hpT
    have hc : (2 * r) % k < k := two_mul_mod_lt q r
    have hrow_mul : p.1 * k + k ≤ L * k := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hp.1)
    have hcol_mul : p.2 * k + k ≤ L * k := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hp.2)
    change p.1 * k + r < L * k ∧ p.2 * k + (2 * r) % k < L * k
    exact ⟨by linarith, by linarith⟩
  · intro x hx y hy hxy hattack
    unfold polyaProductQueens polyaBlockSlice at hx hy
    rcases Finset.mem_biUnion.mp hx with ⟨p, hpT, hxSlice⟩
    rcases Finset.mem_biUnion.mp hy with ⟨p', hp'T, hySlice⟩
    rcases Finset.mem_image.mp hxSlice with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hySlice with ⟨r', hr', rfl⟩
    rw [Finset.mem_range] at hr hr'
    have hc_lt : (2 * r) % k < k := two_mul_mod_lt q r
    have hc'_lt : (2 * r') % k < k := two_mul_mod_lt q r'
    suffices hsame : p = p' ∧ r = r' by
      rcases hsame with ⟨rfl, rfl⟩
      exact hxy rfl
    rcases hattack with hrow | hcol | hdiag | hanti
    · have hrow' : p.1 * k + r = p'.1 * k + r' := hrow
      rcases mul_add_unique hr hr' hrow' with ⟨hp_fst, hr_eq⟩
      have hpeq : p = p' := by
        by_contra hne
        exact hpartT.2 p hpT p' hp'T hne (Or.inl hp_fst)
      exact ⟨hpeq, hr_eq⟩
    · have hcol' : p.2 * k + (2 * r) % k = p'.2 * k + (2 * r') % k := hcol
      rcases mul_add_unique hc_lt hc'_lt hcol' with ⟨hp_snd, hceq⟩
      have hpeq : p = p' := by
        by_contra hne
        exact hpartT.2 p hpT p' hp'T hne (Or.inr (Or.inl hp_snd))
      exact ⟨hpeq, two_mul_mod_inj hr hr' hceq⟩
    · have hdiag' : ((p.2 * k + (2 * r) % k : ℕ) : ℤ) - ((p.1 * k + r : ℕ) : ℤ) =
          ((p'.2 * k + (2 * r') % k : ℕ) : ℤ) - ((p'.1 * k + r' : ℕ) : ℤ) := hdiag
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hdiag'
      have hd_bound : -(3 * (q : ℤ)) ≤ (((2 * r) % k : ℕ) : ℤ) - (r : ℤ) ∧
          (((2 * r) % k : ℕ) : ℤ) - (r : ℤ) ≤ 3 * (q : ℤ) := mod_sub_self_bounds hr
      have hd'_bound : -(3 * (q : ℤ)) ≤ (((2 * r') % k : ℕ) : ℤ) - (r' : ℤ) ∧
          (((2 * r') % k : ℕ) : ℤ) - (r' : ℤ) ≤ 3 * (q : ℤ) := mod_sub_self_bounds hr'
      have hp_diag : (p.2 : ℤ) - (p.1 : ℤ) = (p'.2 : ℤ) - (p'.1 : ℤ) := by
        let X : ℤ := ((p.2 : ℤ) - (p.1 : ℤ)) - ((p'.2 : ℤ) - (p'.1 : ℤ))
        have hX : X * (k : ℤ) =
            ((((2 * r') % k : ℕ) : ℤ) - (r' : ℤ)) - ((((2 * r) % k : ℕ) : ℤ) - (r : ℤ)) := by
          change (((p.2 : ℤ) - (p.1 : ℤ)) - ((p'.2 : ℤ) - (p'.1 : ℤ))) * (k : ℤ) = _
          linarith
        have hkZ : (k : ℤ) = 6 * (q : ℤ) + 1 := by rw [hk_def]; omega
        by_cases hpos : 1 ≤ X
        · have hmul : (1 : ℤ) * (k : ℤ) ≤ X * (k : ℤ) :=
            Int.mul_le_mul_of_nonneg_right hpos (by linarith)
          linarith
        · by_cases hneg : X ≤ -1
          · have hmul : X * (k : ℤ) ≤ (-1 : ℤ) * (k : ℤ) :=
              Int.mul_le_mul_of_nonneg_right hneg (by linarith)
            linarith
          · have hXzero : X = 0 := by omega
            change ((p.2 : ℤ) - (p.1 : ℤ)) - ((p'.2 : ℤ) - (p'.1 : ℤ)) = 0 at hXzero
            linarith
      have hpeq : p = p' := by
        by_contra hne
        exact hpartT.2 p hpT p' hp'T hne (Or.inr (Or.inr (Or.inl hp_diag)))
      subst hpeq
      have hcr : (((2 * r) % k : ℕ) : ℤ) - (r : ℤ) = (((2 * r') % k : ℕ) : ℤ) - (r' : ℤ) := by
        linarith
      exact ⟨rfl, mod_sub_self_inj hr hr' hcr⟩
    · have hanti' : (p.1 * k + r) + (p.2 * k + (2 * r) % k) =
          (p'.1 * k + r') + (p'.2 * k + (2 * r') % k) := hanti
      have hsum_rearr : (p.1 + p.2) * k + (r + (2 * r) % k) =
          (p'.1 + p'.2) * k + (r' + (2 * r') % k) := by
        linarith
      have hrc_lt : r + (2 * r) % k < 2 * k := by omega
      have hr'c'_lt : r' + (2 * r') % k < 2 * k := by omega
      have hno_up : p'.1 + p'.2 ≠ p.1 + p.2 + 1 := by
        intro hstep
        rw [hstep] at hsum_rearr
        have hexp : (p.1 + p.2 + 1) * k = (p.1 + p.2) * k + k := Nat.succ_mul _ _
        rw [hexp] at hsum_rearr
        have hu : r + (2 * r) % k = k + (r' + (2 * r') % k) := by linarith
        exact mod_add_self_no_step hr hr' hu
      have hno_down : p.1 + p.2 ≠ p'.1 + p'.2 + 1 := by
        intro hstep
        rw [hstep] at hsum_rearr
        have hexp : (p'.1 + p'.2 + 1) * k = (p'.1 + p'.2) * k + k := Nat.succ_mul _ _
        rw [hexp] at hsum_rearr
        have hu : r' + (2 * r') % k = k + (r + (2 * r) % k) := by linarith
        exact mod_add_self_no_step hr' hr hu
      have hp_anti : p.1 + p.2 = p'.1 + p'.2 := by
        by_cases hgt_two : p.1 + p.2 + 2 ≤ p'.1 + p'.2
        · have hmul : (p.1 + p.2 + 2) * k ≤ (p'.1 + p'.2) * k :=
            Nat.mul_le_mul_right k hgt_two
          have hexp : (p.1 + p.2 + 2) * k = (p.1 + p.2) * k + 2 * k := by ring
          rw [hexp] at hmul
          omega
        · by_cases hlt_two : p'.1 + p'.2 + 2 ≤ p.1 + p.2
          · have hmul : (p'.1 + p'.2 + 2) * k ≤ (p.1 + p.2) * k :=
              Nat.mul_le_mul_right k hlt_two
            have hexp : (p'.1 + p'.2 + 2) * k = (p'.1 + p'.2) * k + 2 * k := by ring
            rw [hexp] at hmul
            omega
          · omega
      have hpeq : p = p' := by
        by_contra hne
        exact hpartT.2 p hpT p' hp'T hne (Or.inr (Or.inr (Or.inr hp_anti)))
      subst hpeq
      have hrc_eq : r + (2 * r) % k = r' + (2 * r') % k := by linarith
      exact ⟨rfl, mod_add_self_inj hr hr' hrc_eq⟩
  · unfold polyaProductQueens
    rw [Finset.card_biUnion (pairwiseDisjoint_polyaBlockSlice hpartT q)]
    have hconst : ∑ p ∈ T, (polyaBlockSlice k p).card = ∑ _p ∈ T, k := by
      apply Finset.sum_congr rfl
      intro p _
      exact card_polyaBlockSlice q p
    rw [hconst, Finset.sum_const, hcardT, Nat.nsmul_eq_mul]

/-! ### The Thirteen-Queens `L∞`-Minimizer and Its Exact Blowup Moment -/

/-- Ordered list of the `13` queens in the optimal `13 × 13` template (`queensLinfMoment = 106`). -/
def concentricThirteenList : List (ℕ × ℕ) :=
  [(0, 0), (1, 11), (2, 8), (3, 6), (4, 3), (5, 9), (6, 2),
   (7, 4), (8, 10), (9, 7), (10, 5), (11, 12), (12, 1)]

/-- The optimal `13`-queens template achieving `κ = 106 / 169`. -/
def concentricThirteenTemplate : Finset (ℕ × ℕ) :=
  concentricThirteenList.toFinset

theorem nodup_concentricThirteenList : concentricThirteenList.Nodup := by
  decide

theorem isFullQueensConfig_concentricThirteenTemplate :
    IsFullQueensConfig 13 concentricThirteenTemplate := by
  decide

/-- The centered `L∞` sum contributed by a single super-cell `p = (A, B)` at scale `k = 6 * q + 1`. -/
def thirteenSliceMoment (q : ℕ) (p : ℕ × ℕ) : ℤ :=
  let k := 6 * q + 1
  let m := 13 * k
  ∑ x ∈ polyaBlockSlice k p,
    max |2 * (x.1 : ℤ) - ((m : ℤ) - 1)| |2 * (x.2 : ℤ) - ((m : ℤ) - 1)|

theorem thirteenSliceMoment_eq_sum_range (q : ℕ) (A B : ℕ) :
    thirteenSliceMoment q (A, B) =
      ∑ r ∈ Finset.range (6 * q + 1),
        max |2 * ((A * (6 * q + 1) + r : ℕ) : ℤ) - (((13 * (6 * q + 1) : ℕ) : ℤ) - 1)|
            |2 * ((B * (6 * q + 1) + (2 * r) % (6 * q + 1) : ℕ) : ℤ) -
              (((13 * (6 * q + 1) : ℕ) : ℤ) - 1)| := by
  unfold thirteenSliceMoment polyaBlockSlice
  exact Finset.sum_image (fun r _ r' _ heq => by
    have hfst : A * (6 * q + 1) + r = A * (6 * q + 1) + r' := congrArg Prod.fst heq
    omega)

private theorem sum_centered_offset_range (k A : ℕ) (hA : A < 13) (hA_ne : A ≠ 6) :
    ∑ r ∈ Finset.range k, |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| =
      |2 * (A : ℤ) - 12| * (k : ℤ) ^ 2 := by
  by_cases hlt : A < 6
  · have hcongr :
        ∑ r ∈ Finset.range k, |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| =
          ∑ r ∈ Finset.range k, (((13 - 2 * (A : ℤ)) * (k : ℤ) - 1) - 2 * (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hneg : 2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1) ≤ 0 := by
        have : A + 1 ≤ 6 := by omega
        push_cast; nlinarith
      rw [abs_of_nonpos hneg]
      push_cast; ring
    rw [hcongr]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htwo : ∑ r ∈ Finset.range k, (2 * (r : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
      rw [← Finset.mul_sum]; exact two_mul_sum_range_int k
    rw [htwo]
    have habs : |2 * (A : ℤ) - 12| = 12 - 2 * (A : ℤ) := by
      rw [abs_of_nonpos (by omega)]
      ring
    rw [habs]; ring
  · have hgt : 7 ≤ A := by omega
    have hcongr :
        ∑ r ∈ Finset.range k, |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| =
          ∑ r ∈ Finset.range k, (((2 * (A : ℤ) - 13) * (k : ℤ) + 1) + 2 * (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hpos : 0 ≤ 2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1) := by
        push_cast; nlinarith
      rw [abs_of_nonneg hpos]
      push_cast; ring
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htwo : ∑ r ∈ Finset.range k, (2 * (r : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
      rw [← Finset.mul_sum]; exact two_mul_sum_range_int k
    rw [htwo]
    have habs : |2 * (A : ℤ) - 12| = 2 * (A : ℤ) - 12 := by
      rw [abs_of_nonneg (by omega)]
    rw [habs]; ring

private theorem offDiag_row_dom_moment (q A B : ℕ) (hA : A < 13) (_hB : B < 13)
    (hdom : |2 * (B : ℤ) - 12| + 2 ≤ |2 * (A : ℤ) - 12|) :
    thirteenSliceMoment q (A, B) = |2 * (A : ℤ) - 12| * ((6 * q + 1 : ℕ) : ℤ) ^ 2 := by
  rw [thirteenSliceMoment_eq_sum_range]
  let k := 6 * q + 1
  have hA_ne : A ≠ 6 := by
    intro heq; subst heq
    have : (0 : ℤ) ≤ |2 * (B : ℤ) - 12| := abs_nonneg _
    norm_num at hdom; linarith
  have hmax :
      ∑ r ∈ Finset.range k,
          max |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)|
              |2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| =
        ∑ r ∈ Finset.range k, |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have hc : (2 * r) % k < k := two_mul_mod_lt q r
    apply max_eq_left
    have hlowA : |2 * (A : ℤ) - 12| * (k : ℤ) - ((k : ℤ) - 1) ≤
        |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| := by
      have hrew : 2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1) =
          (2 * (A : ℤ) - 12) * (k : ℤ) + (2 * (r : ℤ) - ((k : ℤ) - 1)) := by
        push_cast; ring
      rw [hrew]
      have htri := abs_sub_abs_le_abs_sub ((2 * (A : ℤ) - 12) * (k : ℤ))
        (- (2 * (r : ℤ) - ((k : ℤ) - 1)))
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ)), abs_neg] at htri
      have hr_abs : |2 * (r : ℤ) - ((k : ℤ) - 1)| ≤ (k : ℤ) - 1 := by
        rw [abs_le]; omega
      have hsub_eq : (2 * (A : ℤ) - 12) * (k : ℤ) - -(2 * (r : ℤ) - ((k : ℤ) - 1)) =
          (2 * (A : ℤ) - 12) * (k : ℤ) + (2 * (r : ℤ) - ((k : ℤ) - 1)) := by ring
      rw [hsub_eq] at htri
      linarith
    have hhighB : |2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| ≤
        |2 * (B : ℤ) - 12| * (k : ℤ) + ((k : ℤ) - 1) := by
      have hrew : 2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1) =
          (2 * (B : ℤ) - 12) * (k : ℤ) + (2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring
      rw [hrew]
      have htri := abs_add_le ((2 * (B : ℤ) - 12) * (k : ℤ))
        (2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1))
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ))] at htri
      have hc_abs : |2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1)| ≤ (k : ℤ) - 1 := by
        rw [abs_le]; omega
      linarith
    have hk_pos : (1 : ℤ) ≤ (k : ℤ) := by dsimp [k]; omega
    nlinarith
  change (∑ r ∈ Finset.range k, _) = _
  rw [hmax, sum_centered_offset_range k A hA hA_ne]

private theorem offDiag_col_dom_moment (q A B : ℕ) (_hA : A < 13) (hB : B < 13)
    (hdom : |2 * (A : ℤ) - 12| + 2 ≤ |2 * (B : ℤ) - 12|) :
    thirteenSliceMoment q (A, B) = |2 * (B : ℤ) - 12| * ((6 * q + 1 : ℕ) : ℤ) ^ 2 := by
  rw [thirteenSliceMoment_eq_sum_range]
  let k := 6 * q + 1
  have hB_ne : B ≠ 6 := by
    intro heq; subst heq
    have : (0 : ℤ) ≤ |2 * (A : ℤ) - 12| := abs_nonneg _
    norm_num at hdom; linarith
  have hmax :
      ∑ r ∈ Finset.range k,
          max |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)|
              |2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| =
        ∑ r ∈ Finset.range k, |2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have hc : (2 * r) % k < k := two_mul_mod_lt q r
    apply max_eq_right
    have hlowB : |2 * (B : ℤ) - 12| * (k : ℤ) - ((k : ℤ) - 1) ≤
        |2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| := by
      have hrew : 2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1) =
          (2 * (B : ℤ) - 12) * (k : ℤ) + (2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring
      rw [hrew]
      have htri := abs_sub_abs_le_abs_sub ((2 * (B : ℤ) - 12) * (k : ℤ))
        (- (2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1)))
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ)), abs_neg] at htri
      have hc_abs : |2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1)| ≤ (k : ℤ) - 1 := by
        rw [abs_le]; omega
      have hsub_eq : (2 * (B : ℤ) - 12) * (k : ℤ) - -(2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1)) =
          (2 * (B : ℤ) - 12) * (k : ℤ) + (2 * (((2 * r) % k : ℕ) : ℤ) - ((k : ℤ) - 1)) := by ring
      rw [hsub_eq] at htri
      linarith
    have hhighA : |2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| ≤
        |2 * (A : ℤ) - 12| * (k : ℤ) + ((k : ℤ) - 1) := by
      have hrew : 2 * ((A * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1) =
          (2 * (A : ℤ) - 12) * (k : ℤ) + (2 * (r : ℤ) - ((k : ℤ) - 1)) := by
        push_cast; ring
      rw [hrew]
      have htri := abs_add_le ((2 * (A : ℤ) - 12) * (k : ℤ))
        (2 * (r : ℤ) - ((k : ℤ) - 1))
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ))] at htri
      have hr_abs : |2 * (r : ℤ) - ((k : ℤ) - 1)| ≤ (k : ℤ) - 1 := by
        rw [abs_le]; omega
      linarith
    have hk_pos : (1 : ℤ) ≤ (k : ℤ) := by dsimp [k]; omega
    nlinarith
  change (∑ r ∈ Finset.range k, _) = _
  rw [hmax]
  have hperm :
      (∑ r ∈ Finset.range k, |2 * ((B * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)|) =
        ∑ c ∈ Finset.range k, |2 * ((B * k + c : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| := by
    conv_rhs => rw [← two_mul_mod_image_range q]
    rw [Finset.sum_image]
    intro r hr r' hr' heq
    exact two_mul_mod_inj (Finset.mem_range.mp hr) (Finset.mem_range.mp hr') heq
  rw [hperm, sum_centered_offset_range k B hB hB_ne]

/-! ### Exact evaluation on the two diagonal super-cells `(0, 0)` and `(1, 11)` -/

private theorem two_mul_sum_Ico_int (a b : ℕ) (hab : a ≤ b) :
    2 * (∑ r ∈ Finset.Ico a b, (r : ℤ)) =
      (b : ℤ) * ((b : ℤ) - 1) - (a : ℤ) * ((a : ℤ) - 1) := by
  have hcons := Finset.sum_Ico_consecutive (fun r : ℕ => (r : ℤ)) (Nat.zero_le a) hab
  have hfull := two_mul_sum_range_int b
  have hlow := two_mul_sum_range_int a
  rw [Finset.range_eq_Ico] at hfull hlow
  linarith

private theorem diag_zero_zero_moment (q : ℕ) :
    thirteenSliceMoment q (0, 0) = 441 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 12 := by
  rw [thirteenSliceMoment_eq_sum_range]
  let k := 6 * q + 1
  have hpt :
      ∑ r ∈ Finset.range k,
          max |2 * ((0 * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)|
              |2 * ((0 * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| =
        ∑ r ∈ Finset.range k,
          (((13 * (k : ℤ) - 1) - 2 * ((min r ((2 * r) % k) : ℕ) : ℤ))) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    set c := (2 * r) % k
    have hc : c < k := two_mul_mod_lt q r
    simp only [Nat.zero_mul, Nat.zero_add, Nat.cast_mul]
    have hneg_row : 2 * (r : ℤ) - (↑(13 : ℕ) * (k : ℤ) - 1) ≤ 0 := by
      norm_num; omega
    have hneg_col : 2 * (c : ℤ) - (↑(13 : ℕ) * (k : ℤ) - 1) ≤ 0 := by
      norm_num; omega
    rw [abs_of_nonpos hneg_row, abs_of_nonpos hneg_col, Nat.cast_min]
    norm_num
    simp only [max_def, min_def]
    split_ifs <;> omega
  change (∑ r ∈ Finset.range k, _) = _
  rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit :
      ∑ r ∈ Finset.range k, (2 * ((min r ((2 * r) % k) : ℕ) : ℤ)) =
        (∑ r ∈ Finset.Ico 0 (3 * q + 1), (2 * (r : ℤ))) +
          (∑ r ∈ Finset.Ico (3 * q + 1) (6 * q + 1), (4 * (r : ℤ) - 2 * (k : ℤ))) := by
    have hcov := (Finset.sum_Ico_consecutive
      (fun r : ℕ => 2 * ((min r ((2 * r) % k) : ℕ) : ℤ))
      (Nat.zero_le (3 * q + 1)) (by dsimp [k]; omega : 3 * q + 1 ≤ k)).symm
    rw [Finset.range_eq_Ico, hcov]
    congr 1
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hm : (2 * r) % k = 2 * r := two_mul_mod_six_mul_add_one_of_le (by omega)
      rw [hm, min_eq_left (by omega)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hm : (2 * r) % k = 2 * r - (6 * q + 1) :=
        two_mul_mod_six_mul_add_one_of_gt (by omega) (by omega)
      rw [hm, min_eq_right (by omega)]
      dsimp [k]; omega
  rw [hsplit]
  have hs_left : ∑ r ∈ Finset.Ico 0 (3 * q + 1), (2 * (r : ℤ)) =
      ((3 * q + 1 : ℕ) : ℤ) * (((3 * q + 1 : ℕ) : ℤ) - 1) := by
    rw [← Finset.mul_sum]
    simpa using two_mul_sum_Ico_int 0 (3 * q + 1) (Nat.zero_le _)
  have hs_right :
      ∑ r ∈ Finset.Ico (3 * q + 1) (6 * q + 1), (4 * (r : ℤ) - 2 * (k : ℤ)) =
        2 * (((6 * q + 1 : ℕ) : ℤ) * (((6 * q + 1 : ℕ) : ℤ) - 1) -
          ((3 * q + 1 : ℕ) : ℤ) * (((3 * q + 1 : ℕ) : ℤ) - 1)) -
        ((3 * q : ℕ) : ℤ) * (2 * (k : ℤ)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hfour : ∑ r ∈ Finset.Ico (3 * q + 1) (6 * q + 1), (4 * (r : ℤ)) =
        2 * (2 * ∑ r ∈ Finset.Ico (3 * q + 1) (6 * q + 1), (r : ℤ)) := by
      rw [← Finset.mul_sum]; ring
    rw [hfour, two_mul_sum_Ico_int (3 * q + 1) (6 * q + 1) (by omega)]
    have hcard : 6 * q + 1 - (3 * q + 1) = 3 * q := by omega
    rw [hcard]
  rw [hs_left, hs_right]
  dsimp [k]
  ring

private theorem diag_one_eleven_moment (q : ℕ) :
    thirteenSliceMoment q (1, 11) = 375 * (q : ℤ) ^ 2 + 125 * (q : ℤ) + 10 := by
  rw [thirteenSliceMoment_eq_sum_range]
  let k := 6 * q + 1
  have hpt :
      ∑ r ∈ Finset.range k,
          max |2 * ((1 * k + r : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)|
              |2 * ((11 * k + (2 * r) % k : ℕ) : ℤ) - (((13 * k : ℕ) : ℤ) - 1)| =
        ∑ r ∈ Finset.range k,
          (((11 * (k : ℤ) - 1) - 2 * ((min r (6 * q - (2 * r) % k) : ℕ) : ℤ))) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    set c := (2 * r) % k
    have hc : c < k := two_mul_mod_lt q r
    have hc_le : c ≤ 6 * q := by dsimp [k] at hc; omega
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    have hneg : 2 * (↑(1 : ℕ) * (k : ℤ) + (r : ℤ)) - (↑(13 : ℕ) * (k : ℤ) - 1) ≤ 0 := by
      norm_num; omega
    have hpos : 0 ≤ 2 * (↑(11 : ℕ) * (k : ℤ) + (c : ℤ)) - (↑(13 : ℕ) * (k : ℤ) - 1) := by
      norm_num; omega
    rw [abs_of_nonpos hneg, abs_of_nonneg hpos, Nat.cast_min, Nat.cast_sub hc_le]
    norm_num
    simp only [max_def, min_def]
    split_ifs <;> dsimp [k] at * <;> omega
  change (∑ r ∈ Finset.range k, _) = _
  rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let f : ℕ → ℤ := fun r => 2 * ((min r (6 * q - (2 * r) % k) : ℕ) : ℤ)
  have hfour :
      ∑ r ∈ Finset.range k, f r =
        (∑ r ∈ Finset.Ico 0 (2 * q + 1), f r) +
        (∑ r ∈ Finset.Ico (2 * q + 1) (3 * q + 1), f r) +
        (∑ r ∈ Finset.Ico (3 * q + 1) (4 * q + 1), f r) +
        (∑ r ∈ Finset.Ico (4 * q + 1) (6 * q + 1), f r) := by
    rw [Finset.range_eq_Ico]
    have ha := Finset.sum_Ico_consecutive f (Nat.zero_le (2 * q + 1)) (by omega : 2 * q + 1 ≤ 3 * q + 1)
    have hb := Finset.sum_Ico_consecutive f (Nat.zero_le (3 * q + 1)) (by omega : 3 * q + 1 ≤ 4 * q + 1)
    have hc := Finset.sum_Ico_consecutive f (Nat.zero_le (4 * q + 1)) (by dsimp [k]; omega : 4 * q + 1 ≤ k)
    linarith
  have hsA : ∑ r ∈ Finset.Ico 0 (2 * q + 1), f r =
      ((2 * q + 1 : ℕ) : ℤ) * (((2 * q + 1 : ℕ) : ℤ) - 1) := by
    have hc : ∑ r ∈ Finset.Ico 0 (2 * q + 1), f r = ∑ r ∈ Finset.Ico 0 (2 * q + 1), (2 * (r : ℤ)) := by
      apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_Ico] at hr
      dsimp [f]
      rw [two_mul_mod_six_mul_add_one_of_le (by omega), min_eq_left (by omega)]
    rw [hc, ← Finset.mul_sum]
    simpa using two_mul_sum_Ico_int 0 (2 * q + 1) (Nat.zero_le _)
  have hsB : ∑ r ∈ Finset.Ico (2 * q + 1) (3 * q + 1), f r =
      ((q : ℕ) : ℤ) * (12 * (q : ℤ)) -
        2 * (((3 * q + 1 : ℕ) : ℤ) * (((3 * q + 1 : ℕ) : ℤ) - 1) -
          ((2 * q + 1 : ℕ) : ℤ) * (((2 * q + 1 : ℕ) : ℤ) - 1)) := by
    have hc : ∑ r ∈ Finset.Ico (2 * q + 1) (3 * q + 1), f r =
        ∑ r ∈ Finset.Ico (2 * q + 1) (3 * q + 1), (12 * (q : ℤ) - 4 * (r : ℤ)) := by
      apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_Ico] at hr
      dsimp [f]
      rw [two_mul_mod_six_mul_add_one_of_le (by omega), min_eq_right (by omega)]
      omega
    rw [hc]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : 3 * q + 1 - (2 * q + 1) = q := by omega
    have hmul : ∑ r ∈ Finset.Ico (2 * q + 1) (3 * q + 1), (4 * (r : ℤ)) =
        2 * (2 * ∑ r ∈ Finset.Ico (2 * q + 1) (3 * q + 1), (r : ℤ)) := by
      rw [← Finset.mul_sum]; ring
    rw [hcard, hmul, two_mul_sum_Ico_int (2 * q + 1) (3 * q + 1) (by omega)]
  have hsC : ∑ r ∈ Finset.Ico (3 * q + 1) (4 * q + 1), f r =
      ((4 * q + 1 : ℕ) : ℤ) * (((4 * q + 1 : ℕ) : ℤ) - 1) -
        ((3 * q + 1 : ℕ) : ℤ) * (((3 * q + 1 : ℕ) : ℤ) - 1) := by
    have hc : ∑ r ∈ Finset.Ico (3 * q + 1) (4 * q + 1), f r =
        ∑ r ∈ Finset.Ico (3 * q + 1) (4 * q + 1), (2 * (r : ℤ)) := by
      apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_Ico] at hr
      dsimp [f]
      rw [two_mul_mod_six_mul_add_one_of_gt (by omega) (by omega), min_eq_left (by omega)]
    rw [hc, ← Finset.mul_sum, two_mul_sum_Ico_int (3 * q + 1) (4 * q + 1) (by omega)]
  have hsD : ∑ r ∈ Finset.Ico (4 * q + 1) (6 * q + 1), f r =
      ((2 * q : ℕ) : ℤ) * (24 * (q : ℤ) + 2) -
        2 * (((6 * q + 1 : ℕ) : ℤ) * (((6 * q + 1 : ℕ) : ℤ) - 1) -
          ((4 * q + 1 : ℕ) : ℤ) * (((4 * q + 1 : ℕ) : ℤ) - 1)) := by
    have hc : ∑ r ∈ Finset.Ico (4 * q + 1) (6 * q + 1), f r =
        ∑ r ∈ Finset.Ico (4 * q + 1) (6 * q + 1), ((24 * (q : ℤ) + 2) - 4 * (r : ℤ)) := by
      apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_Ico] at hr
      dsimp [f]
      rw [two_mul_mod_six_mul_add_one_of_gt (by omega) (by omega), min_eq_right (by omega)]
      omega
    rw [hc]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : 6 * q + 1 - (4 * q + 1) = 2 * q := by omega
    have hmul : ∑ r ∈ Finset.Ico (4 * q + 1) (6 * q + 1), (4 * (r : ℤ)) =
        2 * (2 * ∑ r ∈ Finset.Ico (4 * q + 1) (6 * q + 1), (r : ℤ)) := by
      rw [← Finset.mul_sum]; ring
    rw [hcard, hmul, two_mul_sum_Ico_int (4 * q + 1) (6 * q + 1) (by omega)]
  change (k : ℤ) * (11 * (k : ℤ) - 1) - ∑ r ∈ Finset.range k, f r = _
  rw [hfour, hsA, hsB, hsC, hsD]
  dsimp [k]
  ring

/-- **Exact `L∞`-Moment Polynomial of the Pólya Thirteen-Queens Family**:
For every `q : ℕ`, with `k = 6 * q + 1`,
`queensLinfMoment (13 * k) (polyaProductQueens k concentricThirteenTemplate) = 3840 * q² + 1280 * q + 106`. -/
theorem queensLinfMoment_polyaThirteen (q : ℕ) :
    queensLinfMoment (13 * (6 * q + 1))
      (polyaProductQueens (6 * q + 1) concentricThirteenTemplate) =
      3840 * (q : ℤ) ^ 2 + 1280 * (q : ℤ) + 106 := by
  unfold queensLinfMoment polyaProductQueens
  rw [Finset.sum_biUnion
    (pairwiseDisjoint_polyaBlockSlice isFullQueensConfig_concentricThirteenTemplate.1 q)]
  change ∑ p ∈ concentricThirteenList.toFinset, thirteenSliceMoment q p = _
  rw [List.sum_toFinset _ nodup_concentricThirteenList]
  simp only [concentricThirteenList, List.map, List.sum_cons, List.sum_nil]
  rw [diag_zero_zero_moment q,
      diag_one_eleven_moment q,
      offDiag_row_dom_moment q 2 8 (by omega) (by omega) (by norm_num),
      offDiag_row_dom_moment q 3 6 (by omega) (by omega) (by norm_num),
      offDiag_col_dom_moment q 4 3 (by omega) (by omega) (by norm_num),
      offDiag_col_dom_moment q 5 9 (by omega) (by omega) (by norm_num),
      offDiag_col_dom_moment q 6 2 (by omega) (by omega) (by norm_num),
      offDiag_col_dom_moment q 7 4 (by omega) (by omega) (by norm_num),
      offDiag_col_dom_moment q 8 10 (by omega) (by omega) (by norm_num),
      offDiag_row_dom_moment q 9 7 (by omega) (by omega) (by norm_num),
      offDiag_row_dom_moment q 10 5 (by omega) (by omega) (by norm_num),
      offDiag_col_dom_moment q 11 12 (by omega) (by omega) (by norm_num),
      offDiag_row_dom_moment q 12 1 (by omega) (by omega) (by norm_num)]
  push_cast
  ring

theorem three_mul_queensLinfMoment_polyaThirteen (q : ℕ) :
    3 * queensLinfMoment (13 * (6 * q + 1))
        (polyaProductQueens (6 * q + 1) concentricThirteenTemplate) =
      320 * ((6 * q + 1 : ℕ) : ℤ) ^ 2 - 2 := by
  rw [queensLinfMoment_polyaThirteen]
  push_cast
  ring

end TruthMines.QueensCompletionThreshold
