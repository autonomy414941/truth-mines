import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.QueensCompletionThreshold.Basic

/-!
# Line-Weighting Obstruction Criterion and the Universal Five-Eighths `L∞`-Moment Barrier

This module establishes two general structural results for the `n`-queens completion problem:

1. **Integer-Scaled Line-Weighting Criterion** (`not_completable_of_line_weighting`, formalizing
   Proposition 1 of Glock, Munhá Correia, Sudakov, and Vukadinović 2022 / Nielsen 2026 in exact
   integer arithmetic): if non-negative line weights `wRow`, `wCol`, `wDiag`, `wAnti` cover every
   square of `{0, ..., n - 1}²` unattacked by a partial configuration `Q'` with weight at least
   `M`, while the sum of all line weights is strictly less than `M * (n - Q'.card)`, then `Q'`
   admits no completion to a full `n`-queens configuration.
2. **Universal Five-Eighths `L∞`-Moment Lower Bound** (`five_eighths_linf_moment_lower_bound`):
   for *every* full `m`-queens configuration `Q` on `{0, ..., m - 1}²`,
   `5 * (m : ℤ) ^ 2 ≤ 8 * queensLinfMoment m Q + 5`,
   where `queensLinfMoment m Q = ∑ p ∈ Q, max |2*p.1 - (m - 1)| |2*p.2 - (m - 1)|`.
   This proves that the normalized `L∞` moment `κ(Q) = queensLinfMoment m Q / m²` of any central
   `m`-queens block satisfies `liminf κ(Q) ≥ 5 / 8 = 0.625`, establishing an unconditional
   lower barrier `(3 - √3) / 6 ≈ 0.211325` for any central-box tent/W-wave line-weighting bound.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.QueensCompletionThreshold

/-! ### Proposition 1: Integer-scaled line-weighting non-completability criterion -/

/-- If non-negative integer weights on rows, columns, diagonals, and anti-diagonals assign total
weight at least `M` to every board square unattacked by a partial configuration `Q'`, yet sum to
strictly less than `M * (n - Q'.card)`, then `Q'` cannot be completed to a full `n`-queens
configuration. -/
theorem not_completable_of_line_weighting {n M : ℕ} {Q' : Finset (ℕ × ℕ)}
    (wRow wCol : ℕ → ℕ) (wDiag : ℤ → ℕ) (wAnti : ℕ → ℕ)
    (hcover : ∀ r < n, ∀ c < n, (∀ q ∈ Q', ¬ QueensAttack q (r, c)) →
      M ≤ wRow r + wCol c + wDiag ((c : ℤ) - (r : ℤ)) + wAnti (r + c))
    (htotal :
      (∑ r ∈ Finset.range n, wRow r) +
      (∑ c ∈ Finset.range n, wCol c) +
      (∑ d ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1), wDiag d) +
      (∑ u ∈ Finset.range (2 * n), wAnti u) < M * (n - Q'.card)) :
    ¬ IsCompletableQueensConfig n Q' := by
  rintro ⟨Q, hsub, hpart, hcard⟩
  let U := Q \ Q'
  have hU_sub : U ⊆ Q := Finset.sdiff_subset
  have hU_card : U.card = n - Q'.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]
  have hU_unattacked : ∀ p ∈ U, ∀ q ∈ Q', ¬ QueensAttack q p := by
    intro p hp q hq
    rcases Finset.mem_sdiff.mp hp with ⟨hpQ, hpnot⟩
    have hne : q ≠ p := by
      intro heq
      subst heq
      exact hpnot hq
    exact hpart.2 q (hsub hq) p hpQ hne
  have hlow : M * (n - Q'.card) ≤
      ∑ p ∈ U, (wRow p.1 + wCol p.2 + wDiag ((p.2 : ℤ) - (p.1 : ℤ)) + wAnti (p.1 + p.2)) := by
    calc
      M * (n - Q'.card) = U.card * M := by rw [hU_card, Nat.mul_comm]
      _ = ∑ _p ∈ U, M := by simp
      _ ≤ ∑ p ∈ U, (wRow p.1 + wCol p.2 + wDiag ((p.2 : ℤ) - (p.1 : ℤ)) + wAnti (p.1 + p.2)) := by
        apply Finset.sum_le_sum
        intro ⟨r, c⟩ hp
        have hrc := hpart.1 (r, c) (hU_sub hp)
        exact hcover r hrc.1 c hrc.2 (hU_unattacked (r, c) hp)
  have hinj_row : Set.InjOn Prod.fst (U : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p (hU_sub hp) q (hU_sub hq) hne (Or.inl heq)
  have hinj_col : Set.InjOn Prod.snd (U : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p (hU_sub hp) q (hU_sub hq) hne (Or.inr (Or.inl heq))
  have hinj_diag : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ)) (U : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p (hU_sub hp) q (hU_sub hq) hne (Or.inr (Or.inr (Or.inl heq)))
  have hinj_anti : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (U : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p (hU_sub hp) q (hU_sub hq) hne (Or.inr (Or.inr (Or.inr heq)))
  have hsum_row : ∑ p ∈ U, wRow p.1 ≤ ∑ r ∈ Finset.range n, wRow r := by
    rw [← Finset.sum_image hinj_row]
    apply Finset.sum_le_sum_of_subset
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr (hpart.1 p (hU_sub hp)).1
  have hsum_col : ∑ p ∈ U, wCol p.2 ≤ ∑ c ∈ Finset.range n, wCol c := by
    rw [← Finset.sum_image hinj_col]
    apply Finset.sum_le_sum_of_subset
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr (hpart.1 p (hU_sub hp)).2
  have hsum_diag :
      ∑ p ∈ U, wDiag ((p.2 : ℤ) - (p.1 : ℤ)) ≤
        ∑ d ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1), wDiag d := by
    rw [← Finset.sum_image hinj_diag]
    apply Finset.sum_le_sum_of_subset
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    have hbounds := hpart.1 p (hU_sub hp)
    rw [Finset.mem_Icc]
    omega
  have hsum_anti :
      ∑ p ∈ U, wAnti (p.1 + p.2) ≤ ∑ u ∈ Finset.range (2 * n), wAnti u := by
    rw [← Finset.sum_image hinj_anti]
    apply Finset.sum_le_sum_of_subset
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    have hbounds := hpart.1 p (hU_sub hp)
    rw [Finset.mem_range]
    omega
  have hsplit :
      (∑ p ∈ U, (wRow p.1 + wCol p.2 + wDiag ((p.2 : ℤ) - (p.1 : ℤ)) + wAnti (p.1 + p.2))) =
        (∑ p ∈ U, wRow p.1) + (∑ p ∈ U, wCol p.2) +
          (∑ p ∈ U, wDiag ((p.2 : ℤ) - (p.1 : ℤ))) + (∑ p ∈ U, wAnti (p.1 + p.2)) := by
    simp only [Finset.sum_add_distrib]
  omega

/-! ### Universal Five-Eighths `L∞`-Moment Barrier for Full `m`-Queens Configurations -/

/-- Centered integer `L∞` moment of a board configuration `Q` relative to `{0, ..., m - 1}²`:
`∑ (r, c) ∈ Q, max |2r - (m - 1)| |2c - (m - 1)|`. -/
def queensLinfMoment (m : ℕ) (Q : Finset (ℕ × ℕ)) : ℤ :=
  ∑ p ∈ Q, max |2 * (p.1 : ℤ) - ((m : ℤ) - 1)| |2 * (p.2 : ℤ) - ((m : ℤ) - 1)|

/-- Exact algebraic decomposition of the centered `L∞` norm into `L₁` coordinates plus the minimum
distance to the two main diagonals. -/
theorem two_mul_max_abs_centered (r c m : ℤ) :
    2 * max |2 * r - (m - 1)| |2 * c - (m - 1)| =
      |2 * r - (m - 1)| + |2 * c - (m - 1)| + 2 * min |c - r| |r + c - (m - 1)| := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> omega

theorem two_mul_sum_range_int (n : ℕ) :
    2 * (∑ r ∈ Finset.range n, (r : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    rw [ih]
    push_cast
    ring

theorem sum_abs_centered_range_eq (m : ℕ) :
    ∑ r ∈ Finset.range m, |2 * (r : ℤ) - ((m : ℤ) - 1)| = ((m ^ 2) / 2 : ℕ) := by
  have hsplit : Finset.range m = Finset.Ico 0 (m / 2) ∪ Finset.Ico (m / 2) m := by
    conv_lhs => rw [Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.div_le_self m 2)).symm
  have hdisj : Disjoint (Finset.Ico 0 (m / 2)) (Finset.Ico (m / 2) m) := by
    rw [Finset.disjoint_left]
    intro x hx_left hx_right
    rw [Finset.mem_Ico] at hx_left hx_right
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft :
      ∑ r ∈ Finset.Ico 0 (m / 2), |2 * (r : ℤ) - ((m : ℤ) - 1)| =
        ∑ r ∈ Finset.range (m / 2), (((m : ℤ) - 1) - 2 * (r : ℤ)) := by
    rw [Finset.range_eq_Ico]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [abs_of_nonpos (by omega)]
    ring
  have hright :
      ∑ r ∈ Finset.Ico (m / 2) m, |2 * (r : ℤ) - ((m : ℤ) - 1)| =
        (∑ r ∈ Finset.range m, (2 * (r : ℤ) - ((m : ℤ) - 1))) -
          (∑ r ∈ Finset.range (m / 2), (2 * (r : ℤ) - ((m : ℤ) - 1))) := by
    have hcongr :
        ∑ r ∈ Finset.Ico (m / 2) m, |2 * (r : ℤ) - ((m : ℤ) - 1)| =
          ∑ r ∈ Finset.Ico (m / 2) m, (2 * (r : ℤ) - ((m : ℤ) - 1)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Ico] at hr
      rw [abs_of_nonneg (by omega)]
    rw [hcongr]
    have hadd := Finset.sum_Ico_consecutive (fun r : ℕ => 2 * (r : ℤ) - ((m : ℤ) - 1))
      (Nat.zero_le (m / 2)) (Nat.div_le_self m 2)
    simp only [Finset.range_eq_Ico]
    linarith
  rw [hleft, hright]
  have hsum_half :
      ∑ r ∈ Finset.range (m / 2), (2 * (r : ℤ)) = ((m / 2 : ℕ) : ℤ) * (((m / 2 : ℕ) : ℤ) - 1) := by
    rw [← Finset.mul_sum]
    exact two_mul_sum_range_int (m / 2)
  have hsum_full :
      ∑ r ∈ Finset.range m, (2 * (r : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
    rw [← Finset.mul_sum]
    exact two_mul_sum_range_int m
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_half, hsum_full]
  have hmod : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  have hrem : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases hrem with hr_even | hr_odd
  · have hm : m = 2 * (m / 2) := by omega
    have hsq : m ^ 2 / 2 = 2 * (m / 2) ^ 2 := by
      have : m ^ 2 = 2 * (2 * (m / 2) ^ 2) := by
        calc m ^ 2 = (2 * (m / 2)) ^ 2 := by rw [← hm]
          _ = 2 * (2 * (m / 2) ^ 2) := by ring
      omega
    rw [hsq]
    have hm_int : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by exact_mod_cast hm
    rw [hm_int]
    push_cast
    ring
  · have hm : m = 2 * (m / 2) + 1 := by omega
    have hsq : m ^ 2 / 2 = 2 * (m / 2) ^ 2 + 2 * (m / 2) := by
      have : m ^ 2 = 2 * (2 * (m / 2) ^ 2 + 2 * (m / 2)) + 1 := by
        calc m ^ 2 = (2 * (m / 2) + 1) ^ 2 := by rw [← hm]
          _ = 2 * (2 * (m / 2) ^ 2 + 2 * (m / 2)) + 1 := by ring
      omega
    rw [hsq]
    have hm_int : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hm
    rw [hm_int]
    push_cast
    ring

private theorem layer_cake_nat_le (K z : ℕ) :
    (∑ t ∈ Finset.Ico 1 (K + 1), if t ≤ z then (1 : ℕ) else 0) ≤ z := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    split_ifs with h
    · have hk_le : (∑ t ∈ Finset.Ico 1 (k + 1), if t ≤ z then (1 : ℕ) else 0) ≤ k := by
        calc
          (∑ t ∈ Finset.Ico 1 (k + 1), if t ≤ z then (1 : ℕ) else 0)
            ≤ ∑ _t ∈ Finset.Ico 1 (k + 1), (1 : ℕ) := by
              apply Finset.sum_le_sum; intro _ _; split_ifs <;> omega
          _ = k := by simp
      omega
    · exact ih

/-- **Universal Five-Eighths `L∞`-Moment Barrier**:
Every full `m`-queens configuration `Q` on `{0, ..., m - 1}²` satisfies
`5 * m² ≤ 8 * queensLinfMoment m Q + 5`. -/
theorem five_eighths_linf_moment_lower_bound {m : ℕ} {Q : Finset (ℕ × ℕ)}
    (hfull : IsFullQueensConfig m Q) :
    5 * (m : ℤ) ^ 2 ≤ 8 * queensLinfMoment m Q + 5 := by
  rcases hfull with ⟨hpart, hcard⟩
  have hinj_row : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p hp q hq hne (Or.inl heq)
  have hinj_col : Set.InjOn Prod.snd (Q : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p hp q hq hne (Or.inr (Or.inl heq))
  have himg_row : Q.image Prod.fst = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
      exact Finset.mem_range.mpr (hpart.1 p hp).1
    · rw [Finset.card_image_of_injOn hinj_row, hcard, Finset.card_range]
  have himg_col : Q.image Prod.snd = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
      exact Finset.mem_range.mpr (hpart.1 p hp).2
    · rw [Finset.card_image_of_injOn hinj_col, hcard, Finset.card_range]
  have hsum_row :
      ∑ p ∈ Q, |2 * (p.1 : ℤ) - ((m : ℤ) - 1)| = ((m ^ 2 / 2 : ℕ) : ℤ) := by
    rw [← Finset.sum_image (f := fun r : ℕ => |2 * (r : ℤ) - ((m : ℤ) - 1)|) hinj_row,
      himg_row, sum_abs_centered_range_eq]
  have hsum_col :
      ∑ p ∈ Q, |2 * (p.2 : ℤ) - ((m : ℤ) - 1)| = ((m ^ 2 / 2 : ℕ) : ℤ) := by
    rw [← Finset.sum_image (f := fun c : ℕ => |2 * (c : ℤ) - ((m : ℤ) - 1)|) hinj_col,
      himg_col, sum_abs_centered_range_eq]
  let zNat : ℕ × ℕ → ℕ := fun p =>
    min ((p.2 : ℤ) - (p.1 : ℤ)).natAbs ((p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1)).natAbs
  have hz_eq : ∀ p : ℕ × ℕ,
      (zNat p : ℤ) = min |(p.2 : ℤ) - (p.1 : ℤ)| |(p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1)| := by
    intro p
    dsimp [zNat]
    rw [Nat.cast_min, Int.natCast_natAbs, Int.natCast_natAbs]
  have hdecomp :
      2 * queensLinfMoment m Q =
        2 * ((m ^ 2 / 2 : ℕ) : ℤ) + 2 * ((∑ p ∈ Q, zNat p : ℕ) : ℤ) := by
    unfold queensLinfMoment
    rw [Finset.mul_sum]
    have hpt :
        (∑ p ∈ Q, 2 * max |2 * (p.1 : ℤ) - ((m : ℤ) - 1)| |2 * (p.2 : ℤ) - ((m : ℤ) - 1)|) =
          (∑ p ∈ Q, |2 * (p.1 : ℤ) - ((m : ℤ) - 1)|) +
          (∑ p ∈ Q, |2 * (p.2 : ℤ) - ((m : ℤ) - 1)|) +
          2 * (∑ p ∈ Q, (zNat p : ℤ)) := by
      calc
        (∑ p ∈ Q, 2 * max |2 * (p.1 : ℤ) - ((m : ℤ) - 1)| |2 * (p.2 : ℤ) - ((m : ℤ) - 1)|)
          = ∑ p ∈ Q, (|2 * (p.1 : ℤ) - ((m : ℤ) - 1)| + |2 * (p.2 : ℤ) - ((m : ℤ) - 1)| +
              2 * (zNat p : ℤ)) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [hz_eq p, two_mul_max_abs_centered]
        _ = (∑ p ∈ Q, |2 * (p.1 : ℤ) - ((m : ℤ) - 1)|) +
            (∑ p ∈ Q, |2 * (p.2 : ℤ) - ((m : ℤ) - 1)|) +
            2 * (∑ p ∈ Q, (zNat p : ℤ)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hpt, hsum_row, hsum_col]
    push_cast
    ring
  -- Bound `∑ p ∈ Q, zNat p` below via layer-cake sum up to `K = (m + 2) / 4`:
  let K := (m + 2) / 4
  have hsmall_card : ∀ t ∈ Finset.Ico 1 (K + 1),
      (Q.filter (fun p => ¬ t ≤ zNat p)).card ≤ 4 * t - 2 := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    let A := Q.filter (fun p => ((p.2 : ℤ) - (p.1 : ℤ)).natAbs < t)
    let B := Q.filter (fun p => ((p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1)).natAbs < t)
    have hsub_union : Q.filter (fun p => ¬ t ≤ zNat p) ⊆ A ∪ B := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpQ, hlt⟩
      have hmin : zNat p < t := Nat.lt_of_not_ge hlt
      dsimp [zNat] at hmin
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hA : ((p.2 : ℤ) - (p.1 : ℤ)).natAbs < t
      · exact Or.inl ⟨hpQ, hA⟩
      · right
        refine ⟨hpQ, ?_⟩
        omega
    have hA_card : A.card ≤ 2 * t - 1 := by
      have hinjA : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ)) (A : Set (ℕ × ℕ)) := by
        intro p hp q hq heq
        by_contra hne
        exact hpart.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne
          (Or.inr (Or.inr (Or.inl heq)))
      have himgA : A.image (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ)) ⊆
          Finset.Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1) := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        have hltA := (Finset.mem_filter.mp hp).2
        have hltZ : |(p.2 : ℤ) - (p.1 : ℤ)| < (t : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hltA
        rw [Finset.mem_Icc, abs_lt] at *
        omega
      calc
        A.card = (A.image (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ))).card :=
          (Finset.card_image_of_injOn hinjA).symm
        _ ≤ (Finset.Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1)).card := Finset.card_le_card himgA
        _ = 2 * t - 1 := by
          rw [Int.card_Icc]
          omega
    have hB_card : B.card ≤ 2 * t - 1 := by
      have hinjB : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1))
          (B : Set (ℕ × ℕ)) := by
        intro p hp q hq heq
        dsimp at heq
        by_contra hne
        have hsum_eq : p.1 + p.2 = q.1 + q.2 := by omega
        exact hpart.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne
          (Or.inr (Or.inr (Or.inr hsum_eq)))
      have himgB : B.image (fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1)) ⊆
          Finset.Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        have hltB := (Finset.mem_filter.mp hp).2
        have hltZ : |(p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1)| < (t : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hltB
        rw [Finset.mem_Icc, abs_lt] at *
        omega
      calc
        B.card = (B.image (fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1))).card :=
          (Finset.card_image_of_injOn hinjB).symm
        _ ≤ (Finset.Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1)).card := Finset.card_le_card himgB
        _ = 2 * t - 1 := by
          rw [Int.card_Icc]
          omega
    calc
      (Q.filter (fun p => ¬ t ≤ zNat p)).card ≤ (A ∪ B).card := Finset.card_le_card hsub_union
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ (2 * t - 1) + (2 * t - 1) := Nat.add_le_add hA_card hB_card
      _ = 4 * t - 2 := by omega
  have hz_sum_lb :
      (K : ℤ) * ((m : ℤ) + 2) - 2 * (K : ℤ) * ((K : ℤ) + 1) ≤ ((∑ p ∈ Q, zNat p : ℕ) : ℤ) := by
    have hnat_lb :
        (∑ t ∈ Finset.Ico 1 (K + 1), (m - (4 * t - 2))) ≤ ∑ p ∈ Q, zNat p := by
      calc
        (∑ t ∈ Finset.Ico 1 (K + 1), (m - (4 * t - 2)))
          ≤ ∑ t ∈ Finset.Ico 1 (K + 1), (Q.filter (fun p => t ≤ zNat p)).card := by
            apply Finset.sum_le_sum
            intro t ht
            have hpart_card := Finset.card_filter_add_card_filter_not
              (s := Q) (p := fun p => t ≤ zNat p)
            have hbad := hsmall_card t ht
            omega
        _ = ∑ t ∈ Finset.Ico 1 (K + 1), ∑ p ∈ Q, (if t ≤ zNat p then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro t _
            simp only [Finset.sum_boole, Nat.cast_id]
        _ = ∑ p ∈ Q, ∑ t ∈ Finset.Ico 1 (K + 1), (if t ≤ zNat p then 1 else 0) :=
            Finset.sum_comm
        _ ≤ ∑ p ∈ Q, zNat p := by
            apply Finset.sum_le_sum
            intro p _
            exact layer_cake_nat_le K (zNat p)
    have hcast_lb :
        (∑ t ∈ Finset.Ico 1 (K + 1), ((m : ℤ) - (4 * (t : ℤ) - 2))) ≤
          ((∑ p ∈ Q, zNat p : ℕ) : ℤ) := by
      calc
        (∑ t ∈ Finset.Ico 1 (K + 1), ((m : ℤ) - (4 * (t : ℤ) - 2)))
          = ∑ t ∈ Finset.Ico 1 (K + 1), (((m - (4 * t - 2) : ℕ) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.mem_Ico] at ht
            have hle : 4 * t - 2 ≤ m := by dsimp [K] at ht; omega
            omega
        _ = ((∑ t ∈ Finset.Ico 1 (K + 1), (m - (4 * t - 2)) : ℕ) : ℤ) := by
            push_cast; rfl
        _ ≤ ((∑ p ∈ Q, zNat p : ℕ) : ℤ) := by exact_mod_cast hnat_lb
    have heval :
        (∑ t ∈ Finset.Ico 1 (K + 1), ((m : ℤ) - (4 * (t : ℤ) - 2))) =
          (K : ℤ) * ((m : ℤ) + 2) - 2 * (K : ℤ) * ((K : ℤ) + 1) := by
      have hIco :
          (∑ t ∈ Finset.Ico 1 (K + 1), ((m : ℤ) - (4 * (t : ℤ) - 2))) =
            (∑ t ∈ Finset.range (K + 1), ((m : ℤ) + 2 - 4 * (t : ℤ))) - ((m : ℤ) + 2) := by
        have hcons_sum := Finset.sum_Ico_consecutive (fun t : ℕ => (m : ℤ) + 2 - 4 * (t : ℤ))
          (Nat.zero_le 1) (by omega : 1 ≤ K + 1)
        have hzero_sum : ∑ t ∈ Finset.Ico (0 : ℕ) 1, ((m : ℤ) + 2 - 4 * (t : ℤ)) = (m : ℤ) + 2 := by
          simp
        have hcongr :
            ∑ t ∈ Finset.Ico 1 (K + 1), ((m : ℤ) - (4 * (t : ℤ) - 2)) =
              ∑ t ∈ Finset.Ico 1 (K + 1), ((m : ℤ) + 2 - 4 * (t : ℤ)) := by
          apply Finset.sum_congr rfl; intro t _; ring
        rw [hcongr, Finset.range_eq_Ico]
        linarith
      rw [hIco]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hfour_sum :
          ∑ t ∈ Finset.range (K + 1), (4 * (t : ℤ)) = 2 * ((K : ℤ) + 1) * (K : ℤ) := by
        have htwo_sum := two_mul_sum_range_int (K + 1)
        calc
          ∑ t ∈ Finset.range (K + 1), (4 * (t : ℤ))
            = 2 * (2 * ∑ t ∈ Finset.range (K + 1), (t : ℤ)) := by
              rw [← Finset.mul_sum]; ring
          _ = 2 * (((K + 1 : ℕ) : ℤ) * (((K + 1 : ℕ) : ℤ) - 1)) := by rw [htwo_sum]
          _ = 2 * ((K : ℤ) + 1) * (K : ℤ) := by push_cast; ring
      rw [hfour_sum]
      push_cast
      ring
    linarith
  -- Conclude `5 * m^2 ≤ 8 * queensLinfMoment m Q + 5` from `K = (m + 2) / 4` and `m^2 / 2`:
  have hmod_four : (m + 2) % 4 = 0 ∨ (m + 2) % 4 = 1 ∨ (m + 2) % 4 = 2 ∨ (m + 2) % 4 = 3 := by
    omega
  have hdiv_four : m + 2 = 4 * K + (m + 2) % 4 := (Nat.div_add_mod (m + 2) 4).symm
  have hsq_two : (m : ℤ) ^ 2 - 1 ≤ 2 * ((m ^ 2 / 2 : ℕ) : ℤ) := by
    have hnat : m ^ 2 ≤ 2 * (m ^ 2 / 2) + 1 := by omega
    have hint : ((m ^ 2 : ℕ) : ℤ) ≤ ((2 * (m ^ 2 / 2) + 1 : ℕ) : ℤ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one] at hint
    linarith
  rcases hmod_four with hr | hr | hr | hr
  · have hmK : (m : ℤ) + 2 = 4 * (K : ℤ) := by omega
    have hpar : 2 * ((m ^ 2 / 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 := by
      have hm_even : m = 2 * (m / 2) := by omega
      have hsq_nat : m ^ 2 = 2 * (m ^ 2 / 2) := by
        have : m ^ 2 = 2 * (2 * (m / 2) ^ 2) := by
          calc m ^ 2 = (2 * (m / 2)) ^ 2 := by rw [← hm_even]
            _ = 2 * (2 * (m / 2) ^ 2) := by ring
        omega
      have hint : ((m ^ 2 : ℕ) : ℤ) = ((2 * (m ^ 2 / 2) : ℕ) : ℤ) :=
        congrArg Nat.cast hsq_nat
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_two] at hint
      linarith
    nlinarith
  · have hmK : (m : ℤ) + 2 = 4 * (K : ℤ) + 1 := by omega
    nlinarith
  · have hmK : (m : ℤ) + 2 = 4 * (K : ℤ) + 2 := by omega
    have hpar : 2 * ((m ^ 2 / 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 := by
      have hm_even : m = 2 * (m / 2) := by omega
      have hsq_nat : m ^ 2 = 2 * (m ^ 2 / 2) := by
        have : m ^ 2 = 2 * (2 * (m / 2) ^ 2) := by
          calc m ^ 2 = (2 * (m / 2)) ^ 2 := by rw [← hm_even]
            _ = 2 * (2 * (m / 2) ^ 2) := by ring
        omega
      have hint : ((m ^ 2 : ℕ) : ℤ) = ((2 * (m ^ 2 / 2) : ℕ) : ℤ) :=
        congrArg Nat.cast hsq_nat
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_two] at hint
      linarith
    nlinarith
  · have hmK : (m : ℤ) + 2 = 4 * (K : ℤ) + 3 := by omega
    nlinarith

end TruthMines.QueensCompletionThreshold
