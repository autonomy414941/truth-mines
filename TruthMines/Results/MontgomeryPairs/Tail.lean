module

public import TruthMines.Results.MontgomeryPairs.Global
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic tail bound from the near-pair count

Write v(j) for the population within δ of point j, including j.
In a strip of width δ the sum of 1/v(j) is at most one. A telescoping
estimate bounds a whole row after this weighting. Symmetrizing the
ratios v(i)/v(j) then controls the unweighted double sum.
-/

@[expose] public section

noncomputable section

open Finset

namespace TruthMines.Results.MontgomeryPairs

def far (δ x : ℝ) : ℝ := if δ < |x| then 1/x^2 else 0

theorem far_nn (δ x : ℝ) : 0 ≤ far δ x := by
  unfold far
  split <;> positivity

private def side (δ x : ℝ) : ℝ := if δ < x then 1/x^2 else 0

private theorem telescoping {t δ : ℝ} (ht : 1 ≤ t) (hd : 0 < δ) :
    1/(t*δ)^2 ≤ 2/δ^2 * (1/t - 1/(t+1)) := by
  have hp := zero_lt_one.trans_le ht
  field_simp
  linarith

private theorem row_side {s : Finset ℕ} {u v : ℕ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hu : ∀ i ∈ s, ((s.filter (fun j => |u i-u j| ≤ δ)).card : ℝ) ≤ v i) :
    ∑ i ∈ s, side δ (u i) / v i ≤ 2/δ^2 := by
  let R (t : ℝ) := s.filter (fun i => u i ≤ t*δ)
  let f (i : ℕ) := side δ (u i) / v i
  have step {t : ℝ} (ht : 1 ≤ t) :
      ∑ i ∈ R (t+1) \ R t, f i ≤ 1/(t*δ)^2 := by
    let B := R (t+1) \ R t
    have mem {i : ℕ} (hi : i ∈ B) : i ∈ s ∧ t*δ < u i ∧ u i ≤ (t+1)*δ := by
      simp only [B,R,mem_sdiff,mem_filter] at hi
      exact ⟨hi.1.1, lt_of_not_ge (fun h => hi.2 ⟨hi.1.1,h⟩),hi.1.2⟩
    rcases B.eq_empty_or_nonempty with h | h
    · change ∑ i ∈ B, f i ≤ _
      rw [h, sum_empty]
      positivity
    have hp : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr h)
    have hh (i : ℕ) (hi : i ∈ B) : f i ≤ 1/(t*δ)^2/B.card := by
      obtain ⟨his,h₁,h₂⟩ := mem hi
      have hb : B ⊆ s.filter (fun j => |u i-u j| ≤ δ) := by
        intro j hj
        obtain ⟨hjs,h₃,h₄⟩ := mem hj
        exact mem_filter.mpr ⟨hjs, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hv := (Nat.cast_le.mpr (card_le_card hb)).trans (hu i his)
      have hd' := le_mul_of_one_le_left hd.le ht
      rw [show f i = 1/(u i)^2/v i by simp [f,side,hd'.trans_lt h₁]]
      apply (div_le_div_of_nonneg_left (by positivity) hp hv).trans
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one (pow_pos (hd.trans_le hd') _)
          (pow_le_pow_left₀ (hd.trans_le hd').le h₁.le 2)) hp.le
    apply (sum_le_card_nsmul B f _ hh).trans_eq
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
  have bound (n : ℕ) :
      ∑ i ∈ R (n+1), f i ≤ 2/δ^2 * (1-1/(n+1 : ℝ)) := by
    induction n with
    | zero =>
      norm_num
      apply sum_nonpos
      intro i hi
      have hi' : u i ≤ δ := by simpa using (mem_filter.mp hi).2
      simp [f,side,not_lt.mpr hi']
    | succ n ih =>
      have ht : (1:ℝ) ≤ n+1 := by simp
      have hs : R (n+1) ⊆ R (n+1+1) := by
        intro i hi
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨h₁,by linarith⟩
      rw [Nat.cast_succ, ← sum_sdiff hs]
      linarith only [ih, (step ht).trans (telescoping ht hd)]
  obtain ⟨a,ha⟩ := (s.finite_toSet.image (fun i => u i/δ)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge a
  have eq : R (n+1) = s := by
    apply filter_true_of_mem
    intro i hi
    have hb : u i/δ ≤ a := ha ⟨i,hi,rfl⟩
    exact (div_le_iff₀ hd).mp (by linarith)
  have he := bound n
  rw [eq] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

private theorem split_far {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    far δ x = side δ x + side δ (-x) := by
  unfold far side
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, ite_eq_right (show ¬ δ < -x by linarith), add_zero]
  · rw [abs_of_nonpos h, ite_eq_right (show ¬ δ < x by linarith), zero_add, neg_sq]

private theorem ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    2*u ≤ a*(u/b) + b*(u/a) := by
  field_simp
  nlinarith only [mul_nonneg hu (sq_nonneg (a-b))]

private theorem distribution (s : Finset ℕ) (x : ℕ → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∑ i ∈ s, ∑ j ∈ s, far δ (x i - x j) ≤
      (∑ i ∈ s, ((s.filter (fun j => |x i-x j| ≤ δ)).card : ℝ)) * (4/δ^2) := by
  let v (i : ℕ) : ℝ := ((s.filter (fun j => |x i-x j| ≤ δ)).card : ℝ)
  let A (i j : ℕ) := v i * (far δ (x i - x j) / v j)
  have hv (i : ℕ) (hi : i ∈ s) : 0 < v i :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by simpa using hd.le⟩⟩)
  have row (i : ℕ) (hi : i ∈ s) : ∑ j ∈ s, A i j ≤ v i * (4/δ^2) := by
    unfold A
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hv i hi).le
    simp_rw [split_far hd,add_div]
    rw [sum_add_distrib, show (4:ℝ)/δ^2 = 2/δ^2 + 2/δ^2 by ring]
    apply add_le_add
    · apply row_side hd (u := fun j => x i-x j)
      intro j _
      simp only [sub_sub_sub_cancel_left, abs_sub_comm (x _) (x j)]
      exact le_rfl
    · apply row_side hd (u := fun j => -(x i-x j))
      intro j _
      simp only [neg_sub,sub_sub_sub_cancel_right]
      exact le_rfl
  have hh (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      2 * far δ (x i - x j) ≤ A i j + A j i := by
    unfold A
    rw [show far δ (x j - x i) = far δ (x i - x j) by
      rw [far,far,abs_sub_comm,sub_sq_comm]]
    exact ratio (hv i hi) (hv j hj) (far_nn _ _)
  have he := sum_le_sum (s := s) (fun i hi => sum_le_sum (s := s) (hh i hi))
  simp only [← mul_sum,sum_add_distrib] at he
  rw [sum_comm (f := fun i j => A j i)] at he
  have ht := sum_le_sum row
  rw [← sum_mul] at ht
  change _ ≤ (∑ i ∈ s, v i) * (4/δ^2)
  linarith only [he,ht]

theorem Spectrum.near_card (z : Spectrum) (T : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∑ i ∈ range (z.n T), (((range (z.n T)).filter
      (fun j => |z.freq T i j| ≤ δ)).card : ℝ) = z.closePairs T δ + z.n T := by
  let s := range (z.n T)
  have eq (i : ℕ) (hi : i ∈ s) :
      s.filter (fun j => |z.freq T i j| ≤ δ) =
        insert i (s.filter (fun j => j ≠ i ∧ |z.freq T i j| ≤ δ)) := by
    ext j
    by_cases h : j = i
    · simp [h,hi,Spectrum.freq,hd.le]
    · simp [h]
  have hc : (z.n T : ℝ) = ∑ _i ∈ s, (1:ℝ) := by simp [s]
  unfold closePairs
  conv_rhs => rhs; rw [hc]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  change ((s.filter (fun j => |z.freq T i j| ≤ δ)).card : ℝ) = _
  rw [eq i hi, card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]

theorem Spectrum.far_le (z : Spectrum) (T : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), far δ (z.freq T i j) ≤
      (z.closePairs T δ + z.n T) * (4/δ^2) := by
  let s := range (z.n T)
  have ht := distribution s (fun i => Real.log T * z.γ i) hd
  simp only [← mul_sub] at ht
  unfold Spectrum.freq
  apply ht.trans_eq
  congr 1
  exact z.near_card T hd

end TruthMines.Results.MontgomeryPairs
