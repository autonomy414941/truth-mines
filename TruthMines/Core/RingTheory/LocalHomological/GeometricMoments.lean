module

public import TruthMines.Core.RingTheory.LocalHomological.GeometricWeights

@[expose] public section

namespace TruthMines.Core.RingTheory.LocalHomological

open Filter Finset
open scoped Topology

theorem summable_polynomial_geometric (q : ℕ) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^q * t^n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one q
    (show ‖t‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos ht])
  have hshift : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^q * t^(n+1)) :=
    h.comp_injective (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  convert hshift.mul_left t⁻¹ using 1
  funext n
  rw [pow_succ' t]
  field_simp [ht.ne']

/-- The polynomial moment of a one-sided geometric sequence. -/
noncomputable def polynomialMoment (q : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((n+1 : ℕ) : ℝ)^q * t^n

theorem polynomialMoment_ge_one (q : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    1 ≤ polynomialMoment q t := by
  have h := (summable_polynomial_geometric q ht ht').le_tsum 0
    (fun n _ => by positivity)
  simpa [polynomialMoment] using h

/-- Folding a summable nonnegative sequence around N duplicates at most
one copy of each distance. -/
theorem summable_fold_dist {g : ℕ → ℝ} (hg : Summable g) (N : ℕ) :
    Summable (fun n => g (Nat.dist n N)) := by
  apply (summable_nat_add_iff N).mp
  convert hg using 1
  funext n
  rw [Nat.dist_eq_sub_of_le_right (by omega : N ≤ n+N), Nat.add_sub_cancel]

theorem tsum_fold_dist_le {g : ℕ → ℝ} (hg : Summable g)
    (hnonneg : ∀ n, 0 ≤ g n) (N : ℕ) :
    (∑' n, g (Nat.dist n N)) ≤ 2 * ∑' n, g n := by
  have hs := summable_fold_dist hg N
  have hsplit := hs.sum_add_tsum_nat_add N
  have hfirst : (∑ n ∈ range N, g (Nat.dist n N)) ≤ ∑' n, g n := by
    have hinj : Set.InjOn (fun n => N-n) (↑(range N) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_range] at hx hy
      change N-x = N-y at hxy
      omega
    have heq : (∑ n ∈ range N, g (Nat.dist n N)) =
        ∑ m ∈ (range N).image (fun n => N-n), g m := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      apply sum_congr rfl
      intro n hn
      rw [Nat.dist_eq_sub_of_le (le_of_lt (mem_range.mp hn))]
    rw [heq]
    exact hg.sum_le_tsum _ (fun n _ => hnonneg n)
  have htail : (∑' n, g (Nat.dist (n+N) N)) = ∑' n, g n := by
    congr 1
    funext n
    rw [Nat.dist_eq_sub_of_le_right (by omega : N ≤ n+N), Nat.add_sub_cancel]
  rw [← hsplit, htail]
  linarith

theorem polynomial_window_bound (q : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (N : ℕ) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^q * window t N n) ∧
    (∑' n : ℕ, ((n+1 : ℕ) : ℝ)^q * window t N n) ≤
      2 * ((N+1 : ℕ) : ℝ)^q * polynomialMoment q t := by
  let g := fun n : ℕ => ((n+1 : ℕ) : ℝ)^q * t^n
  have hg := summable_polynomial_geometric q ht ht'
  have hf := summable_fold_dist hg N
  have hpoint : ∀ n : ℕ, ((n+1 : ℕ) : ℝ)^q * window t N n ≤
      ((N+1 : ℕ) : ℝ)^q * g (Nat.dist n N) := by
    intro n
    have hnd : n ≤ Nat.dist n N + N := Nat.dist_tri_left' n N
    have hnat : n+1 ≤ (N+1)*(Nat.dist n N+1) := by
      nlinarith
    have hreal : ((n+1 : ℕ) : ℝ) ≤ ((N+1 : ℕ) : ℝ) *
        ((Nat.dist n N+1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ)) hreal q
    rw [mul_pow] at hp
    unfold window g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le _)
  have hsum : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^q * window t N n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (window_nonneg ht.le _ _))
      hpoint (hf.mul_left _)
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' n, ((N+1 : ℕ) : ℝ)^q * g (Nat.dist n N) :=
      hsum.tsum_mono (hf.mul_left _) hpoint
    _ = ((N+1 : ℕ) : ℝ)^q * ∑' n, g (Nat.dist n N) := tsum_mul_left
    _ ≤ ((N+1 : ℕ) : ℝ)^q * (2 * ∑' n, g n) :=
      mul_le_mul_of_nonneg_left (tsum_fold_dist_le hg (fun n => by positivity) N)
        (by positivity)
    _ = _ := by rw [polynomialMoment]; ring

/-- Polynomial-degree q error profiles have a controlled normalized moment.
This is the estimate that lets one choose centers along an unbounded
polynomially normalized subsequence. -/
theorem coefficient_polynomial_moment {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (q N : ℕ) :
    Summable (fun n : ℕ => coefficient b r t N n * (((n+1 : ℕ) : ℝ)^q * r^n)) ∧
    (∑' n : ℕ, coefficient b r t N n * (((n+1 : ℕ) : ℝ)^q * r^n)) ≤
      2 * ((N+1 : ℕ) : ℝ)^q * polynomialMoment q t / mass b r t N := by
  have hp := mass_pos hb hr ht ht' hg N
  have heq : ∀ n : ℕ, coefficient b r t N n * (((n+1 : ℕ) : ℝ)^q * r^n) =
      (((n+1 : ℕ) : ℝ)^q * window t N n) / mass b r t N := by
    intro n
    unfold coefficient
    field_simp [hr.ne', hp.ne']
  simp_rw [heq]
  obtain ⟨hs,hbound⟩ := polynomial_window_bound q ht ht' N
  refine ⟨hs.div_const _, ?_⟩
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right hbound hp.le

end TruthMines.Core.RingTheory.LocalHomological
