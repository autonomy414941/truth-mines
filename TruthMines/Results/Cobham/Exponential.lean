module

public import TruthMines.Results.Cobham.Dominance

/-!
# Uniform amplification at a bounded delay

Any exponential growth on a subsequence forces a reachable returning
branch. The total length of the branching letters doubles over a
fixed period and is comparable to the length of the starting letter.
-/

public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open Filter Finset
open scoped Classical

variable {A : Type} [Fintype A] {σ : A → List A} {a : A}

theorem Exponential.branch (h : Exponential σ a) :
    ∃ b, Reach σ a b ∧ Branch σ b := by
  obtain ⟨r,hr,hf⟩ := h
  obtain ⟨c,hc,hcr⟩ := exists_between hr
  have hc' : 0 < c := zero_lt_one.trans hc
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (Fintype.card A + 1 : ℝ) hc
  have hp' : 0 < p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hp
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]
  have hs (n : ℕ) : (Fintype.card A + 1 : ℝ) * c ^ n ≤ c ^ (n + p) := by
    rw [Nat.add_comm n p,pow_add]
    exact mul_le_mul_of_nonneg_right hp.le (by positivity)
  by_contra hn
  obtain ⟨C,_,hb⟩ := dominate (σ := σ) (a := a) (fun n => c^n)
    (fun _ => one_le_pow₀ hc.le) p hp' hs (fun b h₁ h₂ => (hn ⟨b,h₁,h₂⟩).elim)
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc').mpr hcr)
  obtain ⟨n,hmin,hmax⟩ := (hf.and_eventually (ht.eventually (eventually_gt_atTop C))).exists
  rw [div_pow, lt_div_iff₀ (by positivity)] at hmax
  exact hmax.not_ge (hmin.trans (hb n))

theorem comparable (σ : A → List A) (a : A) :
    ∃ D : ℕ, ∀ n, (∑ b ∈ descendants σ a, len σ b n) ≤ len σ a n * D := by
  have hx (b : A) : ∃ C : ℕ, Reach σ a b → ∀ n, len σ b n ≤ len σ a n * C := by
    by_cases h : Reach σ a b
    · obtain ⟨C,hC⟩ := h.compare
      exact ⟨C,fun _ => hC⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose C hC using hx
  refine ⟨∑ b ∈ descendants σ a, C b,fun n => ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb => hC b ((mem_descendants ..).mp hb) n

theorem Exponential.amplify (h : Exponential σ a) (L : ℕ) :
    ∃ t : ℕ, ∀ n, L * len σ a n ≤ len σ a (n+t) := by
  let B := (descendants σ a).filter (Branch σ)
  let H (n : ℕ) := ∑ b ∈ B, len σ b n
  have hB (b : A) (hr : Reach σ a b) (hb : Branch σ b) (n : ℕ) : len σ b n ≤ H n :=
    Finset.single_le_sum (f := fun b => len σ b n) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨(mem_descendants ..).mpr hr,hb⟩)
  obtain ⟨b,hr,hb⟩ := h.branch
  have hpos (n : ℕ) : 1 ≤ H n := (hb.positive n).trans_le (hB b hr hb n)
  obtain ⟨m,hm,hd⟩ := common_period σ
  have hs (n : ℕ) : 2 * H n ≤ H (n+m) := by
    unfold H
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => hd c (mem_filter.mp hc).2 n
  let j := Fintype.card A + 1
  have hp (n : ℕ) : (Fintype.card A + 1 : ℝ) * H n ≤ (H (n+j*m) : ℝ) := by
    have hu := (Nat.mul_le_mul_right (H n) (Nat.lt_two_pow_self (n := j)).le).trans
      (double_many hs n j)
    unfold j at hu ⊢
    exact_mod_cast hu
  obtain ⟨C,_,hC⟩ := dominate (σ := σ) (a := a) (fun n => H n)
    (fun n => by exact_mod_cast hpos n) (j*m) (Nat.mul_pos (Nat.succ_pos _) hm) hp
    (fun c h₁ h₂ n => by exact_mod_cast hB c h₁ h₂ n)
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have hn (n : ℕ) : len σ a n ≤ N * H n := by
    exact_mod_cast (hC n).trans (mul_le_mul_of_nonneg_right hN.le (Nat.cast_nonneg (H n)))
  obtain ⟨D,hD⟩ := comparable σ a
  let i := L * N * D
  refine ⟨i*m,fun n => ?_⟩
  have hh : H (n+i*m) ≤ len σ a (n+i*m) * D :=
    (Finset.sum_le_sum_of_subset (filter_subset _ _)).trans (hD _)
  have hdp : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hh
    exact (hpos _).not_gt (Nat.lt_succ_of_le hh)
  apply Nat.le_of_mul_le_mul_right _ hdp
  calc
    _ ≤ L * (N * H n) * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hn n))
    _ = i * H n := by unfold i; ring
    _ ≤ 2 ^ i * H n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ _ := (double_many hs n i).trans hh

end TruthMines.Cobham.Morphism
