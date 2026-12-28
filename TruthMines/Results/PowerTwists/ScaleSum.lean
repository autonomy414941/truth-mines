module

public import TruthMines.Results.PowerTwists.Decay

/-!
# Summing all dyadic scales with sharp logarithmic order
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

private lemma sum_losses (l : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (fun n : ℕ => (2*(n:ℝ)+1)^l * q^n) := by
  have hh := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one l (r := q) (by rwa [Real.norm_eq_abs,abs_of_pos hq]))
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hh.mul_left ((2:ℝ)^l/q))
  intro n
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  apply le_trans (b := (2*((n:ℝ)+1))^l * q^n)
  · gcongr; linarith
  rw [mul_pow]
  exact le_of_eq (by field_simp)

variable {ι : Type} [Fintype ι] {c w : ι → ℕ} {α β : ℝ}

/-- The bound is uniform over all finite subsets of the orthant. -/
theorem sum_scales (h : Optimum c w α) (hl : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) (s : Finset (ι → ℕ)),
      ∑ t ∈ s, scaleTerm c w β T t ≤
        C * (2:ℝ)^(α*T) * ((T:ℝ)+1)^(#(maxima c w α)-1) := by
  obtain ⟨q,hq,hq',hu⟩ := decay h hl
  let f (n : ℕ) := (2*(n:ℝ)+1)^Fintype.card ι * q^n
  have hf : Summable f := sum_losses _ hq hq'
  have hn (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hv : 0 ≤ ∑' n, f n := tsum_nonneg hn
  refine ⟨(∑' n, f n)+1,by positivity,?_⟩
  intro T s
  let L := loss c w α T
  have he := hf.sum_le_tsum (s.image L) (fun n _ => hn n)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (he.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) (by positivity))
  rw [← sum_fiberwise_of_maps_to (fun i (hi : i ∈ s) => mem_image_of_mem L hi),
    sum_mul,sum_mul]
  apply sum_le_sum
  intro n _
  let u := s.filter (fun t => L t = n)
  have hl' (t : ι → ℕ) (ht : t ∈ u) : loss c w α T t = n := (mem_filter.mp ht).2
  have hc := Nat.cast_le (α := ℝ) |>.mpr (shell_card h T n u hl')
  push_cast at hc
  change ∑ t ∈ u, _ ≤ _
  apply le_trans (sum_le_sum (g := fun _ => (2:ℝ)^(α*T) * q^n) (fun t ht => by
    simpa only [hl' t ht] using hu T t))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by unfold f; ring)

end PowerTwists
