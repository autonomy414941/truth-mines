module

public import TruthMines.Results.UniformCantor.Row

/-!
# A finite counting bound for integer output vectors
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

open Real

variable {X J : Type*} [Fintype X] [Fintype J]

private theorem product_bound (v : X → J → ℤ) (hv : Function.Injective v)
    (c : J → ℤ → ℝ) (hc : ∀ i, Normalized (c i)) :
    ∑ x, exp (-(∑ i, c i (v x i))) ≤ 1 := by
  let s := univ.image (fun p : X × J => v p.1 p.2)
  let t := Fintype.piFinset (fun _ : J => s)
  have hs : univ.image v ⊆ t := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨(x,i),mem_univ _,rfl⟩
  let w (i : J) (j : ℤ) := exp (-c i j)
  have he : (∑ x, exp (-(∑ i, c i (v x i)))) =
      ∑ y ∈ univ.image v, ∏ i, w i (y i) := by
    rw [sum_image hv.injOn]
    simp only [← sum_neg_distrib,exp_sum,w]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun y _ _ =>
    prod_nonneg (fun _ _ => (exp_pos _).le))).trans ?_
  unfold t
  rw [sum_prod_piFinset s w]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) fun i _ => hc i s

/-- Injective output requires at least log |X| in average total code cost.
This only uses a tangent inequality for the exponential and finite sums. -/
theorem count [Nonempty X] (v : X → J → ℤ) (hv : Function.Injective v)
    (b : J → ℝ) (h : ∀ i, ∃ c : ℤ → ℝ, Normalized c ∧
      (∑ x, c (v x i)) ≤ Fintype.card X * b i) :
    log (Fintype.card X) ≤ ∑ i, b i := by
  choose c hc hb using h
  let N := (Fintype.card X:ℝ)
  let L (x : X) := ∑ i, c i (v x i)
  have hp : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have he (x : X) : log N - L x + 1 ≤ N * exp (-(L x)) := by
    have hh := add_one_le_exp (log N - L x)
    rwa [sub_eq_add_neg, exp_add,exp_log hp] at hh
  have h₁ := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,← mul_sum] at h₁
  have h₂ : N * ∑ x, exp (-L x) ≤ N := by
    simpa using mul_le_mul_of_nonneg_left (product_bound v hv c hc) hp.le
  have h₃ : (∑ x, L x) ≤ N * ∑ i, b i := by
    unfold L
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i _ => hb i
  apply le_of_mul_le_mul_left _ hp
  change N * log N - (∑ x, L x) + N * 1 ≤ N * ∑ x, exp (-L x) at h₁
  change N * log N ≤ _
  linarith only [h₁,h₂,h₃]

end TruthMines.Results.UniformCantor
