module

public import TruthMines.Results.PowerTwists.ProductSieve

/-!
# Disjoint multiplicative windows

Trim a thin initial slice off each coordinate of a rectangle.
For a fixed sufficiently large base K, a positive proportion of
the original volume still consists of squarefree products.
-/

@[expose] public section

open Filter Finset SquarefreeBoxes
open scoped Classical Topology

noncomputable section

namespace PowerTwists

variable {ι : Type} [Fintype ι] {K : ℕ} {u v x : ι → ℕ}

def window (K : ℕ) (u : ι → ℕ) :=
  (admissible fun i => K ^ u i).filter (fun x => ∀ i, K^(u i - 1) ≤ x i)

lemma mem_window : x ∈ window K u ↔
    ((∀ i, x i < K^u i) ∧ Squarefree (∏ i, x i)) ∧ ∀ i, K^(u i-1) ≤ x i :=
  by rw [window,mem_filter,mem_admissible]

lemma windows_disjoint (hK : 1 < K) (hx : x ∈ window K u) (hy : x ∈ window K v) : u = v := by
  obtain ⟨⟨h₁,_⟩,h₂⟩ := mem_window.mp hx
  obtain ⟨⟨h₃,_⟩,h₄⟩ := mem_window.mp hy
  funext i
  have h := (pow_lt_pow_iff_right₀ hK).mp ((h₄ i).trans_lt (h₁ i))
  have h' := (pow_lt_pow_iff_right₀ hK).mp ((h₂ i).trans_lt (h₃ i))
  omega

private def slice (K : ℕ) (u : ι → ℕ) (i : ι) :=
  rect (fun j => K^(u j - if j = i then 1 else 0))

private lemma slice_size (hu : ∀ i, 0 < u i) (i : ι) :
    #(slice K u i) * K = ∏ j, K^u j := by
  rw [slice,card_rect,prod_pow_eq_pow_sum,← pow_succ,prod_pow_eq_pow_sum]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ u (mem_univ i),
    ite_eq_left (rfl : i = i),add_assoc,Nat.sub_add_cancel (hu i)]
  congr 1
  exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1,Nat.sub_zero]

private lemma cover (K : ℕ) (u : ι → ℕ) :
    #(admissible (fun i => K^u i)) ≤ #(window K u) + ∑ i, #(slice K u i) := by
  apply le_trans (b := #(window K u ∪ univ.biUnion (slice K u)))
  · apply card_le_card
    intro x hx
    by_cases h : ∀ i, K^(u i - 1) ≤ x i
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_rect.mpr ?_⟩)
    intro j
    split
    · rename_i he; rw [he]; exact hi
    rw [Nat.sub_zero]
    exact (mem_admissible.mp hx).1 j
  exact (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)

theorem many_windows (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ K : ℕ, 1 < K ∧ ∃ c : ℝ, 0 < c ∧ ∀ u : ι → ℕ, (∀ i, 0 < u i) →
      c * (K:ℝ)^(∑ i, u i) ≤ #(window K u) := by
  obtain ⟨c,hc,N,h⟩ := product_density ι
  obtain ⟨K,hK⟩ := exists_nat_gt (max (max (1:ℝ) N) (Fintype.card ι / (c/2)))
  obtain ⟨hK',hK''⟩ := max_lt_iff.mp hK
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hK'
  have hk : 1 < K := by exact_mod_cast h₁
  have h₀ : 0 < K := by omega
  have hn : N ≤ K := by exact_mod_cast h₂.le
  refine ⟨K,hk,c/2,by positivity,?_⟩
  intro u hu
  let V := (K:ℝ)^(∑ i, u i)
  have he := h (fun i => K ^ u i) (fun i => hn.trans (Nat.le_self_pow (hu i).ne' _))
  simp only [Nat.cast_pow,prod_pow_eq_pow_sum] at he
  have hs : (∑ i, (#(slice K u i):ℝ)) * K = Fintype.card ι * V := by
    rw [sum_mul]
    simp only [← Nat.cast_mul,slice_size hu,prod_pow_eq_pow_sum,sum_const,card_univ,
      nsmul_eq_mul,Nat.cast_pow,V]
  have hd := Nat.cast_le (α := ℝ) |>.mpr (cover K u)
  rw [Nat.cast_add,Nat.cast_sum] at hd
  rw [div_lt_iff₀ (by positivity)] at hK''
  have hb : (∑ i, (#(slice K u i):ℝ)) ≤ c/2 * V := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (K:ℝ))
    rw [hs]
    exact (mul_le_mul_of_nonneg_right hK''.le (by unfold V; positivity : 0 ≤ V)).trans_eq (by ring)
  unfold V at hb
  linarith only [he,hd,hb]

end PowerTwists
