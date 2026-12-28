module

public import TruthMines.Results.PowerTwists.Weights

/-!
# Many distinct maximizing boxes

Allow b−1 free coordinates to vary, in steps divisible by the
cost of one distinguished maximizer. That coordinate can then
complete the total cost exactly. A fixed positive offset in
every coordinate allows a uniform rectangular density estimate.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {ι : Type} [Fintype ι] {c w : ι → ℕ} {α : ℝ}

private lemma budget_codes (j : ι) (hj : j ∈ maxima c w α) (n : ℕ) :
    ∃ S : Finset (ι → ℕ), #S = (n+1)^(#(maxima c w α)-1) ∧ ∀ x ∈ S,
      x j = 0 ∧ grade c x ≤ (∑ i, c i)*n ∧ (grade w x:ℝ) = α*grade c x := by
  let U := (maxima c w α).erase j
  let R (i : ι) := range (if i ∈ U then n+1 else 1)
  refine ⟨Fintype.piFinset R,?_,?_⟩
  · simp only [Fintype.card_piFinset,R,card_range,prod_ite_mem,univ_inter,prod_const,U,
      card_erase_of_mem hj]
  intro x hx
  have he (i : ι) := mem_range.mp (show x i ∈ R i from Fintype.mem_piFinset.mp hx i)
  have hz (i : ι) (hi : i ∉ U) : x i = 0 := by
    have hu := he i
    rw [ite_eq_right hi] at hu
    omega
  refine ⟨hz j (by simp [U]),?_,?_⟩
  · rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    have hh := he i
    split at hh <;> omega
  simp only [grade,Nat.cast_sum,Nat.cast_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · rw [mem_maxima.mp (mem_erase.mp hi).2,mul_assoc]
  simp [hz i hi]

private def fill (c : ι → ℕ) (j : ι) (n : ℕ) (x : ι → ℕ) (i : ι) :=
  1 + c j * x i + if i = j then (∑ l, c l)*n - grade c x else 0

private lemma filled_grade (c w : ι → ℕ) (j : ι) (n : ℕ) (x : ι → ℕ) :
    grade w (fill c j n x) = (∑ i, w i) + c j * grade w x +
      w j * ((∑ i, c i)*n - grade c x) := by
  simp only [grade,fill,mul_add,mul_one,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,mul_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

theorem lower_scales (h : Optimum c w α) :
    ∃ A B : ℕ, 0 < B ∧ ∀ n : ℕ, ∃ S : Finset (ι → ℕ),
      #S = (n+1)^(#(maxima c w α)-1) ∧ ∀ t ∈ S,
      (∀ i, 0 < t i) ∧ grade c t = A+B*n ∧ α*(B*n:ℕ) ≤ (grade w t:ℝ) := by
  obtain ⟨j,hj⟩ := h.attained
  have hj' := h.cost j
  have hs : 0 < ∑ i, c i := hj'.trans_le
    (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ j))
  refine ⟨∑ i, c i,c j*(∑ i, c i),by positivity,?_⟩
  intro n
  obtain ⟨S,hS,he⟩ := budget_codes j hj n
  have hi : Set.InjOn (fill c j n) ↑S := by
    intro x hx y hy hxy
    funext i
    by_cases h₀ : i = j
    · subst i; rw [(he x hx).1,(he y hy).1]
    have hh := congrFun hxy i
    simp only [fill,ite_eq_right h₀,add_zero,add_right_inj] at hh
    exact Nat.eq_of_mul_eq_mul_left hj' hh
  refine ⟨S.image (fill c j n),(card_image_of_injOn hi).trans hS,?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨_,hl,hw⟩ := he x hx
  refine ⟨fun i => by unfold fill; omega,?_,?_⟩
  · rw [filled_grade,add_assoc,← mul_add,Nat.add_sub_of_le hl,mul_assoc]
  rw [filled_grade,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_mul,mem_maxima.mp hj,hw]
  linarith only [Nat.cast_nonneg (α := ℝ) (∑ i, w i)]

end PowerTwists
