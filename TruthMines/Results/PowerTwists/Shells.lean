module

public import TruthMines.Results.PowerTwists.Weights

/-!
# Counting the scales at fixed loss

The loss is the distance from the prescribed cost plus all
nonmaximizing coordinates. Record the cost instead of one
maximizing coordinate. Exactly b−1 coordinates of the resulting
code need a range growing with the prescribed cost.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {ι : Type} [Fintype ι] {c w : ι → ℕ} {α : ℝ}

def loss (c w : ι → ℕ) (α : ℝ) (T : ℕ) (t : ι → ℕ) :=
  (grade c t - T) + (T - grade c t) + ∑ i, if i ∈ maxima c w α then 0 else t i

private lemma recover_scale (hc : ∀ i, 0 < c i) (j : ι) {x y : ι → ℕ}
    (h : grade c x = grade c y) (he : ∀ i, i ≠ j → x i = y i) : x = y := by
  funext i
  by_cases hi : i = j
  · subst i
    unfold grade at h
    rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => c i*y i) (mem_univ j)] at h
    have hu : ∑ i ∈ univ.erase j, c i*x i = ∑ i ∈ univ.erase j, c i*y i :=
      sum_congr rfl fun i hi => by rw [he i (mem_erase.mp hi).1]
    rw [hu] at h
    exact Nat.eq_of_mul_eq_mul_left (hc j) (Nat.add_right_cancel h)
  exact he i hi

lemma shell_card (h : Optimum c w α) (T n : ℕ) (s : Finset (ι → ℕ))
    (hs : ∀ t ∈ s, loss c w α T t = n) :
    #s ≤ (2*n+1)^Fintype.card ι * (T+1)^(#(maxima c w α)-1) := by
  obtain ⟨j,hj⟩ := h.attained
  let S := (maxima c w α).erase j
  let code (t : ι → ℕ) (i : ι) := if i = j then grade c t + n - T else t i
  let width (i : ι) := (2*n+1) * (if i ∈ S then T+1 else 1)
  have he : #(Fintype.piFinset (fun i => range (width i))) =
      (2*n+1)^Fintype.card ι * (T+1)^(#(maxima c w α)-1) := by
    simp only [Fintype.card_piFinset,card_range,width,prod_mul_distrib,
      prod_ite_mem,univ_inter,prod_const,card_univ,S,card_erase_of_mem hj]
  rw [← he]
  apply card_le_card_of_injOn code
  · intro t ht
    have hl := hs t ht
    unfold loss at hl
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [mem_range]
    by_cases hi : i = j
    · subst i
      simp only [code,ite_true,width,S,notMem_erase,ite_false,mul_one]
      omega
    simp only [code,ite_eq_right hi,width]
    by_cases hu : i ∈ maxima c w α
    · rw [ite_eq_left (show i ∈ S from mem_erase.mpr ⟨hi,hu⟩)]
      have ht' : t i ≤ grade c t := (Nat.le_mul_of_pos_left _ (h.cost i)).trans
        (single_le_sum (f := fun i => c i*t i) (fun _ _ => Nat.zero_le _) (mem_univ i))
      have hv : T+n < (2*n+1)*(T+1) := by nlinarith
      omega
    rw [ite_eq_right (show i ∉ S from fun e => hu (mem_erase.mp e).2),mul_one]
    have hv := single_le_sum (f := fun i => if i ∈ maxima c w α then 0 else t i)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [ite_eq_right hu] at hv
    omega
  intro x hx y hy hxy
  apply recover_scale h.cost j
  · have h₁ := hs x hx
    have h₂ := hs y hy
    have hh := congrFun hxy j
    simp only [code,ite_true] at hh
    unfold loss at h₁ h₂
    omega
  intro i hi
  simpa only [code,ite_eq_right hi] using congrFun hxy i

end PowerTwists
