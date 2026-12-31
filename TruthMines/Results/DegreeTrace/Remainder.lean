module

public import TruthMines.Results.DegreeTrace.Envelope

/-!
# Induction for the error of the symmetrized expansion
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

lemma observe_bounded (p : Parameter) (B : ℕ) (S : Finset ℕ) {f : Test} (hf : bounded f) :
    bounded (fun i => observe p B S (translate i f)) :=
  fun i => abs_mean _ fun _ _ => translate_bounded hf i _

lemma propagate {g u : ℕ → ℝ} (h : Smooth p L δ) (hb : j*L ≤ B)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : ∀ i, |X*g i-u i| ≤ X*Y) (a : ℕ) :
    |X*((a.choose j:ℝ)*kernel p B j g) - a.choose j*kernel p B j u| ≤
      X*((a.choose j:ℝ)*(δ^j*Y)) := by
  have hh := h.bound hu (mul_nonneg hX hY) hb
  rw [kernel_sub,kernel_mul] at hh
  rw [mul_left_comm X,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a.choose j:ℝ))]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma approximation_row {g : ℕ → ℝ} {u : ℕ → ℕ → ℝ}
    (h : Smooth p L δ) (ha : a ≤ k) (hb : d*L ≤ B) (hg : bounded g)
    (hX : 0 ≤ X) (hu : ∀ j < d, ∀ i, |X*g i-u j i| ≤ X*envelope k δ m (d-j)) :
    |X*(bin p (B+a)).E g - ∑ j ∈ range d, (a.choose j:ℝ)*kernel p B j (u j)| ≤
      X*envelope k δ (m+1) d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_step ha h.pos.le m d) hX)
  rw [mul_add,mul_sum]
  refine (abs_sub_le _ (X * (∑ j ∈ range d, (a.choose j:ℝ)*kernel p B j g)) _).trans
    (add_le_add ?_ ?_)
  · rw [← mul_sub,abs_mul,abs_of_nonneg hX]
    exact mul_le_mul_of_nonneg_left (h.taylor hg hb a) hX
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact propagate h ((Nat.mul_le_mul_right L (mem_range.mp hj).le).trans hb) hX
    (envelope_pos _ _ _ _).le (hu j (mem_range.mp hj)) a

lemma approximation (h : Smooth p L δ) (hs : S ⊆ range k) (hm : S.card = m)
    (hb : d*L ≤ B) (hd : d ≤ k) {f : Test} (hf : bounded f) :
    |(m.factorial:ℝ)*observe p B S f - expansion p B k d S f| ≤
      (m.factorial:ℝ)*envelope k δ m d := by
  induction m generalizing S d f with
  | zero =>
    have he := card_eq_zero.mp hm
    subst S
    by_cases hz : d = 0
    · subst d
      have hh : |observe p B ∅ f| ≤ 1 := abs_mean _ (fun x _ => hf x)
      simpa [expansion,cutoff,envelope] using hh
    simp [observe,components,law,expansion,words,cutoff,order,weight,injections,mixed,
      Nat.pos_of_ne_zero hz,(envelope_pos k δ 0 d).le]
  | succ m ih =>
    rw [expansion_step hm hd]
    have hcard (z : ℝ) : ((m+1).factorial:ℝ)*z = ∑ _ ∈ S, (m.factorial:ℝ)*z := by
      rw [sum_const,hm,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
    rw [hcard,hcard,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
    rw [observe_pick ha]
    refine approximation_row (u := fun j i =>
      expansion p B k (d-j) (S.erase a) (translate i f)) h (mem_range.mp (hs ha)).le hb
      (observe_bounded p B _ hf) (by positivity) ?_
    intro j _ i
    exact ih ((erase_subset _ _).trans hs) (by rw [card_erase_of_mem ha,hm]; omega)
      ((Nat.mul_le_mul_right _ (Nat.sub_le d j)).trans hb) ((Nat.sub_le d j).trans hd)
      (translate_bounded hf i)

lemma indistinguishable (h : Smooth p L δ) (hs : S ⊆ range k) (ht : T ⊆ range k)
    (hb : d*L ≤ B) (hd : d ≤ k) (he : Match S T d) {f : Test} (hf : bounded f) :
    |observe p B S f - observe p B T f| ≤ 2*envelope k δ S.card d := by
  have hh := approximation h hs rfl hb hd hf
  have hu := approximation h ht he.size.symm hb hd hf
  rw [he.expansion_eq] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (S.card.factorial:ℝ) by positivity)
  rw [← abs_of_pos (show 0 < (S.card.factorial:ℝ) by positivity),← abs_mul,mul_sub]
  rw [abs_of_pos (show 0 < (S.card.factorial:ℝ) by positivity),two_mul,mul_add]
  rw [abs_sub_comm] at hu
  exact (abs_sub_le _ _ _).trans (add_le_add hh hu)

end

end TruthMines.Results.DegreeTrace
