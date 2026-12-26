module

public import TruthMines.Results.Cobham.Reachability

/-!
# Dominating the whole substitution by its returning branches

If an envelope grows by at least the alphabet size plus one over p
steps and dominates every reachable branching letter, it dominates
every reachable letter up to a constant. Induct on the size of the
descendant set, then on time in steps of p. In the same component
each letter has multiplicity at most one unless the starting letter
already branches.
-/

public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open Filter Finset
open scoped Classical

variable {A : Type} [Fintype A] {σ : A → List A} {a : A}

private theorem estimate_step (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n)
    (p : ℕ) (hp : 0 < p) (hstep : ∀ n, (Fintype.card A + 1 : ℝ) * H n ≤ H (n+p))
    {C : ℝ} (hC : 1 ≤ C) (k : ℕ)
    (hsmall : ∀ b, Reach σ a b → (descendants σ b).card ≤ k →
      ∀ n, (len σ b n : ℝ) ≤ C * H n)
    (n : ℕ) (b : A) (hab : Reach σ a b) (hnb : ¬ Branch σ b)
    (hb : (descendants σ b).card ≤ k + 1)
    (hprev : ∀ c, Reach σ a c → (descendants σ c).card ≤ k+1 →
      (len σ c n : ℝ) ≤ ((bound σ : ℝ) ^ p * C) * H n) :
    (len σ b (n+p) : ℝ) ≤ ((bound σ : ℝ) ^ p * C) * H (n+p) := by
  let D := (bound σ : ℝ) ^ p * C
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hd : 0 ≤ D := by unfold D; positivity
  have hn := zero_le_one.trans (hH n)
  let N (c : A) := ((word σ p b).count c : ℝ)
  have he (c : A) : N c * len σ c n ≤ D * H n + N c * (C * H n) := by
    have hc' : 0 ≤ N c := Nat.cast_nonneg _
    by_cases h : c ∈ word σ p b
    · have hbc : Reach σ b c := ⟨p,h⟩
      by_cases hcb : Reach σ c b
      · have hm : N c ≤ 1 := by unfold N; exact_mod_cast count_le_one hnb hcb p hp
        have hcard : (descendants σ c).card ≤ (descendants σ b).card :=
          card_le_card fun d h => (mem_descendants ..).mpr (hbc.trans ((mem_descendants ..).mp h))
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hm).trans
          (hprev _ (hab.trans hbc) (hcard.trans hb))
      · have hsmall' := hbc.fewer hcb
        exact le_add_of_nonneg_of_le (mul_nonneg hd hn)
          (mul_le_mul_of_nonneg_left (hsmall c (hab.trans hbc) (by omega) n) hc')
    · have hz : N c = 0 := by simp [N,List.count_eq_zero.mpr h]
      rw [hz,zero_mul,zero_mul,add_zero]
      exact mul_nonneg hd hn
  have hs : ∑ c, N c = len σ b p := by
    unfold N
    rw [← Nat.cast_sum,sum_count]
    rfl
  have hm : (len σ b p : ℝ) ≤ (bound σ : ℝ) ^ p := by exact_mod_cast len_le σ b p
  have hle : (len σ b p : ℝ) * (C * H n) ≤ D * H n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hc) hn
  conv_lhs => rw [Nat.add_comm,len_add,Nat.cast_sum]
  simp only [Nat.cast_mul]
  refine (Finset.sum_le_sum (fun c _ => he c)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul,hs]
  calc
    _ ≤ (Fintype.card A : ℝ) * (D * H n) + D * H n := add_le_add le_rfl hle
    _ = D * ((Fintype.card A + 1 : ℝ) * H n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hstep n) hd

theorem dominate (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n)
    (p : ℕ) (hp : 0 < p) (hstep : ∀ n, (Fintype.card A + 1 : ℝ) * H n ≤ H (n+p))
    (hB : ∀ b, Reach σ a b → Branch σ b → ∀ n, (len σ b n : ℝ) ≤ H n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, (len σ a n : ℝ) ≤ C * H n := by
  have aux (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ b, Reach σ a b → (descendants σ b).card ≤ k → ∀ n, (len σ b n : ℝ) ≤ C * H n := by
    induction k with
    | zero =>
      exact ⟨1,le_rfl,fun b _ hb => ((descendants_pos σ b).not_ge hb).elim⟩
    | succ k ih =>
      obtain ⟨C,hC,hsmall⟩ := ih
      have hm : 1 ≤ (bound σ : ℝ) := by exact_mod_cast one_le_bound σ
      have hD := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := p) hm) hC
      refine ⟨_,hD,?_⟩
      intro b hab hb n
      induction n using Nat.strong_induction_on generalizing b with
      | h n ih =>
        by_cases hbr : Branch σ b
        · exact (hB b hab hbr n).trans (le_mul_of_one_le_left (zero_le_one.trans (hH n)) hD)
        by_cases h : n < p
        · have hl : (len σ b n : ℝ) ≤ (bound σ : ℝ) ^ n := by exact_mod_cast len_le σ b n
          exact (hl.trans (pow_le_pow_right₀ hm h.le)).trans
            ((le_mul_of_one_le_right (by positivity) hC).trans
              (le_mul_of_one_le_right (zero_le_one.trans hD) (hH n)))
        obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
        exact estimate_step H hH p hp hstep hC k hsmall m b hab hbr hb (ih m (by omega))
  obtain ⟨C,hC,h⟩ := aux (descendants σ a).card
  exact ⟨C,hC,h a (reach_self σ a) le_rfl⟩

end TruthMines.Cobham.Morphism
