module

public import TruthMines.Results.CompressionRate.Basic

/-!
# Tensorizing the single-copy bound

Whatever dependencies a decoder introduces between blocks, its success
weight on a fixed message against a product distribution factors. This
forces the normalized size of every finite power to pass the test.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

open CubeJoin

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {F : Finset (Finset X)}

theorem load_nonneg {w : Obs F → ℝ} (hw : ∀ s, 0 ≤ w s) (T g : Finset X) :
    0 ≤ load w T g :=
  sum_nonneg fun s _ => by split <;> simp [hw]

theorem best_response (w : Obs F → ℝ) :
    ∃ D : Finset X → Finset X, ∀ T g, load w T g ≤ load w T (D T) := by
  classical
  have aux (T : Finset X) : ∃ h, ∀ g, load w T g ≤ load w T h := by
    obtain ⟨h, _, hh⟩ := univ.exists_max_image (load w T) univ_nonempty
    exact ⟨h, fun g => hh g (mem_univ _)⟩
  exact Classical.axiomOfChoice aux

private theorem fixed_message (w : Obs F → ℝ) (u g : Word X n) :
    (∏ i, load w (u i) (g i)) =
      ∑ s : Fin n → Obs F, if ∀ i, Hit (s i) (u i) (g i) then ∏ i, w (s i) else 0 := by
  unfold load
  rw [Fintype.prod_sum]
  simp only [Fintype.prod_ite_zero]
  apply sum_congr rfl
  intro s _
  by_cases h : ∀ i, Hit (s i) (u i) (g i) <;> simp [h]

private theorem prod_sum_pow {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ a, f a) ^ n = ∑ a : Fin n → α, ∏ i, f (a i) := by
  simpa using Fintype.prod_sum (fun (_ : Fin n) a => f a)

private theorem table_lower (F : Finset (Finset X)) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (w : Obs F → ℝ) (hw : ∀ s, 0 ≤ w s) :
    ∃ D : Finset X → Finset X,
      exp (-t * size F n) * (∑ s, w s) ^ n ≤
        (∑ T, exp (-t * T.card) * load w T (D T)) ^ n := by
  classical
  obtain ⟨D, hD⟩ := best_response w
  refine ⟨D, ?_⟩
  obtain ⟨G, hG⟩ := exists_table F n
  rw [prod_sum_pow w, prod_sum_pow (fun T => exp (-t * T.card) * load w T (D T)), mul_sum]
  calc
    _ ≤ ∑ s : Fin n → Obs F, ∑ u : Word X n,
        exp (-t * cost u) * (if ∀ i, Hit (s i) (u i) (G u i) then ∏ i, w (s i) else 0) := by
      apply sum_le_sum
      intro s _
      obtain ⟨u, hu, hg⟩ := hG s
      have hw' : 0 ≤ ∏ i, w (s i) := prod_nonneg fun _ _ => hw _
      refine le_trans ?_ (single_le_sum (f := fun u : Word X n =>
        exp (-t * cost u) * (if ∀ i, Hit (s i) (u i) (G u i) then ∏ i, w (s i) else 0))
        (fun _ _ => mul_nonneg (exp_pos _).le (by split <;> simp [hw'])) (mem_univ u))
      rw [ite_eq_left hg]
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.2 (mul_le_mul_of_nonpos_left (by exact_mod_cast hu) (by linarith))) hw'
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro u _
      rw [← mul_sum, ← fixed_message, prod_mul_distrib, ← exp_sum, ← mul_sum, cost,
        Nat.cast_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact Finset.prod_le_prod₀ (fun _ _ => load_nonneg hw _ _) fun i _ => hD _ _

/-- A scheme on any positive power certifies the test at its average cost. -/
theorem test_size_div (F : Finset (Finset X)) {n : ℕ} (hn : 0 < n) :
    Test F (size F n / (n : ℝ)) := by
  intro t ht w hw
  obtain ⟨D, h⟩ := table_lower F n t ht w hw
  refine ⟨D, ?_⟩
  apply le_of_pow_le_pow_left₀ hn.ne'
  · exact sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (load_nonneg hw _ _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [mul_pow, ← exp_nat_mul,
    show (n : ℝ) * (-t * (size F n / (n : ℝ))) = -t * size F n by field_simp]
  exact h

/-- The counting bound on the disjoint union of n shattered sets. -/
theorem vc_le_size (hF : F.Nonempty) (n : ℕ) : n * F.vcDim ≤ size F n := by
  have h : F.shatterer.Nonempty := ⟨∅, mem_shatterer.2 (shatters_empty.2 hF)⟩
  obtain ⟨S, hs, hS⟩ := F.shatterer.exists_mem_eq_sup h card
  let A := combine (fun _ : Fin n => S)
  have sh : (power F n).Shatters A := by
    intro P hp
    have row (i : Fin n) : ∃ f ∈ F, S ∩ f = splitSet P i := by
      apply mem_shatterer.1 hs
      exact fun _ hx => mem_combine.1 (hp (mem_splitSet.1 hx))
    choose f hf he using row
    refine ⟨combine f, by simpa, ?_⟩
    ext ⟨i,x⟩
    simpa only [A, mem_inter, mem_combine, mem_splitSet] using Finset.ext_iff.1 (he i) x
  have hc : A.card = n * F.vcDim := by simp [A, cost, vcDim, hS]
  exact hc.symm.trans_le (sh.card_le_vcDim.trans (vcDim_le_ucs _))

end

end TruthMines.Results.CompressionRate
