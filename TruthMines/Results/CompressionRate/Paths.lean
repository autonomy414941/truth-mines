module

public import TruthMines.Results.CompressionRate.Potential

/-!
# Accumulating one-copy estimates along the word

The first decoder entry may be chosen against weights incorporating all
future charges. After fixing the first message, retain only the weight
of observations that can use it, and proceed on the suffix. This produces
a table depending on messages alone.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

noncomputable section

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {F : Finset (Finset X)} {n : ℕ} {a c q x M η K : ℝ}

def paths (s : Z → Fin n → Obs F) (p : Z → Fin n → Option (Finset X))
    (w : Z → ℝ) (a q x : ℝ) (D : Word X n → Word X n) : ℝ :=
  ∑ u, ∑ z, if ∀ i, Accept (s z i) (p z i) (u i) (D u i)
    then w z * potential q (x + (cost u - n * a)) else 0

def joinTable (d : Finset X → Finset X) (D : Finset X → Word X n → Word X n) :
    Word X (n+1) → Word X (n+1) :=
  fun u => Fin.cons (d (u 0)) (D (u 0) (fun i => u i.succ))

private theorem paths_join (s : Z → Fin (n+1) → Obs F)
    (p : Z → Fin (n+1) → Option (Finset X)) (w : Z → ℝ) (a q x : ℝ)
    (d : Finset X → Finset X) (D : Finset X → Word X n → Word X n) :
    paths s p w a q x (joinTable d D) =
      ∑ T, paths (fun z i => s z i.succ) (fun z i => p z i.succ)
        (fun z => if Accept (s z 0) (p z 0) T (d T) then w z else 0)
        a q (x + (T.card - a)) (D T) := by
  unfold paths
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Finset X)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro z _
  have split_cost : cost ((Fin.consEquiv (fun _ : Fin (n+1) => Finset X)) (T,u)) =
      T.card + cost u := by
    unfold cost
    rw [Fin.sum_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [split_cost, Nat.cast_add, Nat.cast_succ,
    show x + ((T.card : ℝ) + cost u - ((n : ℝ) + 1) * a) =
      x + (T.card - a) + (cost u - n * a) by ring]
  simp only [Fin.forall_fin_succ, joinTable, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  by_cases h : Accept (s z 0) (p z 0) T (d T) <;> simp [h]

omit [DecidableEq X] in
/-- Price cap for every possible continuation, including the empty one. -/
private theorem next_cap (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hcap : 2 * q * (max x 0 + (↑(n+1) : ℝ) * Fintype.card X) ≤ M)
    (T : Finset X) :
    2 * q * (max (x + (T.card - a)) 0 + (n : ℝ) * Fintype.card X) ≤ M := by
  have ht : (T.card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ T
  have h : max (x + (T.card - a)) 0 ≤ max x 0 + Fintype.card X := by
    apply max_le
    · linarith [le_max_left x 0]
    · exact add_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  apply le_trans _ hcap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  linarith

/-- Discounted success bound for a whole word of observations, indexed
by an arbitrary finite set of inputs Z with nonnegative weights. -/
theorem Margin.paths_bound (h : Margin F a c) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hη : 0 < η) (hq : 0 ≤ q)
    (hk : exp (c - K) * Fintype.card (Finset X) ≤
      (1 - exp (-η)) * exp (-M * Fintype.card X))
    (hcap : 2 * q * (max x 0 + n * Fintype.card X) ≤ M)
    (s : Z → Fin n → Obs F) (p : Z → Fin n → Option (Finset X))
    (hp : ∀ z i, ∃ T ⊆ (s z i).1, Allowed (p z i) T)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ D, (∑ z, w z * exp (∑ i, (charge c η K (s z i) (p z i) -
      q * (Fintype.card X + a)^2))) * potential q x ≤ paths s p w a q x D := by
  induction n generalizing x w with
  | zero =>
    refine ⟨id, ?_⟩
    simp [paths, cost, sum_mul]
  | succ n ih =>
    let W := fun z => w z * exp (∑ i : Fin n,
      (charge c η K (s z i.succ) (p z i.succ) - q * (Fintype.card X + a)^2))
    have hW (z) : 0 ≤ W z := mul_nonneg (hw _) (exp_pos _).le
    have hx : 2 * q * max x 0 ≤ M :=
      le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (by positivity)) hcap
    obtain ⟨d, hd⟩ := h.step ha hc hη hq hx hk (fun z => s z 0) (fun z => p z 0)
      (fun z => hp z 0) W hW
    have suffix (T : Finset X) := ih (next_cap ha hq hcap T)
      (fun z i => s z i.succ) (fun z i => p z i.succ) (fun z i => hp z i.succ)
      (fun z => if Accept (s z 0) (p z 0) T (d T) then w z else 0)
      (fun z => by split <;> simp [hw])
    choose D hD using suffix
    refine ⟨joinTable d D, ?_⟩
    rw [paths_join]
    apply le_trans _ (hd.trans (le_trans _ (sum_le_sum (s := univ) (fun T _ => hD T))))
    · apply mul_le_mul_of_nonneg_right _ (potential_pos _ _).le
      apply sum_le_sum
      intro z _
      rw [Fin.sum_univ_succ, exp_add]
      unfold W
      exact le_of_eq (by ring)
    · apply sum_le_sum
      intro T _
      rw [sum_mul]
      simp only [ite_mul, zero_mul, W]
      exact le_rfl

end

end TruthMines.Results.CompressionRate
