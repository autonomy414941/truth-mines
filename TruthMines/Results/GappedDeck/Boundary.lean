module

public import TruthMines.Results.GappedDeck.Annihilate

/-!
# Detecting the next boundary correction
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

lemma basis_before (j : ℕ) : (basis (j+1)).eval (j:ℝ) ≠ 0 := by
  rw [basis_eval,Nat.cast_succ,show (j:ℝ)-(j+1) = -1 by ring,
    descPochhammer_eval_eq_prod_range]
  exact prod_ne_zero_iff.mpr fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i]

lemma Moments.next (h : Moments N k d) (hj : j+1 < k) (hm : j ≤ N)
    (hz : ∀ i ≤ N, i < j → d i = 0) (hv : Vanish N d (j+1)) : d j = 0 := by
  let F (i : ℕ) := (basis (j+1)).eval (i:ℝ) - ((j+1).factorial:ℝ)*count (j+1) i
  have he : dot N d F = 0 := by
    unfold F
    rw [dot_sub,hv _ (basis_degree _).le,dot_smul,h.left hj,mul_zero,sub_zero]
  have hF : F j ≠ 0 := by
    simpa [F,count] using basis_before j
  rw [dot,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hm))] at he
  · exact (mul_eq_zero.mp he).resolve_right hF
  intro i hi hne
  rcases hne.lt_or_gt with hh|hh
  · rw [hz i (Nat.le_of_lt_succ (mem_range.mp hi)) hh,zero_mul]
  unfold F
  rw [basis_count (show j+1 ≤ i from hh),sub_self,mul_zero]

lemma Moments.induct (h : Moments N k d) (he : d N = 0) (hj : j < k) :
    Vanish N d j ∧ ∀ i ≤ N, i < j → d i = 0 := by
  induction j with
  | zero =>
    refine ⟨fun P hp => ?_,by intros; omega⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    simp only [eval_C,h.constant hj]
  | succ j ih =>
    obtain ⟨hv,hz⟩ := ih (by omega)
    have hh := h.raise hj he hz hv
    refine ⟨hh,fun i hi hij => ?_⟩
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl|hl
    · exact h.next hj hi hz hh
    exact hz i hi hl

end

end TruthMines.Results.GappedDeck
