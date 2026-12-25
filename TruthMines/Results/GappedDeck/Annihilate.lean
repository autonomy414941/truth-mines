module

public import TruthMines.Results.GappedDeck.Endpoints

/-!
# Bootstrapping to ordinary polynomial moments
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

def Vanish (N : ℕ) (d : ℕ → ℝ) (j : ℕ) :=
  ∀ P : ℝ[X], P.natDegree ≤ j → dot N d (fun i => P.eval (i:ℝ)) = 0

lemma basis_degree (j : ℕ) : (basis j).natDegree = j := by
  rw [basis,natDegree_comp,descPochhammer_natDegree,natDegree_X_sub_C,mul_one]

lemma basis_monic (j : ℕ) : (basis j).Monic := by
  rw [Monic.def,basis,leadingCoeff_comp (by rw [natDegree_X_sub_C]; decide),
    leadingCoeff_X_sub_C,one_pow,mul_one]
  exact monic_descPochhammer ℝ j

lemma Vanish.extend (h : Vanish N d j) {Q : ℝ[X]} (hq : Q.natDegree = j+1)
    (hm : Q.Monic) (he : dot N d (fun i => Q.eval (i:ℝ)) = 0) : Vanish N d (j+1) := by
  intro P hp
  have hh : (P - C (P.coeff (j+1)) * Q).natDegree ≤ j := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_sub,coeff_C_mul]
    rcases (show j+1 ≤ i from hi).eq_or_lt with hh|hh
    · subst i
      rw [← hq,hm.coeff_natDegree,mul_one,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hh),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt hh),mul_zero,sub_zero]
  have hv := h _ hh
  simp only [eval_sub,eval_mul,eval_C,dot_sub,dot_smul,he,mul_zero,sub_zero] at hv
  exact hv

lemma Moments.extra (h : Moments N k d) (hj : j+1 < k) (he : d N = 0) :
    dot N d (fun i => count j i * i) = 0 := by
  have hh : dot N d (fun i => count j i * count 1 (N-i)) =
      dot N d (fun i => ((N:ℝ)-1)*count j i - count j i * i) := by
    apply sum_congr rfl
    intro i hi
    have hi := Nat.le_of_lt_succ (mem_range.mp hi)
    rcases hi.eq_or_lt with rfl|hl
    · simp [he]
    dsimp only
    rw [count_one,Nat.cast_sub hi,spike,ite_eq_right (by omega : N-i ≠ 0)]
    ring
  rw [h _ _ hj,dot_sub,dot_smul,h.left (by omega : j < k),mul_zero] at hh
  linarith

lemma Moments.raise (h : Moments N k d) (hj : j+1 < k) (he : d N = 0)
    (hz : ∀ i ≤ N, i < j → d i = 0) (hv : Vanish N d j) : Vanish N d (j+1) := by
  refine hv.extend (Q := basis j * X) (by rw [natDegree_mul_X (basis_monic j).ne_zero,
    basis_degree]) (by rw [Monic.def,leadingCoeff_mul_X]; exact basis_monic j) ?_
  calc
    _ = dot N d (fun i => (j.factorial:ℝ)*(count j i * i)) := by
      apply sum_congr rfl
      intro i hmem
      rcases lt_or_ge i j with hi|hi
      · simp [hz i (Nat.le_of_lt_succ (mem_range.mp hmem)) hi]
      dsimp only
      rw [eval_mul_X,basis_count hi,mul_assoc]
    _ = 0 := by rw [dot_smul,h.extra hj he,mul_zero]

end

end TruthMines.Results.GappedDeck
