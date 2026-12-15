import TruthMines.SquarefulTriples.PrimitivePairs

/-!
# Signed coefficients of the primitive pair counts

Both mixed terms have the same coprimality factor.
-/

open Filter Finset Real Topology ArithmeticFunction

noncomputable section

namespace SquarefulTriples.Hyperbola

def primaryAt (e : Bool) (d : ℕ) := oddMu d * primary (lead e d) (lead false d)

def secondaryAt (e : Bool) (d : ℕ) :=
  oddMu d * secondary (lead e d) (nextTerm e d) (lead false d) (nextTerm false d)

def slope (e : Bool) := ∑' d, primaryAt e d

def correction (e : Bool) := ∑' d, secondaryAt e d

lemma primaryAt_eq (e : Bool) :
    primaryAt e = fun d => primary (lead e 1) (lead false 1) * joint (1/2) (1/2) d := by
  ext d
  simp only [primaryAt,primary,joint,lead,firstCoeff,weight_one]
  ring

lemma secondaryAt_eq (e : Bool) : secondaryAt e = fun d =>
    secondary (lead e 1) (nextTerm e 1) (lead false 1) (nextTerm false 1) * joint (1/2) (1/3) d := by
  ext d
  simp only [secondaryAt,secondary,joint,lead,firstCoeff,nextTerm,nextCoeff,weight_one]
  ring

lemma primaryAt_summable (e : Bool) : Summable (primaryAt e) := by
  rw [primaryAt_eq]
  exact (joint_summable (by norm_num) (by norm_num)).mul_left _

lemma secondaryAt_summable (e : Bool) : Summable (secondaryAt e) := by
  rw [secondaryAt_eq]
  exact (joint_summable (by norm_num) (by norm_num)).mul_left _

lemma slope_pos (e : Bool) : 0 < slope e := by
  rw [slope,primaryAt_eq,tsum_mul_left,primary]
  exact mul_pos (mul_pos (mul_pos (lead_pos _ _) (lead_pos _ _))
    (kernel_pos (by decide) (by norm_num))) (joint_pos (by norm_num) (by norm_num))

lemma correction_neg (e : Bool) : correction e < 0 := by
  rw [correction,secondaryAt_eq,tsum_mul_left,secondary]
  refine mul_neg_of_neg_of_pos (add_neg ?_ ?_) (joint_pos (by norm_num) (by norm_num))
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (lead_pos _ _) (next_neg _ _))
      (kernel_pos (by decide) (by norm_num))
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (next_neg _ _) (lead_pos _ _))
      (kernel_pos (by decide) (by norm_num))

end SquarefulTriples.Hyperbola
