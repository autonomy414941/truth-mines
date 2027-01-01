module

public import TruthMines.Results.VariableTrace.Multiplier

/-!
# Uniform control of the geometric multiplication operator
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z h : ℝ} {x y : Bits} {f g : Test}

lemma Bound.mono (hf : Bound n f B) (hm : m ≤ n) : Bound m f B :=
  fun u hu => hf u (hu.trans hm)

lemma Bound.weaken (hf : Bound n f B) (h : B ≤ E) : Bound n f E :=
  fun u hu => (hf u hu).trans h

lemma leading_bound (p : Parameter) (b : Sym) (hX : |X| ≤ B) (hY : |Y| ≤ B) :
    |oneBit b * (p.d / rate p * X + Y)| ≤ B / rate p := by
  have hp := rate_pos p
  have hd := p.pos
  have hb := (abs_nonneg _).trans hX
  unfold oneBit
  split
  · rw [one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < p.d / rate p)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hX (by positivity)) hY).trans_eq ?_
    field_simp
    unfold rate
    ring
  rw [zero_mul,abs_zero]
  positivity

lemma advance_control (p : Parameter) (hz : 1 ≤ z) (hu : x.length ≤ n)
    (hs : (z-1)*(2*n) ≤ rate p) (hf : Bound x.length f B) :
    |advance p z f x| ≤ 2*x.length*(B / rate p) := by
  have hp := rate_pos p
  have hd := p.pos
  have hB := (abs_nonneg _).trans (hf _ le_rfl)
  have hc : 0 ≤ (z-1)*p.d / rate p := by have := sub_nonneg.mpr hz; positivity
  induction x generalizing f with
  | nil => simp [advance]
  | cons b x ih =>
    have hu' : x.length ≤ n := by simp only [List.length_cons] at hu; omega
    have h₁ := ih hu' (hf.mono (by simp))
    have h₂ := ih (f := fun t => f (b::t)) hu' (fun t ht => hf _ (Nat.succ_le_succ ht))
    rw [advance,List.length_cons,Nat.cast_succ]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul ((z-1)*p.d / rate p),abs_mul z,abs_of_nonneg hc,
      abs_of_nonneg (by linarith : 0 ≤ z)]
    refine (add_le_add (add_le_add (leading_bound p b (hf x (by simp)) (hf _ le_rfl))
      (mul_le_mul_of_nonneg_left h₁ hc)) (mul_le_mul_of_nonneg_left h₂ (by linarith))).trans ?_
    have he : (z-1)*p.d/rate p + z = 1 + (z-1)/rate p := by
      field_simp
      unfold rate
      ring
    have hh : (z-1)/rate p * (2*x.length) ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_one hp]
      exact le_trans (by have := sub_nonneg.mpr hz; gcongr) hs
    rw [add_assoc,← add_mul,he]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ B / rate p by positivity)]

end

end TruthMines.Results.VariableTrace
