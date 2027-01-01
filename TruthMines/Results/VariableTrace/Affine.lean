module

public import TruthMines.Results.VariableTrace.Faces

/-!
# Eliminating a slice by multiplication with a normalized affine function
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

variable {I : Finset ℕ}

def factorCost (n k : ℕ) := (n:ℝ)^(5*k+4)

lemma factor_bound (h : Grid p n) (hb : 0 ≤ B)
    (hd : 1/(n:ℝ)^(4*k) ≤ 2*|δ|) (hX : |X| ≤ (n:ℝ)^(k+3)*B)
    (hY : |Y| ≤ (n:ℝ)^(k+3)*B) : |δ⁻¹*(X-Y)| ≤ factorCost n k * B := by
  have hn := h.pos
  have hd' : 0 < |δ| := by
    have := (show 0 < 1/(n:ℝ)^(4*k) by positivity).trans_le hd
    linarith
  have hh : |δ|⁻¹ ≤ 2*(n:ℝ)^(4*k) := by
    rw [inv_le_iff_one_le_mul₀ hd']
    linarith only [(div_le_iff₀ (by positivity)).mp hd]
  rw [abs_mul,abs_inv]
  refine (mul_le_mul hh ((abs_sub _ _).trans (add_le_add hX hY)) (abs_nonneg _)
    (by positivity)).trans ?_
  rw [factorCost,show 5*k+4 = 4*k+(k+3)+1 by omega,pow_succ (n:ℝ) (4*k+(k+3)),
    pow_add (n:ℝ) (4*k) (k+3)]
  linarith only [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n by linarith [h.large])
    (show 0 ≤ (n:ℝ)^(4*k)*n^(k+3)*B by positivity)]

lemma affine (h : Grid p n) (hi : I ⊆ range n) (hy : y.length = n)
    (hd : 1/(n:ℝ)^(4*I.card) ≤ 2*|probe n I x - probe n I y|) (hf : Bound n f B) :
    ∃ g : Test, Bound n g (factorCost n I.card * B) ∧ ∀ u : Bits,
      (trace p u).E g = (probe n I x - probe n I y)⁻¹ *
        (probe n I u - probe n I y) * (trace p u).E f := by
  have hc : I.card ≤ n := (card_le_card hi).trans_eq (card_range _)
  obtain ⟨v,hv,he⟩ := lift_reading (j := 0) h hi (by omega) hf
  let c := (probe n I x - probe n I y)⁻¹
  refine ⟨fun u => c*(v u - probe n I y * f u),fun u hu => ?_,fun u => ?_⟩
  · have hb := (abs_nonneg _).trans (hf u hu)
    apply factor_bound h hb hd (hv u hu)
    rw [abs_mul]
    exact mul_le_mul (probe_bound h hi hy.le) (hf u hu) (abs_nonneg _) (by positivity)
  rw [(trace p u).mul,(trace p u).sub,(trace p u).mul,he,← sub_mul,← mul_assoc]
  rfl

lemma eliminate (h : Grid p n) (hi : I ⊆ range n) (hy : y.length = n)
    (hd : 1/(n:ℝ)^(4*I.card) ≤ 2*|probe n I x - probe n I y|) (hf : Bound n f B) :
    ∃ g : Test, Bound n g (factorCost n I.card ^ 2 * B) ∧
      (trace p x).E g = (trace p x).E f ∧
      (∀ u : Bits, 0 ≤ (trace p u).E f → 0 ≤ (trace p u).E g) ∧
      ∀ u : Bits, probe n I u = probe n I y ∨ (trace p u).E f = 0 →
        (trace p u).E g = 0 := by
  obtain ⟨v,hv,he⟩ := affine h hi hy hd hf
  obtain ⟨g,hg,he'⟩ := affine h hi hy hd hv
  have hn := h.pos
  have hz : probe n I x - probe n I y ≠ 0 := by
    intro hz
    rw [hz,abs_zero,mul_zero] at hd
    exact (by positivity : 0 < 1/(n:ℝ)^(4*I.card)).not_ge hd
  refine ⟨g,by rw [sq,mul_assoc]; exact hg,?_,fun u hu => ?_,fun u hu => ?_⟩
  · rw [he',he,inv_mul_cancel₀ hz,one_mul,one_mul]
  · rw [he',he,← mul_assoc,← sq]
    exact mul_nonneg (sq_nonneg _) hu
  rw [he',he]
  rcases hu with hu|hu <;> simp [hu]

end

end TruthMines.Results.VariableTrace
