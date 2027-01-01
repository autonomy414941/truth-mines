module

public import TruthMines.Results.VariableTrace.Control

/-!
# Geometric interpolation nodes with controlled separation
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

def node (n : ℕ) := 1 + 1/(n:ℝ)^4

structure Grid (p : Parameter) (n : ℕ) : Prop where
  large : 8 ≤ (n:ℝ)
  rate_le : 1 ≤ n*rate p

lemma good_grid (h : Horizon p n R S) : Grid p n := by
  refine ⟨by linarith [h.large,h.self],?_⟩
  linarith [h.retain,mul_le_mul_of_nonneg_right h.self (rate_pos p).le]

namespace Grid

variable (h : Grid p n)
include h

lemma pos : 0 < (n:ℝ) := by linarith [h.large]

lemma one : 1 ≤ (n:ℝ) := by linarith [h.large]

omit h in
lemma ratio (n : ℕ) : 1 ≤ node n := by
  unfold node
  exact le_add_of_nonneg_right (by positivity)

lemma close (hj : j ≤ n) : node n ^ j ≤ 1 + 2*j/(n:ℝ)^4 ∧ node n ^ j ≤ 2 := by
  have hn := h.pos
  induction j with
  | zero => norm_num
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have he : node n ^ (j+1) ≤ 1 + 2*↑(j+1:ℕ)/(n:ℝ)^4 := by
      rw [pow_succ,Nat.cast_succ]
      change node n ^ j * (1 + 1/(n:ℝ)^4) ≤ _
      rw [mul_add,mul_one,show 2*((j:ℝ)+1) = 2*j+2 by ring,add_div,← add_assoc]
      exact add_le_add ha (by rw [← mul_div_assoc,mul_one]; gcongr)
    refine ⟨he,he.trans ?_⟩
    have hh : 2*↑(j+1:ℕ)/(n:ℝ)^4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hc : (↑(j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
      have hd : (2:ℝ) ≤ (n:ℝ)^3 :=
        le_trans (by linarith [h.large]) (le_self_pow₀ h.one (by decide))
      rw [show (4:ℕ) = 3+1 by decide,pow_succ]
      gcongr
    linarith

lemma stable (hj : j ≤ n) : (node n ^ j-1)*(2*n) ≤ rate p := by
  have hn := h.pos
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have ht : node n ^ j - 1 ≤ 2*n/(n:ℝ)^4 := by
    refine le_trans ?_ (by gcongr : 2*j/(n:ℝ)^4 ≤ 2*n/(n:ℝ)^4)
    linarith [(h.close hj).1]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*(n:ℝ))).trans ?_
  refine le_trans (b := 1/(n:ℝ)) ?_ ((div_le_iff₀ hn).mpr (by rw [mul_comm]; exact h.rate_le))
  field_simp
  linarith [h.large]

omit h in
lemma apart (n : ℕ) (hij : i ≠ j) : 1/(n:ℝ)^4 ≤ |node n^i - node n^j| := by
  have step (i j : ℕ) (hij : i < j) : 1/(n:ℝ)^4 ≤ node n^j - node n^i := by
    have he := pow_le_pow_right₀ (ratio n) (show i+1 ≤ j from hij)
    rw [pow_succ] at he
    have hh := le_mul_of_one_le_left (show 0 ≤ 1/(n:ℝ)^4 by positivity)
      (one_le_pow₀ (ratio n) (n := i))
    change node n ^ i * (1 + 1/(n:ℝ)^4) ≤ node n ^ j at he
    linarith
  rcases hij.lt_or_gt with hj|hj
  · rw [abs_sub_comm]
    exact (step _ _ hj).trans (le_abs_self _)
  exact (step _ _ hj).trans (le_abs_self _)

lemma operator (hj : j ≤ n) (hf : Bound n f B) :
    Bound n (advance p (node n^j) f) ((n:ℝ)^3*B) := by
  intro u hu
  have hp := rate_pos p
  have hn := h.pos
  have hb := (abs_nonneg _).trans (hf u hu)
  refine (advance_control p (one_le_pow₀ (ratio n)) hu (h.stable hj) (hf.mono hu)).trans ?_
  have he : B/rate p ≤ (n:ℝ)*B := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h.rate_le hb]
  calc
    _ ≤ (n:ℝ)*n*(n*B) := by gcongr; linarith [h.large]
    _ = _ := by ring

end Grid

end

end TruthMines.Results.VariableTrace
