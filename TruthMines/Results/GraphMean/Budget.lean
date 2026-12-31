module

public import TruthMines.Results.GraphMean.Samples

/-!
# Running the robust decoder on empirical edge means
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

def sampleSize (n t : ℕ) := 16*n^5*t^2

lemma sampling (h : Window n s) (ht : 0 < t) {D : Table → Graph n}
    (hd : Recovers p n t D) (G : Graph n) :
    prob (sample (observation p G) (sampleSize n t))
      (fun u => D (empirical (sampleSize n t) u) ≠ G) ≤ exp (-(n:ℝ)) := by
  have hn := h.npos
  let δ : ℝ := 1/((n:ℝ)^2*t)
  have he : δ ≤ 2 := by
    have hu : 1 ≤ (n:ℝ)^2*t := by exact_mod_cast (show 0 < n^2*t by positivity)
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hh : (n:ℝ)^2*δ = 1/(t:ℝ) := by unfold δ; field_simp
  have hm : 0 < sampleSize n t := by unfold sampleSize; positivity
  refine (sample_error hd G hm (by unfold δ; positivity) he hh.le).trans ?_
  have h₁ : -(δ^2)*↑(sampleSize n t)/8 = -2*(n:ℝ) := by
    simp only [δ,sampleSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  have h₂ : (n:ℝ)^2*2 ≤ exp n := by
    have hu : s ≤ n := by
      have hl := h.lower
      have hv : s ≤ s^4 := by simpa using Nat.pow_le_pow_right h.pos (by decide : 1 ≤ 4)
      omega
    rw [mul_comm]
    refine le_trans ?_ (h.overhead.trans (exp_le_exp.mpr (Nat.cast_le.mpr hu)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn) (by decide))
      (by norm_num)
  rw [h₁,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

lemma upper_cost (h : Window n s) (p : Parameter) :
    ∃ (t m : ℕ) (D : Table → Graph n), 0 < t ∧ t ≤ m ∧
      (m:ℝ) ≤ exp ((9+2*(exponent p+4))*√(n:ℝ)) ∧ Recovers p n t D ∧
      ∀ G, prob (sample (observation p G) m) (fun u => D (empirical m u) ≠ G) ≤ exp (-(n:ℝ)) := by
  let t := ⌈3*exp (exponent p * √(n:ℝ))⌉₊
  have ht : 3*exp (exponent p * √(n:ℝ)) ≤ t := Nat.le_ceil _
  have hp : 0 < t := (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) ht)
  obtain ⟨D,hd⟩ := decoder h p ht
  have hn := h.npos
  have hs := h.sq.trans h.sqrt_bounds.1
  have hr := h.one.trans hs
  refine ⟨t,sampleSize n t,D,hp,?_,?_,hd,sampling h hp hd⟩
  · have hh : t ≤ t^2 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
    exact hh.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hb : (t:ℝ) ≤ exp ((exponent p+4)*√(n:ℝ)) := by
    have hu : 1 ≤ exp (exponent p * √(n:ℝ)) :=
      one_le_exp_iff.mpr (mul_nonneg (exponent_pos p).le (sqrt_nonneg _))
    have he : 4 ≤ exp (4*√(n:ℝ)) := by linarith [add_one_le_exp (4*√(n:ℝ))]
    rw [add_mul,exp_add]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  have hu : 16*(n:ℝ)^5 ≤ exp (9*√(n:ℝ)) := by
    have he : 8 ≤ exp (8*√(n:ℝ)) := by linarith [add_one_le_exp (8*√(n:ℝ))]
    rw [show 16*(n:ℝ)^5 = 8*(2*(n:ℝ)^5) by ring]
    refine (mul_le_mul he h.overhead (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  simp only [sampleSize,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  refine (mul_le_mul hu (pow_le_pow_left₀ (by positivity) hb 2)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,Nat.cast_ofNat,exp_le_exp]
  exact le_of_eq (by ring)

end

end TruthMines.Results.GraphMean
