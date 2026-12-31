module

public import TruthMines.Results.RoundAverage.Fit

/-!
# Counting the local tests shared by all candidate pairs
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open scoped Classical

lemma family_size {q₀ : Scale p} (hh : q₀.m+1 ≤ q₀.D) (hs : 32 ≤ (q₀.B:ℝ))
    (hn : (n:ℝ) ≤ exp q₀.B) (δ : ℝ) :
    ((family q₀ n δ).card:ℝ) ≤ exp (20*(q₀.B:ℝ)) := by
  let B : ℝ := q₀.B
  have he : 2*q₀.D+1 ≤ q₀.B := q₀.room
  have hw : q₀.D ≤ q₀.B := by omega
  have hu : (↑(2*q₀.D+1):ℝ) ≤ B := Nat.cast_le.mpr he
  have hp (i : ℕ) (hi : i ≤ 2*q₀.B) : (2:ℝ)^i ≤ exp (4*B) := by
    refine (power_exp _ (by norm_num) _).trans (exp_le_exp.mpr ?_)
    have ht : (i:ℝ) ≤ 2*B := by unfold B; exact_mod_cast hi
    linarith
  have hB : 32 ≤ B := hs
  have h₁ : ((earlyTests q₀ n).card:ℝ) ≤ exp (19*B) := by
    refine (Nat.cast_le.mpr (early_card q₀ n)).trans ?_
    have ht : (↑(2*q₀.D+1):ℝ) ≤ exp B := by linarith [add_one_le_exp B]
    have hn' : (n:ℝ)+1 ≤ exp (2*B) := by
      have hh' := plus_two hs (by linarith [exp_pos q₀.B] : (n:ℝ) ≤ 2*exp q₀.B)
      unfold B
      linarith
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at ht ⊢
    refine (mul_le_mul (hp _ (by omega)) (mul_le_mul ht
      (mul_le_mul (hp _ (by omega)) hn' (by positivity) (exp_pos _).le)
      (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
    simp only [← exp_add,exp_le_exp]
    linarith
  have h₂ : ((lateTests q₀ n δ).card:ℝ) ≤ exp (19*B) := by
    refine (Nat.cast_le.mpr (late_card q₀ n δ)).trans ?_
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    refine (mul_le_mul (hp _ (by omega)) (mul_le_mul (hp _ (by omega)) (hp _ (by omega))
      (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
    simp only [← exp_add,exp_le_exp]
    linarith
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact (add_exp hs h₁ h₂).trans (exp_le_exp.mpr (by unfold B; linarith))

namespace Regime

variable (h : Regime p k s R n)
include h

lemma width : s ≤ h.choice.B := by
  change s ≤ s^68
  exact Nat.le_self_pow (by decide) _

lemma total_tests (δ : ℝ) :
    ((family h.choice n δ).card:ℝ) ≤ exp (20*(h.choice.B:ℝ)) := by
  have hb : (s:ℝ) ≤ h.choice.B := Nat.cast_le.mpr h.width
  exact family_size h.context (by linarith [h.coarse.size]) (h.upper.trans (exp_le_exp.mpr hb)) δ

end Regime

end

end TruthMines.Results.RoundAverage
