module

public import TruthMines.Results.SyncTrace.Mean

/-!
# Uniform linearization of the length generating function
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}

structure Near (ε : ℝ) (z : ℂ) : Prop where
  unit : ‖z‖ ≤ 1
  close : ‖1-z‖ ≤ ε

lemma Near.one (h : 0 ≤ ε) : Near ε 1 := ⟨norm_one.le,by simpa⟩

lemma Near.power (hz : Near ε z) (n : ℕ) : ‖1-z^n‖ ≤ n*ε :=
  (freq_power hz.unit n).trans (mul_le_mul_of_nonneg_left hz.close (Nat.cast_nonneg _))

lemma Near.power_le (hz : Near ε z) (n : ℕ) : ‖z^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hz.unit

lemma Near.nonneg (hz : Near ε z) : 0 ≤ ε := (norm_nonneg _).trans hz.close

lemma Near.weaken (hz : Near ε z) (h : ε ≤ δ) : Near δ z := ⟨hz.unit,hz.close.trans h⟩

lemma linear_power (hz : Near ε z) (hv : Near ε v) (k : ℕ) :
    ‖z^k-v^k-k*(z-v)‖ ≤ (k:ℝ)^2*(ε*‖z-v‖) := by
  have he := hz.nonneg
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z^(k+1)-v^(k+1)-((↑(k+1:ℕ)):ℂ)*(z-v) =
        z*(z^k-v^k-k*(z-v)) - ((1-z)*k+(1-v^k))*(z-v) by
        push_cast; rw [pow_succ,pow_succ]; ring]
    have hh : ‖(1-z)*k+(1-v^k)‖ ≤ ε*k+k*ε := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hv.power k))
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right hz.close (Nat.cast_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,Nat.cast_succ]
    refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz.unit).trans ih)
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _))).trans ?_
    linarith only [mul_nonneg he (norm_nonneg (z-v))]

lemma pgf_linear (hz : Near ε z) (hv : Near ε v) (hs : second P ≤ H) :
    ‖pgf P z-pgf P v-meanLength P*(z-v)‖ ≤ H*(ε*‖z-v‖) := by
  have he : (meanLength P:ℂ) = cm P (fun w => (w.length:ℂ)) := by
    simpa only [meanLength,Complex.ofReal_natCast] using
      (cm_real P (fun w => (w.length:ℝ))).symm
  rw [he,pgf,pgf,← cm_mul',← cm_sub,← cm_sub]
  exact cm_second (fun w => linear_power hz hv w.length) hs (mul_nonneg hz.nonneg (norm_nonneg _))

def remainder (P : Experiment Bits) (z : ℂ) := pgf P z-1-meanLength P*(z-1)

lemma remainder_lip (hz : Near ε z) (hv : Near ε v) (hs : second P ≤ H) :
    ‖remainder P z-remainder P v‖ ≤ H*(ε*‖z-v‖) := by
  rw [remainder,remainder,show pgf P z-1-meanLength P*(z-1) -
      (pgf P v-1-meanLength P*(v-1)) = pgf P z-pgf P v-meanLength P*(z-v) by ring]
  exact pgf_linear hz hv hs

lemma remainder_bound (hz : Near ε z) (hs : second P ≤ H) : ‖remainder P z‖ ≤ H*ε^2 := by
  have hh := remainder_lip hz (Near.one hz.nonneg) hs
  rw [show remainder P 1 = 0 by simp [remainder,pgf_one],sub_zero,norm_sub_rev z] at hh
  have hH : 0 ≤ H := (P.nonneg (fun w : Bits => sq_nonneg (w.length:ℝ))).trans hs
  rw [sq]
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.close hz.nonneg) hH)

end

end TruthMines.Results.SyncTrace
