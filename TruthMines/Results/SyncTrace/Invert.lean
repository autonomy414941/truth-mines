module

public import TruthMines.Results.SyncTrace.Residual

/-!
# Bounds for inversion of a block recurrence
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
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}

/-- A bound for the cost at a single drop in rank. -/
def gain (H : ℝ) (n R : ℕ) := 16*H^3*(↑n+1)^(R+2)

lemma gain_low (hH : 2 ≤ H) (n R : ℕ) : 1 ≤ gain H n R := by
  have hh : 1 ≤ H := by linarith
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hh)) (one_le_pow₀ (by simp))

lemma gain_top (hH : 2 ≤ H) (n R : ℕ) (hr : r ≤ R) :
    4*(4*H^3*(↑n+1)^(r+2)) ≤ gain H n R := by
  have hh : 0 ≤ H := by linarith
  rw [← mul_assoc,← mul_assoc,show (4:ℝ)*4=16 by norm_num,gain]
  gcongr; simp

lemma gain_base (hH : 2 ≤ H) (n R r : ℕ) : 4*H^3 ≤ gain H n R ^ (r+1) := by
  have hh : 0 ≤ H := by linarith
  refine le_trans ?_ (le_self_pow₀ (gain_low hH n R) (by omega : r+1 ≠ 0))
  exact le_trans (b := 16*H^3) (by gcongr; norm_num)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

lemma gain_step (hH : 2 ≤ H) (n R : ℕ) (hr : r ≤ R) (hK : 0 ≤ K) :
    4*H^3*K + 2*(4*H^3*(↑n+1)^(r+2)*K*gain H n R^(r+1)) ≤
      K*gain H n R^(r+1+1) := by
  have hh : 0 ≤ H := by linarith
  have hZ := gain_low hH n R
  have hZ' := one_le_pow₀ (n := r+1) hZ
  have hh' : 4*H^3*K ≤ 4*H^3*(↑n+1)^(r+2)*K*gain H n R^(r+1) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hZ')
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))) hK
  rw [pow_succ (gain H n R) (r+1)]
  linarith only [hh',mul_le_mul_of_nonneg_right (gain_top hH n R hr)
    (show 0 ≤ K*gain H n R^(r+1) by positivity),show 0 ≤ 4*H^3*K by positivity]

/-- At each rank one can prescribe an arbitrary scalar multiple of
one output statistic independently for the two input letters. -/
def CanInvert (C : Emission) (ε : ℝ) (z : ℂ) (A : ℝ) (r : ℕ) : Prop :=
  ∀ {K : ℝ} {f : Signal}, Shape ε r K f →
    ∀ {e : Sym → ℂ}, (∀ b, ‖e b‖ ≤ 1) →
    ∃ F : Sym → Signal, (∀ j, Shape ε r (K*A^(r+1)) (F j)) ∧
      ∀ b y, responseTo C z F b y = e b*f y

lemma CanInvert.both (hi : CanInvert C ε z A r) (hg : ∀ b, Shape ε r K (G b)) :
    ∃ F : Sym → Signal, (∀ j, Shape ε r (2*(K*A^(r+1))) (F j)) ∧
      ∀ b y, responseTo C z F b y = G b y := by
  have he (j b : Sym) : ‖basis j b‖ ≤ 1 := by unfold basis; split <;> simp
  obtain ⟨U,hu,hu'⟩ := hi (hg 0) (he 0)
  obtain ⟨V,hv,hv'⟩ := hi (hg 1) (he 1)
  refine ⟨fun j x => 1*U j x+1*V j x,fun j => (hu j).mix (hv j) ?_,fun b y => ?_⟩
  · rw [norm_one]; linarith
  rw [response_mix,hu',hv']
  fin_cases b <;> norm_num [basis]

end

end TruthMines.Results.SyncTrace
