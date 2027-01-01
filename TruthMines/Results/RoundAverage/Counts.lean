module

public import TruthMines.Results.CircularTrace.CutSum

/-!
# Short prefixes from a finite family of bounded count tests

An embedding with i skipped letters contributes to exactly one coefficient.
Dividing by a bound that depends on the number of matches and skips,
independently of the word length, permits simultaneous testing at all
complex arguments in a fixed small disk.
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open Polynomial

def pattern (w x : Bits) := embed (fun _ => 1) w x

lemma order_bound (w x : Bits) : (pattern w x).natDegree ≤ x.length := by
  unfold pattern
  induction x generalizing w with
  | nil => cases w <;> simp [embed]
  | cons a x ih =>
    cases w with
    | nil => simp [embed]
    | cons b w =>
      rw [embed,List.length_cons]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X,add_comm]
        exact Nat.add_le_add_right (ih _) _
      split
      · exact (ih _).trans (Nat.le_succ _)
      simp

lemma count_bound (w x : Bits) (i : ℕ) :
    ((pattern w x).coeff i).im = 0 ∧ ‖(pattern w x).coeff i‖ ≤ 2^(w.length+i) := by
  unfold pattern
  induction x generalizing w i with
  | nil => cases w <;> cases i <;> simp [embed,coeff_one]
  | cons a x ih =>
    cases w with
    | nil => cases i <;> simp [embed,coeff_one]
    | cons b w =>
      rw [embed,coeff_add,List.length_cons]
      cases i with
      | zero =>
        rw [coeff_X_mul_zero,zero_add]
        split
        · exact ⟨(ih w 0).1,(ih w 0).2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
        simp
      | succ i =>
        rw [coeff_X_mul]
        have h₁ := ih (b::w) i
        have h₂ := ih w (i+1)
        rw [List.length_cons,show w.length+1+i = w.length+(i+1) by omega] at h₁
        rw [show w.length+1+(i+1) = w.length+(i+1)+1 by omega,pow_succ,mul_two]
        split
        · rw [Complex.add_im,h₁.1,h₂.1,add_zero]
          exact ⟨rfl,(norm_add_le _ _).trans (add_le_add h₁.2 h₂.2)⟩
        rw [coeff_zero,add_zero]
        exact ⟨h₁.1,h₁.2.trans (le_add_of_nonneg_right (by positivity))⟩

def tally (w : Bits) (i : ℕ) : Test :=
  fun x => ((pattern w x).coeff i).re / 2^(w.length+i)

lemma tally_bounded (w : Bits) (i : ℕ) : bounded (tally w i) := by
  intro x
  rw [tally,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(w.length+i)),div_le_one (by positivity)]
  exact (Complex.abs_re_le_norm _).trans (count_bound w x i).2

def powerWeight (w : Bits) (z : ℂ) (i : ℕ) := (2:ℂ)^(w.length+i)*z^i

lemma expand_read (w : Bits) (z : ℂ) (hx : x.length ≤ n) :
    pull z w (fun _ => 1) x =
      ∑ i ∈ range (n+1), powerWeight w z i * (tally w i x:ℂ) := by
  change (pattern w x).eval z = _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((order_bound w x).trans hx))]
  refine sum_congr rfl fun i _ => ?_
  have he : (((pattern w x).coeff i).re:ℂ) = (pattern w x).coeff i := by
    apply Complex.ext <;> simp [(count_bound w x i).1]
  rw [tally,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,he,powerWeight]
  field_simp

end

end TruthMines.Results.RoundAverage
