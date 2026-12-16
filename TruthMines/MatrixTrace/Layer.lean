module

public import TruthMines.MatrixTrace.Model

/-!
# Triangular states with column statistics as coefficients

The row direction sees a function of one common mask as its coefficient.
When products are formed, the column ranks add. Taking the column inverse
at a fixed mask will turn these coefficients into bounded scalars.
-/

@[expose] public section

namespace TruthMines.MatrixTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {n D T r R : ℕ} {δ ε : ℝ} {z α : ℂ} {u : List ℕ → ℂ}

abbrev Mask (n : ℕ) := {I : List ℕ // I.length ≤ n}
abbrev Surface (n : ℕ) := Grid → Mask n → ℂ

/-- A row recurrence of rank r allowing a column state of rank D in each
constant term. Both are evaluated with the same list of column indices. -/
inductive Layer (n : ℕ) (δ ε : ℝ) (D : ℕ) : ℕ → Surface n → Prop
  | coeff {r : ℕ} {u : List ℕ → ℂ} (hu : State 0 ε D u) :
      Layer n δ ε D r (fun _ I => u I.val)
  | mix {r : ℕ} {A B : Surface n} {α β : ℂ}
      (hA : Layer n δ ε D r A) (hB : Layer n δ ε D r B) (h : ‖α‖+‖β‖ ≤ 1) :
      Layer n δ ε D r (fun U I => α*A U I+β*B U I)
  | step {r : ℕ} {A : Surface n} {z : ℂ}
      (hz : Disk 0 δ (r+1) z) (h0 : ∀ I, A [] I = 0)
      (hs : ∀ x : Bits, Layer n δ ε D r (fun U I => (A (U++[x]) I - z*A U I)/4^r)) :
      Layer n δ ε D (r+1) A

namespace Layer

variable {A B C : Surface n}

lemma scalar (h : ‖z‖ ≤ 1) : Layer n δ ε D r (fun _ _ => z) :=
  .coeff (.scalar h)

lemma scale (hA : Layer n δ ε D r A) (h : ‖α‖ ≤ 1) :
    Layer n δ ε D r (fun U I => α*A U I) := by
  simpa using hA.mix (scalar (z := 0) (by simp)) (α := α) (β := 0) (by simpa)

lemma widen (hA : Layer n δ ε D r A) (hδ : 0 ≤ δ) (he : 0 ≤ ε) (hd : D ≤ T)
    (hr : r ≤ R) : Layer n δ ε T R A := by
  induction hA generalizing R with
  | coeff hu => exact coeff (hu.weaken le_rfl le_rfl he hd)
  | mix _ _ h ihA ihB => exact mix (ihA hr) (ihB hr) h
  | @step r A z hz h0 _ ih =>
    obtain ⟨R,rfl⟩ : ∃ k, R = k+1 := ⟨R-1,by omega⟩
    refine step (hz.weaken le_rfl le_rfl hδ hr) h0 fun x => ?_
    have hh : ‖(4:ℂ)^r/4^R‖ ≤ 1 := by
      rw [norm_div,norm_pow,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    convert (ih x (show r ≤ R by omega)).scale hh using 1
    funext U I
    field_simp

lemma reflect (hA : Layer n δ ε D r A) : Layer n δ ε D r (fun U I => conj (A U I)) := by
  induction hA with
  | coeff hu => exact coeff hu.conjugate
  | mix _ _ h ihA ihB =>
    simp only [map_add,map_mul]
    exact mix ihA ihB (by simpa)
  | step hz h0 _ ih =>
    refine step hz.conjugate (by simp [h0]) fun x => ?_
    simpa [map_ofNat] using ih x

lemma coeff_mul (hu : State 0 ε D u) (hA : Layer n δ ε T r A) (he : 0 ≤ ε) :
    Layer n δ ε (D+T) r (fun U I => u I.val*A U I) := by
  induction hA with
  | coeff hv => exact coeff (hu.mul hv le_rfl he)
  | @mix r A B α β _ _ h ihA ihB =>
    simp_rw [mul_add,mul_left_comm _ α,mul_left_comm _ β]
    exact mix ihA ihB h
  | step hz h0 _ ih =>
    refine step hz (by simp [h0]) fun x => ?_
    convert ih x using 1
    funext U I
    ring

end Layer

end

end TruthMines.MatrixTrace
