module

public import TruthMines.Results.MatrixTrace.Model
public import TruthMines.Results.AverageTrace.Unit

/-!
# From a complex test to a bounded real test
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {ι : Type} {F : ι → ℂ} {A : ℝ}

variable {P Q : Experiment ι}

lemma project (hP : ∀ U, 0 < P.mass U → ‖F U‖ ≤ exp A)
    (hQ : ∀ U, 0 < Q.mass U → ‖F U‖ ≤ exp A)
    (hg : 0 < ‖cm P F - cm Q F‖) :
    ∃ T : ι → ℝ, bounded T ∧ P.E T - Q.E T = exp (-A)*‖cm P F - cm Q F‖ := by
  let z := cm P F - cm Q F
  let v := conj (direction z)
  have hv : ‖v‖ = 1 := (Complex.norm_conj _).trans (dir_norm hg)
  have hz : v * z = (‖z‖:ℂ) := by
    calc
      _ = v * ((‖z‖:ℂ)*direction z) := by rw [norm_dir hg]
      _ = _ := by rw [mul_left_comm,show v*direction z = 1 from star_mul (dir_norm hg),mul_one]
  let T (U : ι) := if ‖F U‖ ≤ exp A then exp (-A)*(v*F U).re else 0
  have he (P : Experiment ι) (hp : ∀ U, 0 < P.mass U → ‖F U‖ ≤ exp A) :
      P.E T = exp (-A)*(v*cm P F).re := by
    rw [show P.E T = P.E (fun U => exp (-A)*(v*F U).re) from
      econgr (fun U hu => ite_eq_left (hp U hu))]
    simp only [Complex.mul_re,P.mul,P.sub,cm]
  refine ⟨T,fun U => ?_,?_⟩
  · unfold T
    split
    next ht =>
      rw [abs_mul,abs_of_pos (exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (exp_pos _).le).trans ?_
      rw [norm_mul,hv,one_mul]
      exact (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq
        (by rw [← exp_add,neg_add_cancel,exp_zero])
    simp
  rw [he P hP,he Q hQ,← mul_sub,← Complex.sub_re,← mul_sub,hz,Complex.ofReal_re]

end

end TruthMines.Results.MatrixTrace
