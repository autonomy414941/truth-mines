module

public import TruthMines.Results.EFunctions.Values

/-!
# An example outside the constant-coefficient construction

The modified Bessel function I₀(2z) has Taylor derivatives given by
central binomial coefficients in even positions and zero in odd ones.
Its equation has a singularity at the expansion center.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions.Bessel

open Finset PowerSeries
open scoped Nat
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers)

def series : Series :=
  mk fun n => if Even n then 1 / (((n/2)! : ℚ)^2) else 0

lemma coeff_even (m : ℕ) : coeff (2*m) series = 1 / ((m ! : ℚ)^2) := by
  simp [series]

lemma coeff_odd (m : ℕ) : coeff (2*m+1) series = 0 := by
  simp [series,Nat.even_iff]

lemma jet_even (m : ℕ) : jet (2*m) series = ((2*m).choose m : ℚ) := by
  rw [jet_apply,coeff_even,← mul_div_assoc,mul_one,div_eq_iff (by positivity),two_mul,sq,
    ← mul_assoc]
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m m).symm

lemma arithmetic : Arithmetic series := by
  refine ⟨2,by norm_num,fun n => ?_,fun n => ⟨1,by decide,?_,fun i hi => ?_⟩⟩
  · rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
    · rw [← two_mul,jet_even,norm_nat]
      exact_mod_cast (Nat.choose_le_two_pow (2*m) m).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))
    · rw [jet_apply,coeff_odd,mul_zero,norm_zero]
      positivity
  · simp only [Nat.cast_one]; exact one_le_pow₀ (by norm_num)
  · rw [Nat.cast_one,one_mul]
    rcases Nat.even_or_odd i with ⟨m,rfl⟩|⟨m,rfl⟩
    · rw [← two_mul,jet_even]; exact natCast_mem _ _
    · rw [jet_apply,coeff_odd,mul_zero]; exact integers.zero_mem

private lemma recurrence (n : ℕ) :
    coeff (n+2) series * ((n:ℚ)+2)^2 = 4 * coeff n series := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [← two_mul,← mul_add_one,coeff_even,coeff_even,Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [show 2*m+1+2 = 2*(m+1)+1 by omega,coeff_odd,coeff_odd,mul_zero,zero_mul]

lemma equation :
    X * derivative (derivative series) = (4:Series) * (X * series) - derivative series := by
  ext n
  cases n with
  | zero =>
    rw [map_sub,show (4:Series) * (X*series) = X * (4*series) from by ring,
      coeff_derivative,coeff_zero_eq_constantCoeff]
    simp [series]
  | succ n =>
    rw [map_sub,show (4:Series) * (X*series) = X * (4*series) from by ring,
      coeff_succ_X_mul,coeff_succ_X_mul,coeff_derivative,coeff_derivative,
      show (4:Series) = C 4 from (map_ofNat C 4).symm,coeff_C_mul]
    push_cast
    linear_combination recurrence n

theorem isEFunction : IsEFunction series := by
  refine ⟨arithmetic,2,Polynomial.X,![4 * Polynomial.X, -1],Polynomial.X_ne_zero,?_⟩
  rw [Fin.sum_univ_two]
  change ((Polynomial.X : Poly) : Series) * derivative (derivative series) =
    (((4:Poly)*Polynomial.X : Poly) : Series) * series + ((-1:Poly) : Series) * derivative series
  rw [Polynomial.coe_mul,Polynomial.coe_X,equation]
  have h4 : ((4:Poly) : Series) = 4 := map_ofNat (algebraMap Poly Series) 4
  simp [h4,sub_eq_add_neg,mul_assoc]

def term (n : ℕ) : ℝ := 1 / ((n ! : ℝ)^2)

lemma term_pos (n : ℕ) : 0 < term n := by unfold term; positivity

theorem summable : Summable term := by
  refine Summable.of_nonneg_of_le (fun n => (term_pos n).le) ?_ (Real.summable_pow_div_factorial 1)
  intro n
  rw [term,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀
    (by exact_mod_cast Nat.factorial_pos n) (by decide))

theorem value_eq : value series = ((∑' n, term n : ℝ) : ℂ) := by
  refine arithmetic.hasSum.unique ?_
  have he : HasSum (fun n => (↑(coeff (2*n) series) : ℂ)) ((∑' n, term n : ℝ) : ℂ) := by
    simpa [term,coeff_even] using Complex.hasSum_ofReal.mpr summable.hasSum
  have ho : HasSum (fun n => (↑(coeff (2*n+1) series) : ℂ)) 0 := by simp [coeff_odd]
  simpa only [add_zero] using HasSum.even_add_odd
    (f := fun n => (↑(coeff n series) : ℂ)) he ho

end TruthMines.EFunctions.Bessel
