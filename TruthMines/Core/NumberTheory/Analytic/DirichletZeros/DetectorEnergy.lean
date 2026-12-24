module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DetectorTails
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! ## Energy of the prime-supported detector -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Set MeasureTheory
open scoped BigOperators Classical

/-- The prime coefficient has the same uniformly bounded energy at every moment order. -/
theorem density_prime_energy :
    ∃ C : ℝ, 0<C ∧ ∀ η U X B : ℝ, 0≤η → 1≤U → 0≤B → B≤X → ∀ k : ℕ,
      (∑ n ∈ Finset.Icc 1 ⌈Real.exp U⌉₊,
        ((n:ℝ)+B)*‖densityPrimeCoeff η X (Real.exp U) k n‖^2)≤C*η^2*U^2 := by
  obtain ⟨C,hC,hHarm⟩ := mangoldt_harmonic_cutoff
  refine ⟨2*C,by positivity,?_⟩
  intro η U X B hη hU hB hBX k
  let Y := Real.exp U
  let S : Finset ℕ := (Finset.Icc 1 ⌈Y⌉₊).filter
    (fun n : ℕ => n.Prime ∧ X<(n:ℝ) ∧ (n:ℝ)≤Y)
  have hS (n : ℕ) (hn : n∈S) : 1≤n ∧ n.Prime ∧ X<(n:ℝ) ∧ Real.log n≤U := by
    obtain ⟨hn',hp,hX,hY⟩ := Finset.mem_filter.mp hn
    have hn1 := (Finset.mem_Icc.mp hn').1
    exact ⟨hn1,hp,hX,(Real.log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le hn1) hY).trans_eq (Real.log_exp U)⟩
  have hsum : (∑ n ∈ Finset.Icc 1 ⌈Y⌉₊,((n:ℝ)+B)*‖densityPrimeCoeff η X Y k n‖^2) =
      ∑ n ∈ S,((n:ℝ)+B)*‖densityPrimeCoeff η X Y k n‖^2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hn'
    have hnot : ¬(n.Prime ∧ X<(n:ℝ) ∧ (n:ℝ)≤Y) := fun h => hn' (Finset.mem_filter.mpr ⟨hn,h⟩)
    simp [densityPrimeCoeff,hnot]
  change (∑ n ∈ Finset.Icc 1 ⌈Y⌉₊,((n:ℝ)+B)*‖densityPrimeCoeff η X Y k n‖^2) ≤ _
  rw [hsum]
  have hpt (n : ℕ) (hn : n∈S) :
      ((n:ℝ)+B)*‖densityPrimeCoeff η X Y k n‖^2≤
        (2*η^2*U)*(ArithmeticFunction.vonMangoldt n/(n:ℝ)) := by
    obtain ⟨hn1,hp,hX,hlog⟩ := hS n hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_one.trans_le hn1
    have hY := (Finset.mem_filter.mp hn).2.2.2
    have hΛ : ArithmeticFunction.vonMangoldt n≤U := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact hlog
    have hweight : densityWeight η k n≤η*ArithmeticFunction.vonMangoldt n/(n:ℝ) := by
      unfold densityWeight
      exact mul_le_of_le_one_right (by positivity)
        (densityPoissonWeight_le_one k (mul_nonneg hη (Real.log_natCast_nonneg n)))
    have hweight0 := densityWeight_nonneg hη k n
    rw [densityPrimeCoeff,ite_eq_left ⟨hp,hX,hY⟩,Complex.norm_real,Real.norm_of_nonneg (densityWeight_nonneg hη k n)]
    calc
      _ ≤ (2*(n:ℝ))*(η*ArithmeticFunction.vonMangoldt n/(n:ℝ))^2 := by gcongr; linarith
      _ = (2*η^2)*(ArithmeticFunction.vonMangoldt n/(n:ℝ))*ArithmeticFunction.vonMangoldt n := by
        field_simp
      _ ≤ _ := by
        calc _ ≤ (2*η^2)*(ArithmeticFunction.vonMangoldt n/(n:ℝ))*U := by gcongr
          _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ S,(2*η^2*U)*(ArithmeticFunction.vonMangoldt n/(n:ℝ)) := Finset.sum_le_sum hpt
    _ ≤ (2*η^2*U)*(C*U) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hHarm U hU S (fun n hn => ⟨(hS n hn).1,(hS n hn).2.2.2⟩)) (by positivity)
    _ = _ := by ring

/-- The true detector polynomial is continuous in the ordinate. -/
theorem densityPrimePolynomial_continuous {N : ℕ} (χ : DirichletCharacter ℂ N)
    (η X Y : ℝ) (k : ℕ) : Continuous (fun t => densityPrimePolynomial χ η X Y t k) := by
  unfold densityPrimePolynomial
  apply continuous_finsetSum
  intro n hn
  apply continuous_const.mul
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).const_cpow (Or.inl
    (Nat.cast_ne_zero.mpr (Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1).ne')))

end TruthMines.Core.NumberTheory.Analytic
