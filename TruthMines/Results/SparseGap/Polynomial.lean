module

public import TruthMines.Results.SparseGap.Degree
public import TruthMines.Results.SparseGap.Parameters
public import TruthMines.Results.SparseGap.Relabel

/-!
# An inverse-sixth-power Mahler gap

Compress a polynomial to the degree scale on which a Dobrowolski estimate
contradicts the assumed measure. No factorization restrictions are imposed
on the polynomial being compressed.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset Real SparseMahler
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)

private lemma log_gap {P : ℤ[X]} (h : 1 < (overC P).mahlerMeasure) :
    1 / (10^19 * (#P.support : ℝ)^6) ≤ log (overC P).mahlerMeasure := by
  let k := #P.support
  have hp : P ≠ 0 := by rintro rfl; norm_num [overC] at h
  have hk : 0 < k := card_pos.mpr (support_nonempty.mpr hp)
  by_contra! hsmall
  obtain ⟨m,hm,hlo,hhi⟩ := scale_choice hk (log_pos h) hsmall
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1000:ℝ) ≤ m := by nlinarith
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hmN : 0 < m := by exact_mod_cast hm0
  let r := 1 / (m:ℝ)^8
  let N := m^(50*k)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hm1) (by positivity)
  have hN : 0 < N := by unfold N; positivity
  have hA : (r ^ k)^2 + (k:ℝ)^2 ≤ (m:ℝ)^2 := by
    have hu := pow_le_one₀ (pow_pos hr k).le (pow_le_one₀ hr.le hr' (n := k)) (n := 2)
    nlinarith
  obtain ⟨Q,_,hdeg,he⟩ := relabel hp hN hr hr' hA
  have he' := abs_le.mp (he.trans (error_budget hk hm))
  have hpos : 0 < log (overC Q).mahlerMeasure := by
    have hu : 1 / (1000000 * (m:ℝ)^3) < 1 / (100000 * (m:ℝ)^3) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith [pow_pos hm0 3])
    linarith only [hu,hlo,he'.2]
  have hQ := degree_bound ((log_pos_iff (mahlerMeasure_nonneg _)).mp hpos)
    hm' (degree_budget hk hm hdeg)
  have hgap : 1 / (10000 * (m:ℝ)^3) + 1 / (1000000 * (m:ℝ)^3) <
      1 / (100 * (m:ℝ)^3) := by
    field_simp
    norm_num
  linarith only [hgap,hhi,hQ,he'.1]

/-- Every integer polynomial of Mahler measure greater than one is separated
from one by an inverse polynomial in its number of nonzero coefficients. -/
theorem sparse_polynomial_gap_proof {P : ℤ[X]}
    (h : 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure) :
    1 + 1 / (10^19 * (#P.support : ℝ)^6) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
  le_sub_iff_add_le'.mp ((log_gap h).trans (log_le_sub_one_of_pos (zero_lt_one.trans h)))

end TruthMines.Results.SparseGap
