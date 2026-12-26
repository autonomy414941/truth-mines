module

public import TruthMines.Results.SparseMahler.FactorHeight
public import TruthMines.Results.SparseMahler.Constants
public import TruthMines.Results.SparseMahler.ShortWitness

/-!
# A singly exponential gap for the Mahler measure of a sparse polynomial

See the accompanying README for the comparison with Dobrowolski's
general sparse theorem and the structure of the proof.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset Real
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)

variable {P : ℤ[X]}

private lemma monic_bound (hm : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (h : 1 < (overC P).mahlerMeasure) (h2 : (overC P).mahlerMeasure < 2) :
    1 + 1 / (2 : ℝ) ^ (32768 * (#P.support) ^ 4) ≤ (overC P).mahlerMeasure := by
  let k := #P.support
  let g := (freeRoots (overC P)).card
  have hk : 0 < k := card_pos.mpr (support_nonempty.mpr hm.ne_zero)
  have hg : (0 : ℝ) < g := Nat.cast_pos.mpr (free_pos hm h)
  obtain ⟨T,ht,ht0,hM,hfree,hdeg⟩ := short_witness hm h0 (le_refl k) h
  have hH := total_height ht (by rwa [ht0]) (by rwa [hM])
  rw [hfree,hM] at hH
  let H := log (overC P).mahlerMeasure
  have hpos : 0 < H := Real.log_pos h
  have hf : 0 ≤ heightFactor (10 * k) := by unfold heightFactor; positivity
  have hcost : 1 ≤ (2 : ℝ) ^ (32768*k^4) * H := by
    apply le_of_mul_le_mul_right _ hg
    rw [one_mul]
    calc
      (g : ℝ) ≤ heightFactor (10*k) * ((T.natDegree : ℝ) * H) := hH
      _ ≤ heightFactor (10*k) * ((spanFactor k (polygonBudget k) * (g : ℝ)) * H) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hdeg) hpos.le) hf
      _ = (heightFactor (10*k) * spanFactor k (polygonBudget k)) * H * g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (complexity_bound hk) hpos.le) hg.le
  apply le_sub_iff_add_le'.mp
  exact ((div_le_iff₀' (by positivity)).mpr hcost).trans
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans h))

private lemma endpoints_bound (h0 : P.coeff 0 ≠ 0) (h : 1 < (overC P).mahlerMeasure) :
    1 + 1 / (2 : ℝ) ^ (32768 * (#P.support) ^ 4) ≤ (overC P).mahlerMeasure := by
  by_cases h2 : (overC P).mahlerMeasure < 2
  · obtain ⟨_,hm | hm⟩ := unit_endpoints h2 h0
    · exact monic_bound hm h0 h h2
    · have h' := monic_bound hm (by rwa [coeff_neg,neg_ne_zero])
        (by rwa [measure_neg]) (by rwa [measure_neg])
      rwa [support_neg,measure_neg] at h'
  · apply le_trans _ (le_of_not_gt h2)
    rw [← one_add_one_eq_two]
    apply add_le_add_right
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

private lemma shift (Q : ℤ[X]) :
    #(X*Q).support = #Q.support ∧ (overC (X*Q)).mahlerMeasure = (overC Q).mahlerMeasure := by
  constructor
  · have he : (X*Q).support = Q.support.image Nat.succ := by
      ext i
      cases i with
      | zero => simp [mem_support_iff]
      | succ i => simp [mem_support_iff,coeff_X_mul]
    rw [he,card_image_of_injective _ Nat.succ_injective]
  · have hx : (X : ℂ[X]).mahlerMeasure = 1 := by
      simpa using mahlerMeasure_X_sub_C (0 : ℂ)
    rw [overC,Polynomial.map_mul,map_X,mahlerMeasure_mul,hx,one_mul]

/-- A Mahler measure gap in terms of the number of nonzero coefficients.
Arbitrary integer polynomials, including those with cyclotomic factors,
multiple roots and zero constant coefficient, are allowed. -/
theorem sparse_mahler_general_proof {P : ℤ[X]} (h : 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure) :
    1 + 1 / (2 : ℝ) ^ (32768 * (#P.support) ^ 4) ≤
      (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  change 1 < (overC P).mahlerMeasure at h
  change _ ≤ (overC P).mahlerMeasure
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h0 : P.coeff 0 = 0
    · obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr h0
      obtain ⟨hs,he⟩ := shift Q
      rw [he] at h
      rw [hs,he]
      have hQ : Q ≠ 0 := by
        rintro rfl
        norm_num [overC] at h
      rw [natDegree_X_mul hQ] at hn
      exact ih Q.natDegree (by omega) h rfl
    · exact endpoints_bound h0 h

end TruthMines.Results.SparseMahler
