-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.GoodLocalConjugacy4
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # The integral centralizer at good reduction

If a commuting matrix has integral characteristic coefficients, scaling a
hypothetical entry of norm greater than one to a unit would give a
nonzero nilpotent in the actual separable residue centralizer.  This is
impossible.  The characteristic-polynomial definition of integral
centralizer units is consequently exactly the intersection with the
hyperspecial subgroup at every good place. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial MeasureTheory
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical

namespace TruthMines.Results.GL4BeyondEndoscopy

theorem charpolyCoeff_scaled_four {F : Type*} [Field F] (c : F)
    (A : Matrix (Fin 4) (Fin 4) F) (j : ℕ) (hj : j ≤ 4) :
    (c • A).charpoly.coeff (4-j) = c^j*A.charpoly.coeff (4-j) := by
  have hj' : j ≤ Fintype.card (Fin 4) := by simpa using hj
  have hL := Matrix.charpoly_coeff_eq_sum_minors (c • A) j hj'
  have hR := Matrix.charpoly_coeff_eq_sum_minors A j hj'
  rw [Fintype.card_fin] at hL hR
  have hsum :
      (∑ s ∈ Finset.univ.powersetCard j,
        ((c • A).submatrix (Subtype.val : s → Fin 4) (Subtype.val : s → Fin 4)).det) =
      c^j * ∑ s ∈ Finset.univ.powersetCard j, (A.submatrix (Subtype.val : s → Fin 4)
        (Subtype.val : s → Fin 4)).det := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    change (c • A.submatrix (Subtype.val : s → Fin 4) (Subtype.val : s → Fin 4)).det = _
    rw [Matrix.det_smul,Fintype.card_coe,(Finset.mem_powersetCard.mp hs).2]
  rw [hL,hR,hsum]
  ring

section Local

variable (F : Type*) [NormedField F] [IsUltrametricDist F]

local notation "O" => integers F
local notation "k" => res F
local notation "M" => Matrix (Fin 4) (Fin 4)
local notation "ι" => Subring.subtype (ValuationSubring.toSubring (integers F))
local notation "red" => IsLocalRing.residue (integers F)

/-- Integral characteristic coefficients force integral entries for
every matrix commuting with a matrix of separable reduction. -/
theorem integral_entries_of_good_centralizer4 (A B : M F)
    (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hsep : ((localMatrixLift4 F A hA).map red).charpoly.Separable)
    (hAB : Commute A B) (hB : ∀ j, ‖B.charpoly.coeff j‖ ≤ 1) :
    ∀ i j, ‖B i j‖ ≤ 1 := by
  by_contra! hbad
  obtain ⟨i,j,hij⟩ := hbad
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun p => ‖B p.1 p.2‖) Finset.univ_nonempty
  let b := B p.1 p.2
  let c := b⁻¹
  have hmax (i j : Fin 4) : ‖B i j‖ ≤ ‖b‖ := hp (i,j) (Finset.mem_univ _)
  have hb : 1 < ‖b‖ := hij.trans_le (hmax i j)
  have hb0 : b ≠ 0 := by intro h; rw [h,norm_zero] at hb; norm_num at hb
  have hc : ‖c‖ < 1 := by rw [show c = b⁻¹ from rfl,norm_inv]; exact inv_lt_one_of_one_lt₀ hb
  let S := c • B
  have hS (i j : Fin 4) : ‖S i j‖ ≤ 1 := by
    change ‖c*B i j‖ ≤ 1
    rw [norm_mul,show ‖c‖ = ‖b‖⁻¹ from norm_inv _]
    calc
      _ ≤ ‖b‖⁻¹*‖b‖ := mul_le_mul_of_nonneg_left (hmax i j) (by positivity)
      _ = _ := inv_mul_cancel₀ (norm_pos_iff.mpr hb0).ne'
  let A₀ := localMatrixLift4 F A hA
  let S₀ := localMatrixLift4 F S hS
  have hAS : Commute A₀ S₀ := by
    change A₀*S₀=S₀*A₀
    apply Matrix.map_injective (show Function.Injective (ι) from Subtype.val_injective)
    simp only [Matrix.map_mul,A₀,S₀]
    change A*(c • B) = (c • B)*A
    rw [Matrix.mul_smul,Matrix.smul_mul,hAB.eq]
  have hpoly : (S₀.map red).charpoly = (X : k[X])^4 := by
    apply Polynomial.ext
    intro j
    by_cases hj : j < 4
    · have hkj : 4-j ≤ 4 := Nat.sub_le _ _
      have hpos : 0 < 4-j := Nat.sub_pos_of_lt hj
      have hcoeff : (S₀.charpoly.coeff j : F) = c^(4-j) * B.charpoly.coeff j := by
        have h := congrArg (fun p : F[X] => p.coeff j) (Matrix.charpoly_map S₀ ι).symm
        rw [Polynomial.coeff_map,show S₀.map ι = S from rfl] at h
        change (S₀.charpoly.coeff j : F) = S.charpoly.coeff j at h
        rw [h]
        have he := charpolyCoeff_scaled_four c B (4-j) hkj
        rw [Nat.sub_sub_self hj.le] at he
        exact he
      have hnorm : ‖S₀.charpoly.coeff j‖ < 1 := by
        change ‖(S₀.charpoly.coeff j : F)‖ < 1
        rw [hcoeff,norm_mul,norm_pow]
        exact (mul_le_of_le_one_right (by positivity) (hB j)).trans_lt
          (pow_lt_one₀ (norm_nonneg c) hc hpos.ne')
      rw [Matrix.charpoly_map,Polynomial.coeff_map,residue_eq_zero_iff_norm.mpr hnorm,
        Polynomial.coeff_X_pow,ite_eq_right hj.ne]
    · by_cases he : j = 4
      · subst j
        rw [show (S₀.map red).charpoly.coeff 4 = 1 by
          simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using
            (S₀.map red).charpoly_monic.coeff_natDegree,Polynomial.coeff_X_pow,ite_eq_left rfl]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show (S₀.map red).charpoly.natDegree < j by
          rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; omega),
          Polynomial.coeff_X_pow,ite_eq_right he]
  have hpow : (S₀.map red)^4 = 0 := by
    have h := Matrix.aeval_self_charpoly (S₀.map red)
    rwa [hpoly,map_pow,aeval_X] at h
  have hzero := commuting_nilpotent_eq_zero4 (A₀.map red) (S₀.map red) hsep
    (hAS.map (red).mapMatrix) hpow
  have hh := congrArg (fun T : M k => T p.1 p.2) hzero
  have hentry : S₀ p.1 p.2 = 1 := by
    apply Subtype.ext
    change b⁻¹*b = 1
    exact inv_mul_cancel₀ hb0
  change red (S₀ p.1 p.2) = 0 at hh
  rw [hentry,map_one] at hh
  exact one_ne_zero hh

end Local


/-- The literal characteristic-coefficient unit locus in the frozen
statement equals the true intersection with the hyperspecial. -/
theorem integralCentralizerUnits4_eq_hyperspecial (v : FinPlace ℚ)
    (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hA : ∀ i j, ‖(embedFinitePlaceGL4 v γ).val i j‖ ≤ 1)
    (hsep : ((localMatrixLift4 ((Place.fin v).Completion) (embedFinitePlaceGL4 v γ).val hA).map
      (IsLocalRing.residue (integers ((Place.fin v).Completion)))).charpoly.Separable) :
    integralCentralizerUnits4 v γ = {t : localCentralizerGL4 v γ | t.val ∈ Hyperspecial 4 v} := by
  ext t
  constructor
  · intro ht
    have hAB : Commute (embedFinitePlaceGL4 v γ).val t.val.val := by
      exact congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp t.property).symm
    exact mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one v t.val
      (integral_entries_of_good_centralizer4 ((Place.fin v).Completion) _ _ hA hsep hAB ht.1) ht.2
  · intro ht
    refine ⟨?_,finitePlaceIntegralSubgroup_norm_det v ht⟩
    have h := finitePlaceIntegralEntryNorm v ht
    let B := localMatrixLift4 ((Place.fin v).Completion) t.val.val h
    intro j
    have he := congrArg (fun p : ((Place.fin v).Completion)[X] => p.coeff j)
      (Matrix.charpoly_map B (integers ((Place.fin v).Completion)).toSubring.subtype).symm
    rw [Polynomial.coeff_map,show B.map (integers ((Place.fin v).Completion)).toSubring.subtype = t.val.val from rfl] at he
    rw [← he]
    exact norm_coe_le_one _

end TruthMines.Results.GL4BeyondEndoscopy
