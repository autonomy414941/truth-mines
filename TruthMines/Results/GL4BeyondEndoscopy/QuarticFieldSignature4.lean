-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticFieldDiscriminant4
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # The frozen real signature agrees with the actual number field -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial NumberField InfinitePlace Module
open scoped Classical Polynomial BigOperators ComplexConjugate
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

variable (a : Fin 3 → ℤ) (c : ℤ)
local notation "P" => steinbergCharPoly 4 a c
local notation "p" => (Polynomial.map (algebraMap ℤ ℚ) P)
local notation "E₀" => monogenicRationalAlgebra4 P
variable [Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
local notation "D" => quarticDiscPoly (fun i => (a i:ℝ)) (c:ℝ)
local notation "n" => InfinitePlace.nrComplexPlaces E₀

theorem quarticFieldDiscriminant4_real :
    D = (globalYunIndex4 P (quarticMonic4 a c) : ℝ)^2 * (NumberField.discr E₀ : ℝ) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (quarticFieldDiscriminant4 a c)
  push_cast at h
  have hm := map_quarticDiscPoly (algebraMap ℤ ℝ) a c
  change ((quarticDiscPoly a c : ℤ):ℝ) = D at hm
  exact hm.symm.trans h

theorem quarticFieldDiscriminant4_ne_zero : D≠0 := by
  rw [quarticFieldDiscriminant4_real a c]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (globalYunIndex4_pos P (quarticMonic4 a c)).ne'))
    (by exact_mod_cast NumberField.discr_ne_zero E₀)

private theorem quarticRealRoot_iff_embedding4 (z : ℂ) :
    Polynomial.aeval z (steinbergCharPoly 4 (fun i => (a i:ℝ)) (c:ℝ))=0 ↔
      ∃ φ : E₀ →ₐ[ℚ] ℂ, φ (AdjoinRoot.root p)=z := by
  have he : Polynomial.aeval z (steinbergCharPoly 4 (fun i => (a i:ℝ)) (c:ℝ)) =
      Polynomial.aeval z p := by
    simp only [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
    congr 1
    rw [map_steinbergCharPoly4, Polynomial.map_map]
    have hmap : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)=algebraMap ℤ ℂ := Subsingleton.elim _ _
    rw [hmap,map_steinbergCharPoly4]
    change steinbergCharPoly 4 (fun i => ((a i:ℝ):ℂ)) ((c:ℝ):ℂ) =
      steinbergCharPoly 4 (fun i => (a i:ℂ)) (c:ℂ)
    congr 1
  rw [he,quarticRootEmbeddings4 a c]

/-- Total reality of the actual characteristic field is equivalent
to the frozen regular split chamber. -/
theorem quarticSplit_iff_totallyReal4 :
    IsSplitQuarticPoint (fun i => (a i:ℝ)) (c:ℝ) ↔ IsTotallyReal E₀ := by
  constructor
  · intro h
    refine ⟨fun w => InfinitePlace.isReal_iff.mpr ?_⟩
    let φ := InfinitePlace.embedding w
    let ψ : E₀ →ₐ[ℚ] ℂ := RingHom.equivRatAlgHom E₀ ℂ φ
    have hroot := (quarticRealRoot_iff_embedding4 a c (ψ (AdjoinRoot.root p))).mpr ⟨ψ,rfl⟩
    have him := h.2 _ hroot
    apply ComplexEmbedding.isReal_iff.mpr
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · change conj (ψ (AdjoinRoot.root p))=ψ (AdjoinRoot.root p)
      exact Complex.conj_eq_iff_im.mpr him
  · intro h
    let : IsTotallyReal E₀ := h
    refine ⟨quarticFieldDiscriminant4_ne_zero a c,fun z hz => ?_⟩
    obtain ⟨φ,rfl⟩ := (quarticRealRoot_iff_embedding4 a c z).mp hz
    have hr := NumberField.IsTotallyReal.complexEmbedding_isReal φ.toRingHom
    have he := congrArg (fun f : E₀ →+* ℂ => f (AdjoinRoot.root p))
      (ComplexEmbedding.isReal_iff.mp hr)
    exact Complex.conj_eq_iff_im.mp he

/-- The actual complex-place count of the quartic field is exactly
the frozen archimedean-signature selector. -/
theorem quarticRealSignatureR2_eq_nrComplexPlaces4 :
    quarticRealSignatureR2 (fun i => (a i:ℝ)) (c:ℝ) = n := by
  have hn : n≤2 := by
    have hr := InfinitePlace.card_add_two_mul_card_eq_rank E₀
    rw [quarticFieldDegree4 a c] at hr
    omega
  have hsplit : IsSplitQuarticPoint (fun i => (a i:ℝ)) (c:ℝ) ↔ n=0 :=
    (quarticSplit_iff_totallyReal4 a c).trans NumberField.nrComplexPlaces_eq_zero_iff.symm
  rw [quarticRealSignatureR2]
  by_cases h : n=0
  · rw [ite_eq_left (hsplit.mpr h),h]
  rw [ite_eq_right (fun e => h (hsplit.mp e))]
  have hp : 0 < (globalYunIndex4 P (quarticMonic4 a c) : ℝ) := by
    exact_mod_cast globalYunIndex4_pos P (quarticMonic4 a c)
  have hsign := NumberField.sign_discr E₀
  have hcases : n=1∨n=2 := by omega
  rcases hcases with hn₁|hn₂
  · rw [hn₁] at hsign
    norm_num at hsign
    have hd : NumberField.discr E₀<0 := hsign
    have hm : D<0 := by
      rw [quarticFieldDiscriminant4_real a c]
      exact mul_neg_of_pos_of_neg (pow_pos hp _) (by exact_mod_cast hd)
    rw [ite_eq_left (show IsMixedQuarticPoint (fun i => (a i:ℝ)) (c:ℝ) from hm),hn₁]
  · rw [hn₂] at hsign
    norm_num at hsign
    have hd : 0 < NumberField.discr E₀ := hsign
    have hm : 0<D := by
      rw [quarticFieldDiscriminant4_real a c]
      exact mul_pos (pow_pos hp _) (by exact_mod_cast hd)
    rw [ite_eq_right (show ¬IsMixedQuarticPoint (fun i => (a i:ℝ)) (c:ℝ) from not_lt_of_ge hm.le),hn₂]

end TruthMines.Results.GL4BeyondEndoscopy
