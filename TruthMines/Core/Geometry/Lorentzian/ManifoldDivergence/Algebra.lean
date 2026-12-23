module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix calculus and boundary-normal algebra for manifold divergence

This module provides Jacobi's formula for the derivative of the determinant and of
`√|det G|`, block-triangular determinant factorization for boundary chart transitions,
Cramer's formula for the `(0, 0)` entry of `G⁻¹`, and the unique outward unit normal and
flux-density identity for nondegenerate symmetric matrices with nondegenerate tangential
block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Matrix MeasureTheory
open scoped BigOperators Topology Matrix

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

/-- Derivative of `z ↦ (G z).det` within `s` at a point where `G y = 1` is the trace of the
entrywise derivative. -/
theorem hasFDerivWithinAt_det_of_eq_one {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {G : E → Matrix ι ι ℝ} {G' : ι → ι → E →L[ℝ] ℝ} {s : Set E} {y : E}
    (hG : ∀ i j, HasFDerivWithinAt (fun z => G z i j) (G' i j) s y)
    (h1 : G y = 1) :
    HasFDerivWithinAt (fun z => (G z).det) (∑ i : ι, G' i i) s y := by
  have hterm : ∀ σ : Equiv.Perm ι,
      HasFDerivWithinAt (fun z => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, G z (σ i) i)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∑ k : ι, (∏ i ∈ Finset.univ.erase k, G y (σ i) i) • G' (σ k) k) s y := by
    intro σ
    have hprod := HasFDerivWithinAt.finsetProd (u := Finset.univ)
      (g := fun i z => G z (σ i) i) (g' := fun i => G' (σ i) i)
      (fun i _ => hG (σ i) i)
    exact hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum := HasFDerivWithinAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  have heq : (fun z => (G z).det) =
      fun z => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, G z (σ i) i := by
    funext z; rw [Matrix.det_apply']
  rw [heq]
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [h1]
  · intro σ _ hσ
    have hzero : ∀ k : ι, ∏ i ∈ Finset.univ.erase k, G y (σ i) i = 0 := by
      intro k
      by_contra hne
      have hall : ∀ i ∈ Finset.univ.erase k, σ i = i := by
        intro i hi
        by_contra hsi
        apply hne
        exact Finset.prod_eq_zero hi (by simp [h1, hsi])
      apply hσ
      ext x
      by_cases hx : x = k
      · subst hx
        by_contra hsk
        have hmem : σ x ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hsk, Finset.mem_univ _⟩
        exact hsk (σ.injective (hall (σ x) hmem))
      · exact hall x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
    simp [hzero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Jacobi's formula: derivative of `z ↦ (G z).det` within `s` at a point where `G y` is
invertible. -/
theorem hasFDerivWithinAt_det {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {G : E → Matrix ι ι ℝ} {G' : ι → ι → E →L[ℝ] ℝ} {s : Set E} {y : E}
    (hG : ∀ i j, HasFDerivWithinAt (fun z => G z i j) (G' i j) s y)
    (hdet : IsUnit (G y).det) :
    HasFDerivWithinAt (fun z => (G z).det)
      ((G y).det • ∑ i : ι, ∑ j : ι, (G y)⁻¹ i j • G' j i) s y := by
  let H : E → Matrix ι ι ℝ := fun z => (G y)⁻¹ * G z
  let H' : ι → ι → E →L[ℝ] ℝ := fun i k => ∑ j : ι, (G y)⁻¹ i j • G' j k
  have hH : ∀ i k, HasFDerivWithinAt (fun z => H z i k) (H' i k) s y := fun i k => by
    change HasFDerivWithinAt (fun z => ∑ j : ι, (G y)⁻¹ i j * G z j k)
      (∑ j : ι, (G y)⁻¹ i j • G' j k) s y
    exact HasFDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hG j k).const_mul _
  have hH1 : H y = 1 := Matrix.nonsing_inv_mul (G y) hdet
  have hd := (hasFDerivWithinAt_det_of_eq_one hH hH1).const_mul (G y).det
  have heq : (fun z => (G y).det * (H z).det) = fun z => (G z).det := by
    funext z
    simp only [H]
    rw [← Matrix.det_mul, ← mul_assoc, Matrix.mul_nonsing_inv (G y) hdet, one_mul]
  rwa [heq] at hd

/-- Derivative of `z ↦ √|det (G z)|` within `s` at a point where `G y` is invertible.
Works uniformly for both positive and negative determinants. -/
theorem hasFDerivWithinAt_sqrt_abs_det {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {G : E → Matrix ι ι ℝ} {G' : ι → ι → E →L[ℝ] ℝ} {s : Set E} {y : E}
    (hG : ∀ i j, HasFDerivWithinAt (fun z => G z i j) (G' i j) s y)
    (hdet : IsUnit (G y).det) :
    HasFDerivWithinAt (fun z => Real.sqrt |(G z).det|)
      (((2 : ℝ)⁻¹ * Real.sqrt |(G y).det|) •
        ∑ i : ι, ∑ j : ι, (G y)⁻¹ i j • G' j i) s y := by
  have hd := hasFDerivWithinAt_det hG hdet
  have hne : (G y).det ≠ 0 := hdet.ne_zero
  rcases hne.lt_or_gt with hneg | hpos
  · have hneg' : -(G y).det > 0 := by linarith
    have habs : ∀ᶠ z in 𝓝[s] y, |(G z).det| = -(G z).det := by
      have hlt : ∀ᶠ z in 𝓝[s] y, (G z).det < 0 :=
        hd.continuousWithinAt.eventually (isOpen_Iio.mem_nhds hneg)
      filter_upwards [hlt] with z hz using abs_of_neg hz
    have hsqrt := (Real.hasDerivAt_sqrt hneg'.ne').comp_hasFDerivWithinAt y hd.neg
    have hcongr : HasFDerivWithinAt (fun z => Real.sqrt |(G z).det|) _ s y :=
      hsqrt.congr_of_eventuallyEq
        (habs.mono fun z hz => by simp [hz]) (by simp [abs_of_neg hneg])
    refine hcongr.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    have hsq : Real.sqrt (-(G y).det) ≠ 0 := (Real.sqrt_pos.mpr hneg').ne'
    simp only [FunLike.coe_smul, _root_.neg_apply, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [abs_of_neg hneg]
    field_simp [hsq]
    rw [Real.sq_sqrt hneg'.le]
    ring
  · have habs : ∀ᶠ z in 𝓝[s] y, |(G z).det| = (G z).det := by
      have hgt : ∀ᶠ z in 𝓝[s] y, 0 < (G z).det :=
        hd.continuousWithinAt.eventually (isOpen_Ioi.mem_nhds hpos)
      filter_upwards [hgt] with z hz using abs_of_pos hz
    have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivWithinAt y hd
    have hcongr : HasFDerivWithinAt (fun z => Real.sqrt |(G z).det|) _ s y :=
      hsqrt.congr_of_eventuallyEq
        (habs.mono fun z hz => by simp [hz]) (by simp [abs_of_pos hpos])
    refine hcongr.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    have hsq : Real.sqrt (G y).det ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [abs_of_pos hpos]
    field_simp [hsq]
    rw [Real.sq_sqrt hpos.le]

/-- Density transformation law under a congruence `Jᵀ * G * J`. -/
theorem sqrt_abs_det_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J G : Matrix ι ι ℝ) :
    Real.sqrt |(Jᵀ * G * J).det| = |J.det| * Real.sqrt |G.det| := by
  have hdet : (Jᵀ * G * J).det = J.det ^ 2 * G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hdet, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- Determinant of a matrix whose first row vanishes off the diagonal. -/
theorem det_blockLowerTriangular {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hzero : ∀ j : Fin m, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [Fin.succAbove_zero]
  · intro j _ hj
    rcases Fin.eq_succ_of_ne_zero hj with ⟨k, rfl⟩
    simp [hzero k]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Cramer's formula for the `(0, 0)` entry of the inverse of a square matrix of size `m + 1`. -/
theorem inv_zero_zero_eq_det_submatrix_div_det {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    G⁻¹ 0 0 = (G.submatrix Fin.succ Fin.succ).det / G.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  have hdet_upd : (G.updateRow 0 (Pi.single 0 1)).det = (G.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same,
        Fin.succAbove_zero]
      congr 1
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdet_upd, div_eq_inv_mul]

/-- Outward normal sign `ε = sign((G⁻¹) 0 0) ∈ {1, -1}` (`-1` for spacelike boundary in
Lorentzian signature, `+1` for timelike or Riemannian boundary). -/
def outwardSign {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  if 0 < G⁻¹ 0 0 then 1 else -1

/-- Coordinate vector of the outward-pointing unit normal to `{x 0 = 0}` for a nondegenerate
symmetric matrix `G` with nondegenerate tangential block `G.submatrix Fin.succ Fin.succ`. -/
def outwardNormalVec {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin (m + 1) → ℝ :=
  fun i => -(outwardSign G / Real.sqrt |G⁻¹ 0 0|) * G⁻¹ i 0

lemma outwardSign_eq_one_or_neg_one {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    outwardSign G = 1 ∨ outwardSign G = -1 := by
  unfold outwardSign
  split_ifs <;> simp

lemma outwardSign_sq {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    outwardSign G * outwardSign G = 1 := by
  rcases outwardSign_eq_one_or_neg_one G with h | h <;> simp [h]

lemma inv_zero_zero_ne_zero {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : IsUnit G.det) (hH : IsUnit (G.submatrix Fin.succ Fin.succ).det) :
    G⁻¹ 0 0 ≠ 0 := by
  rw [inv_zero_zero_eq_det_submatrix_div_det G]
  exact div_ne_zero hH.ne_zero hG.ne_zero

lemma outwardSign_mul_abs {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hne : G⁻¹ 0 0 ≠ 0) :
    outwardSign G * |G⁻¹ 0 0| = G⁻¹ 0 0 := by
  unfold outwardSign
  split_ifs with h
  · simp [abs_of_pos h]
  · have hneg : G⁻¹ 0 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    simp [abs_of_neg hneg]

lemma outwardSign_mul_self_inv_zero_zero {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hne : G⁻¹ 0 0 ≠ 0) :
    outwardSign G * G⁻¹ 0 0 = |G⁻¹ 0 0| := by
  have h := outwardSign_mul_abs hne
  calc
    outwardSign G * G⁻¹ 0 0 = outwardSign G * (outwardSign G * |G⁻¹ 0 0|) := by rw [h]
    _ = (outwardSign G * outwardSign G) * |G⁻¹ 0 0| := by ring
    _ = |G⁻¹ 0 0| := by rw [outwardSign_sq, one_mul]

/-- The outward unit normal has strictly negative `0`-th coordinate. -/
theorem outwardNormalVec_zero_neg {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : IsUnit G.det) (hH : IsUnit (G.submatrix Fin.succ Fin.succ).det) :
    outwardNormalVec G 0 < 0 := by
  have hne := inv_zero_zero_ne_zero hG hH
  have habs : 0 < |G⁻¹ 0 0| := abs_pos.mpr hne
  have hsq : 0 < Real.sqrt |G⁻¹ 0 0| := Real.sqrt_pos.mpr habs
  have hval : outwardNormalVec G 0 = -Real.sqrt |G⁻¹ 0 0| := by
    unfold outwardNormalVec
    have hmul : outwardSign G * G⁻¹ 0 0 = |G⁻¹ 0 0| := outwardSign_mul_self_inv_zero_zero hne
    have hsq2 : Real.sqrt |G⁻¹ 0 0| * Real.sqrt |G⁻¹ 0 0| = |G⁻¹ 0 0| :=
      Real.mul_self_sqrt habs.le
    field_simp [hsq.ne']
    linarith
  rw [hval]
  linarith

/-- Lowering the outward unit normal gives a scalar multiple of the covector `e₀`. -/
theorem outwardNormalVec_mulVec {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : IsUnit G.det) :
    G *ᵥ outwardNormalVec G =
      Pi.single 0 (-(outwardSign G / Real.sqrt |G⁻¹ 0 0|)) := by
  ext i
  change ∑ j, G i j * (-(outwardSign G / Real.sqrt |G⁻¹ 0 0|) * G⁻¹ j 0) = _
  have hsum : ∑ j, G i j * (-(outwardSign G / Real.sqrt |G⁻¹ 0 0|) * G⁻¹ j 0) =
      -(outwardSign G / Real.sqrt |G⁻¹ 0 0|) * (G * G⁻¹) i 0 := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, Matrix.mul_nonsing_inv G hG, Matrix.one_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

/-- The outward unit normal is orthogonal to all tangential basis vectors `eⱼ₊₁`. -/
theorem outwardNormalVec_orth {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : IsUnit G.det) (j : Fin m) :
    (G *ᵥ outwardNormalVec G) j.succ = 0 := by
  rw [outwardNormalVec_mulVec hG, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]

/-- The signed squared norm of the outward unit normal equals `outwardSign G`. -/
theorem outwardNormalVec_norm {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : IsUnit G.det) (hH : IsUnit (G.submatrix Fin.succ Fin.succ).det) :
    outwardNormalVec G ⬝ᵥ (G *ᵥ outwardNormalVec G) = outwardSign G := by
  have hne := inv_zero_zero_ne_zero hG hH
  have habs : 0 < |G⁻¹ 0 0| := abs_pos.mpr hne
  have hsq : 0 < Real.sqrt |G⁻¹ 0 0| := Real.sqrt_pos.mpr habs
  rw [outwardNormalVec_mulVec hG, dotProduct_single]
  have h0 : outwardNormalVec G 0 = -(outwardSign G / Real.sqrt |G⁻¹ 0 0|) * G⁻¹ 0 0 := rfl
  rw [h0]
  have hss : outwardSign G * outwardSign G = 1 := outwardSign_sq G
  field_simp [hsq.ne']
  rw [sq, hss, one_mul, Real.sq_sqrt habs.le, outwardSign_mul_abs hne]

/-- Uniqueness of the outward-pointing unit normal vector. -/
theorem outwardNormalVec_unique {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : IsUnit G.det) (hH : IsUnit (G.submatrix Fin.succ Fin.succ).det)
    {v : Fin (m + 1) → ℝ}
    (horth : ∀ j : Fin m, (G *ᵥ v) j.succ = 0)
    (hnorm : |v ⬝ᵥ (G *ᵥ v)| = 1)
    (hout : v 0 < 0) :
    v = outwardNormalVec G := by
  have hne := inv_zero_zero_ne_zero hG hH
  have habs : 0 < |G⁻¹ 0 0| := abs_pos.mpr hne
  have hsq : 0 < Real.sqrt |G⁻¹ 0 0| := Real.sqrt_pos.mpr habs
  set c : ℝ := (G *ᵥ v) 0
  have hGv : G *ᵥ v = Pi.single 0 c := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [c]
    · simp [horth j]
  have hv : v = fun i => c * G⁻¹ i 0 := by
    have hmul : G⁻¹ *ᵥ (G *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
    rw [← hmul, hGv]
    ext i
    simp [Matrix.mulVec, dotProduct_single, mul_comm]
  have hv0 : v 0 = c * G⁻¹ 0 0 := congrFun hv 0
  have hc_abs : |c| = (Real.sqrt |G⁻¹ 0 0|)⁻¹ := by
    have hquad : v ⬝ᵥ (G *ᵥ v) = c ^ 2 * G⁻¹ 0 0 := by
      rw [hGv, dotProduct_single, hv0]
      ring
    rw [hquad, abs_mul, abs_pow, sq_abs] at hnorm
    have hcsq : c ^ 2 = |G⁻¹ 0 0|⁻¹ := by
      field_simp [habs.ne'] at hnorm ⊢
      linarith
    have h1 : |c| ^ 2 = ((Real.sqrt |G⁻¹ 0 0|)⁻¹) ^ 2 := by
      rw [sq_abs, hcsq, inv_pow, Real.sq_sqrt habs.le]
    nlinarith [abs_nonneg c, inv_nonneg.mpr hsq.le, h1]
  have hc_eq : c = -(outwardSign G / Real.sqrt |G⁻¹ 0 0|) := by
    have hprod : c * G⁻¹ 0 0 < 0 := hv0 ▸ hout
    have hsign : c * outwardSign G < 0 := by
      have hmul : G⁻¹ 0 0 = outwardSign G * |G⁻¹ 0 0| := (outwardSign_mul_abs hne).symm
      rw [hmul] at hprod
      nlinarith [habs]
    rcases outwardSign_eq_one_or_neg_one G with hs | hs
    · have hc_neg : c < 0 := by rw [hs] at hsign; linarith
      rw [abs_of_neg hc_neg] at hc_abs
      rw [hs]; field_simp [hsq.ne'] at hc_abs ⊢; linarith
    · have hc_pos : 0 < c := by rw [hs] at hsign; linarith
      rw [abs_of_pos hc_pos] at hc_abs
      rw [hs]; field_simp [hsq.ne'] at hc_abs ⊢; linarith
  rw [hv, hc_eq]
  rfl

/-- Exact boundary-flux density identity:
`ε * g(X, ν) * √|det H| = - X⁰ * √|det G|`. -/
theorem outwardNormalVec_flux_identity {m : ℕ}
    {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : IsUnit G.det) (hH : IsUnit (G.submatrix Fin.succ Fin.succ).det)
    (X : Fin (m + 1) → ℝ) :
    outwardSign G * (X ⬝ᵥ (G *ᵥ outwardNormalVec G)) *
      Real.sqrt |(G.submatrix Fin.succ Fin.succ).det| =
      -(X 0 * Real.sqrt |G.det|) := by
  have hne := inv_zero_zero_ne_zero hG hH
  have habs_inv : 0 < |G⁻¹ 0 0| := abs_pos.mpr hne
  have hsq_inv : 0 < Real.sqrt |G⁻¹ 0 0| := Real.sqrt_pos.mpr habs_inv
  have hcramer : |(G.submatrix Fin.succ Fin.succ).det| = |G⁻¹ 0 0| * |G.det| := by
    have h := inv_zero_zero_eq_det_submatrix_div_det G
    have hmul : (G.submatrix Fin.succ Fin.succ).det = G⁻¹ 0 0 * G.det := by
      field_simp [hG.ne_zero] at h
      linarith
    rw [hmul, abs_mul]
  rw [outwardNormalVec_mulVec hG, dotProduct_single, hcramer, Real.sqrt_mul habs_inv.le]
  have hss : outwardSign G ^ 2 = 1 := by
    rw [sq]; exact outwardSign_sq G
  field_simp [hsq_inv.ne']
  rw [hss, one_mul]

/-- Any principal submatrix of a positive-definite real matrix is positive definite. -/
theorem submatrix_posDef_of_posDef {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hpos : G.PosDef) : (G.submatrix Fin.succ Fin.succ).PosDef :=
  hpos.submatrix (Fin.succ_injective m)

/-- For a positive-definite real matrix, `(G⁻¹) 0 0 > 0`, so `outwardSign G = 1`. -/
theorem outwardSign_eq_one_of_posDef {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hpos : G.PosDef) : outwardSign G = 1 := by
  have hinv_pos : G⁻¹.PosDef := hpos.inv
  have hdiag : 0 < G⁻¹ 0 0 := hinv_pos.diag_pos
  simp [outwardSign, hdiag]

/-- Canonical linear embedding `y' ↦ (0, y')` of `ℝ^m` into the boundary `{y 0 = 0}` of `ℝ^{m+1}`. -/
def halfSpaceEmbedding (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ({ toFun := fun y' => WithLp.toLp 2 (Fin.cons 0 y'.ofLp)
     map_add' := fun x y => by
       ext i
       rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
     map_smul' := fun c x => by
       ext i
       rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp } :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))).toContinuousLinearMap

/-- Canonical linear projection `y ↦ Fin.tail y` from `ℝ^{m+1}` to `ℝ^m`. -/
def halfSpaceProj (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ({ toFun := fun y => WithLp.toLp 2 (Fin.tail y.ofLp)
     map_add' := fun x y => by ext j; simp [Fin.tail]
     map_smul' := fun c x => by ext j; simp [Fin.tail] } :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).toContinuousLinearMap

@[simp]
lemma halfSpaceEmbedding_zero (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) :
    halfSpaceEmbedding m y' 0 = 0 := rfl

@[simp]
lemma halfSpaceEmbedding_succ (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    halfSpaceEmbedding m y' j.succ = y' j := rfl

@[simp]
lemma halfSpaceProj_apply (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    halfSpaceProj m y j = y j.succ := rfl

@[simp]
lemma halfSpaceProj_comp_embedding (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) :
    halfSpaceProj m (halfSpaceEmbedding m y') = y' := by
  ext j; simp

lemma halfSpaceEmbedding_proj_of_zero {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y 0 = 0) :
    halfSpaceEmbedding m (halfSpaceProj m y) = y := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [hy]
  · simp

lemma halfSpaceEmbedding_injective (m : ℕ) : Function.Injective (halfSpaceEmbedding m) :=
  Function.LeftInverse.injective (halfSpaceProj_comp_embedding m)

/-- The coordinate hyperplane `{y : y 0 = 0}` in `ℝ^{m+1}` has Lebesgue measure zero. -/
theorem volume_hyperplane_zero_eq_zero (m : ℕ) :
    volume { y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 = 0 } = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin (m + 1))).toLinearMap
  have hS : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ S := by
      rw [htop]; trivial
    change (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 = 0 at hmem
    simp at hmem
  have hset : { y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 = 0 } = (S : Set _) := rfl
  rw [hset]
  exact Measure.addHaar_submodule volume S hS

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
