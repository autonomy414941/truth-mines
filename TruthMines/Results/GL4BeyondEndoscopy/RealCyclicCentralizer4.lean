-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicChart4

/-!
# Actual centralizer factorization in the cyclic-vector chart

Every endomorphism that commutes with the companion matrix is uniquely
specified by its first column. This realizes the whole centralizer
algebra, including non-semisimple companions. The invertible part
gives an explicit full-measure factorization for the regular orbit
measure, without separate torus choices on the split and nonsplit loci.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix MeasureTheory Set Polynomial
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

/-- Polynomial realization of the centralizer, using coefficients in
the power basis of the standard cyclic vector. -/
def companionCentralizerLinear4 (d : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] M4 where
  toFun a := ∑ j : Fin 4, a j • companionMatrix4 d ^ j.val
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [smul_smul, Finset.smul_sum]

theorem companionCentralizerLinear4_col (d a : Fin 4 → ℝ) (i : Fin 4) :
    companionCentralizerLinear4 d a i 0 = a i := by
  change (∑ j : Fin 4, a j • companionMatrix4 d ^ j.val) i 0 = _
  simp_rw [Matrix.sum_apply, Matrix.smul_apply]
  have h (j : Fin 4) : (companionMatrix4 d ^ j.val) i 0 = if i = j then 1 else 0 := by
    have hh := congrArg (fun A : M4 => A i j) (krylovFrame4_companion d)
    simpa [krylovFrame4,Matrix.one_apply] using hh
  simp [h, smul_eq_mul]

theorem companionCentralizerLinear4_commutes (d a : Fin 4 → ℝ) :
    Commute (companionCentralizerLinear4 d a) (companionMatrix4 d) := by
  change (∑ j : Fin 4, a j • companionMatrix4 d ^ j.val) * companionMatrix4 d =
    companionMatrix4 d * (∑ j : Fin 4, a j • companionMatrix4 d ^ j.val)
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']

private theorem centralizer_mul_pow_col4 (d : Fin 4 → ℝ) (A : M4)
    (hA : Commute A (companionMatrix4 d)) (i j : Fin 4) :
    A i j = ((companionMatrix4 d ^ j.val) * A) i 0 := by
  have hC (l : Fin 4) : (companionMatrix4 d ^ j.val) l 0 = if l = j then 1 else 0 := by
    simpa [krylovFrame4, Matrix.one_apply] using
      congrArg (fun B : M4 => B l j) (krylovFrame4_companion d)
  have heq : (A * companionMatrix4 d ^ j.val) i 0 = A i j := by
    simp [Matrix.mul_apply, hC]
  rw [← heq, (hA.pow_right j.val).eq]

/-- Uniqueness in the actual commutant, no regularity hypothesis hidden. -/
theorem companionCentralizer_eq_of_col4 (d : Fin 4 → ℝ) (A B : M4)
    (hA : Commute A (companionMatrix4 d)) (hB : Commute B (companionMatrix4 d))
    (h : ∀ i : Fin 4, A i 0 = B i 0) : A = B := by
  ext i j
  rw [centralizer_mul_pow_col4 d A hA i j, centralizer_mul_pow_col4 d B hB i j]
  simp_rw [Matrix.mul_apply,h]

theorem companionCentralizer_eq_polynomial4 (d : Fin 4 → ℝ) (A : M4)
    (hA : Commute A (companionMatrix4 d)) :
    companionCentralizerLinear4 d (fun i => A i 0) = A := by
  apply companionCentralizer_eq_of_col4 d _ _ (companionCentralizerLinear4_commutes d _) hA
  exact fun i => companionCentralizerLinear4_col d _ i

theorem companionCentralizer_inv_commutes (d a : Fin 4 → ℝ)
    (h : (companionCentralizerLinear4 d a).det ≠ 0) :
    Commute (companionCentralizerLinear4 d a)⁻¹ (companionMatrix4 d) := by
  let A := companionCentralizerLinear4 d a
  let C := companionMatrix4 d
  have hAC : A * C = C * A := (companionCentralizerLinear4_commutes d a).eq
  have h₁ := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)
  have h₂ := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)
  change A⁻¹ * C = C * A⁻¹
  calc
    A⁻¹ * C = A⁻¹ * (C * A) * A⁻¹ := by
      rw [mul_assoc, mul_assoc, h₁, mul_one]
    _ = A⁻¹ * (A * C) * A⁻¹ := by rw [hAC]
    _ = C * A⁻¹ := by rw [← mul_assoc, h₂, one_mul]

def centralizerProductChart4 (d : Fin 4 → ℝ) (x : M4) : M4 :=
  chartFrame4 x * companionCentralizerLinear4 d (x 3)

def centralizerProductDomain4 (d : Fin 4 → ℝ) : Set M4 :=
  {x | (chartFrame4 x).det ≠ 0 ∧ (companionCentralizerLinear4 d (x 3)).det ≠ 0}

def centralizerProductRange4 (d : Fin 4 → ℝ) : Set M4 :=
  {g | g.det ≠ 0 ∧ (companionCentralizerLinear4 d (fun i => g⁻¹ i 0)).det ≠ 0}

def centralizerProductInv4 (d : Fin 4 → ℝ) (g : M4) : M4 :=
  let B := companionCentralizerLinear4 d (fun i => g⁻¹ i 0)
  fun j i => if j = 3 then B⁻¹ i 0 else (g*B) i (j+1)

theorem centralizerProductInv_frame4 (d : Fin 4 → ℝ) (g : M4) (hg : g.det ≠ 0) :
    chartFrame4 (centralizerProductInv4 d g) =
      g * companionCentralizerLinear4 d (fun i => g⁻¹ i 0) := by
  let B := companionCentralizerLinear4 d (fun i => g⁻¹ i 0)
  have hzero (i : Fin 4) : (g * B) i 0 = if i = 0 then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [show ∀ j : Fin 4, B j 0 = g⁻¹ j 0 from companionCentralizerLinear4_col d _]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
      Matrix.one_apply]
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [B] using (hzero i).symm
  · rw [chartFrame4_col_succ]
    fin_cases j <;> rfl

private theorem centralizerProductInv_poly4 (d : Fin 4 → ℝ) (g : M4)
    (hB : (companionCentralizerLinear4 d (fun i => g⁻¹ i 0)).det ≠ 0) :
    companionCentralizerLinear4 d (centralizerProductInv4 d g 3) =
      (companionCentralizerLinear4 d (fun i => g⁻¹ i 0))⁻¹ := by
  simp only [centralizerProductInv4]
  exact companionCentralizer_eq_polynomial4 d _
    (companionCentralizer_inv_commutes d _ hB)

theorem centralizerProduct_right_inv4 (d : Fin 4 → ℝ) (g : M4)
    (hg : g ∈ centralizerProductRange4 d) :
    centralizerProductChart4 d (centralizerProductInv4 d g) = g := by
  rw [centralizerProductChart4,centralizerProductInv_frame4 d g hg.1,
    centralizerProductInv_poly4 d g hg.2,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hg.2)]

private theorem chartFrame_inv_col (x : M4) (hx : (chartFrame4 x).det ≠ 0) (i : Fin 4) :
    (chartFrame4 x)⁻¹ i 0 = if i = 0 then 1 else 0 := by
  have hh := congrArg (fun A : M4 => A i 0)
    (Matrix.nonsing_inv_mul (chartFrame4 x) (isUnit_iff_ne_zero.mpr hx))
  simpa [Matrix.mul_apply,chartFrame4_col_zero,Matrix.one_apply] using hh

theorem centralizerProduct_inv_poly4 (d : Fin 4 → ℝ) (x : M4)
    (hx : x ∈ centralizerProductDomain4 d) :
    companionCentralizerLinear4 d (fun i => (centralizerProductChart4 d x)⁻¹ i 0) =
      (companionCentralizerLinear4 d (x 3))⁻¹ := by
  let A := companionCentralizerLinear4 d (x 3)
  have hA := companionCentralizer_inv_commutes d (x 3) hx.2
  have hInv : (centralizerProductChart4 d x)⁻¹ = A⁻¹ * (chartFrame4 x)⁻¹ := by
    change (chartFrame4 x * A)⁻¹ = _
    exact Matrix.mul_inv_rev _ _
  rw [hInv]
  have heq : (fun i : Fin 4 => (A⁻¹ * (chartFrame4 x)⁻¹) i 0) =
      fun i => A⁻¹ i 0 := by
    funext i
    simp [Matrix.mul_apply,chartFrame_inv_col x hx.1]
  rw [heq]
  exact companionCentralizer_eq_polynomial4 d _ hA

theorem centralizerProduct_left_inv4 (d : Fin 4 → ℝ) (x : M4)
    (hx : x ∈ centralizerProductDomain4 d) :
    centralizerProductInv4 d (centralizerProductChart4 d x) = x := by
  let A := companionCentralizerLinear4 d (x 3)
  have hB := centralizerProduct_inv_poly4 d x hx
  have hP : centralizerProductChart4 d x *
      companionCentralizerLinear4 d (fun i => (centralizerProductChart4 d x)⁻¹ i 0) =
      chartFrame4 x := by
    rw [hB,centralizerProductChart4,Matrix.mul_nonsing_inv_cancel_right _ _
      (isUnit_iff_ne_zero.mpr hx.2)]
  have hAA : ((companionCentralizerLinear4 d (fun i =>
      (centralizerProductChart4 d x)⁻¹ i 0))⁻¹) = A := by
    rw [hB, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.2)]
  ext j i
  fin_cases j
  · simp [centralizerProductInv4,hP,chartFrame4,Matrix.single]
  · simp [centralizerProductInv4,hP,chartFrame4,Matrix.single]
  · simp [centralizerProductInv4,hP,chartFrame4,Matrix.single]
  · simp [centralizerProductInv4,hAA,A,companionCentralizerLinear4_col]

theorem centralizerProduct_mapsTo4 (d : Fin 4 → ℝ) :
    MapsTo (centralizerProductChart4 d) (centralizerProductDomain4 d)
      (centralizerProductRange4 d) := by
  intro x hx
  refine ⟨?_,?_⟩
  · rw [centralizerProductChart4,Matrix.det_mul]
    exact mul_ne_zero hx.1 hx.2
  · rw [centralizerProduct_inv_poly4 d x hx, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hx.2

theorem centralizerProductInv_mapsTo4 (d : Fin 4 → ℝ) :
    MapsTo (centralizerProductInv4 d) (centralizerProductRange4 d)
      (centralizerProductDomain4 d) := by
  intro g hg
  refine ⟨?_,?_⟩
  · rw [centralizerProductInv_frame4 d g hg.1,Matrix.det_mul]
    exact mul_ne_zero hg.1 hg.2
  · rw [centralizerProductInv_poly4 d g hg.2,Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hg.2

theorem centralizerProduct_injOn4 (d : Fin 4 → ℝ) :
    InjOn (centralizerProductChart4 d) (centralizerProductDomain4 d) := by
  intro x hx y hy he
  simpa [centralizerProduct_left_inv4 d x hx,centralizerProduct_left_inv4 d y hy] using
    congrArg (centralizerProductInv4 d) he

theorem centralizerProduct_image4 (d : Fin 4 → ℝ) :
    centralizerProductChart4 d '' centralizerProductDomain4 d = centralizerProductRange4 d := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact centralizerProduct_mapsTo4 d hx
  · intro hg
    exact ⟨centralizerProductInv4 d g,centralizerProductInv_mapsTo4 d hg,
      centralizerProduct_right_inv4 d g hg⟩

end TruthMines.Results.GL4BeyondEndoscopy
