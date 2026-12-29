-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanAlgebra4
public import TruthMines.Results.GL4BeyondEndoscopy.RealCartanShell4

/-! # Exact Cartan representatives and the discriminant normalization

The native evaluation matrices are shown invertible precisely on the
regular quartic locus, give the actual companion similarity, and identify
all of its polynomial centralizer units with the frozen Cartan subgroups. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Set
open scoped Classical Matrix Polynomial ComplexConjugate
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

theorem vieta_root4 {R : Type*} [CommRing R] (z : Fin 4 → R) (i : Fin 4) :
    z i^4 - (vietaQuarticB (z 0) (z 1) (z 2) (z 3)) 0 * z i^3 +
      (vietaQuarticB (z 0) (z 1) (z 2) (z 3)) 1 * z i^2 -
      (vietaQuarticB (z 0) (z 1) (z 2) (z 3)) 2 * z i + z 0*z 1*z 2*z 3 = 0 := by
  fin_cases i <;> simp [vietaQuarticB] <;> ring

/-- Split regular quartic: exact evaluation determinant and true matrix
intertwining of the chosen Cartan representative with the companion. -/
theorem splitEvaluation_data4 (u : Fin 4 → ℝˣ) (b : Fin 3 → ℝ) (c : ℝ)
    (ht : (splitTorusHom4 u).val.charpoly = steinbergCharPoly 4 b c)
    (hD : quarticDiscPoly b c ≠ 0) :
    let E := splitEvaluation4 (fun i => (u i : ℝ))
    E.det ≠ 0 ∧ E * companionMatrix4 (quarticCompanionCoeff4 b c) = (splitTorusHom4 u).val * E ∧
      |E.det| = Real.sqrt |quarticDiscPoly b c| := by
  let z : V4 := fun i => (u i : ℝ)
  let E := splitEvaluation4 z
  have hC := ht
  rw [charpoly_splitTorusHom4,steinbergCharPoly4_vieta] at hC
  obtain ⟨hb,hc⟩ := steinbergCharPoly4_inj hC
  have hsq : quarticDiscPoly b c = E.det ^ 2 := by
    rw [← hb,← hc,quarticDiscPoly_vieta]
    change _ = (Matrix.vandermonde z).det ^ 2
    rw [det_vandermonde4]
    dsimp only [z]
    ring
  refine ⟨?_,?_,?_⟩
  · intro h
    exact hD (by rw [hsq,h,zero_pow]; decide)
  · change Matrix.vandermonde z * _ = Matrix.diagonal z * _
    apply vandermonde_mul_companion4
    intro i
    rw [← hb,← hc]
    exact vieta_root4 z i
  · change |E.det| = Real.sqrt |quarticDiscPoly b c|
    rw [show |quarticDiscPoly b c| = E.det^2 by rw [hsq,abs_of_nonneg (sq_nonneg _)],Real.sqrt_sq_eq_abs]

theorem mixedVieta4 (a₀ a₁ : ℝ) (z : ℂ) (b : Fin 3 → ℝ) (c : ℝ)
    (ht : (mixedMat4 a₀ a₁ z).charpoly = steinbergCharPoly 4 b c) :
    (fun i => (b i : ℂ)) = vietaQuarticB (a₀ : ℂ) (a₁ : ℂ) z (conj z) ∧
      (c : ℂ) = (a₀ : ℂ)*(a₁ : ℂ)*z*(conj z) := by
  have hC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) ht
  rw [charpoly_mixedMat4,Polynomial.map_mul,Polynomial.map_mul,map_real_quad_conj_factor,
    map_steinbergCharPoly4] at hC
  have hlin (x : ℝ) : (X-C x).map (algebraMap ℝ ℂ) = X-C (x : ℂ) := by simp
  rw [hlin,hlin,← mul_assoc,steinbergCharPoly4_vieta] at hC
  obtain ⟨hb,hc⟩ := steinbergCharPoly4_inj hC
  exact ⟨hb.symm,hc.symm⟩

theorem ellipticVieta4 (z w : ℂ) (b : Fin 3 → ℝ) (c : ℝ)
    (ht : (ellipticMat4 z w).charpoly = steinbergCharPoly 4 b c) :
    (fun i => (b i : ℂ)) = vietaQuarticB z (conj z) w (conj w) ∧
      (c : ℂ) = z*(conj z)*w*(conj w) := by
  have hC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) ht
  rw [charpoly_ellipticMat4,Polynomial.map_mul,map_real_quad_conj_factor,
    map_real_quad_conj_factor,← mul_assoc,steinbergCharPoly4_vieta,map_steinbergCharPoly4] at hC
  obtain ⟨hb,hc⟩ := steinbergCharPoly4_inj hC
  exact ⟨hb.symm,hc.symm⟩

/-- Mixed signature discriminant calibration, with the factor 2 for the
one pair of complex roots and no nonvanishing assumptions on the test. -/
theorem mixedEvaluation_data4 (a₀ a₁ : ℝ) (z : ℂ) (b : Fin 3 → ℝ) (c : ℝ)
    (ht : (mixedMat4 a₀ a₁ z).charpoly = steinbergCharPoly 4 b c)
    (hD : quarticDiscPoly b c ≠ 0) :
    let E := mixedEvaluation4 a₀ a₁ z
    E.det ≠ 0 ∧ E * companionMatrix4 (quarticCompanionCoeff4 b c) = mixedMat4 a₀ a₁ z * E ∧
      2 * |E.det| = Real.sqrt |quarticDiscPoly b c| := by
  let E := mixedEvaluation4 a₀ a₁ z
  let Z : Fin 4 → ℂ := ![(a₀ : ℂ),(a₁ : ℂ),z,conj z]
  obtain ⟨hb,hc⟩ := mixedVieta4 a₀ a₁ z b c ht
  have hd : 2 * |E.det| = Real.sqrt |quarticDiscPoly b c| :=
    (mixedEvaluation_abs_det4 a₀ a₁ z).trans (vandermonde_norm_eq_sqrt_disc4 b c Z hb hc)
  refine ⟨?_,?_,hd⟩
  · intro h
    rw [h,abs_zero,mul_zero] at hd
    exact (Real.sqrt_pos.mpr (abs_pos.mpr hD)).ne' hd.symm
  · apply mixedEvaluation_mul_companion4
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h|h <;> subst x
    all_goals rw [congrFun hb 0,congrFun hb 1,congrFun hb 2,hc]
    all_goals (simp [vietaQuarticB]; ring)

/-- Two complex pairs, and hence exact factor 4 in the real determinant. -/
theorem ellipticEvaluation_data4 (z w : ℂ) (b : Fin 3 → ℝ) (c : ℝ)
    (ht : (ellipticMat4 z w).charpoly = steinbergCharPoly 4 b c)
    (hD : quarticDiscPoly b c ≠ 0) :
    let E := ellipticEvaluation4 z w
    E.det ≠ 0 ∧ E * companionMatrix4 (quarticCompanionCoeff4 b c) = ellipticMat4 z w * E ∧
      4 * |E.det| = Real.sqrt |quarticDiscPoly b c| := by
  let E := ellipticEvaluation4 z w
  let Z : Fin 4 → ℂ := ![z,conj z,w,conj w]
  obtain ⟨hb,hc⟩ := ellipticVieta4 z w b c ht
  have hd : 4 * |E.det| = Real.sqrt |quarticDiscPoly b c| :=
    (ellipticEvaluation_abs_det4 z w).trans (vandermonde_norm_eq_sqrt_disc4 b c Z hb hc)
  refine ⟨?_,?_,hd⟩
  · intro h
    rw [h,abs_zero,mul_zero] at hd
    exact (Real.sqrt_pos.mpr (abs_pos.mpr hD)).ne' hd.symm
  · apply ellipticEvaluation_mul_companion4
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h|h <;> subst x
    all_goals rw [congrFun hb 0,congrFun hb 1,congrFun hb 2,hc]
    all_goals (simp [vietaQuarticB]; ring)

/-- Any Cartan group whose elements commute with the specified representative
has their conjugated matrices in its native companion centralizer. -/
theorem cartan_conjugated_commutes4 (H : Subgroup RealGL4) (t : H) (d : V4) (S : RealGL4)
    (hComm : ∀ u v : H, u*v = v*u)
    (hS : S.val * companionMatrix4 d = t.val.val * S.val) (u : H) :
    Commute (S⁻¹*u.val*S).val (companionMatrix4 d) := by
  have hL : S.val*S⁻¹.val = 1 := S.val_inv
  have hR : S⁻¹.val*S.val = 1 := S.inv_val
  have hC : companionMatrix4 d = S⁻¹.val*t.val.val*S.val := by
    have h := congrArg (fun A : M4 => S⁻¹.val*A) hS
    rw [← Matrix.mul_assoc,hR,Matrix.one_mul,← Matrix.mul_assoc] at h
    exact h
  have ht : u.val.val*t.val.val = t.val.val*u.val.val :=
    congrArg (fun x : H => x.val.val) (hComm u t)
  change (S⁻¹.val*u.val.val*S.val)*companionMatrix4 d = _
  rw [hC]
  change (S⁻¹.val*u.val.val*S.val)*(S⁻¹.val*t.val.val*S.val) =
    (S⁻¹.val*t.val.val*S.val)*(S⁻¹.val*u.val.val*S.val)
  calc
    _ = S⁻¹.val*u.val.val*(S.val*S⁻¹.val)*t.val.val*S.val := by noncomm_ring
    _ = S⁻¹.val*(u.val.val*t.val.val)*S.val := by rw [hL,Matrix.mul_one]; noncomm_ring
    _ = S⁻¹.val*(t.val.val*u.val.val)*S.val := by rw [ht]
    _ = _ := by
      rw [show S⁻¹.val*t.val.val*S.val*(S⁻¹.val*u.val.val*S.val) =
        S⁻¹.val*t.val.val*(S.val*S⁻¹.val)*u.val.val*S.val by noncomm_ring,hL,Matrix.mul_one,
        Matrix.mul_assoc]
      noncomm_ring

/-- Recover the entire polynomial commutant of a companion after applying
an actual Cartan similarity. -/
theorem cartan_polynomial_conjugation4 (d : V4) (S t A : RealGL4)
    (hS : S.val * companionMatrix4 d = t.val * S.val)
    (hA : Commute A.val (companionMatrix4 d)) :
    (S*A*S⁻¹).val = ∑ j : Fin 4, A.val j 0 • t.val ^ j.val := by
  have hp := companionCentralizer_eq_polynomial4 d A.val hA
  change S.val*A.val*S⁻¹.val = _
  calc
    _ = S.val * companionCentralizerLinear4 d (fun i => A.val i 0) * S⁻¹.val := by rw [hp]
    _ = _ := by
      rw [evaluation_mul_centralizer4 d S.val t.val hS,Matrix.mul_assoc]
      have hh : S.val*S⁻¹.val = 1 := S.val_inv
      rw [hh,Matrix.mul_one]

end TruthMines.Results.GL4BeyondEndoscopy
