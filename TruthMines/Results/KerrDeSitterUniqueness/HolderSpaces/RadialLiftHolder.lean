/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialRemainder
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Uniform top Hölder seminorm of the actual radial lift

The near pair is treated by one scaled Taylor remainder. For far radial
pairs both jets are compared to the same axis Taylor polynomial.
Translations of the retained parameters use the already established
uniform derivative estimate on the difference of two translates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped ContDiff NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The highest possible derivative of an ordinary polynomial is constant. -/
theorem JetDegreeLE.top_derivative_constant {n : ℕ} {f : E → ℝ} (h : JetDegreeLE n f)
    (x y : E) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n f y := by
  have hs : ContDiff ℝ (n+1 : ℕ) f := h.smooth.of_le (by simp)
  have hder (z : E) (hz : z ∈ (univ : Set E)) : ‖fderiv ℝ (iteratedFDeriv ℝ n f) z‖ ≤ 0 := by
    rw [fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map,
      h.zero_of_lt _ (Nat.lt_succ_self _),norm_zero]
  have h' := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n) z)
    hder (mem_univ y) (mem_univ x)
  rw [zero_mul] at h'
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h' (norm_nonneg _)))

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial X]

/-- Uniform top-jet Hölder seminorm of the true radial lift, on the smooth
even analytic class used for zonal polynomial approximation. -/
theorem exists_radial_top_holder_bound (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : ℝ × P → ℝ}, ContDiff ℝ ω f →
      ContDiff ℝ n (radialExtend f : X × P → ℝ) →
      (∀ z : ℝ × P, f (-z.1,z.2) = f z) →
      ∀ {H : ℝ}, 0 ≤ H →
      (∀ v w, ‖iteratedFDeriv ℝ n f v-iteratedFDeriv ℝ n f w‖ ≤ H*dist v w^(α:ℝ)) →
      ∀ v w : X × P, ‖iteratedFDeriv ℝ n (radialExtend f) v-
        iteratedFDeriv ℝ n (radialExtend f) w‖ ≤ K*H*dist v w^(α:ℝ) := by
  obtain ⟨D,hD,hrem⟩ := exists_radial_remainder_bound (X := X) (P := P) n α hα hα₁
  obtain ⟨B,hB,hsup⟩ := exists_radial_top_bound (X := X) (P := P) n
  let A := D*((4:ℝ)^(α:ℝ)+(5:ℝ)^(α:ℝ))
  have hA : 0 ≤ A := by positivity
  have hDA : D ≤ A := by
    dsimp [A]
    have h4 : 1 ≤ (4:ℝ)^(α:ℝ) := Real.one_le_rpow (by norm_num) α.coe_nonneg
    exact le_mul_of_one_le_right hD (by linarith [Real.rpow_nonneg (by norm_num : 0 ≤ (5:ℝ)) (α:ℝ)])
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro f hf hF he H hH hholder
  have hf' : ContDiff ℝ n f := hf.of_le (by simp)
  have hradial (x y : X) (a : P) :
      ‖iteratedFDeriv ℝ n (radialExtend f) (x,a) -
        iteratedFDeriv ℝ n (radialExtend f) (y,a)‖ ≤ A*H*dist x y^(α:ℝ) := by
    let T := jetTaylor f ((0:ℝ),a) n
    let g := f-T
    have hT : JetDegreeLE n T := jetTaylor_degree _ _ _
    have hRT : JetDegreeLE n (radialExtend T : X × P → ℝ) :=
      radial_jetTaylor_degree n hf' he a
    have hg : ContDiff ℝ n g := hf'.sub (hT.smooth.of_le (by simp))
    have hgF : ContDiff ℝ n (radialExtend g : X × P → ℝ) :=
      hF.sub (hRT.smooth.of_le (by simp))
    have hz (j : ℕ) (hj : j ≤ n) : iteratedFDeriv ℝ j g (0,a) = 0 := by
      dsimp only [g]
      rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt
        (hT.smooth.of_le (by simp)).contDiffAt, iteratedFDeriv_jetTaylor_center hf.contDiffAt hj,sub_self]
    have hsub (v : ℝ × P) : iteratedFDeriv ℝ n g v = iteratedFDeriv ℝ n f v-iteratedFDeriv ℝ n T v :=
      iteratedFDeriv_sub_apply hf'.contDiffAt (hT.smooth.of_le (by simp)).contDiffAt
    have hdiff (v w : ℝ × P) :
        ‖iteratedFDeriv ℝ n g v-iteratedFDeriv ℝ n g w‖ ≤ H*dist v w^(α:ℝ) := by
      rw [hsub,hsub,hT.top_derivative_constant v w,sub_sub_sub_cancel_right]
      exact hholder v w
    have hsubR (v : X × P) : iteratedFDeriv ℝ n (radialExtend g) v =
        iteratedFDeriv ℝ n (radialExtend f) v-iteratedFDeriv ℝ n (radialExtend T) v := by
      change iteratedFDeriv ℝ n ((radialExtend f : X × P → ℝ)-radialExtend T) v = _
      exact iteratedFDeriv_sub_apply hF.contDiffAt (hRT.smooth.of_le (by simp)).contDiffAt
    have hdiffR : iteratedFDeriv ℝ n (radialExtend f) (x,a) -
          iteratedFDeriv ℝ n (radialExtend f) (y,a) =
        iteratedFDeriv ℝ n (radialExtend g) (x,a) -
          iteratedFDeriv ℝ n (radialExtend g) (y,a) := by
      rw [hsubR,hsubR,hRT.top_derivative_constant (x,a) (y,a),sub_sub_sub_cancel_right]
    obtain ⟨hpoint,hnear⟩ := hrem hg hgF a hH hz hdiff
    rw [hdiffR]
    by_cases hxy : dist x y < ‖x‖/4
    · have hx : x ≠ 0 := by intro hx; rw [hx,norm_zero,zero_div] at hxy; exact (not_lt_of_ge dist_nonneg) hxy
      exact (hnear x y hx hxy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDA hH) (Real.rpow_nonneg dist_nonneg _))
    · have hx : ‖x‖ ≤ 4*dist x y := by linarith [le_of_not_gt hxy]
      have hy : ‖y‖ ≤ 5*dist x y := by
        have h : ‖y‖ ≤ ‖x‖+dist x y := by rw [dist_comm,dist_eq_norm]; exact (norm_le_norm_sub_add y x).trans_eq (add_comm _ _)
        linarith
      have hx' := Real.rpow_le_rpow (norm_nonneg x) hx α.coe_nonneg
      have hy' := Real.rpow_le_rpow (norm_nonneg y) hy α.coe_nonneg
      rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) dist_nonneg] at hx'
      rw [Real.mul_rpow (by norm_num : 0 ≤ (5:ℝ)) dist_nonneg] at hy'
      calc
        _ ≤ D*H*‖x‖^(α:ℝ)+D*H*‖y‖^(α:ℝ) := (_root_.norm_sub_le _ _).trans (add_le_add (hpoint x) (hpoint y))
        _ ≤ D*H*((4:ℝ)^(α:ℝ)*dist x y^(α:ℝ)) +
            D*H*((5:ℝ)^(α:ℝ)*dist x y^(α:ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx' (mul_nonneg hD hH))
            (mul_le_mul_of_nonneg_left hy' (mul_nonneg hD hH))
        _ = _ := by dsimp [A]; ring
  have hparam (x : X) (a b : P) :
      ‖iteratedFDeriv ℝ n (radialExtend f) (x,a) -
        iteratedFDeriv ℝ n (radialExtend f) (x,b)‖ ≤ B*H*dist a b^(α:ℝ) := by
    let c : ℝ × P := (0,a-b)
    let g := (fun z => f (z+c))-f
    have hg : ContDiff ℝ ω g := (hf.comp (contDiff_id.add contDiff_const)).sub hf
    have hrad : (radialExtend g : X × P → ℝ) =
        (fun z => radialExtend f (z+((0:X),a-b)))-radialExtend f := by
      funext z
      simp [radialExtend,g,c,Pi.sub_apply,Prod.mk_add_mk]
    have hgF : ContDiff ℝ n (radialExtend g : X × P → ℝ) := by
      rw [hrad]
      exact (hF.comp (contDiff_id.add contDiff_const)).sub hF
    have hge (z : ℝ × P) : g (-z.1,z.2) = g z := by
      dsimp [g,c]
      rw [add_zero,
        show z+((0:ℝ),a-b) = (z.1,z.2+(a-b)) by apply Prod.ext <;> simp,
        he (z.1,z.2+(a-b)),he z]
    have hgb (z : ℝ × P) : ‖iteratedFDeriv ℝ n g z‖ ≤ H*dist a b^(α:ℝ) := by
      dsimp only [g]
      have ht : ContDiff ℝ n (fun z => f (z+c)) := hf'.comp (contDiff_id.add contDiff_const)
      rw [iteratedFDeriv_sub_apply ht.contDiffAt hf'.contDiffAt,
        iteratedFDeriv_comp_add_right]
      have h := hholder (z+c) z
      rw [dist_eq_norm,add_sub_cancel_left] at h
      simpa [c,Prod.norm_def,dist_eq_norm] using h
    have h := hsup hg hgF hge (by positivity : 0 ≤ H*dist a b^(α:ℝ)) hgb (x,b)
    have ht : ContDiff ℝ n (fun z : X × P => radialExtend f (z+((0:X),a-b))) := hF.comp (contDiff_id.add contDiff_const)
    rw [hrad,iteratedFDeriv_sub_apply ht.contDiffAt hF.contDiffAt,
      iteratedFDeriv_comp_add_right] at h
    rw [show ((x,b):X × P)+((0:X),a-b) = (x,a) by apply Prod.ext <;> simp [Prod.mk_add_mk]] at h
    simpa only [mul_assoc] using h
  intro v w
  have hx : dist v.1 w.1 ≤ dist v w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist v.2 w.2 ≤ dist v w := by rw [Prod.dist_eq]; exact le_max_right _ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (radialExtend f) v -
          iteratedFDeriv ℝ n (radialExtend f) (w.1,v.2)‖ +
          ‖iteratedFDeriv ℝ n (radialExtend f) (w.1,v.2)-
          iteratedFDeriv ℝ n (radialExtend f) w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A*H*dist v.1 w.1^(α:ℝ) + B*H*dist v.2 w.2^(α:ℝ) :=
      add_le_add (hradial v.1 w.1 v.2) (hparam w.1 v.2 w.2)
    _ ≤ A*H*dist v w^(α:ℝ)+B*H*dist v w^(α:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hx α.coe_nonneg) (mul_nonneg hA hH))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hy α.coe_nonneg) (mul_nonneg hB hH))
    _ = _ := by ring

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
