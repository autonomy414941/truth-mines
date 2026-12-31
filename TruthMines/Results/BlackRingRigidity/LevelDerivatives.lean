/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.LevelGeometry
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ring level function has no spatial critical points off the ring
axis and excluded radius-zero circle. The proof uses the squared level
identity, avoiding differentiation of the square root. -/

@[expose] public noncomputable section

open Set TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity

private def coordProj (i : I) : E →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private def du1 (x : E) : E →L[ℝ] ℝ :=
  (2*x 1) • coordProj 1 + (2*x 2) • coordProj 2

private def du2 (x : E) : E →L[ℝ] ℝ :=
  (2*x 3) • coordProj 3 + (2*x 4) • coordProj 4

private theorem hasFDerivAt_u1 (x : E) : HasFDerivAt u1 (du1 x) x := by
  convert (((coordProj 1).hasFDerivAt (x := x)).pow 2).add
      (((coordProj 2).hasFDerivAt (x := x)).pow 2) using 1
  ext y
  simp [u1,du1,coordProj,two_nsmul]
  ring

private theorem hasFDerivAt_u2 (x : E) : HasFDerivAt u2 (du2 x) x := by
  convert (((coordProj 3).hasFDerivAt (x := x)).pow 2).add
      (((coordProj 4).hasFDerivAt (x := x)).pow 2) using 1
  ext y
  simp [u2,du2,coordProj,two_nsmul]
  ring

theorem D_u1 (x : E) (i : I) :
    D i u1 x = 2*x 1*e i 1 + 2*x 2*e i 2 := by
  rw [D, Coordinate.partialAlong, (hasFDerivAt_u1 x).fderiv]
  simp [du1,coordProj]

theorem D_u2 (x : E) (i : I) :
    D i u2 x = 2*x 3*e i 3 + 2*x 4*e i 4 := by
  rw [D, Coordinate.partialAlong, (hasFDerivAt_u2 x).fderiv]
  simp [du2,coordProj]

def ringFraction (x : E) : ℝ := 4*u2 x/(u1 x+u2 x+1)^2

theorem rho_squared_fraction {ν : ℝ} (hν : 0 < ν) (x : E) :
    (ν*rho ν x)^2=1-ringFraction x := by
  unfold ringFraction
  have hR := (sum_u_add_one_pos x).ne'
  field_simp [hR]
  nlinarith only [rho_factored hν x]

private theorem hasFDerivAt_ringFraction (x : E) :
    HasFDerivAt ringFraction
      (((u1 x+u2 x+1)^2)⁻¹ • (4:ℝ) • du2 x -
        (4*u2 x / ((u1 x+u2 x+1)^2)^2) •
          (2*(u1 x+u2 x+1)) • (du1 x+du2 x)) x := by
  have hR := ((hasFDerivAt_u1 x).add (hasFDerivAt_u2 x)).add_const 1
  have hU := (hasFDerivAt_u2 x).const_mul 4
  have hInv := (hasDerivAt_inv (pow_ne_zero 2 (sum_u_add_one_pos x).ne')).comp_hasFDerivAt
    x (hR.pow 2)
  convert hU.mul hInv using 1
  · ext y
    simp [ringFraction,div_eq_mul_inv]
  · ext y
    simp [div_eq_mul_inv,two_nsmul]
    ring

theorem D_ringFraction (x : E) (i : I) :
    D i ringFraction x =
      4*((u1 x+u2 x+1)*D i u2 x -
        2*u2 x*(D i u1 x + D i u2 x))/(u1 x+u2 x+1)^3 := by
  simp only [D,Coordinate.partialAlong,(hasFDerivAt_ringFraction x).fderiv,
    (hasFDerivAt_u1 x).fderiv,(hasFDerivAt_u2 x).fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [(sum_u_add_one_pos x).ne']
  ring

theorem D_rho_fraction_relation {ν : ℝ} (hν : 0 < ν) {x : E}
    (hx : x ∈ ringRegular) (i : I) :
    2*ν^2*rho ν x * D i (rho ν) x = -D i ringFraction x := by
  have hρ : DifferentiableAt ℝ (rho ν) x :=
    ((contDiffOn_rho hν x hx).contDiffAt (ringRegular_open.mem_nhds hx)).differentiableAt (by simp)
  have hleft := ((hρ.hasFDerivAt.const_mul ν).pow 2)
  have eq : (fun y => (ν*rho ν y)^2) = (fun y => 1-ringFraction y) :=
    funext (rho_squared_fraction hν)
  rw [eq] at hleft
  have hright := (hasFDerivAt_const x (1:ℝ)).sub (hasFDerivAt_ringFraction x)
  have he := hleft.unique hright
  have he' := congrArg (fun f : E →L[ℝ] ℝ => f (e i)) he
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, zero_sub, Nat.cast_ofNat, pow_one, two_nsmul] at he'
  simp only [D,Coordinate.partialAlong,(hasFDerivAt_ringFraction x).fderiv]
  linear_combination he'

/-- The normalized level is regular off the ring axis inside its smooth
chart. This includes the entire horizon. -/
theorem exists_spatialpartial_rho_ne_zero {ν : ℝ} (hν : 0 < ν) {x : E}
    (hx : x ∈ ringRegular) (ha : x ∉ ringAxis) :
    ∃ i : I, i ≠ 0 ∧ D i (rho ν) x ≠ 0 := by
  by_contra! h
  have hv : 0 < u2 x := lt_of_le_of_ne (u2_nonneg x)
    (fun he => ha ((mem_ringAxis_iff x).mpr he.symm))
  have hR := (sum_u_add_one_pos x).ne'
  have hzero (i : I) (hi : i ≠ 0) : D i ringFraction x = 0 := by
    have he := D_rho_fraction_relation hν hx i
    simpa [h i hi] using he.symm
  have hn1 : D 1 ringFraction x = -16*u2 x*x 1/(u1 x+u2 x+1)^3 := by
    rw [D_ringFraction,D_u1,D_u2]
    simp [e]
    ring
  have hn2 : D 2 ringFraction x = -16*u2 x*x 2/(u1 x+u2 x+1)^3 := by
    rw [D_ringFraction,D_u1,D_u2]
    simp [e]
    ring
  have hu1 : u1 x=0 := by
    have h1 := hzero 1 (by decide)
    have h2 := hzero 2 (by decide)
    rw [hn1] at h1
    rw [hn2] at h2
    have h1' := (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero _ hR)
    have h2' := (div_eq_zero_iff.mp h2).resolve_right (pow_ne_zero _ hR)
    have h1'' : u2 x*x 1=0 := by linarith only [h1']
    have h2'' : u2 x*x 2=0 := by linarith only [h2']
    simp [u1,(mul_eq_zero.mp h1'').resolve_left hv.ne',(mul_eq_zero.mp h2'').resolve_left hv.ne']
  have hv1 : u2 x ≠ 1 := by
    intro he
    exact hx.ne' ((sigma0_zero_iff x).mpr ⟨hu1,he⟩)
  have hn3 : D 3 ringFraction x = 8*(1-u2 x)*x 3/(u1 x+u2 x+1)^3 := by
    rw [D_ringFraction,D_u1,D_u2]
    simp [e,hu1]
    ring
  have hn4 : D 4 ringFraction x = 8*(1-u2 x)*x 4/(u1 x+u2 x+1)^3 := by
    rw [D_ringFraction,D_u1,D_u2]
    simp [e,hu1]
    ring
  have h3 := hzero 3 (by decide)
  have h4 := hzero 4 (by decide)
  rw [hn3] at h3
  rw [hn4] at h4
  have h3num := (div_eq_zero_iff.mp h3).resolve_right (pow_ne_zero _ hR)
  have h4num := (div_eq_zero_iff.mp h4).resolve_right (pow_ne_zero _ hR)
  have h3' : (1-u2 x)*x 3=0 := by linarith only [h3num]
  have h4' : (1-u2 x)*x 4=0 := by linarith only [h4num]
  have hneq : 1-u2 x ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hz3 := (mul_eq_zero.mp h3').resolve_left hneq
  have hz4 := (mul_eq_zero.mp h4').resolve_left hneq
  simp [u2,hz3,hz4] at hv

end TruthMines.Results.BlackRingRigidity
