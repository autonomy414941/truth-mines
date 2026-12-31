/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.LevelGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! The actual compact time-zero level sections are products of a round
two-sphere and a circle in shifted cylindrical coordinates. No spherical
radial scaling of the original Cartesian points is used. -/

@[expose] public noncomputable section
open Set
namespace TruthMines.Results.BlackRingRigidity

namespace Toroidal

abbrev V3 := EuclideanSpace ℝ (Fin 3)
abbrev V2 := EuclideanSpace ℝ (Fin 2)

def center (α : ℝ) := 1 / Real.sqrt (1-α^2)
def radius (α : ℝ) := α * center α

theorem center_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : 0 < center α := by
  unfold center
  exact one_div_pos.mpr (Real.sqrt_pos_of_pos (by nlinarith [mul_pos (sub_pos.mpr hα1) (by linarith : 0<1+α)]))

theorem radius_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : 0 < radius α :=
  mul_pos hα (center_pos hα hα1)

theorem radius_lt_center {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : radius α < center α :=
  mul_lt_of_lt_one_left (center_pos hα hα1) hα1

theorem center_sq {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    center α ^ 2 * (1-α^2) = 1 := by
  have hd : 0 < 1-α^2 := by nlinarith [mul_pos (sub_pos.mpr hα1) (by linarith : 0<1+α)]
  unfold center
  rw [div_pow,Real.sq_sqrt hd.le,one_pow,div_mul_cancel₀ _ hd.ne']

theorem radius_sq {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    radius α ^ 2 = center α ^ 2 - 1 := by
  unfold radius
  nlinarith only [center_sq hα hα1]

theorem rho_eq_iff {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) (hc1 : ν*c < 1) (x : E) :
    rho ν x = c ↔ u1 x + (Real.sqrt (u2 x)-center (ν*c))^2 = radius (ν*c)^2 := by
  let α := ν*c
  let C := center α
  let r := radius α
  let R := u1 x+u2 x+1
  let w := Real.sqrt (u2 x)
  have hα : 0 < α := mul_pos hν hc
  have hα1 : α < 1 := hc1
  have hC : 0 < C := center_pos hα hα1
  have hR : 0 < R := sum_u_add_one_pos x
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2=u2 x := Real.sq_sqrt (u2_nonneg x)
  have hCr := radius_sq hα hα1
  have hCs := center_sq hα hα1
  have hf := rho_factored hν x
  change (ν*rho ν x)^2*R^2=R^2-4*u2 x at hf
  change rho ν x=c ↔ u1 x+(w-C)^2=r^2
  constructor
  · intro h
    rw [h] at hf
    change α^2*R^2=R^2-4*u2 x at hf
    have he : R^2=(2*C*w)^2 := by
      linear_combination -C^2*hf - R^2*hCs - 4*C^2*hw2
    have hR' : R=2*C*w := (sq_eq_sq₀ hR.le (by positivity)).mp he
    dsimp [R] at hR'
    nlinarith only [hR',hCr,hw2]
  · intro h
    have hR' : R=2*C*w := by
      dsimp [R]
      nlinarith only [h,hCr,hw2]
    have he : (ν*rho ν x)^2 * R^2 = α^2*R^2 := by
      rw [hf]
      have hp : R^2=(2*C*w)^2 := congrArg (fun t : ℝ => t^2) hR'
      linear_combination (1-α^2)*hp + 4*w^2*hCs + 4*hw2
    have hs : (ν*rho ν x)^2 = α^2 := mul_right_cancel₀ (pow_ne_zero _ hR.ne') he
    have hs' := (sq_eq_sq₀ (mul_nonneg hν.le (rho_nonneg hν x)) hα.le).mp hs
    exact mul_left_cancel₀ hν.ne' hs'

theorem norm_sq3 (x : V3) : ‖x‖^2=x 0^2+x 1^2+x 2^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]

theorem norm_sq2 (x : V2) : ‖x‖^2=x 0^2+x 1^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

/-- Explicit Cartesian embedding of a sphere and an independent ring angle. -/
def embed (α : ℝ) (p : V3 × V2) : E :=
  ![0,p.1 0,p.1 1,(center α+p.1 2)*p.2 0,(center α+p.1 2)*p.2 1]

theorem continuous_embed (α : ℝ) : Continuous (embed α) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [embed,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
  all_goals fun_prop

theorem section_image {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) (hc1 : ν*c < 1) :
    embed (ν*c) ''
        (Metric.sphere (0 : V3) (radius (ν*c)) ×ˢ Metric.sphere (0 : V2) 1) =
      {x : E | x 0=0 ∧ rho ν x=c} := by
  let α := ν*c
  let C := center α
  let r := radius α
  have hα : 0 < α := mul_pos hν hc
  have hC := center_pos hα hc1
  have hr := radius_pos hα hc1
  have hrc := radius_lt_center hα hc1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hp3 : ‖p.1‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hp.1
    have hp2 : ‖p.2‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hp.2
    have hp3sq := norm_sq3 p.1
    have hp2sq := norm_sq2 p.2
    rw [hp3] at hp3sq
    rw [hp2,one_pow] at hp2sq
    have hpos : 0 < C+p.1 2 := by
      have hb : |p.1 2| ≤ r := by
        apply (sq_le_sq₀ (abs_nonneg _) hr.le).mp
        rw [sq_abs]
        nlinarith only [hp3sq,sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
      linarith [neg_abs_le (p.1 2)]
    have hu2 : u2 (embed α p)=(C+p.1 2)^2 := by
      simp only [u2,embed,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
      linear_combination -(C+p.1 2)^2*hp2sq
    refine ⟨rfl,(rho_eq_iff hν hc hc1 _).mpr ?_⟩
    change u1 (embed α p)+(Real.sqrt (u2 (embed α p))-C)^2=r^2
    rw [hu2,Real.sqrt_sq_eq_abs,abs_of_pos hpos]
    simp only [u1,embed,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    linarith [show (C+p.1 2-C)^2=(p.1 2)^2 by ring]
  · rintro ⟨h0,hρ⟩
    have hρ' : rho ν x < ν⁻¹ := by
      rw [hρ, ← one_div]
      exact (lt_div_iff₀ hν).mpr (by nlinarith)
    have hu2 := (rho_lt_inv_iff hν x).mp hρ'
    let w := Real.sqrt (u2 x)
    have hw : 0 < w := Real.sqrt_pos_of_pos hu2
    have hw2 : w^2=u2 x := Real.sq_sqrt hu2.le
    let p : V3 := WithLp.toLp 2 ![x 1,x 2,w-C]
    let q : V2 := WithLp.toLp 2 ![x 3/w,x 4/w]
    have hp : p ∈ Metric.sphere (0 : V3) r := by
      rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) hr.le,norm_sq3]
      change u1 x+(w-C)^2=r^2
      exact (rho_eq_iff hν hc hc1 x).mp hρ
    have hq : q ∈ Metric.sphere (0 : V2) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_sq2,one_pow]
      change (x 3/w)^2+(x 4/w)^2=1
      field_simp [hw.ne']
      simpa [u2] using hw2.symm
    refine ⟨(p,q),⟨hp,hq⟩,?_⟩
    ext i
    fin_cases i <;> simp [embed,p,q,h0,C,α]
    all_goals field_simp [hw.ne'] <;> ring

/-- Connectedness is proved from the actual toroidal section, not inherited
from the spherical Myers--Perry radius. -/
theorem section_pathConnected {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) (hc1 : ν*c < 1) :
    IsPathConnected {x : E | x 0=0 ∧ rho ν x=c} := by
  have h3 : IsPathConnected (Metric.sphere (0 : V3) (radius (ν*c))) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp [V3]) _
      (radius_pos (mul_pos hν hc) hc1).le
  have h2 : IsPathConnected (Metric.sphere (0 : V2) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp [V2]) _ zero_le_one
  rw [← section_image hν hc hc1]
  exact (h3.prod h2).image (continuous_embed (ν*c))

end Toroidal
end TruthMines.Results.BlackRingRigidity
