/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCarterFields
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationMetric
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationODEJets
import Mathlib.Tactic
/-! The actual reflected Kerr profiles expressed in the Carter
Gram blocks, together with their scalar radial and angular jets. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Kerr
open ScalarJet RawCircular

variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P) (D : AngleClock P)

def H (p : OrbitPlane) := (1-(u P D p)^2)*Δu P D p
def D1 (p : OrbitPlane) := 2*(r P C p)*(1-(P.Λ/3)*(2*(r P C p)^2+P.a^2))-2*P.M
def D2 (p : OrbitPlane) := 2-2*(P.Λ/3)*P.a^2-12*(P.Λ/3)*(r P C p)^2
def H1 (p : OrbitPlane) := 2*(u P D p)*((P.Λ/3)*P.a^2-1-2*(P.Λ/3)*P.a^2*(u P D p)^2)
def H2 (p : OrbitPlane) := 2*((P.Λ/3)*P.a^2-1)-12*(P.Λ/3)*P.a^2*(u P D p)^2
def vx (p : OrbitPlane) := deriv (Radial.r P C) p.1
def vy (p : OrbitPlane) := deriv (Polar.u D) p.2

theorem H_smooth : ContDiff ℝ ∞ (H P D) :=
  (contDiff_const.sub ((u_smooth P D).pow 2)).mul (Δu_smooth P D)
theorem H_pos {p : OrbitPlane} (hp : p.2∈Set.Ioo 0 Real.pi) : 0<H P D p :=
  mul_pos (axisFactor_pos P D hp) (Δu_pos P D p)

def QB : OrbitPlane→OrbitMatrix := Carter.baseBlock P.a (clockScale C) (clockScale D) (r P C) (u P D)
def GB : OrbitPlane→OrbitMatrix := Carter.cycBlock P.a (xi P) (r P C) (u P D) (Δr P C) (H P D)

theorem gram_cross (p : OrbitPlane) :
    Δr P C p-R P C p*Δu P D p= -N P C D p := by
  unfold Δr R Δu Polar.δ N sig u kdsDeltaRScalar
  unfold R
  ring

theorem gram_tt (p : OrbitPlane) :
    (P.a^2*H P D p-Δr P C p)*A P C D p-
      P.a^2*(1-(u P D p)^2)*(N P C D p)^2 =
      -Δr P C p*Δu P D p*(sig P C D p)^2 := by
  rw [show N P C D p=R P C p*Δu P D p-Δr P C p by linarith [gram_cross P C D p]]
  unfold H A R sig
  ring

theorem model_eq_blocks : modelMetric P C D=blockLift (QB P C D) (GB P C D) := by
  funext q
  rw [metric_entries]
  let p : OrbitPlane := (q 2,q 3)
  have hs := (sig_pos P C D p).ne'
  have ha := (A_pos P C D p).ne'
  have hx := (xi_pos P).ne'
  have ES : Carter.sig (r P C p) (u P D p) P.a=sig P C D p := rfl
  have EN : N P C D p=R P C p*Δu P D p-Δr P C p := by
    linarith [gram_cross P C D p]
  have ET : -U2 P C D p+V2 P C D p*(drag P C D p)^2 =
      (P.a^2*H P D p-Δr P C p)/((xi P)^2*sig P C D p) := by
    unfold U2 V2 drag
    calc
      _ = (P.a^2*(1-(u P D p)^2)*(N P C D p)^2-
          Δr P C p*Δu P D p*(sig P C D p)^2)/((xi P)^2*sig P C D p*A P C D p) := by
        field_simp [hs,ha,hx]; ring
      _ = _ := by
        rw [show P.a^2*(1-(u P D p)^2)*(N P C D p)^2-
          Δr P C p*Δu P D p*(sig P C D p)^2 =
          (P.a^2*H P D p-Δr P C p)*A P C D p by linarith [gram_tt P C D p]]
        field_simp [hs,ha,hx]
  have EP : -(V2 P C D p*drag P C D p) =
      P.a*((1-(u P D p)^2)*Δr P C p-R P C p*H P D p)/((xi P)^2*sig P C D p) := by
    unfold V2 drag H
    rw [EN]
    field_simp [ha,hs,hx]
    ring
  have EV : V2 P C D p =
      ((R P C p)^2*H P D p-P.a^2*(1-(u P D p)^2)^2*Δr P C p)/((xi P)^2*sig P C D p) := by
    unfold V2 H A
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularMetricSqMat4,blockLift,slotIndex,QB,GB,Carter.baseBlock,Carter.cycBlock,
      Carter.axis,Matrix.submatrix_apply,sym2]
  all_goals first | exact ET | exact EP | exact EV | exact Or.inl ES.symm

theorem r_jet (p : OrbitPlane) (hp : p.1∈Set.Ioo 0 Real.pi) :
    actual (r P C) p = Carter.radialJet (r P C p) (vx P C p) (clockScale C) (D1 P C p) := by
  unfold r vx
  rw [actual_fst (Radial.r_smooth P C)]
  simp only [Carter.radialJet]
  congr 1
  funext i j
  rw [Radial.r_rate_second P C hp]
  simp only [D1,r]
  split <;> ring

theorem u_jet (p : OrbitPlane) (hp : p.2∈Set.Ioo 0 Real.pi) :
    actual (u P D) p = Carter.angularJet (u P D p) (vy P D p) (clockScale D) (H1 P D p) := by
  unfold u vy
  rw [actual_snd (Polar.u_smooth D (div_nonneg P.Λ_pos.le (by norm_num)))]
  simp only [Carter.angularJet]
  congr 1
  funext i j
  rw [Polar.u_rate_second D (div_nonneg P.Λ_pos.le (by norm_num)) hp]
  simp only [H1,u,Polar.δ]
  split <;> ring

theorem delta_jet (p : OrbitPlane) (hp : p.1∈Set.Ioo 0 Real.pi) :
    actual (Δr P C) p = Carter.radPolyJet (Δr P C p) (D1 P C p) (D2 P C p) (vx P C p) (clockScale C) := by
  have hr := r_smooth P C
  unfold Δr kdsDeltaRScalar
  rw [actual_sub (((hr.pow 2).add contDiff_const).mul (contDiff_const.sub (contDiff_const.mul (hr.pow 2))))
      (contDiff_const.mul hr),
    actual_mul ((hr.pow 2).add contDiff_const) (contDiff_const.sub (contDiff_const.mul (hr.pow 2))),
    actual_add (hr.pow 2) contDiff_const,actual_sub contDiff_const (contDiff_const.mul (hr.pow 2)),
    actual_mul contDiff_const (hr.pow 2),actual_mul contDiff_const hr,
    actual_sq hr,actual_const,actual_const,actual_const,actual_const,
    r_jet P C p hp]
  apply ScalarJet.ext
  · simp [Carter.radialJet,Carter.radPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,ScalarJet.sq,ScalarJet.const,pow_two]
  · funext i
    fin_cases i <;> simp [Carter.radialJet,Carter.radPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,
      ScalarJet.sq,ScalarJet.const,D1]; ring
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Carter.radialJet,Carter.radPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,
        ScalarJet.sq,ScalarJet.const,D1,D2]; ring

theorem H_jet (p : OrbitPlane) (hp : p.2∈Set.Ioo 0 Real.pi) :
    actual (H P D) p=Carter.angPolyJet (H P D p) (H1 P D p) (H2 P D p) (vy P D p) (clockScale D) := by
  have hu := u_smooth P D
  change actual (fun z=>(1-(u P D z)^2)*(1+(P.Λ/3)*P.a^2*(u P D z)^2)) p=_
  rw [actual_mul (contDiff_const.sub (hu.pow 2)) (contDiff_const.add (contDiff_const.mul (hu.pow 2))),
    actual_sub contDiff_const (hu.pow 2),actual_add contDiff_const (contDiff_const.mul (hu.pow 2)),
    actual_mul contDiff_const (hu.pow 2),actual_sq hu,actual_const,actual_const,
    u_jet P D p hp]
  apply ScalarJet.ext
  · simp [Carter.angularJet,Carter.angPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,ScalarJet.sq,ScalarJet.const,H,Δu,Polar.δ,u,pow_two]
  · funext i
    fin_cases i <;> simp [Carter.angularJet,Carter.angPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,
      ScalarJet.sq,ScalarJet.const,H1]; ring
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Carter.angularJet,Carter.angPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,
        ScalarJet.sq,ScalarJet.const,H1,H2]; ring

theorem QB_smooth (i j : OrbitSlot) : ContDiff ℝ ∞ (fun p=>QB P C D p i j) :=
  Carter.baseBlock_smooth P.a (clockScale C) (clockScale D) (r_smooth P C) (u_smooth P D) i j
theorem GB_smooth (i j : OrbitSlot) : ContDiff ℝ ∞ (fun p=>GB P C D p i j) :=
  Carter.cycBlock_smooth P.a (xi P) (r_smooth P C) (u_smooth P D) (Δr_smooth P C)
    (H_smooth P D) (xi_pos P).ne' (fun p=>(sig_pos P C D p).ne') i j

def rect : Set OrbitPlane := Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi
theorem regular_blocks : RegularBlocks (QB P C D) (GB P C D) rect := by
  refine ⟨isOpen_Ioo.prod isOpen_Ioo,?_,?_,?_,?_⟩
  · intro p _
    unfold QB
    rw [Carter.baseBlock_det,isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (clockScale_pos C).ne')
      (pow_ne_zero _ (clockScale_pos D).ne')) (pow_ne_zero _ (sig_pos P C D p).ne')
  · intro p hp
    unfold GB
    rw [Carter.cycBlock_det _ _ _ _ _ _ _ (xi_pos P).ne' (sig_pos P C D p).ne',isUnit_iff_ne_zero]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (delta_pos P C hp.1).ne' (H_pos P D hp.2).ne'))
      (pow_ne_zero _ (xi_pos P).ne')
  · intro p _ i j; exact (QB_smooth P C D i j).differentiable (by simp) p
  · intro p _ i j; exact (GB_smooth P C D i j).differentiable (by simp) p

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Kerr
