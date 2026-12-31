/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.LevelDerivatives
public import TruthMines.Results.BlackRingRigidity.CanonicalRingMetric
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Pole-free cylindrical coframes of the fixed Cartesian chart.
The algebraic decomposition into the two polar blocks is used only
on the off-axis chart, with the original Cartesian metric retained
on the full domain. -/

@[expose] public noncomputable section
open Set TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity

def ringU (x : E) := u1 x-u2 x+1
def ringDu1 (x : E) (i : I) := 2*x 1*e 1 i+2*x 2*e 2 i
def ringDu2 (x : E) (i : I) := 2*x 3*e 3 i+2*x 4*e 4 i
def ringOm1 (x : E) (i : I) := -x 2*e 1 i+x 1*e 2 i
def ringOm2 (x : E) (i : I) := -x 4*e 3 i+x 3*e 4 i

def scaledDXi (x : E) (i : I) :=
  -(ringU x*ringDu1 x i+2*u1 x*ringDu2 x i)*(1/sigma0 x)^2

def scaledDEta (x : E) (i : I) :=
  -(-2*u2 x*ringDu1 x i+ringU x*ringDu2 x i)*(1/sigma0 x)^2

def plane12 (x : E) (i j : I) :=
    (ringU x)^2*(1/sigma0 x)^2*(e 1 i*e 1 j+e 2 i*e 2 j) +
    4*u2 x*(1/sigma0 x)^2*ringOm1 x i*ringOm1 x j +
    (1/2:ℝ)*ringU x*(1/sigma0 x)^2*(ringDu1 x i*ringDu2 x j+ringDu1 x j*ringDu2 x i) +
    u1 x*(1/sigma0 x)^2*ringDu2 x i*ringDu2 x j

def plane34 (x : E) (i j : I) :=
    (ringU x)^2*(1/sigma0 x)^2*(e 3 i*e 3 j+e 4 i*e 4 j) +
    4*u1 x*(1/sigma0 x)^2*ringOm2 x i*ringOm2 x j -
    (1/2:ℝ)*ringU x*(1/sigma0 x)^2*(ringDu1 x i*ringDu2 x j+ringDu1 x j*ringDu2 x i) +
    u2 x*(1/sigma0 x)^2*ringDu1 x i*ringDu1 x j

theorem sigma0_sq_ringU (x : E) : sigma0 x^2=ringU x^2+4*u1 x*u2 x := by
  rw [sigma0_sq]
  unfold ringU
  ring

theorem ringXi_eta_diff (x : E) :
    ringXi x-ringEta x=2/sigma0 x := by
  unfold ringXi ringEta
  ring

theorem ringXi_square_deficit {x : E} (hσ : 0 < sigma0 x) :
    1-(ringXi x)^2=4*u1 x/(sigma0 x)^2 := by
  unfold ringXi
  field_simp [hσ.ne']
  linear_combination sigma0_sq x

theorem ringEta_square_excess {x : E} (hσ : 0 < sigma0 x) :
    (ringEta x)^2-1=4*u2 x/(sigma0 x)^2 := by
  unfold ringEta
  field_simp [hσ.ne']
  linear_combination sigma0_sq_complement x

theorem planar_one_identity (x : E) (i j : I) :
    4*u1 x*(e 1 i*e 1 j+e 2 i*e 2 j) =
      ringDu1 x i*ringDu1 x j+4*ringOm1 x i*ringOm1 x j := by
  unfold ringDu1 ringOm1 u1
  ring

theorem planar_two_identity (x : E) (i j : I) :
    4*u2 x*(e 3 i*e 3 j+e 4 i*e 4 j) =
      ringDu2 x i*ringDu2 x j+4*ringOm2 x i*ringOm2 x j := by
  unfold ringDu2 ringOm2 u2
  ring

theorem plane_sum {x : E} (hσ : 0<sigma0 x) (i j : I) :
    plane12 x i j+plane34 x i j =
      e 1 i*e 1 j+e 2 i*e 2 j+e 3 i*e 3 j+e 4 i*e 4 j := by
  have hstep : plane12 x i j+plane34 x i j =
      ((ringU x)^2*(e 1 i*e 1 j+e 2 i*e 2 j+e 3 i*e 3 j+e 4 i*e 4 j)+
        u2 x*(ringDu1 x i*ringDu1 x j+4*ringOm1 x i*ringOm1 x j)+
        u1 x*(ringDu2 x i*ringDu2 x j+4*ringOm2 x i*ringOm2 x j))/(sigma0 x)^2 := by
    unfold plane12 plane34
    field_simp [hσ.ne']
    ring
  rw [hstep]
  apply (div_eq_iff (pow_ne_zero 2 hσ.ne')).mpr
  linear_combination
    -u2 x*planar_one_identity x i j - u1 x*planar_two_identity x i j -
      (e 1 i*e 1 j+e 2 i*e 2 j+e 3 i*e 3 j+e 4 i*e 4 j)*sigma0_sq_ringU x

theorem plane12_polar {x : E} (hσ : 0 < sigma0 x) (h1 : 0 < u1 x) (i j : I) :
    plane12 x i j =
      scaledDXi x i*scaledDXi x j/(1-(ringXi x)^2)+ringOm1 x i*ringOm1 x j/u1 x := by
  rw [ringXi_square_deficit hσ]
  have hL : plane12 x i j =
      (4*u1 x*(ringU x)^2*(e 1 i*e 1 j+e 2 i*e 2 j) +
        16*u1 x*u2 x*ringOm1 x i*ringOm1 x j+
        2*u1 x*ringU x*(ringDu1 x i*ringDu2 x j+ringDu1 x j*ringDu2 x i)+
        4*(u1 x)^2*ringDu2 x i*ringDu2 x j)/(4*u1 x*(sigma0 x)^2) := by
    unfold plane12
    field_simp [hσ.ne',h1.ne']
    ring
  have hR :
      scaledDXi x i*scaledDXi x j/(4*u1 x/(sigma0 x)^2)+ringOm1 x i*ringOm1 x j/u1 x =
      ((ringU x*ringDu1 x i+2*u1 x*ringDu2 x i)*
        (ringU x*ringDu1 x j+2*u1 x*ringDu2 x j)+
        4*(sigma0 x)^2*ringOm1 x i*ringOm1 x j)/(4*u1 x*(sigma0 x)^2) := by
    unfold scaledDXi
    field_simp [hσ.ne',h1.ne']
  rw [hL,hR]
  congr 1
  linear_combination
    (ringU x)^2 * planar_one_identity x i j -
      4*ringOm1 x i*ringOm1 x j*sigma0_sq_ringU x

theorem plane34_polar {x : E} (hσ : 0 < sigma0 x) (h2 : 0 < u2 x) (i j : I) :
    plane34 x i j =
      scaledDEta x i*scaledDEta x j/((ringEta x)^2-1)+ringOm2 x i*ringOm2 x j/u2 x := by
  rw [ringEta_square_excess hσ]
  have hL : plane34 x i j =
      (4*u2 x*(ringU x)^2*(e 3 i*e 3 j+e 4 i*e 4 j) +
        16*u1 x*u2 x*ringOm2 x i*ringOm2 x j-
        2*u2 x*ringU x*(ringDu1 x i*ringDu2 x j+ringDu1 x j*ringDu2 x i)+
        4*(u2 x)^2*ringDu1 x i*ringDu1 x j)/(4*u2 x*(sigma0 x)^2) := by
    unfold plane34
    field_simp [hσ.ne',h2.ne']
    ring
  have hR :
      scaledDEta x i*scaledDEta x j/(4*u2 x/(sigma0 x)^2)+ringOm2 x i*ringOm2 x j/u2 x =
      ((-2*u2 x*ringDu1 x i+ringU x*ringDu2 x i)*
        (-2*u2 x*ringDu1 x j+ringU x*ringDu2 x j)+
        4*(sigma0 x)^2*ringOm2 x i*ringOm2 x j)/(4*u2 x*(sigma0 x)^2) := by
    unfold scaledDEta
    field_simp [hσ.ne',h2.ne']
  rw [hL,hR]
  congr 1
  linear_combination
    (ringU x)^2 * planar_two_identity x i j -
      4*ringOm2 x i*ringOm2 x j*sigma0_sq_ringU x

theorem D_u1_coframe (x : E) (i : I) : D i u1 x=ringDu1 x i := by
  rw [D_u1]
  fin_cases i <;> simp [ringDu1,e]

theorem D_u2_coframe (x : E) (i : I) : D i u2 x=ringDu2 x i := by
  rw [D_u2]
  fin_cases i <;> simp [ringDu2,e]

private theorem diff_u1 (x : E) : DifferentiableAt ℝ u1 x := by
  unfold u1
  fun_prop

private theorem diff_u2 (x : E) : DifferentiableAt ℝ u2 x := by
  unfold u2
  fun_prop

theorem D_sigma0 {x : E} (hσ : 0 < sigma0 x) (i : I) :
    D i sigma0 x = ((u1 x+u2 x-1)*(ringDu1 x i+ringDu2 x i)+2*ringDu1 x i)/sigma0 x := by
  have hsd : DifferentiableAt ℝ sigma0 x :=
    ((contDiffOn_sigma0.contDiffAt (ringRegular_open.mem_nhds hσ)).differentiableAt (by simp))
  have hU1 := diff_u1 x
  have hU2 := diff_u2 x
  have hA : DifferentiableAt ℝ (fun y => u1 y+u2 y-1) x :=
    (hU1.add hU2).sub_const _
  have hB : DifferentiableAt ℝ (fun y => 4*u1 y) x := hU1.const_mul _
  have hAA : DifferentiableAt ℝ (fun y => (u1 y+u2 y-1)*(u1 y+u2 y-1)) x := hA.mul hA
  have hUV : DifferentiableAt ℝ (fun y => u1 y+u2 y) x := hU1.add hU2
  have hc : DifferentiableAt ℝ (fun _ : E => (1:ℝ)) x := differentiableAt_const _
  have hEq : (fun y => sigma0 y*sigma0 y) =
      (fun y => (u1 y+u2 y-1)*(u1 y+u2 y-1)+4*u1 y) := by
    funext y
    simpa [pow_two] using sigma0_sq y
  have h := congrArg (fun f => Coordinate.partialAlong e i f x) hEq
  rw [Coordinate.partialAlong_mul e hsd hsd,
    Coordinate.partialAlong_add e hAA hB,
    Coordinate.partialAlong_mul e hA hA] at h
  have h4 : Coordinate.partialAlong e i (fun y => 4*u1 y) x =
      4*Coordinate.partialAlong e i u1 x := by
    rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hU1,
      Coordinate.partialAlong_const,zero_mul,zero_add]
  rw [h4,Coordinate.partialAlong_sub e hUV hc,
    Coordinate.partialAlong_add e hU1 hU2,Coordinate.partialAlong_const,sub_zero] at h
  change D i sigma0 x*sigma0 x+sigma0 x*D i sigma0 x =
    (D i u1 x+D i u2 x)*(u1 x+u2 x-1)+(u1 x+u2 x-1)*(D i u1 x+D i u2 x)+4*D i u1 x at h
  rw [D_u1_coframe,D_u2_coframe] at h
  apply (eq_div_iff hσ.ne').mpr
  linear_combination h/2

private theorem D_div_sigma {f : E → ℝ} {x : E} (hσ : 0 < sigma0 x)
    (hf : DifferentiableAt ℝ f x) (i : I) :
    D i (fun y => f y*(1/sigma0 y)) x =
      D i f x/sigma0 x-f x*D i sigma0 x/(sigma0 x)^2 := by
  have hsd : DifferentiableAt ℝ sigma0 x :=
    ((contDiffOn_sigma0.contDiffAt (ringRegular_open.mem_nhds hσ)).differentiableAt (by simp))
  have hI := (hasDerivAt_inv hσ.ne').comp_hasFDerivAt x hsd.hasFDerivAt
  simp only [one_div]
  change D i (fun y => f y * (((fun z : ℝ => z⁻¹) ∘ sigma0) y)) x = _
  unfold D
  rw [Coordinate.partialAlong_mul e hf hI.differentiableAt]
  unfold Coordinate.partialAlong
  rw [hI.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,one_div]
  ring

theorem D_ringXi {x : E} (hσ : 0 < sigma0 x) (i : I) :
    D i ringXi x = (2/sigma0 x)*scaledDXi x i := by
  unfold ringXi
  have hf : DifferentiableAt ℝ (fun y => -(u1 y+u2 y-1)) x :=
    (((diff_u1 x).add (diff_u2 x)).sub_const _).neg
  rw [D_div_sigma hσ hf]
  have hD : D i (fun y => -(u1 y+u2 y-1)) x =
      -(D i u1 x+D i u2 x) := by
    unfold D Coordinate.partialAlong
    have hUV : DifferentiableAt ℝ (fun y => u1 y+u2 y) x := (diff_u1 x).add (diff_u2 x)
    have hc : DifferentiableAt ℝ (fun _ : E => (1:ℝ)) x := differentiableAt_const _
    rw [fderiv_fun_neg,fderiv_fun_sub hUV hc,
      fderiv_fun_add (diff_u1 x) (diff_u2 x),fderiv_const]
    simp
  rw [hD,D_u1_coframe,D_u2_coframe,D_sigma0 hσ]
  unfold scaledDXi
  field_simp [hσ.ne']
  unfold ringU
  linear_combination -(ringDu1 x i+ringDu2 x i)*sigma0_sq x

theorem D_ringEta {x : E} (hσ : 0 < sigma0 x) (i : I) :
    D i ringEta x = (2/sigma0 x)*scaledDEta x i := by
  unfold ringEta
  have hf : DifferentiableAt ℝ (fun y => -(u1 y+u2 y+1)) x :=
    (((diff_u1 x).add (diff_u2 x)).add_const _).neg
  rw [D_div_sigma hσ hf]
  have hD : D i (fun y => -(u1 y+u2 y+1)) x =
      -(D i u1 x+D i u2 x) := by
    unfold D Coordinate.partialAlong
    have hUV : DifferentiableAt ℝ (fun y => u1 y+u2 y) x := (diff_u1 x).add (diff_u2 x)
    have hc : DifferentiableAt ℝ (fun _ : E => (1:ℝ)) x := differentiableAt_const _
    rw [fderiv_fun_neg,fderiv_fun_add hUV hc,
      fderiv_fun_add (diff_u1 x) (diff_u2 x),fderiv_const]
    simp
  rw [hD,D_u1_coframe,D_u2_coframe,D_sigma0 hσ]
  unfold scaledDEta
  field_simp [hσ.ne']
  unfold ringU
  linear_combination -(ringDu1 x i+ringDu2 x i)*sigma0_sq x

end TruthMines.Results.BlackRingRigidity
