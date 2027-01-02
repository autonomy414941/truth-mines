/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonConductivity3D
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorConductivity2D
import Mathlib.Tactic

/-! # Finite order of the genuine interior and horizon twist germs

The two distinct polar values make each of the actual conductivity
solutions nonconstant on its connected open domain. The canonical
strong unique continuation theorem therefore supplies a finite first
nonzero centered Taylor derivative, including on the lifted radial axis.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def axisVector3 (y:ℝ):E₃:=y•EuclideanSpace.single (2:Fin 3) 1

theorem axisVector3_radial (y:ℝ):radialProj (axisVector3 y)=0:=by
  apply (radialAxis_zero_iff _).2
  simp [axisVector3]

theorem axisVector3_last (y:ℝ):axisVector3 y 2=y:=by simp [axisVector3]

theorem axisVector3_mem (S:Space){y:ℝ}(hy:y∈Ioo (0:ℝ) Real.pi):axisVector3 y∈horizonCylinder3 S:=by
  rw [horizonCylinder3_mem,axisVector3_radial,norm_zero,axisVector3_last]
  exact ⟨mul_pos S.μ_pos Real.pi_pos,hy⟩

theorem horizonTwist3_axisVector (S:Space)(Q:GlobalTwist S)(right:Bool)(y:ℝ):
    horizonTwist3 S Q right (axisVector3 y)=Q.Y (horizonOrbit S right (0,y)):=by
  unfold horizonTwist3 lift3 radialPoint horizonTwist
  rw [axisVector3_radial,norm_zero,axisVector3_last]
  rfl

theorem horizonTwist3_nonconstant (S:Space)(Q:GlobalTwist S)(right:Bool)(hJ:Q.J≠0)(z:E₃):
    ∃w∈horizonCylinder3 S,horizonTwist3 S Q right w≠horizonTwist3 S Q right z:=by
  by_contra! H
  let f:=fun y:ℝ=>horizonTwist3 S Q right (axisVector3 y)
  let c:=horizonTwist3 S Q right z
  have E:EqOn f (fun _=>c) (Ioo (0:ℝ) Real.pi):=fun y hy=>H _ (axisVector3_mem S hy)
  have fc:Continuous f:=(horizonTwist3_smooth S Q right).continuous.comp (continuous_id.smul continuous_const)
  have C:=E.closure fc continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at C
  have C0:f 0=c:=C ⟨le_rfl,Real.pi_pos.le⟩
  have Cπ:f Real.pi=c:=C ⟨Real.pi_pos.le,le_rfl⟩
  unfold f at C0 Cπ
  rw [horizonTwist3_axisVector] at C0 Cπ
  change Q.Y ((horizonOrbit S right (0,0)).1,0)=c at C0
  change Q.Y ((horizonOrbit S right (0,Real.pi)).1,Real.pi)=c at Cπ
  rw [Q.axisLeft] at C0
  rw [Q.axisRight] at Cπ
  apply hJ
  linarith

def meridianVector2 (x y:ℝ):E₂:=WithLp.toLp 2 ![x,y]

theorem meridianVector2_apply (x y:ℝ):euclideanPlane (meridianVector2 x y)=(x,y):=rfl

theorem meridianVector2_continuous (x:ℝ):Continuous (meridianVector2 x):=by
  have E:meridianVector2 x=fun y=>x•EuclideanSpace.single (0:Fin 2) 1+y•EuclideanSpace.single (1:Fin 2) 1:=by
    funext y
    ext i
    fin_cases i <;> simp [meridianVector2]
  rw [E]
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem interiorTwist2_nonconstant (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0)(z:E₂):
    ∃w∈interiorDomain2 S,interiorTwist2 S Q w≠interiorTwist2 S Q z:=by
  by_contra! H
  let x:=S.μ*Real.pi/2
  have hx:x∈Ioo 0 (S.μ*Real.pi):=⟨half_pos (mul_pos S.μ_pos Real.pi_pos),half_lt_self (mul_pos S.μ_pos Real.pi_pos)⟩
  let f:=fun y:ℝ=>interiorTwist2 S Q (meridianVector2 x y)
  let c:=interiorTwist2 S Q z
  have E:EqOn f (fun _=>c) (Ioo (0:ℝ) Real.pi):=by
    intro y hy
    apply H
    change euclideanPlane (meridianVector2 x y)∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi
    rw [meridianVector2_apply]
    exact ⟨hx,hy⟩
  have fc:Continuous f:=(interiorTwist2_smooth S Q).continuous.comp (meridianVector2_continuous x)
  have C:=E.closure fc continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at C
  have C0:f 0=c:=C ⟨le_rfl,Real.pi_pos.le⟩
  have Cπ:f Real.pi=c:=C ⟨Real.pi_pos.le,le_rfl⟩
  unfold f interiorTwist2 at C0 Cπ
  dsimp only [Function.comp_apply] at C0 Cπ
  rw [meridianVector2_apply] at C0 Cπ
  change Q.Y ((horizonOrbit S false (x,0)).1,0)=c at C0
  change Q.Y ((horizonOrbit S false (x,Real.pi)).1,Real.pi)=c at Cπ
  rw [Q.axisLeft] at C0
  rw [Q.axisRight] at Cπ
  apply hJ
  linarith

theorem horizonTwist3_finite_order (S:Space)(Q:GlobalTwist S)(right:Bool)(hJ:Q.J≠0)
    {z:E₃}(hz:z∈horizonCylinder3 S):
    ∃k:ℕ,iteratedFDeriv ℝ k (fun w=>horizonTwist3 S Q right w-horizonTwist3 S Q right z) z≠0∧
      ∀j<k,iteratedFDeriv ℝ j (fun w=>horizonTwist3 S Q right w-horizonTwist3 S Q right z) z=0:=by
  classical
  have H:=conductivity_finite_order (by norm_num : 2≤3) (horizonCylinder3_open S)
    (horizonCylinder3_convex S).isPreconnected (horizonConductivity3_smoothOn S right)
      (horizonTwist3_smooth S Q right).contDiffOn
      (fun _ h=>horizonConductivity3_pos S right h) (fun _ h=>horizonConductivity3_equation S Q right h)
      hz (horizonTwist3_nonconstant S Q right hJ z)
  exact ⟨Nat.find H,Nat.find_spec H,fun j hj=>not_not.mp (Nat.find_min H hj)⟩

theorem interiorTwist2_finite_order (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0)
    {z:E₂}(hz:z∈interiorDomain2 S):
    ∃k:ℕ,iteratedFDeriv ℝ k (fun w=>interiorTwist2 S Q w-interiorTwist2 S Q z) z≠0∧
      ∀j<k,iteratedFDeriv ℝ j (fun w=>interiorTwist2 S Q w-interiorTwist2 S Q z) z=0:=by
  classical
  have H:=conductivity_finite_order (by norm_num : 2≤2) (interiorDomain2_open S)
    (interiorDomain2_convex S).isPreconnected (interiorConductivity2_smoothOn S)
      (interiorTwist2_smooth S Q).contDiffOn
      (fun _ h=>interiorConductivity2_pos S h) (fun _ h=>interiorConductivity2_equation S Q h)
      hz (interiorTwist2_nonconstant S Q hJ z)
  exact ⟨Nat.find H,Nat.find_spec H,fun j hj=>not_not.mp (Nat.find_min H hj)⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
