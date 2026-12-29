/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferencePrincipal5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryPrincipal5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma calR4_drift_zero5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ (calR4 S g) X (stationaryTorusGen4 a b X)=0 := by
  have hd : DifferentiableAt ℝ (calR4 S g) (rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) X) := by
    simp only [zero_mul,rotT2_4_zero]
    exact ((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotT2_4_at_zero a b X)
  have h : HasDerivAt (fun t : ℝ=>calR4 S g (rotT2_4 (t*a) (t*b) X))
      (fderiv ℝ (calR4 S g) X (stationaryTorusGen4 a b X)) 0 := by
    change HasDerivAt (fun t : ℝ=>calR4 S g (rotT2_4 (t*a) (t*b) X)) _ 0 at he
    simpa only [zero_mul,rotT2_4_zero] using he
  have hEq : (fun t : ℝ=>calR4 S g (rotT2_4 (t*a) (t*b) X))=fun _=>calR4 S g X := by
    funext t
    unfold calR4
    rw [S.rot_invariant_r _ _ _ hX,collingFactor4_rotation5 S g _ _ hX]
  rw [hEq] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

lemma nativeCollarCoordinates_drift5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hX : X∈S.U_shell) (a b : ℝ) :
    fderiv ℝ (nativeCollarCoordinates4 S g) X (stationaryTorusGen4 a b X)=
      (0,stationaryTorusGen4 a b (retractSection S X)) := by
  have hρ := (((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hR := (((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have h := (hρ.prodMk hR).fderiv
  change fderiv ℝ (nativeCollarCoordinates4 S g) X = _ at h
  rw [h,ContinuousLinearMap.prod_apply,calR4_drift_zero5 D a b hX,retractSection_drift S hX a b]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
