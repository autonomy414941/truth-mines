/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFlatTailMoments
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicParallelFlatJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularParallelComponents
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameEnergy

/-!
# Actual affine periodic frame generator jets
The radial transport equation, its constant horizon initial condition,
and the full native connection jets give all generator jets of the
actual frame, including its ordinary (unscaled) inverse.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma radiusZeroParameter_eq_radialScale (z : E) :
    radiusZeroParameter z = radialScale 0 z := by
  simp [radiusZeroParameter, radialScale, sub_eq_add_neg, neg_smul]

lemma radialScale_zero_radial_add (z : E) (t : ℝ) :
    radialScale 0 (z + t • e 1) = radialScale 0 z := by
  ext i
  by_cases hi:i=1
  · subst i
    simp
  · rw [radialScale_other 0 _ hi, radialScale_other 0 _ hi]
    simp [Pi.add_apply, Pi.smul_apply, e, hi]

lemma radialScale_zero_reconstruct (z : E) : radialScale 0 z + z 1 • e 1 = z := by
  simp [radialScale, neg_smul]

theorem liftedRadialFrame_actual_ode {g : MetricField} {F : ℝ → E → FrameColumns}
    {U : Set E} {R : ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (Ioo (-R) R ×ˢ U))
    (hODE : ∀ r ∈ Ioo (-R) R, ∀ z ∈ U, ∀ i a:I,
      HasDerivAt (fun t => F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    {z : E} (hz : z ∈ radialCylinder U R) (i a : I) :
    D 1 (fun y => liftedRadialFrame F y i a) z =
      -∑ b:I, c.Γc g z a 1 b * liftedRadialFrame F z i b := by
  have hS := contDiffOn_pi.mp (contDiffOn_pi.mp (liftedRadialFrame_smooth hF) i) a
  have hd := (hS.contDiffAt ((radialCylinder_open hU R).mem_nhds hz)).differentiableAt (by simp)
  let γ : ℝ→E := fun t=>z+t • e 1
  have hline : HasDerivAt γ (e 1) 0 := by
    simpa [γ] using ((hasDerivAt_id (0:ℝ)).smul_const (e 1)).const_add z
  have hzero:γ 0=z:=by simp [γ]
  have hd' : DifferentiableAt ℝ (fun y=>liftedRadialFrame F y i a) (γ 0):=by rwa [hzero]
  have hleft := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t=>liftedRadialFrame F (γ t) i a)
    (fderiv ℝ (fun y=>liftedRadialFrame F y i a) (γ 0) (e 1)) 0 at hleft
  rw [hzero] at hleft
  let shift:ℝ→ℝ:=fun t=>z 1+t
  have hshift : HasDerivAt shift 1 0 := by
    simpa [shift] using (hasDerivAt_id (0:ℝ)).const_add (z 1)
  have hs0:shift 0=z 1:=by simp [shift]
  have hright0:HasDerivAt (fun t=>F t (radialScale 0 z) i a)
      (c.radialParallelRhs g (radialScale 0 z) (z 1,F (z 1) (radialScale 0 z) i) a)
      (shift 0):=by simpa only [hs0] using hODE (z 1) (abs_lt.mp hz.2) (radialScale 0 z) hz.1 i a
  have hright := hright0.comp 0 hshift
  have he : (fun t:ℝ => liftedRadialFrame F (z + t • e 1) i a) =
      (fun t:ℝ => F (z 1 + t) (radialScale 0 z) i a) := by
    funext t
    rw [liftedRadialFrame,radialScale_zero_radial_add]
    simp [Pi.add_apply,Pi.smul_apply,e]
  have hleft' : HasDerivAt (fun t:ℝ => liftedRadialFrame F (z + t • e 1) i a)
      (D 1 (fun y => liftedRadialFrame F y i a) z) 0 := hleft
  have hright' : HasDerivAt (fun t:ℝ => F (z 1+t) (radialScale 0 z) i a)
      (c.radialParallelRhs g (radialScale 0 z) (z 1,F (z 1) (radialScale 0 z) i) a) 0 := by
    simpa [Function.comp_def,shift] using hright
  rw [he] at hleft'
  rw [hleft'.unique hright']
  simp [radialParallelRhs, liftedRadialFrame,radialScale_zero_reconstruct]

/-- The actual radial solution, evaluated at its radius-zero parameter,
has every ordinary generator jet zero on the horizon. -/
theorem liftedPeriodicFrame_allGeneratorFlat {g : MetricField} {F : ℝ → E → FrameColumns}
    {U : Set E} {R : ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (Ioo (-R) R ×ˢ U))
    (hinit : ∀ z ∈ U, F 0 z = e)
    (hODE : ∀ r ∈ Ioo (-R) R, ∀ z ∈ U, ∀ i a:I,
      HasDerivAt (fun t => F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    (hΓ : ∀ a b:I, AllGeneratorFlat (radialCylinder U R) (fun z => c.Γc g z a 1 b))
    (i a:I) : AllGeneratorFlat (radialCylinder U R) (fun z => liftedRadialFrame F z i a) := by
  let W := radialCylinder U R
  let V := euclideanCoordinates5 ⁻¹' W
  have hW : IsOpen W := radialCylinder_open hU R
  have hV : IsOpen V := hW.preimage euclideanCoordinates5.continuous
  let C : I → I → _ → ℝ := fun a b z => -c.Γc g (euclideanCoordinates5 z) a 1 b
  let H : I → _ → ℝ := fun a z => liftedRadialFrame F (euclideanCoordinates5 z) i a
  have hs (a:I) : ContDiffOn ℝ ∞ (fun z => liftedRadialFrame F z i a) W :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (liftedRadialFrame_smooth hF) i) a
  have hHs (a:I) : ContDiffOn ℝ ∞ (H a) V :=
    (hs a).comp euclideanCoordinates5.contDiff.contDiffOn (fun _ hz => hz)
  have hCs : ∀ m:ℕ,∀ a b:I, IsUFlatUpTo V m (C a b) := fun m a b =>
    (hΓ a b m).neg hV
  have hH0 : ∀ z ∈ V,z 1=0→∀ a:I,H a z=e i a := by
    intro z hz h0 a
    have hh := liftedRadialFrame_horizon hinit (show euclideanCoordinates5 z ∈ W from hz)
      (by simpa only [euclideanCoordinates5_apply] using h0)
    exact congrFun (congrFun hh i) a
  have hHode : ∀ z∈V,∀ a:I,pderiv5 1 (H a) z=∑ b:I,C a b z*H b z := by
    intro z hz a
    have hd := pderiv5_comp_euclideanCoordinates5
      (((hs a).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)) 1
    change pderiv5 1 (H a) z = _ at hd
    rw [hd,c.liftedRadialFrame_actual_ode hU hF hODE hz i a]
    simp [C,H,neg_mul,Finset.sum_neg_distrib]
  exact fun m => radialLinearTransport_flat_all hV hHs hCs (e i) hH0 hHode m a

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
