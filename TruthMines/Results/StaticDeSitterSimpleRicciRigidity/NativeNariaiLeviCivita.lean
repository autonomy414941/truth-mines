/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiConnection
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiAmbientMetricDerivative
import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # True Levi-Civita connection of the Nariai witness

Use actual pullbacks of ordinary constant ambient fields, which span every
native tangent space, including the horizons. Compatibility is tensorial,
and torsion uses the genuine manifold Lie bracket.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle Filter ContinuousLinearMap
open scoped ContDiff Manifold RealInnerProductSpace Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {L : ℝ} [Fact (0 < L)]
local notation "M" => ClosedCylinder3 L
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M
local notation "I₀" => 𝓘(ℝ,Euc3)

/-- Pullback of an ambient vector field under the genuine parametrization. -/
def nariaiPullField (Y : Euc3 → Euc3) : Fld :=
  VectorField.mpullback I3 I₀ nariaiParam Y

theorem nariaiPullField_push (Y : Euc3→Euc3) (p : M) :
    nariaiVelocity (nariaiPullField Y) p=Y (nariaiParam p) :=
  (nariaiDerivative_invertible p).self_apply_inverse _

theorem nariaiPullField_smoothAt (Y : Euc3→Euc3) (p : M)
    (hY : ContDiffAt ℝ ∞ Y (nariaiParam p)) :
    ContMDiffAt I3 I3.tangent ∞ (T% (nariaiPullField Y)) p := by
  have h : ContMDiffAt I₀ (𝓘(ℝ,Euc3)).tangent ∞
      (fun z : Euc3 => TotalSpace.mk' Euc3 (E := TangentSpace I₀) z (Y z)) (nariaiParam p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr hY
  exact h.mpullback_vectorField_preimage (closedCylinder_param_smooth L p)
    (nariaiDerivative_invertible p) (by simp)

def nariaiConstField (u : Euc3) : Fld := nariaiPullField (Function.const Euc3 u)

theorem nariaiConstField_smooth (u : Euc3) : ContMDiff I3 I3.tangent ∞ (T% (nariaiConstField (L:=L) u)) :=
  fun p => nariaiPullField_smoothAt (Function.const Euc3 u) p contDiffAt_const

theorem nariaiConstField_push (u : Euc3) (p : M) :
    nariaiVelocity (nariaiConstField u) p=u := nariaiPullField_push _ p

theorem nariaiConstField_rev (p : M) (u : TangentSpace I3 p) :
    nariaiConstField (nariaiDerivative p u) p=u :=
  (nariaiDerivative_invertible p).inverse_apply_self _

theorem nariaiConstField_connection_push (u : Euc3) (p : M) (v : TangentSpace I3 p) :
    nariaiDerivative p (nariaiConnection (nariaiConstField u) p v)=
      nariaiAmbientGamma (nariaiParam p) u (nariaiDerivative p v) := by
  change nariaiDerivative p (nariaiConnFun (nariaiConstField u) p v)=_
  rw [nariaiConnFun_push,show nariaiVelocity (nariaiConstField u)=fun _ : M=>u from
    funext (nariaiConstField_push u),mvfderiv_const,zero_apply,zero_add]

theorem nariaiConstField_bracket (u v : Euc3) (p : M) :
    VectorField.mlieBracket I3 (nariaiConstField u) (nariaiConstField v) p=0 := by
  have : IsManifold I3 (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I3 2 M)
  have hu : ContMDiffAt I₀ (𝓘(ℝ,Euc3)).tangent ∞
      (fun z : Euc3 => TotalSpace.mk' Euc3 (E := TangentSpace I₀) z u) (nariaiParam p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hv : ContMDiffAt I₀ (𝓘(ℝ,Euc3)).tangent ∞
      (fun z : Euc3 => TotalSpace.mk' Euc3 (E := TangentSpace I₀) z v) (nariaiParam p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have h := VectorField.mpullback_mlieBracket (I:=I3) (I':=I₀)
    (f:=nariaiParam) (n:=∞) (V:=Function.const Euc3 u) (W:=Function.const Euc3 v)
    (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
    (closedCylinder_param_smooth L p) (by simp)
  rw [ChartFrame.constVector_bracket u v] at h
  change VectorField.mlieBracket I3
    (VectorField.mpullback I3 I₀ nariaiParam (Function.const Euc3 u))
    (VectorField.mpullback I3 I₀ nariaiParam (Function.const Euc3 v)) p=0
  rw [← h]
  exact map_zero _

theorem nariaiConnection_torsionFree : (nariaiConnection (L:=L)).torsion=0 := by
  ext p u v
  let x := nariaiDerivative p u
  let y := nariaiDerivative p v
  have hu : nariaiConstField x p=u := nariaiConstField_rev p u
  have hv : nariaiConstField y p=v := nariaiConstField_rev p v
  rw [← hu,← hv,CovariantDerivative.torsion_apply _
    ((nariaiConstField_smooth x p).mdifferentiableAt (by simp))
    ((nariaiConstField_smooth y p).mdifferentiableAt (by simp)),nariaiConstField_bracket]
  apply (nariaiDerivative_invertible p).injective
  simp only [map_sub,sub_zero,nariaiConstField_connection_push]
  change nariaiAmbientGamma (nariaiParam p) y (nariaiVelocity (nariaiConstField x) p) -
    nariaiAmbientGamma (nariaiParam p) x (nariaiVelocity (nariaiConstField y) p)=nariaiDerivative p 0
  rw [map_zero,nariaiConstField_push,nariaiConstField_push,nariaiAmbientGamma_symm (nariaiParam p) y x,sub_self]

theorem nariaiConstField_pair (u v : Euc3) :
    nariaiCylinderMetric.pairField (nariaiConstField u) (nariaiConstField v) =
      fun q : M => nariaiAmbientBilin (nariaiParam q) u v := by
  funext q
  change nariaiAmbientBilin (nariaiParam q)
    (nariaiVelocity (nariaiConstField u) q) (nariaiVelocity (nariaiConstField v) q)=_
  rw [nariaiConstField_push,nariaiConstField_push]

/-- Actual metric derivative vanishes on the spanning native fields. -/
theorem nariaiConstField_metricDefect (p : M) (u v : Euc3) (w : TangentSpace I3 p) :
    nariaiCylinderMetric.metricDefect nariaiConnection p (nariaiConstField u) (nariaiConstField v) w=0 := by
  have hx : nariaiParam p ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (shell_norm_pos (cylinderToShell p)))
  have hΓ := nariaiAmbientGamma_metric hx u v (nariaiDerivative p w)
  have hF : ContDiffAt ℝ ∞ (fun x : Euc3 => nariaiAmbientBilin x u v) (nariaiParam p) :=
    ((nariaiAmbientBilin_smoothAt hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hd : mvfderiv I3 (nariaiCylinderMetric.pairField (nariaiConstField u) (nariaiConstField v)) p w =
      fderiv ℝ (fun x : Euc3 => nariaiAmbientBilin x u v) (nariaiParam p) (nariaiDerivative p w) := by
    rw [nariaiConstField_pair]
    change mfderiv I3 𝓘(ℝ,ℝ) ((fun x : Euc3 => nariaiAmbientBilin x u v) ∘ nariaiParam) p w=_
    rw [mfderiv_comp p (hF.contMDiffAt.mdifferentiableAt (by simp))
      ((closedCylinder_param_smooth L p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  unfold PseudoRiemannianMetric.metricDefect
  simp only [sub_apply,comp_apply]
  rw [hd]
  change _ - nariaiAmbientBilin (nariaiParam p) (nariaiVelocity (nariaiConstField v) p)
    (nariaiDerivative p (nariaiConnection (nariaiConstField u) p w)) -
      nariaiAmbientBilin (nariaiParam p) (nariaiVelocity (nariaiConstField u) p)
        (nariaiDerivative p (nariaiConnection (nariaiConstField v) p w))=0
  rw [nariaiConstField_push,nariaiConstField_push,nariaiConstField_connection_push,
    nariaiConstField_connection_push,hΓ]
  have hs (a b : Euc3) : nariaiAmbientBilin (nariaiParam p) a b =
    nariaiAmbientBilin (nariaiParam p) b a := by
    rw [nariaiAmbientBilin_scalar,nariaiAmbientBilin_scalar,real_inner_comm a b]
    ring
  rw [hs v (nariaiAmbientGamma (nariaiParam p) u (nariaiDerivative p w)),
    hs u (nariaiAmbientGamma (nariaiParam p) v (nariaiDerivative p w))]
  ring

theorem nariaiConnection_compatible : nariaiCylinderMetric.Compatible (nariaiConnection (L:=L)) := by
  intro p Y Z hY hZ w
  let u := nariaiDerivative p (Y p)
  let v := nariaiDerivative p (Z p)
  have h₁ : nariaiConstField u p=Y p := nariaiConstField_rev p (Y p)
  have h₂ : nariaiConstField v p=Z p := nariaiConstField_rev p (Z p)
  have hd := nariaiCylinderMetric.metricDerivative_apply nariaiConnection p w Y Z hY hZ
  have hd' := nariaiCylinderMetric.metricDerivative_apply nariaiConnection p w
    (nariaiConstField u) (nariaiConstField v)
    ((nariaiConstField_smooth u p).mdifferentiableAt (by simp))
    ((nariaiConstField_smooth v p).mdifferentiableAt (by simp))
  rw [h₁,h₂,nariaiConstField_metricDefect] at hd'
  rw [hd',PseudoRiemannianMetric.metricDefect] at hd
  simp only [sub_apply,comp_apply] at hd
  rw [nariaiCylinderMetric.symmetric p (Z p) (nariaiConnection Y p w),
    nariaiCylinderMetric.symmetric p (Y p) (nariaiConnection Z p w)] at hd
  change mvfderiv I3 (nariaiCylinderMetric.pairField Y Z) p w =
    nariaiCylinderMetric.form p (nariaiConnection Y p w) (Z p) +
      nariaiCylinderMetric.form p (nariaiConnection Z p w) (Y p)
  linarith

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
