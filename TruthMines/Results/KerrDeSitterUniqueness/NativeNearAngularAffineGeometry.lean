/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularDriftTransfer
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReferenceGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReferenceGeometry
import Mathlib.Tactic

/-! True signed affine meridian charts, including the ordinary-axis
normal-first coordinate exchange. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def angularSignedAffineEquiv (a b:ℝ)(fx fy swap:Bool):E₂≃ᵐ E₂ :=
  let e:=(horizonAffineEquiv a 0 fx).trans (polarAffineEquiv 0 b fy)
  if swap then e.trans cornerPlaneSwap else e

private theorem angularSignedAffineEquiv_coords (a b:ℝ)(fx fy swap:Bool)(z:E₂):
    let x:=a+(if fx then -z 0 else z 0)
    let y:=b+(if fy then -z 1 else z 1)
    (angularSignedAffineEquiv a b fx fy swap z) 0=(if swap then y else x) ∧
    (angularSignedAffineEquiv a b fx fy swap z) 1=(if swap then x else y):=by
  let E:=(horizonAffineEquiv a 0 fx).trans (polarAffineEquiv 0 b fy)
  have h0:=horizonAffine_coords a 0 fx z
  have h1:=polarAffine_coords 0 b fy (horizonAffine a 0 fx z)
  have hE:(E z) 0=a+(if fx then -z 0 else z 0) ∧
      (E z) 1=b+(if fy then -z 1 else z 1):=by
    change (polarAffine 0 b fy (horizonAffine a 0 fx z)) 0=_ ∧
      (polarAffine 0 b fy (horizonAffine a 0 fx z)) 1=_
    rw [h1.1,h1.2,h0.1,h0.2,zero_add,zero_add]
    exact ⟨rfl,rfl⟩
  cases swap
  · exact hE
  · change (E z) 1=_  ∧  (E z) 0=_
    exact ⟨hE.2,hE.1⟩

theorem angularSignedAffineEquiv_preserves (a b:ℝ)(fx fy swap:Bool):
    MeasurePreserving (angularSignedAffineEquiv a b fx fy swap) volume volume:=by
  have h:MeasurePreserving ((horizonAffineEquiv a 0 fx).trans (polarAffineEquiv 0 b fy)) volume volume:=
    (polarAffine_preserving 0 b fy).comp (horizonAffine_preserving a 0 fx)
  cases swap
  · exact h
  · exact cornerPlaneSwap_preserving.comp h

def angularSignedLinear (fx fy swap:Bool):E₂ →L[ℝ]E₂:=
  let x:=(if fx then -1 else 1) • EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)
  let y:=(if fy then -1 else 1) • EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)
  microscopicEuclideanCLM.comp (if swap then y.prod x else x.prod y)

theorem angularSignedLinear_coords (fx fy swap:Bool)(z:E₂):
    let x:=if fx then -z 0 else z 0
    let y:=if fy then -z 1 else z 1
    (angularSignedLinear fx fy swap z) 0=(if swap then y else x) ∧
    (angularSignedLinear fx fy swap z) 1=(if swap then x else y):=by
  cases fx <;> cases fy <;> cases swap <;> constructor <;>
    simp [angularSignedLinear,microscopicEuclideanCLM_apply,microscopicEuclidean]

theorem angularSignedLinear_norm (fx fy swap:Bool)(z:E₂):
    ‖angularSignedLinear fx fy swap z‖=‖z‖:=by
  have H:=angularSignedLinear_coords fx fy swap z
  have E:‖angularSignedLinear fx fy swap z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two,H.1,H.2]
    cases fx <;> cases fy <;> cases swap <;> simp [Real.norm_eq_abs,sq_abs] <;> ring
  nlinarith [norm_nonneg (angularSignedLinear fx fy swap z),norm_nonneg z]

def angularMeridianAffine (a b:ℝ)(fx fy swap:Bool):AngularMeridianAffine where
  equiv:=angularSignedAffineEquiv a b fx fy swap
  linear:=angularSignedLinear fx fy swap
  offset:=microscopicEuclidean (if swap then b else a,if swap then a else b)
  apply_eq:=by
    intro z
    have H:=angularSignedAffineEquiv_coords a b fx fy swap z
    have G:=angularSignedLinear_coords fx fy swap z
    ext k
    fin_cases k
    · change (angularSignedAffineEquiv a b fx fy swap z) 0=angularSignedLinear fx fy swap z 0+_
      rw [H.1,G.1]; cases swap <;> simp [microscopicEuclidean] <;> ring
    · change (angularSignedAffineEquiv a b fx fy swap z) 1=angularSignedLinear fx fy swap z 1+_
      rw [H.2,G.2]; cases swap <;> simp [microscopicEuclidean] <;> ring
  norm_linear:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z=>by rw [angularSignedLinear_norm,one_mul])
  preserves:=angularSignedAffineEquiv_preserves a b fx fy swap

theorem angularMeridianAffine_coords (a b:ℝ)(fx fy swap:Bool)(z:E₂):
    let x:=a+(if fx then -z 0 else z 0)
    let y:=b+(if fy then -z 1 else z 1)
    ((angularMeridianAffine a b fx fy swap).equiv z) 0=(if swap then y else x) ∧
    ((angularMeridianAffine a b fx fy swap).equiv z) 1=(if swap then x else y):=
  angularSignedAffineEquiv_coords a b fx fy swap z

/-- Non-radial horizontal patches with the ordinary-axis density use
the same physical center and the normal-first meridian. -/
def nearAngularAxisAffine (north:Bool)(d:ℝ):AngularMeridianAffine :=
  angularMeridianAffine 0 d false (!north) true

/-- Corner-based meridian with the chosen inward longitudinal sign.
For case H take baseRight=right; for case I choose the nearer horizon. -/
def nearAngularCornerAffine (S:Space)(i right north baseRight:Bool)(c d:ℝ):AngularMeridianAffine :=
  angularMeridianAffine
    (if baseRight then S.μ*Real.pi-nearAngularXCenter S i right c else nearAngularXCenter S i right c)
    d (if baseRight then !(i&&right) else i&&right) (!north) false

theorem nearAngularAxisAffine_coords (north:Bool)(d r:ℝ)(z:E₂):
    ((nearAngularAxisAffine north d).equiv (r•z)) 0=nearAngularNormal north d r z  ∧
    ((nearAngularAxisAffine north d).equiv (r•z)) 1=(r•z) 0:=by
  have H:=angularMeridianAffine_coords 0 d false (!north) true (r•z)
  cases north <;> simpa [nearAngularAxisAffine,nearAngularNormal] using H

theorem nearAngularCornerAffine_coords (S:Space)(i right north baseRight:Bool)(c d r:ℝ)(z:E₂):
    let e:=nearAngularCornerAffine S i right north baseRight c d
    let x:=(nearAngularPhysicalMap S i right north c d r z) 0
    (e.equiv (r•z)) 0=(if baseRight then S.μ*Real.pi-x else x) ∧
    (e.equiv (r•z)) 1=nearAngularNormal north d r z:=by
  let a:=nearAngularXCenter S i right c
  have H:=angularMeridianAffine_coords (if baseRight then S.μ*Real.pi-a else a) d
    (if baseRight then !(i&&right) else i&&right) (!north) false (r•z)
  have G:=(horizonAffine_coords a (nearAngularCenter north d) (i&&right) (r•z)).1
  change ((angularMeridianAffine _ d _ (!north) false).equiv (r•z)) 0=_  ∧  _
  unfold nearAngularPhysicalMap
  change _=(if baseRight then S.μ*Real.pi-(horizonAffine a _ (i&&right) (r•z)) 0 else _) ∧ _
  rw [G]
  cases i <;> cases right <;> cases north <;> cases baseRight <;>
    simp [nearAngularCornerAffine,nearAngularNormal] at H ⊢ <;>
    constructor <;> linarith [H.1,H.2]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
