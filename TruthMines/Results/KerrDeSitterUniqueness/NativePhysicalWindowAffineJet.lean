/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowFiniteCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetCoordinates
import Mathlib.Tactic

/-! The four native signed charts really are translations of physical
Euclidean coordinates composed with linear isometries. Thus every
actual iterated derivative norm of a scalar pulls back without a
norm loss, even at reflected boundary points. No regularity estimate
or analytic radius selection is made here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem windowHorizonLinear_coords (flip:Bool)(z:E₂):
    (horizonAffineLinear flip z) 0=(if flip then -z 0 else z 0)∧
    (horizonAffineLinear flip z) 1=z 1:=by
  have h:=horizonAffine_coords 0 0 flip z
  have h0:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i <;> rfl
  simpa only [horizonAffine,h0,zero_add] using h

private theorem windowPolarLinear_coords (flip:Bool)(z:E₂):
    (polarAffineLinear flip z) 0=z 0∧
    (polarAffineLinear flip z) 1=(if flip then -z 1 else z 1):=by
  have h:=polarAffine_coords 0 0 flip z
  have h0:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i <;> rfl
  simpa only [polarAffine,h0,zero_add] using h

/-- The already defined native longitudinal reflection as a genuine
surjective linear isometry (the identity in the unreflected chart). -/
def windowHorizonReflectionIso (flip:Bool):E₂≃ₗᵢ[ℝ] E₂ where
  toLinearEquiv:=LinearEquiv.ofInvolutive (horizonAffineLinear flip).toLinearMap (by
    intro z
    ext i
    have h:=windowHorizonLinear_coords flip z
    have hh:=windowHorizonLinear_coords flip (horizonAffineLinear flip z)
    change (horizonAffineLinear flip (horizonAffineLinear flip z)) i=z i
    fin_cases i <;> cases flip <;> simp_all)
  norm_map':=by
    intro z
    change ‖horizonAffineLinear flip z‖=‖z‖
    have h:=windowHorizonLinear_coords flip z
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    cases flip <;> simp_all [Fin.sum_univ_two,Real.norm_eq_abs]

/-- The already defined native angular reflection as a genuine
surjective linear isometry. -/
def windowPolarReflectionIso (flip:Bool):E₂≃ₗᵢ[ℝ] E₂ where
  toLinearEquiv:=LinearEquiv.ofInvolutive (polarAffineLinear flip).toLinearMap (by
    intro z
    ext i
    have h:=windowPolarLinear_coords flip z
    have hh:=windowPolarLinear_coords flip (polarAffineLinear flip z)
    change (polarAffineLinear flip (polarAffineLinear flip z)) i=z i
    fin_cases i <;> cases flip <;> simp_all)
  norm_map':=by
    intro z
    change ‖polarAffineLinear flip z‖=‖z‖
    have h:=windowPolarLinear_coords flip z
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    cases flip <;> simp_all [Fin.sum_univ_two,Real.norm_eq_abs]

theorem windowHorizonReflectionIso_apply (flip:Bool)(z:E₂):
    windowHorizonReflectionIso flip z=horizonAffineLinear flip z:=rfl

theorem windowPolarReflectionIso_apply (flip:Bool)(z:E₂):
    windowPolarReflectionIso flip z=polarAffineLinear flip z:=rfl

private theorem windowSwap_coords (z:E₂):
    (axisNormalSwapIso z) 0=z 1∧(axisNormalSwapIso z) 1=z 0:=by
  constructor <;> rfl

/-- The affine physical image of the corner chart. -/
def cornerWindow_affine (S:Space)(right north:Bool)(z:E₂):E₂:=
  ((windowHorizonReflectionIso right).trans (windowPolarReflectionIso (!north))) z+
    microscopicEuclidean (if right then S.μ*Real.pi else 0,if north then 0 else Real.pi)

/-- The affine physical image of the normal-first axis chart. -/
def axisWindow_affine (north:Bool)(c:ℝ)(z:E₂):E₂:=
  (axisNormalSwapIso.trans (windowPolarReflectionIso (!north))) z+
    microscopicEuclidean (c,if north then 0 else Real.pi)

/-- The affine physical image of the horizon-first chart. -/
def horizonWindow_affine (S:Space)(right:Bool)(d:ℝ)(z:E₂):E₂:=
  windowHorizonReflectionIso right z+microscopicEuclidean (if right then S.μ*Real.pi else 0,d)

/-- The affine physical image of the actual normal-first interior. -/
def interiorWindow_affine (c z:E₂):E₂:=
  axisNormalSwapIso z+microscopicEuclidean (c 1,c 0)

theorem cornerWindow_affine_coords (S:Space)(right north:Bool)(z:E₂):
    (cornerWindow_affine S right north z) 0=(if right then S.μ*Real.pi-z 0 else z 0)∧
    (cornerWindow_affine S right north z) 1=(if north then z 1 else Real.pi-z 1):=by
  have h:=windowHorizonLinear_coords right z
  have hh:=windowPolarLinear_coords (!north) (horizonAffineLinear right z)
  change (polarAffineLinear (!north) (horizonAffineLinear right z)+
      microscopicEuclidean (if right then S.μ*Real.pi else 0,if north then 0 else Real.pi)) 0=_∧_
  change ((polarAffineLinear (!north) (horizonAffineLinear right z)) 0+
      (if right then S.μ*Real.pi else 0))=_∧
    ((polarAffineLinear (!north) (horizonAffineLinear right z)) 1+
      (if north then 0 else Real.pi))=_
  cases right <;> cases north <;> simp_all <;> (first | linarith | constructor <;> linarith)

theorem axisWindow_affine_coords (north:Bool)(c:ℝ)(z:E₂):
    (axisWindow_affine north c z) 0=c+z 1∧
    (axisWindow_affine north c z) 1=(if north then z 0 else Real.pi-z 0):=by
  have h:=windowSwap_coords z
  have hh:=windowPolarLinear_coords (!north) (axisNormalSwapIso z)
  change ((polarAffineLinear (!north) (axisNormalSwapIso z)) 0+c)=_∧
    ((polarAffineLinear (!north) (axisNormalSwapIso z)) 1+(if north then 0 else Real.pi))=_
  cases north <;> simp_all <;> (first | linarith | constructor <;> linarith)

theorem horizonWindow_affine_coords (S:Space)(right:Bool)(d:ℝ)(z:E₂):
    (horizonWindow_affine S right d z) 0=(if right then S.μ*Real.pi-z 0 else z 0)∧
    (horizonWindow_affine S right d z) 1=d+z 1:=by
  have h:=windowHorizonLinear_coords right z
  change (horizonAffineLinear right z) 0+(if right then S.μ*Real.pi else 0)=_∧
    (horizonAffineLinear right z) 1+d=_
  cases right <;> simp_all <;> (first | linarith | constructor <;> linarith)

theorem interiorWindow_affine_coords (c z:E₂):
    (interiorWindow_affine c z) 0=c 1+z 1∧(interiorWindow_affine c z) 1=c 0+z 0:=by
  have h:=windowSwap_coords z
  change (axisNormalSwapIso z) 0+c 1=_∧(axisNormalSwapIso z) 1+c 0=_
  rw [h.1,h.2]
  constructor <;> ring

theorem physicalTargetPoint_coords (S:Space)(z:E₂):
    physicalTargetPoint S z=(z 0/S.μ,z 1):=rfl

/-- The inverse relation to the actual physical target coordinates,
with the true modulus scaling rather than a Euclidean proxy. -/
theorem physicalTargetPoint_eq_iff (S:Space)(z:E₂)(p:OrbitPlane):
    physicalTargetPoint S z=p↔z=microscopicEuclidean (S.μ*p.1,p.2):=by
  rw [physicalTargetPoint_coords]
  constructor
  · intro h
    have h0:=congrArg Prod.fst h
    have h1:=congrArg Prod.snd h
    change z 0/S.μ=p.1 at h0
    change z 1=p.2 at h1
    ext i
    fin_cases i
    · change z 0=S.μ*p.1
      exact ((div_eq_iff S.μ_pos.ne').mp h0).trans (mul_comm _ _)
    · exact h1
  · intro h
    rw [h]
    apply Prod.ext
    · change S.μ*p.1/S.μ=p.1
      field_simp [S.μ_pos.ne']
    · rfl

theorem cornerWindow_affine_point (S:Space)(right north:Bool)(z:E₂):
    physicalTargetPoint S (cornerWindow_affine S right north z)=
      cornerPhysicalOrbit S right north (euclideanPlane z):=by
  rw [physicalTargetPoint_coords,cornerPhysicalOrbit_coords,euclideanPlane_apply]
  obtain ⟨h0,h1⟩:=cornerWindow_affine_coords S right north z
  rw [h0,h1]
  apply Prod.ext
  · cases right <;> simp [sub_div,S.μ_pos.ne']
  · rfl

theorem axisWindow_affine_point (S:Space)(north:Bool)(c:ℝ)(z:E₂):
    physicalTargetPoint S (axisWindow_affine north c z)=axisPhysicalOrbit S north c (euclideanPlane z):=by
  rw [physicalTargetPoint_coords,axisPhysicalOrbit_coords,euclideanPlane_apply]
  obtain ⟨h0,h1⟩:=axisWindow_affine_coords north c z
  rw [h0,h1]

theorem horizonWindow_affine_point (S:Space)(right:Bool)(d:ℝ)(z:E₂):
    physicalTargetPoint S (horizonWindow_affine S right d z)=
      horizonTranslatedOrbit S right d (euclideanPlane z):=by
  rw [physicalTargetPoint_coords,euclideanPlane_apply]
  unfold horizonTranslatedOrbit horizonOrbit
  obtain ⟨h0,h1⟩:=horizonWindow_affine_coords S right d z
  rw [h0,h1]
  apply Prod.ext
  · cases right <;> simp [sub_div,S.μ_pos.ne']
  · rfl

theorem interiorWindow_affine_point (S:Space)(c z:E₂):
    physicalTargetPoint S (interiorWindow_affine c z)=interiorAxialChart S c z:=by
  rw [physicalTargetPoint_coords]
  unfold interiorAxialChart
  rw [nativeOpenAxisNormalChart_coords]
  obtain ⟨h0,h1⟩:=interiorWindow_affine_coords c z
  rw [h0,h1]
  simp only [zero_add,ite_true,PiLp.add_apply]
  rw [add_comm (c 0),add_comm (c 1)]

theorem cornerWindow_affine_at_chart (S:Space)(right north:Bool){z:E₂}{p:OrbitPlane}
    (h:cornerPhysicalOrbit S right north (euclideanPlane z)=p):
    cornerWindow_affine S right north z=microscopicEuclidean (S.μ*p.1,p.2):=
  (physicalTargetPoint_eq_iff S _ _).mp ((cornerWindow_affine_point S right north z).trans h)

theorem axisWindow_affine_at_chart (S:Space)(north:Bool)(c:ℝ){z:E₂}{p:OrbitPlane}
    (h:axisPhysicalOrbit S north c (euclideanPlane z)=p):
    axisWindow_affine north c z=microscopicEuclidean (S.μ*p.1,p.2):=
  (physicalTargetPoint_eq_iff S _ _).mp ((axisWindow_affine_point S north c z).trans h)

theorem horizonWindow_affine_at_chart (S:Space)(right:Bool)(d:ℝ){z:E₂}{p:OrbitPlane}
    (h:horizonTranslatedOrbit S right d (euclideanPlane z)=p):
    horizonWindow_affine S right d z=microscopicEuclidean (S.μ*p.1,p.2):=
  (physicalTargetPoint_eq_iff S _ _).mp ((horizonWindow_affine_point S right d z).trans h)

theorem interiorWindow_affine_at_chart (S:Space)(c:E₂){z:E₂}{p:OrbitPlane}
    (h:interiorAxialChart S c z=p):
    interiorWindow_affine c z=microscopicEuclidean (S.μ*p.1,p.2):=
  (physicalTargetPoint_eq_iff S _ _).mp ((interiorWindow_affine_point S c z).trans h)

theorem windowAffine_iteratedFDeriv_norm (e:E₂≃ₗᵢ[ℝ] E₂)(t:E₂)(f:E₂→ℝ)(k:ℕ)(z:E₂):
    ‖iteratedFDeriv ℝ k (fun w=>f (e w+t)) z‖=
      ‖iteratedFDeriv ℝ k f (e z+t)‖:=by
  calc
    _=‖iteratedFDeriv ℝ k (fun w=>f (w+t)) (e z)‖:=
      e.norm_iteratedFDeriv_comp_right (fun w=>f (w+t)) z k
    _=_:=by rw [iteratedFDeriv_comp_add_right]

theorem cornerWindow_affine_scalar (S:Space)(right north:Bool)(f:OrbitPlane→ℝ):
    f∘cornerPhysicalOrbit S right north∘euclideanPlane=physicalTargetScalar S f∘cornerWindow_affine S right north:=by
  funext z
  exact congrArg f (cornerWindow_affine_point S right north z).symm

theorem axisWindow_affine_scalar (S:Space)(north:Bool)(c:ℝ)(f:OrbitPlane→ℝ):
    f∘axisPhysicalOrbit S north c∘euclideanPlane=physicalTargetScalar S f∘axisWindow_affine north c:=by
  funext z
  exact congrArg f (axisWindow_affine_point S north c z).symm

theorem horizonWindow_affine_scalar (S:Space)(right:Bool)(d:ℝ)(f:OrbitPlane→ℝ):
    f∘horizonTranslatedOrbit S right d∘euclideanPlane=physicalTargetScalar S f∘horizonWindow_affine S right d:=by
  funext z
  exact congrArg f (horizonWindow_affine_point S right d z).symm

theorem interiorWindow_affine_scalar (S:Space)(c:E₂)(f:OrbitPlane→ℝ):
    f∘interiorAxialChart S c=physicalTargetScalar S f∘interiorWindow_affine c:=by
  funext z
  exact congrArg f (interiorWindow_affine_point S c z).symm

/-- Exact transport of each actual derivative order, without loss
or restriction to a chosen regularity class. -/
theorem cornerWindow_affine_jet_norm (S:Space)(right north:Bool)(f:OrbitPlane→ℝ)(k:ℕ)(z:E₂):
    ‖iteratedFDeriv ℝ k (f∘cornerPhysicalOrbit S right north∘euclideanPlane) z‖=
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (cornerWindow_affine S right north z)‖:=by
  rw [cornerWindow_affine_scalar]
  exact windowAffine_iteratedFDeriv_norm _ _ _ k z

theorem axisWindow_affine_jet_norm (S:Space)(north:Bool)(c:ℝ)(f:OrbitPlane→ℝ)(k:ℕ)(z:E₂):
    ‖iteratedFDeriv ℝ k (f∘axisPhysicalOrbit S north c∘euclideanPlane) z‖=
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (axisWindow_affine north c z)‖:=by
  rw [axisWindow_affine_scalar]
  exact windowAffine_iteratedFDeriv_norm _ _ _ k z

theorem horizonWindow_affine_jet_norm (S:Space)(right:Bool)(d:ℝ)(f:OrbitPlane→ℝ)(k:ℕ)(z:E₂):
    ‖iteratedFDeriv ℝ k (f∘horizonTranslatedOrbit S right d∘euclideanPlane) z‖=
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (horizonWindow_affine S right d z)‖:=by
  rw [horizonWindow_affine_scalar]
  exact windowAffine_iteratedFDeriv_norm _ _ _ k z

theorem interiorWindow_affine_jet_norm (S:Space)(c:E₂)(f:OrbitPlane→ℝ)(k:ℕ)(z:E₂):
    ‖iteratedFDeriv ℝ k (f∘interiorAxialChart S c) z‖=
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (interiorWindow_affine c z)‖:=by
  rw [interiorWindow_affine_scalar]
  exact windowAffine_iteratedFDeriv_norm _ _ _ k z

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
