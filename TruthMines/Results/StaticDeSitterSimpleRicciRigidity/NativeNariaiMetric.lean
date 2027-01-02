/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeCylinderTangent
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The true Nariai spatial metric

The metric is pulled back along the smooth shell parametrization with its
actual tangent derivative. Its value is the product metric on the closed
cylinder, not just an expression in a coordinate chart.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

open Set MeasureTheory Bundle FiberBundle Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology
open TruthMines.Core.Geometry.Lorentzian

abbrev EucBilin := Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ

def realEuclideanBilin : EucBilin := innerSL ℝ

@[simp] theorem realEuclideanBilin_apply (u v : Euc3) :
    realEuclideanBilin u v = inner ℝ u v := rfl

/-- The continuous bilinear form of the unit-radius round cylinder written
in shell ambient coordinates. The zero input plays no role in its pullback. -/
def nariaiAmbientBilin (x : Euc3) : EucBilin :=
  (‖x‖ ^ 2)⁻¹ • realEuclideanBilin +
    ((‖x‖ ^ 2)⁻¹ - ((‖x‖ ^ 2)⁻¹)^2) •
      (innerSL ℝ x).smulRight (innerSL ℝ x)

theorem nariaiAmbientBilin_apply (x u v : Euc3) :
    nariaiAmbientBilin x u v = warpedShellAmbientForm (fun _ => 1) x u v := by
  simp only [nariaiAmbientBilin, warpedShellAmbientForm, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, realEuclideanBilin_apply,
    smul_eq_mul]
  ring

/-- Smoothness is used only away from the center, where the ordinary norm
and inverse squared norm are smooth. -/
theorem nariaiAmbientBilin_smoothAt {x : Euc3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) nariaiAmbientBilin x := by
  have hnorm := contDiffAt_norm ℝ hx (n := (⊤ : ℕ∞))
  have hq := (hnorm.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Euc3 => innerSL ℝ p) x :=
    (innerSL ℝ : Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ).contDiff.contDiffAt
  have hb : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : Euc3 => (innerSL ℝ p).smulRight (innerSL ℝ p)) x := hl.smulRight hl
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Euc3 => realEuclideanBilin) x :=
    contDiffAt_const
  have hid : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun _ : Euc3 => ContinuousLinearMap.id ℝ ℝ) x := contDiffAt_const
  have hfirst := ((hid.smulRight hq).smulRight hc).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))
  have hsecond := ((hid.smulRight (hq.sub (hq.pow 2))).smulRight hb).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))
  have hh := hfirst.add hsecond
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at hh
  convert hh using 1
  funext y
  rfl

/-- The actual shell embedding, and its manifold differential. -/
def nariaiParam {L : ℝ} (z : ClosedCylinder3 L) : Euc3 := cylinderToShell z

def nariaiDerivative {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L) :
    TangentSpace I3 z →L[ℝ] Euc3 :=
  mfderiv I3 𝓘(ℝ, Euc3) nariaiParam z

/-- Literal pullback of the ambient pairing along the true manifold derivative. -/
def nariaiCylinderForm {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L) :
    TangentSpace I3 z →L[ℝ] TangentSpace I3 z →L[ℝ] ℝ :=
  (nariaiAmbientBilin (nariaiParam z)).bilinearComp (nariaiDerivative z) (nariaiDerivative z)

/-- Smooth composition of bilinear forms with the actual coordinate linear maps. -/
private theorem smooth_bilinearComp {L : ℝ} [Fact (0 < L)]
    (C : ClosedCylinder3 L → EucBilin) (D : ClosedCylinder3 L → Euc3 →L[ℝ] Euc3)
    (p : ClosedCylinder3 L)
    (hC : ContMDiffAt I3 𝓘(ℝ, EucBilin) ∞ C p)
    (hD : ContMDiffAt I3 𝓘(ℝ, Euc3 →L[ℝ] Euc3) ∞ D p) :
    ContMDiffAt I3 𝓘(ℝ, EucBilin) ∞ (fun q => (C q).bilinearComp (D q) (D q)) p := by
  let flip : EucBilin →L[ℝ] EucBilin :=
    (ContinuousLinearMap.flipₗᵢ ℝ Euc3 Euc3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf (x : EucBilin) : ContMDiffAt 𝓘(ℝ,EucBilin) 𝓘(ℝ,EucBilin) ∞ flip x := by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EucBilin => flip y) := by fun_prop
    exact hd.contDiffAt.contMDiffAt
  have h₁ : ContMDiffAt I3 𝓘(ℝ,EucBilin) ∞ (fun q => (C q).comp (D q)) p :=
    hC.clm_comp hD
  have h₂ : ContMDiffAt I3 𝓘(ℝ,EucBilin) ∞ (fun q => ((C q).comp (D q)).flip) p :=
    (hf _).comp p h₁
  have h₃ : ContMDiffAt I3 𝓘(ℝ,EucBilin) ∞
    (fun q => (((C q).comp (D q)).flip).comp (D q)) p := h₂.clm_comp hD
  exact (hf _).comp p h₃

/-- The pullback bilinear section is smooth in the actual tangent bundle.
In a preferred chart this is precisely smooth composition of the actual
coordinate derivative with the ambient pairing. -/
theorem nariaiCylinderForm_smooth {L : ℝ} [Fact (0 < L)] :
    ContMDiff I3 (I3.prod 𝓘(ℝ,EucBilin)) ∞
      (fun p : ClosedCylinder3 L => TotalSpace.mk' EucBilin
        (E := fun q : ClosedCylinder3 L => TangentSpace I3 q →L[ℝ] TangentSpace I3 q →L[ℝ] ℝ)
        p (nariaiCylinderForm p)) := by
  intro p
  rw [Bundle.contMDiffAt_section]
  let t := trivializationAt Euc3 (TangentSpace I3) p
  let u := trivializationAt Euc3 (TangentSpace 𝓘(ℝ,Euc3)) (nariaiParam p)
  let D := inTangentCoordinates I3 𝓘(ℝ,Euc3) id nariaiParam
    (mfderiv I3 𝓘(ℝ,Euc3) nariaiParam) p
  let C := nariaiAmbientBilin ∘ nariaiParam (L := L)
  have hF := closedCylinder_param_smooth L
  have hpos : 0 < ‖nariaiParam p‖ := shell_norm_pos (cylinderToShell p)
  have hC : ContMDiffAt I3 𝓘(ℝ,EucBilin) ∞ C p :=
    ((nariaiAmbientBilin_smoothAt (norm_ne_zero_iff.mp (ne_of_gt hpos))).contMDiffAt
      ).comp p (hF p)
  have hD : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞ D p :=
    (hF p).mfderiv_const (m := ∞) (by simp)
  have h := smooth_bilinearComp C D p hC hD
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Euc3 (TangentSpace I3) p),
    hF.continuous.continuousAt.eventually
      (u.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Euc3
        (TangentSpace 𝓘(ℝ,Euc3)) (nariaiParam p)))] with q hq hu
  ext a b
  change (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
    (Euc3 →L[ℝ] ℝ) (fun r : ClosedCylinder3 L => TangentSpace I3 r →L[ℝ] ℝ)
      p q p q (nariaiCylinderForm q)) a b = _
  rw [inCoordinates_apply_eq₂ hq hq
    (show q ∈ (trivializationAt ℝ (fun _ : ClosedCylinder3 L => ℝ) p).baseSet from trivial)]
  simp only [C, Function.comp_apply, ContinuousLinearMap.bilinearComp_apply]
  let eJ := t.continuousLinearEquivAt ℝ q hq
  let eI := u.continuousLinearEquivAt ℝ (nariaiParam q) hu
  have hIs (v : Euc3) : eI.symm v = v := by
    change (u.continuousLinearEquivAt ℝ (nariaiParam q) hu).symm v = v
    rw [Trivialization.symm_continuousLinearEquivAt_eq u hu]
    change (trivializationAt Euc3 (TangentSpace 𝓘(ℝ,Euc3)) (nariaiParam p)).symmL ℝ
      (nariaiParam q) v = v
    rw [TangentBundle.symmL_trivializationAt_eq_core
      (show nariaiParam q ∈ (chartAt Euc3 (nariaiParam p)).source from trivial)]
    rw [tangentBundleCore_coordChange_model_space]
    rfl
  have hI (v : Euc3) : eI v = v := by
    calc
      eI v = eI (eI.symm v) := congrArg eI (hIs v).symm
      _ = v := eI.apply_symm_apply v
  have hcoord (v : Euc3) : D q v = nariaiDerivative q (eJ.symm v) := by
    unfold D inTangentCoordinates nariaiDerivative
    change (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
      Euc3 (TangentSpace 𝓘(ℝ,Euc3)) p q (nariaiParam p) (nariaiParam q)
      (mfderiv I3 𝓘(ℝ,Euc3) nariaiParam q)) v = _
    rw [ContinuousLinearMap.inCoordinates_eq hq hu]
    change eI (mfderiv I3 𝓘(ℝ,Euc3) nariaiParam q (eJ.symm v)) = _
    rw [hI]
    rfl
  have ht (v : Euc3) : t.symm q v = eJ.symm v := by
    rw [← Trivialization.symmL_apply (R := ℝ) t hq,
      ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t hq]
    rfl
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  change nariaiCylinderForm q (t.symm q a) (t.symm q b) =
    nariaiAmbientBilin (nariaiParam q) (D q a) (D q b)
  rw [ht, ht, hcoord, hcoord]
  rfl

/-- Actual derivatives with Euclidean, rather than type-tagged tangent,
codomains. -/
def cylinderRadialDifferential {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L) :
    TangentSpace I3 z →L[ℝ] ℝ :=
  mfderiv I3 𝓘(ℝ,ℝ) cylinderRadialCoordinate z

def cylinderDirectionDifferential {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L) :
    TangentSpace I3 z →L[ℝ] Euc3 :=
  mfderiv I3 𝓘(ℝ,Euc3) cylinderDirectionCoordinate z

/-- The pullback is exactly the sum of radial and spherical Euclidean pairings. -/
theorem nariaiCylinderForm_apply {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L)
    (a b : TangentSpace I3 z) :
    nariaiCylinderForm z a b =
      (cylinderRadialDifferential z a) *
        (cylinderRadialDifferential z b) +
        inner ℝ (cylinderDirectionDifferential z a)
          (cylinderDirectionDifferential z b) := by
  have ha : nariaiDerivative z a =
      shellTangent (z.1 : ℝ) (cylinderRadialDifferential z a) (z.2 : Euc3)
        (cylinderDirectionDifferential z a) := closedCylinder_param_mfderiv z a
  have hb : nariaiDerivative z b =
      shellTangent (z.1 : ℝ) (cylinderRadialDifferential z b) (z.2 : Euc3)
        (cylinderDirectionDifferential z b) := closedCylinder_param_mfderiv z b
  change nariaiAmbientBilin (nariaiParam z) (nariaiDerivative z a)
    (nariaiDerivative z b) = _
  rw [nariaiAmbientBilin_apply, ha, hb]
  change warpedShellAmbientForm (fun _ => 1) ((1 + (z.1 : ℝ)) • (z.2 : Euc3))
    (shellTangent (z.1 : ℝ) (cylinderRadialDifferential z a) (z.2 : Euc3)
      (cylinderDirectionDifferential z a))
    (shellTangent (z.1 : ℝ) (cylinderRadialDifferential z b) (z.2 : Euc3)
      (cylinderDirectionDifferential z b)) = _
  have h₁ : inner ℝ (z.2 : Euc3) (cylinderDirectionDifferential z a) = 0 :=
    cylinderDirectionCoordinate_orthogonal z a
  have h₂ : inner ℝ (z.2 : Euc3) (cylinderDirectionDifferential z b) = 0 :=
    cylinderDirectionCoordinate_orthogonal z b
  exact (warpedShellAmbientForm_shellTangent (fun _ => 1) z.1.property.1
    (sphere_norm_one z.2) h₁ h₂).trans (by rw [one_mul])

theorem nariaiCylinderForm_positive {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L)
    {a : TangentSpace I3 z} (ha : a ≠ 0) : 0 < nariaiCylinderForm z a a := by
  rw [nariaiCylinderForm_apply, real_inner_self_eq_norm_sq]
  by_contra! h
  have h₁ : cylinderRadialDifferential z a = 0 := by
    nlinarith [sq_nonneg ‖cylinderDirectionDifferential z a‖]
  have h₂ : cylinderDirectionDifferential z a = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg (cylinderRadialDifferential z a)]
  exact ha (cylinderCoordinates_mfderiv_eq_zero z a h₁ h₂)

/-- The genuine smooth positive-definite metric of the Nariai cylinder. -/
def nariaiCylinderMetric {L : ℝ} [Fact (0 < L)] : PseudoRiemannianMetric I3 (ClosedCylinder3 L) where
  form := nariaiCylinderForm
  smooth_form := nariaiCylinderForm_smooth
  symmetric z a b := by
    change nariaiCylinderForm z a b = nariaiCylinderForm z b a
    rw [nariaiCylinderForm_apply, nariaiCylinderForm_apply, mul_comm, real_inner_comm]
  nondegenerate z := by
    intro a b h
    by_contra hab
    have hp := nariaiCylinderForm_positive z (sub_ne_zero.mpr hab)
    have hz := congrArg (fun l : TangentSpace I3 z →L[ℝ] ℝ => l (a-b)) h
    have hh : nariaiCylinderForm z (a-b) (a-b) = 0 := by
      change nariaiCylinderForm z a (a-b) = nariaiCylinderForm z b (a-b) at hz
      calc
        nariaiCylinderForm z (a-b) (a-b) =
            nariaiCylinderForm z a (a-b) - nariaiCylinderForm z b (a-b) :=
          congrArg (fun l : TangentSpace I3 z →L[ℝ] ℝ => l (a-b))
            (map_sub (nariaiCylinderForm z) a b)
        _ = 0 := sub_eq_zero.mpr hz
    exact (ne_of_gt hp) hh

theorem nariaiCylinderMetric_riemannian {L : ℝ} [Fact (0 < L)] :
    letI : IsManifold (𝓡∂ (2 + 1)) ∞ (ClosedCylinder3 L) := closedCylinderIsManifold L
    ManifoldDivergence.IsRiemannian (m := 2) (nariaiCylinderMetric (L := L)) := by
  intro z a ha
  exact nariaiCylinderForm_positive z ha

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
