/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiAmbientConnection
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Tactic.Abel

/-! # Actual native covariant differentiation of the closed Nariai cylinder -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle ContinuousLinearMap Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

variable {L : ℝ} [Fact (0 < L)]
local notation "M" => ClosedCylinder3 L
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M
local notation "I₀" => 𝓘(ℝ,Euc3)

/-- True ambient components of a native tangent field. -/
def nariaiVelocity (Y : Fld) (p : M) : Euc3 := nariaiDerivative p (Y p)

theorem nariaiVelocity_smoothAt (Y : Fld) (p : M)
    (hY : ContMDiffAt I3 I3.tangent ∞ (T% Y) p) :
    ContMDiffAt I3 I₀ ∞ (nariaiVelocity Y) p := by
  have hF : ContMDiff I3 I₀ ∞ (nariaiParam (L:=L)) := closedCylinder_param_smooth L
  have htm := (hF p).contMDiffAt_tangentMap (X := ⟨p,Y p⟩) (by simp : (∞ : ℕ∞ω)+1≤∞)
  exact (contMDiff_snd_tangentBundle_modelSpace Euc3 I₀).contMDiffAt.comp p
    (htm.comp p hY)

theorem nariaiVelocity_mdifferentiableAt (Y : Fld) (p : M)
    (hY : MDifferentiableAt I3 I3.tangent (T% Y) p) : MDifferentiableAt I3 I₀ (nariaiVelocity Y) p := by
  have hF : ContMDiff I3 I₀ ∞ (nariaiParam (L:=L)) := closedCylinder_param_smooth L
  have htm := (hF p).contMDiffAt_tangentMap (X := ⟨p,Y p⟩) (by simp : (1 : ℕ∞ω)+1≤∞)
  exact ((contMDiff_snd_tangentBundle_modelSpace (n:=1) Euc3 I₀).contMDiffAt.mdifferentiableAt
    (by simp)).comp p ((htm.mdifferentiableAt (by simp)).comp p hY)

/-- Connection in the genuine global ambient coordinates. Its differential
terms are native manifold derivatives, including at both horizons. -/
def nariaiConnFun (Y : Fld) (p : M) : TangentSpace I3 p →L[ℝ] TangentSpace I3 p :=
  (nariaiDerivative p).inverse.comp
    (mvfderiv I3 (nariaiVelocity Y) p +
      (nariaiAmbientGamma (nariaiParam p) (nariaiVelocity Y p)).comp (nariaiDerivative p))

theorem nariaiConnFun_push (Y : Fld) (p : M) (u : TangentSpace I3 p) :
    nariaiDerivative p (nariaiConnFun Y p u) =
      mvfderiv I3 (nariaiVelocity Y) p u +
        nariaiAmbientGamma (nariaiParam p) (nariaiVelocity Y p) (nariaiDerivative p u) := by
  simp only [nariaiConnFun,comp_apply,add_apply]
  exact (nariaiDerivative_invertible p).self_apply_inverse _

theorem nariaiConnFun_covariant : IsCovariantDerivativeOn Euc3 (nariaiConnFun (L:=L)) univ := by
  constructor
  · intro Y Z p hY hZ hp
    have hvel : nariaiVelocity (Y+Z) = nariaiVelocity Y+nariaiVelocity Z :=
      funext fun q => map_add _ _ _
    have hd : mvfderiv I3 (nariaiVelocity (Y+Z)) p =
        mvfderiv I3 (nariaiVelocity Y) p + mvfderiv I3 (nariaiVelocity Z) p := by
      rw [hvel]
      exact mvfderiv_add (nariaiVelocity_mdifferentiableAt Y p hY)
        (nariaiVelocity_mdifferentiableAt Z p hZ)
    ext1 u
    apply (nariaiDerivative_invertible p).injective
    rw [nariaiConnFun_push,hd,hvel]
    simp only [add_apply,Pi.add_apply,map_add,nariaiConnFun_push]
    abel
  · intro Y f p hY hf hp
    have hvel : nariaiVelocity (f • Y) = f • nariaiVelocity Y :=
      funext fun q => by
        change nariaiDerivative q (f q • Y q)=f q • nariaiDerivative q (Y q)
        exact map_smul _ _ _
    have hd : mvfderiv I3 (nariaiVelocity (f • Y)) p =
        f p • mvfderiv I3 (nariaiVelocity Y) p +
          (mvfderiv I3 f p).smulRight (nariaiVelocity Y p) := by
      rw [hvel]
      exact mvfderiv_smul hf (nariaiVelocity_mdifferentiableAt Y p hY)
    ext1 u
    apply (nariaiDerivative_invertible p).injective
    rw [nariaiConnFun_push,hd,hvel]
    simp only [add_apply,smul_apply,smulRight_apply,map_add,map_smul,nariaiConnFun_push,smul_add]
    change f p • mvfderiv I3 (nariaiVelocity Y) p u + (mvfderiv I3 f p) u • nariaiVelocity Y p +
      nariaiAmbientGamma (nariaiParam p) (f p • nariaiVelocity Y p) (nariaiDerivative p u) =
      f p • mvfderiv I3 (nariaiVelocity Y) p u + f p •
        nariaiAmbientGamma (nariaiParam p) (nariaiVelocity Y p) (nariaiDerivative p u) +
      (mvfderiv I3 f p) u • nariaiVelocity Y p
    rw [map_smul,smul_apply]
    abel

def nariaiConnection : CovariantDerivative I3 Euc3 (TangentSpace I3 : M → Type _) where
  toFun := nariaiConnFun
  isCovariantDerivativeOnUniv := nariaiConnFun_covariant

/-- Actual local coordinates of a manifold differential into the global
Euclidean ambient model. -/
theorem nariai_deriv_in_coordinates (F : M → Euc3) (p q : M) :
    inTangentCoordinates I3 I₀ _root_.id F (mfderiv I3 I₀ F) p q =
      (mvfderiv I3 F q).comp ((trivializationAt Euc3 (TangentSpace I3) p).symmL ℝ q) := by
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  rw [TangentBundle.continuousLinearMapAt_model_space]
  rfl

theorem nariaiConnFun_smoothAt (Y : Fld) (p : M)
    (hY : ContMDiffAt I3 I3.tangent ∞ (T% Y) p) :
    ContMDiffAt I3 (I3.prod 𝓘(ℝ,Euc3 →L[ℝ] Euc3)) ∞
      (fun q => TotalSpace.mk' (Euc3 →L[ℝ] Euc3)
        (E := fun r : M => TangentSpace I3 r →L[ℝ] TangentSpace I3 r) q (nariaiConnFun Y q)) p := by
  let F := nariaiParam (L:=L)
  let V := nariaiVelocity Y
  let J := inTangentCoordinates I3 I₀ _root_.id F (mfderiv I3 I₀ F) p
  let K := inTangentCoordinates I3 I₀ _root_.id V (mfderiv I3 I₀ V) p
  have hF : ContMDiff I3 I₀ ∞ F := closedCylinder_param_smooth L
  have hV := nariaiVelocity_smoothAt Y p hY
  have hJ : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞ J p :=
    (hF p).mfderiv_const (m:=∞) (by simp)
  have hK : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞ K p :=
    hV.mfderiv_const (m:=∞) (by simp)
  let t := trivializationAt Euc3 (TangentSpace I3) p
  have htp : p ∈ t.baseSet := mem_baseSet_trivializationAt Euc3 (TangentSpace I3) p
  have hJinv : (J p).IsInvertible := by
    change (inTangentCoordinates I3 I₀ _root_.id F (mfderiv I3 I₀ F) p p).IsInvertible
    rw [nariai_deriv_in_coordinates]
    change ((nariaiDerivative p).comp (t.symmL ℝ p)).IsInvertible
    rw [← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t htp]
    exact (nariaiDerivative_invertible p).comp isInvertible_equiv
  have hI : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞ (fun q => (J q).inverse) p :=
    hJinv.contDiffAt_map_inverse.contMDiffAt.comp p hJ
  have hFp : F p ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (shell_norm_pos (cylinderToShell p)))
  have hΓ : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3 →L[ℝ] Euc3) ∞
      (nariaiAmbientGamma ∘ F) p := by
    have h := nariaiAmbientGamma_smoothOn.contDiffAt
      ((isClosed_singleton (x:=(0:Euc3))).isOpen_compl.mem_nhds hFp)
    exact h.contMDiffAt.comp p (hF p)
  have hG : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞
      (fun q => nariaiAmbientGamma (F q) (V q)) p := hΓ.clm_apply hV
  have hR := hI.clm_comp (hK.add (hG.clm_comp hJ))
  apply (contMDiffAt_hom_bundle (IB:=I3) (IM:=I3) _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  apply hR.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds htp] with q hq
  let A := t.continuousLinearEquivAt ℝ q hq
  have hJq : J q=(nariaiDerivative q).comp A.symm.toContinuousLinearMap := by
    change inTangentCoordinates I3 I₀ _root_.id F (mfderiv I3 I₀ F) p q = _
    rw [nariai_deriv_in_coordinates,Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t hq]
    rfl
  have hKq : K q=(mvfderiv I3 V q).comp A.symm.toContinuousLinearMap := by
    change inTangentCoordinates I3 I₀ _root_.id V (mfderiv I3 I₀ V) p q = _
    rw [nariai_deriv_in_coordinates,Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t hq]
  have hJi : (J q).IsInvertible := by
    rw [hJq]
    exact (nariaiDerivative_invertible q).comp isInvertible_equiv
  change inCoordinates Euc3 (TangentSpace I3) Euc3 (TangentSpace I3) p q p q
    (nariaiConnFun Y q) = _
  rw [inCoordinates_eq hq hq]
  ext1 u
  apply hJi.injective
  change J q (A (nariaiConnFun Y q (A.symm u))) = J q ((J q).inverse
    (K q u + nariaiAmbientGamma (F q) (V q) (J q u)))
  rw [hJi.self_apply_inverse,hJq,hKq]
  simp only [comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  exact nariaiConnFun_push Y q (A.symm u)

theorem nariaiConnection_smooth (U : Set M) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn Euc3 ∞ (nariaiConnection (L:=L)).toFun U := by
  constructor
  intro Y hY p hp
  exact (nariaiConnFun_smoothAt Y p
    ((hY p hp).contMDiffAt (hU.mem_nhds hp))).contMDiffWithinAt

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
