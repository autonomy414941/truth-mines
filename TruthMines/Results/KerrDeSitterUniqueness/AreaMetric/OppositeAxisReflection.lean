module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphFromGeodesic
import Mathlib.Tactic

/-! # Reflection at the opposite axis preserves the genuine geodesic equation

The reversed distance parameter and reflected vertical coordinate
are transformed by one explicit affine isometry of the coordinate
plane. The actual scalar fields, area tensor, and first and second
derivatives are transported together. No second geodesic or
different metric is substituted at the other collapsed endpoint. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def verticalReflect (c:ℝ)(q:Plane):Plane:=(q.1,c-q.2)

def verticalReflectLinear : Plane→L[ℝ] Plane:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] theorem verticalReflectLinear_apply (q:Plane):
    verticalReflectLinear q=(q.1,-q.2):=rfl

theorem verticalReflect_involutive (c:ℝ):Function.Involutive (verticalReflect c):=by
  intro q;ext <;> simp [verticalReflect]

theorem verticalReflect_deriv (c:ℝ)(p:Plane):
    HasFDerivAt (verticalReflect c) verticalReflectLinear p:=by
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_sub c)

theorem verticalReflect_smooth (c:ℝ):ContDiff ℝ ∞ (verticalReflect c):=
  contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

def reflectedAreaFields (c:ℝ)(F:Fields):Fields where
  lapse q:=F.lapse (verticalReflect c q)
  axial q:=F.axial (verticalReflect c q)
  conformal q:=F.conformal (verticalReflect c q)
  twist q:=F.twist (verticalReflect c q)

@[simp] theorem reflectedAreaFields_k (c:ℝ)(F:Fields)(q:Plane):
    (reflectedAreaFields c F).k q=F.k (verticalReflect c q):=rfl

@[simp] theorem reflectedAreaFields_density (c:ℝ)(F:Fields)(q:Plane):
    completionDensity (reflectedAreaFields c F) q=completionDensity F (verticalReflect c q):=rfl

theorem reflected_directional (c:ℝ){k:Plane→ℝ}{q:Plane}(hk:DifferentiableAt ℝ k q)(v:Plane):
    directional v (fun p=>k (verticalReflect c p)) (verticalReflect c q)=
      directional (verticalReflectLinear v) k q := by
  have A:HasFDerivAt k (fderiv ℝ k q) (verticalReflect c (verticalReflect c q)):=by
    rw [verticalReflect_involutive c q];exact hk.hasFDerivAt
  have C:=A.comp (verticalReflect c q) (verticalReflect_deriv c (verticalReflect c q))
  unfold directional
  rw [show (fun p=>k (verticalReflect c p))=k∘verticalReflect c from rfl,C.fderiv,ContinuousLinearMap.comp_apply]

theorem reversed_reflected_geodesic {μ L c:ℝ}{F:Fields}{γ:ℝ→Plane}
    (reg:∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t)
    (kd:∀t∈Ioo 0 L,DifferentiableAt ℝ F.k (γ t))
    (unit:∀t∈Ioo 0 L,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 L,HasDerivAt (deriv γ)
      (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
        (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t):
    let γ':=fun s:ℝ=>verticalReflect c (γ (L-s))
    let F':=reflectedAreaFields c F
    ∀s∈Ioo 0 L,ContDiffAt ℝ ∞ γ' s∧
      deriv γ' s= -verticalReflectLinear (deriv γ (L-s))∧
      areaMetric μ F' (γ' s) (deriv γ' s) (deriv γ' s)=1∧
      HasDerivAt (deriv γ')
        (-(2*directional (deriv γ' s) F'.k (γ' s))•deriv γ' s+
          (μ^2*(deriv γ' s).1^2+(deriv γ' s).2^2)•
          (μ⁻¹^2*orbitD 0 F'.k (γ' s),orbitD 1 F'.k (γ' s))) s := by
  dsimp only
  let γ':=fun s:ℝ=>verticalReflect c (γ (L-s))
  let F':=reflectedAreaFields c F
  have src(s:ℝ)(hs:s∈Ioo 0 L):L-s∈Ioo 0 L:=⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  have rev(s:ℝ):HasDerivAt (fun t:ℝ=>L-t) (-1) s:=by simpa using (hasDerivAt_id s).const_sub L
  have vel(s:ℝ)(hs:s∈Ioo 0 L):
      HasDerivAt γ' (-verticalReflectLinear (deriv γ (L-s))) s:=by
    have D:HasDerivAt (fun t:ℝ=>γ (L-t)) ((-1:ℝ)•deriv γ (L-s)) s:=
      ((reg _ (src s hs)).differentiableAt (by simp)).hasDerivAt.scomp_of_eq s (rev s) (by rfl)
    have A:HasDerivAt (verticalReflect c ∘ fun t=>γ (L-t)) (verticalReflectLinear ((-1:ℝ)•deriv γ (L-s))) s:=
      (verticalReflect_deriv c (γ (L-s))).comp_hasDerivAt s D
    rw [map_smul,neg_one_smul] at A
    exact A
  intro s hs
  let t:=L-s
  let q:=γ t
  let v:=deriv γ t
  have tI:=src s hs
  have cs:ContDiffAt ℝ ∞ γ' s:=
    (verticalReflect_smooth c).contDiffAt.comp s ((reg t tI).comp s (contDiffAt_const.sub contDiffAt_id))
  have vd:deriv γ' s= -verticalReflectLinear v:=(vel s hs).deriv
  have E:areaMetric μ F' (γ' s) (deriv γ' s) (deriv γ' s)=1:=by
    rw [vd]
    change Real.exp (2*F.k (verticalReflect c (verticalReflect c q)))*
      (μ^2*(-verticalReflectLinear v).1*(-verticalReflectLinear v).1+(-verticalReflectLinear v).2*(-verticalReflectLinear v).2)=1
    rw [verticalReflect_involutive c q]
    have H:=unit t tI
    convert H using 1
    unfold areaMetric areaScale
    simp only [verticalReflectLinear_apply,Prod.fst_neg,Prod.snd_neg,neg_neg,q,v]
    ring
  refine ⟨cs,vd,E,?_⟩
  let A:=-(2*directional v F.k q)•v+(μ^2*v.1^2+v.2^2)•
    (μ⁻¹^2*orbitD 0 F.k q,orbitD 1 F.k q)
  have D:HasDerivAt (fun s:ℝ=>deriv γ (L-s)) ((-1:ℝ)•A) s:=
    (acc _ tI).scomp_of_eq s (rev s) (by rfl)
  have V:HasDerivAt (fun s:ℝ=> -verticalReflectLinear (deriv γ (L-s))) (verticalReflectLinear A) s:=by
    have H:=((verticalReflectLinear.hasFDerivAt).comp_hasDerivAt s D).neg
    change HasDerivAt (fun s=> -verticalReflectLinear (deriv γ (L-s))) (-verticalReflectLinear ((-1:ℝ)•A)) s at H
    rw [map_smul,neg_one_smul,neg_neg] at H
    exact H
  have EV:deriv γ'=ᶠ[𝓝 s] fun s=>-verticalReflectLinear (deriv γ (L-s)):=
    (show ∀ᶠ x in 𝓝 s,x∈Ioo 0 L from isOpen_Ioo.mem_nhds hs).mono (fun x hx=>(vel x hx).deriv)
  have H:=V.congr_of_eventuallyEq EV
  rw [vd]
  convert H using 1
  have dir:directional (-verticalReflectLinear v) F'.k (verticalReflect c q)=
      -directional v F.k q:=by
    change directional (-verticalReflectLinear v) (fun p=>F.k (verticalReflect c p)) (verticalReflect c q)=_
    rw [reflected_directional c (kd t tI),map_neg]
    unfold directional
    rw [map_neg,show verticalReflectLinear (verticalReflectLinear v)=v by simp [verticalReflectLinear_apply]]
  have xdir:orbitD 0 F'.k (verticalReflect c q)=orbitD 0 F.k q:=by
    change directional (planarBasis 0) (fun p=>F.k (verticalReflect c p)) (verticalReflect c q)=_
    rw [reflected_directional c (kd t tI),show verticalReflectLinear (planarBasis 0)=planarBasis 0 by ext <;> simp [planarBasis]]
    rfl
  have ydir:orbitD 1 F'.k (verticalReflect c q)= -orbitD 1 F.k q:=by
    change directional (planarBasis 1) (fun p=>F.k (verticalReflect c p)) (verticalReflect c q)=_
    rw [reflected_directional c (kd t tI)]
    rw [show verticalReflectLinear (planarBasis 1)= -planarBasis 1 by ext <;> simp [planarBasis]]
    change directional (-planarBasis 1) F.k q=_
    unfold directional
    rw [map_neg]
  change -(2*directional (-verticalReflectLinear v) F'.k (verticalReflect c q))•(-verticalReflectLinear v)+
    (μ^2*(-verticalReflectLinear v).1^2+(-verticalReflectLinear v).2^2)•
    (μ⁻¹^2*orbitD 0 F'.k (verticalReflect c q),orbitD 1 F'.k (verticalReflect c q))=verticalReflectLinear A
  rw [dir,xdir,ydir]
  dsimp [A]
  ext <;> simp [verticalReflectLinear_apply,smul_eq_mul] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
