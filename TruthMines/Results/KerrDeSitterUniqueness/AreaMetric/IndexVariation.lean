module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GeodesicRadius
import Mathlib.Tactic

/-! # Second derivative of the genuine area energy along affine endpoint variations

The velocity variation is independent of the parameter at a fixed geodesic time.
Its quadratic contribution is computed with the actual horizontal metric at the
unvaried point, while its conformal scale is evaluated at the varied point. -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

private def normalizedEnergy (h : ℝ→ℝ) (P Q u : ℝ) :=
  Real.exp (2*(h u-h 0))*(1+2*P*u+Q*u^2)

private theorem twoJet {h h' : ℝ→ℝ} {c P Q : ℝ}
    (dh : ∀ᶠ t in 𝓝 0, HasDerivAt h (h' t) t) (ddh : HasDerivAt h' c 0) :
    deriv (normalizedEnergy h P Q) 0=2*h' 0+2*P ∧
    deriv (deriv (normalizedEnergy h P Q)) 0=2*c+4*(h' 0)^2+8*(h' 0)*P+2*Q := by
  let E:=fun t=>Real.exp (2*(h t-h 0))
  let V:=fun t:ℝ=>1+2*P*t+Q*t^2
  let dV:=fun t:ℝ=>2*P+2*Q*t
  have D (t:ℝ) (dt:HasDerivAt h (h' t) t) : HasDerivAt E (2*h' t*E t) t := by
    convert (((dt.sub_const (h 0)).const_mul 2).exp) using 1
    dsimp [E]; ring
  have B (t:ℝ) : HasDerivAt V (dV t) t := by
    have v:=(((hasDerivAt_id t).const_mul (2*P)).const_add 1).add ((hasDerivAt_pow 2 t).const_mul Q)
    convert v using 1 <;> first | rfl | dsimp [V,dV]; norm_num; ring
  have E0:E 0=1 := by simp [E]
  have V0:V 0=1 := by simp [V]
  have q0:dV 0=2*P := by simp [dV]
  have Z:=D 0 dh.self_of_nhds
  have f (t:ℝ) (dt:HasDerivAt h (h' t) t) :
      deriv (normalizedEnergy h P Q) t=2*h' t*E t*V t+E t*dV t := by
    exact ((D t dt).mul (B t)).deriv
  constructor
  · rw [f 0 dh.self_of_nhds,E0,V0,q0];ring
  · have eq:deriv (normalizedEnergy h P Q)=ᶠ[𝓝 0] (fun t=>2*h' t*E t*V t+E t*dV t) :=
      dh.mono fun t dt=>f t dt
    have dB : HasDerivAt dV (2*Q) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).const_mul (2*Q)).const_add (2*P)) using 1 <;> simp [dV]
    have v:=((((ddh.const_mul 2).mul Z).mul (B 0)).add (Z.mul dB))
    change HasDerivAt (fun t=>2*h' t*E t*V t+E t*dV t) _ 0 at v
    rw [eq.deriv_eq, v.deriv]
    simp only [Pi.mul_apply,E0,V0,q0];ring

/-- Fix a time of the reference unit-speed curve and move its position
and velocity affinely. This evaluation uses the metric at the *moving*
position, so its scalar second derivative includes the gradient of the
conformal factor and is not just the flat kinetic index form. -/
def affineAreaEnergy (μ : ℝ) (F : Fields) (q T V W : OrbitPlane) (u : ℝ) :=
  areaMetric μ F (q+u•V) (T+u•W) (T+u•W)

theorem affineAreaEnergy_derivatives {μ : ℝ} {F : Fields} {q T V W : OrbitPlane}
    (unit : areaMetric μ F q T T=1) {p : ℝ→ℝ} {c : ℝ}
    (first : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s:ℝ=>F.k (q+s•V)) (p t) t)
    (second : HasDerivAt p c 0) :
    deriv (affineAreaEnergy μ F q T V W) 0=2*p 0+2*areaMetric μ F q T W ∧
    deriv (deriv (affineAreaEnergy μ F q T V W)) 0=
      2*c+4*(p 0)^2+8*p 0*areaMetric μ F q T W+2*areaMetric μ F q W W := by
  let h:=fun t:ℝ=>F.k (q+t•V)
  have eq:affineAreaEnergy μ F q T V W=
      normalizedEnergy h (areaMetric μ F q T W) (areaMetric μ F q W W) := by
    funext t
    change _=Real.exp (2*(F.k (q+t•V)-h 0))*_
    rw [show h 0=F.k q by simp [h],mul_sub,Real.exp_sub,←unit]
    unfold affineAreaEnergy areaMetric areaScale
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp [(Real.exp_pos (2*F.k q)).ne'];ring
  rw [eq]
  exact twoJet first second

open TruthMines.Core.Geometry.Lorentzian.Ernst

private theorem affineLineDeriv (q V : OrbitPlane) (t : ℝ) :
    HasDerivAt (fun s:ℝ=>q+s•V) V t := by
  simpa using ((hasDerivAt_id t).smul_const V).const_add q

/-- Intrinsic first and second variation at a regular point, requiring only
two actual derivatives of the native conformal factor. -/
theorem affineAreaEnergy_jet {μ : ℝ} {F : Fields} {q T V W : OrbitPlane}
    (unit : areaMetric μ F q T T=1) (reg : ContDiffAt ℝ 2 F.k q) :
    deriv (affineAreaEnergy μ F q T V W) 0=
        2*directional V F.k q+2*areaMetric μ F q T W ∧
    deriv (deriv (affineAreaEnergy μ F q T V W)) 0=
      2*directional V (directional V F.k) q+4*(directional V F.k q)^2+
      8*directional V F.k q*areaMetric μ F q T W+2*areaMetric μ F q W W := by
  let c:=fun t:ℝ=>q+t•V
  have c0:c 0=q := by simp [c]
  have dc:Tendsto c (𝓝 0) (𝓝 q) := c0 ▸ (affineLineDeriv q V 0).continuousAt.tendsto
  have d1:∀ᶠ t in 𝓝 0, HasDerivAt (fun s=>F.k (c s)) (directional V F.k (c t)) t := by
    filter_upwards [dc.eventually (reg.eventually (by norm_num))] with t ht
    exact HasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasFDerivAt (affineLineDeriv q V t)
  have K : ContDiffAt ℝ 1 (directional V F.k) (c 0) := c0.symm ▸ directional_contDiffAt (n:=1) V reg
  have d2:= HasFDerivAt.comp_hasDerivAt 0 (K.differentiableAt (by norm_num)).hasFDerivAt (affineLineDeriv q V 0)
  have fromJets:= affineAreaEnergy_derivatives unit (W:=W) d1 d2
  simpa only [c0,directional] using fromJets

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
