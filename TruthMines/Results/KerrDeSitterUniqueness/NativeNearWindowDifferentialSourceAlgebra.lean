/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearWindowKineticSource
import Mathlib.Tactic

/-! Exact first-derivative source algebra in native orbit and
packed coordinates. Scaling the density by its fixed positive
center does not change the drift or divided-normal term. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem conformalDot_one_literal (f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot 1 f g p=orbD 0 f p*orbD 0 g p+orbD 1 f p*orbD 1 g p:=by
  simp [conformalDot,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]

theorem unitWindowJetDot_packed {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(x:E₂):
    unitWindowJetDot (f∘euclideanPlane) (g∘euclideanPlane) x=conformalDot 1 f g (euclideanPlane x):=by
  unfold unitWindowJetDot
  rw [Fin.sum_univ_two,plane_partial (fs.differentiable (by simp) _) 0,
    plane_partial (gs.differentiable (by simp) _) 0,plane_partial (fs.differentiable (by simp) _) 1,
    plane_partial (gs.differentiable (by simp) _) 1,conformalDot_one_literal]

def windowOrbitAxialSource (q v Q T hq:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  -Q p/2-2*T p-conformalDot 1 q v p/q p-hq p/q p

theorem windowOrbitAxialSource_packed {q v Q T hq:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v):
    windowOrbitAxialSource q v Q T hq∘euclideanPlane=
      unitWindowRegularLogSource false (q∘euclideanPlane) (v∘euclideanPlane)
        (Q∘euclideanPlane) (T∘euclideanPlane) (hq∘euclideanPlane):=by
  funext x
  unfold windowOrbitAxialSource unitWindowRegularLogSource
  rw [unitWindowJetDot_packed qs vs]
  simp only [Function.comp_apply,Bool.false_eq_true,ite_false]
  ring

theorem windowOrbitFourthSource_packed {q v z hq hv:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(zs:ContDiff ℝ ∞ z):
    regularFourthTwistSource q v z hq hv∘euclideanPlane=
      unitWindowFourthTwistSource (q∘euclideanPlane) (v∘euclideanPlane) (z∘euclideanPlane)
        (hq∘euclideanPlane) (hv∘euclideanPlane):=by
  funext x
  unfold regularFourthTwistSource unitWindowFourthTwistSource
  rw [unitWindowJetDot_packed qs zs,unitWindowJetDot_packed vs zs]
  rfl

theorem normalizedOrbitDensity_orbD {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (i:Fin 2)(p:OrbitPlane):
    orbD i (normalizedOrbitDensity q) p=orbD i q p/q (0,0):=by
  rw [show normalizedOrbitDensity q=(fun p=>(q (0,0))⁻¹*q p) from by
    funext p;unfold normalizedOrbitDensity;rw [div_eq_mul_inv,mul_comm]]
  rw [orbD_mul contDiff_const qs]
  simp [orbD,div_eq_mul_inv,mul_comm]

theorem normalizedOrbitDensity_quotient {q g:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (i:Fin 2)(hg:∀p,orbD i q p=(if i=0 then p.1 else p.2)*g p):
    ∀p,orbD i (normalizedOrbitDensity q) p=(if i=0 then p.1 else p.2)*(g p/q (0,0)):=by
  intro p
  rw [normalizedOrbitDensity_orbD qs,hg,mul_div_assoc]

theorem windowOrbitAxialSource_normalized {q v Q T hq:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (h0:q (0,0)≠0){p:OrbitPlane}(hp:q p≠0):
    windowOrbitAxialSource (normalizedOrbitDensity q) v Q T (fun p=>hq p/q (0,0)) p=
      windowOrbitAxialSource q v Q T hq p:=by
  unfold windowOrbitAxialSource
  rw [conformalDot_one_literal,conformalDot_one_literal,normalizedOrbitDensity_orbD qs,
    normalizedOrbitDensity_orbD qs]
  unfold normalizedOrbitDensity
  field_simp

theorem windowOrbitFourthSource_normalized {q v z hq hv:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (h0:q (0,0)≠0){p:OrbitPlane}(hp:q p≠0):
    regularFourthTwistSource (normalizedOrbitDensity q) v z (fun p=>hq p/q (0,0)) hv p=
      regularFourthTwistSource q v z hq hv p:=by
  unfold regularFourthTwistSource
  rw [conformalDot_one_literal (normalizedOrbitDensity q) z,conformalDot_one_literal q z,
    normalizedOrbitDensity_orbD qs,normalizedOrbitDensity_orbD qs]
  unfold normalizedOrbitDensity
  field_simp

private theorem windowDot_evenX {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)
    (fe:∀x y,f (-x,y)=f (x,y))(ge:∀x y,g (-x,y)=g (x,y))(x y:ℝ):
    conformalDot 1 f g (-x,y)=conformalDot 1 f g (x,y):=by
  have hF0:orbD 0 f (-x,y)= -orbD 0 f (x,y):=by
    simpa using orbD_signX fs 1 (fun x y=>by rw [fe,one_mul]) 0 x y
  have hF1:orbD 1 f (-x,y)=orbD 1 f (x,y):=by
    simpa using orbD_signX fs 1 (fun x y=>by rw [fe,one_mul]) 1 x y
  have hG0:orbD 0 g (-x,y)= -orbD 0 g (x,y):=by
    simpa using orbD_signX gs 1 (fun x y=>by rw [ge,one_mul]) 0 x y
  have hG1:orbD 1 g (-x,y)=orbD 1 g (x,y):=by
    simpa using orbD_signX gs 1 (fun x y=>by rw [ge,one_mul]) 1 x y
  rw [conformalDot_one_literal,conformalDot_one_literal,hF0,hF1,hG0,hG1,neg_mul_neg]

private theorem windowDot_evenY {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)
    (fe:∀x y,f (x,-y)=f (x,y))(ge:∀x y,g (x,-y)=g (x,y))(x y:ℝ):
    conformalDot 1 f g (x,-y)=conformalDot 1 f g (x,y):=by
  have hF0:orbD 0 f (x,-y)=orbD 0 f (x,y):=by
    simpa using orbD_signY fs 1 (fun x y=>by rw [fe,one_mul]) 0 x y
  have hF1:orbD 1 f (x,-y)= -orbD 1 f (x,y):=by
    simpa using orbD_signY fs 1 (fun x y=>by rw [fe,one_mul]) 1 x y
  have hG0:orbD 0 g (x,-y)=orbD 0 g (x,y):=by
    simpa using orbD_signY gs 1 (fun x y=>by rw [ge,one_mul]) 0 x y
  have hG1:orbD 1 g (x,-y)= -orbD 1 g (x,y):=by
    simpa using orbD_signY gs 1 (fun x y=>by rw [ge,one_mul]) 1 x y
  rw [conformalDot_one_literal,conformalDot_one_literal,hF0,hF1,hG0,hG1,neg_mul_neg]

theorem windowOrbitAxialSource_evenX {q v Q T hq:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)
    (qe:∀x y,q (-x,y)=q (x,y))(ve:∀x y,v (-x,y)=v (x,y))
    (Qe:∀x y,Q (-x,y)=Q (x,y))(Te:∀x y,T (-x,y)=T (x,y))(he:∀x y,hq (-x,y)=hq (x,y)):
    ∀x y,windowOrbitAxialSource q v Q T hq (-x,y)=windowOrbitAxialSource q v Q T hq (x,y):=by
  intro x y
  unfold windowOrbitAxialSource
  rw [windowDot_evenX qs vs qe ve,qe,Qe,Te,he]

theorem windowOrbitAxialSource_evenY {q v Q T hq:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)
    (qe:∀x y,q (x,-y)=q (x,y))(ve:∀x y,v (x,-y)=v (x,y))
    (Qe:∀x y,Q (x,-y)=Q (x,y))(Te:∀x y,T (x,-y)=T (x,y))(he:∀x y,hq (x,-y)=hq (x,y)):
    ∀x y,windowOrbitAxialSource q v Q T hq (x,-y)=windowOrbitAxialSource q v Q T hq (x,y):=by
  intro x y
  unfold windowOrbitAxialSource
  rw [windowDot_evenY qs vs qe ve,qe,Qe,Te,he]

theorem windowOrbitFourthSource_evenX {q v z hq hv:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(zs:ContDiff ℝ ∞ z)
    (qe:∀x y,q (-x,y)=q (x,y))(ve:∀x y,v (-x,y)=v (x,y))(ze:∀x y,z (-x,y)=z (x,y))
    (hqe:∀x y,hq (-x,y)=hq (x,y))(hve:∀x y,hv (-x,y)=hv (x,y)):
    ∀x y,regularFourthTwistSource q v z hq hv (-x,y)=regularFourthTwistSource q v z hq hv (x,y):=by
  intro x y
  unfold regularFourthTwistSource
  rw [windowDot_evenX qs zs qe ze,windowDot_evenX vs zs ve ze,qe,ze,hqe,hve]

theorem windowOrbitFourthSource_evenY {q v z hq hv:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(zs:ContDiff ℝ ∞ z)
    (qe:∀x y,q (x,-y)=q (x,y))(ve:∀x y,v (x,-y)=v (x,y))(ze:∀x y,z (x,-y)=z (x,y))
    (hqe:∀x y,hq (x,-y)=hq (x,y))(hve:∀x y,hv (x,-y)=hv (x,y)):
    ∀x y,regularFourthTwistSource q v z hq hv (x,-y)=regularFourthTwistSource q v z hq hv (x,y):=by
  intro x y
  unfold regularFourthTwistSource
  rw [windowDot_evenY qs zs qe ze,windowDot_evenY vs zs ve ze,qe,ze,hqe,hve]

/-- A true smooth divided derivative is unique even on its axis,
by continuity from the actual nonzero normal coordinate. -/
theorem orbitNormalQuotient_unique (i:Fin 2){f g h:OrbitPlane→ℝ}
    (gc:Continuous g)(hc:Continuous h)
    (hg:∀p,orbD i f p=(if i=0 then p.1 else p.2)*g p)
    (hh:∀p,orbD i f p=(if i=0 then p.1 else p.2)*h p):g=h:=by
  have hEq(p:OrbitPlane)(hp:(if i=0 then p.1 else p.2)≠0):g p=h p:=by
    exact mul_left_cancel₀ hp ((hg p).symm.trans (hh p))
  have hclosed:IsClosed {p:OrbitPlane|g p=h p}:=isClosed_eq gc hc
  funext p
  by_cases hp:(if i=0 then p.1 else p.2)=0
  · have hi:i=0∨i=1:=by omega
    rcases hi with rfl|rfl
    · have hsub:Ioi (0:ℝ)×ˢ(univ:Set ℝ)⊆{p|g p=h p}:=by
        intro p hp
        exact hEq p (by simpa using hp.1.ne')
      have H:=closure_minimal hsub hclosed
      rw [closure_prod_eq,closure_Ioi,closure_univ] at H
      exact H ⟨by simp [show p.1=0 from hp],mem_univ _⟩
    · have h10:(1:Fin 2)≠0:=by decide
      have hsub:(univ:Set ℝ)×ˢIoi (0:ℝ)⊆{p|g p=h p}:=by
        intro p hp
        exact hEq p (by simpa [h10] using hp.2.ne')
      have H:=closure_minimal hsub hclosed
      rw [closure_prod_eq,closure_univ,closure_Ioi] at H
      exact H ⟨mem_univ _,by simp [show p.2=0 by simpa [h10] using hp]⟩
  · exact hEq p hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
