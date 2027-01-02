/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianTranslationDirect
import Mathlib.Tactic

/-! # Exact conversion to the covariant bulk system

The differentiated scalar target equations are rearranged in the
orthonormal target frame. The curvature `-4` terms and the two
cosmological terms are retained exactly, with the radius-variation
current `R` supplying the remaining source. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)(A:TargetBackground)

private theorem weighted_sum_scale (i:Fin 2)(c:ℝ)
    {ρ f g h:OrbitPlane→ℝ}{z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ ρ z)(fs:ContDiffAt ℝ ∞ f z)
    (gs:ContDiffAt ℝ ∞ g z)(hs:ContDiffAt ℝ ∞ h z):
    d μ i (fun q=>ρ q*(h q+c*f q*g q)) z=
      d μ i (fun q=>ρ q*h q) z+
      c*(d μ i (fun q=>ρ q*f q) z*g z+ρ z*f z*d μ i g z):=by
  have E:(fun q=>ρ q*(h q+c*f q*g q))=
      fun q=>ρ q*h q+c*((ρ q*f q)*g q):=by funext q;ring
  rw [E,d_sumTwo μ i ((ρs.mul hs).differentiableAt (by simp))
    ((contDiffAt_const.mul ((ρs.mul fs).mul gs)).differentiableAt (by simp)),
    d_scale μ i c (((ρs.mul fs).mul gs).differentiableAt (by simp)),
    d_product μ i ((ρs.mul fs).differentiableAt (by simp)) (gs.differentiableAt (by simp))]

private theorem radius_product_decompose (i:Fin 2){ρ v f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hρ:ρ z≠0)(ρd:DifferentiableAt ℝ ρ z)(vd:DifferentiableAt ℝ v z)
    (fd:DifferentiableAt ℝ f z):
    d μ i (fun q=>v q*f q) z=v z/ρ z*d μ i (fun q=>ρ q*f q) z+
      (d μ i v z-v z/ρ z*d μ i ρ z)*f z:=by
  rw [d_product μ i vd fd,d_product μ i ρd fd]
  field_simp [hρ]
  ring

variable {P Z s v:OrbitPlane→ℝ}
variable {z:OrbitPlane}

private theorem covariantComponent1 (i:Fin 2)
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (Ps:ContDiffAt ℝ ∞ P z)(Zs:ContDiffAt ℝ ∞ Z z):
    let F:=variationFields A P Z s v
    d μ i (fun q=>F.ρ q*C1 μ F i q) z+
      2*B μ F i z*(F.ρ z*C2 μ F i z)-4*F.ρ z*B μ F i z*W μ F i z =
      d μ i (fun q=>A.ρ q*d μ i P q) z+
      4*A.ρ z*targetB μ A i z*BVariation μ A P Z i z+
      2*Z z*(d μ i (fun q=>A.ρ q*targetB μ A i q) z-
        2*A.ρ z*d μ i A.p z*targetB μ A i z):=by
  dsimp [variationFields,C1,C2,W,B,BVariation]
  have H:=weighted_sum_scale μ i 2 ρs (targetB_smoothAt μ A i ps Ys)
    Zs (d_smoothAt μ i Ps)
  change d μ i (fun q=>A.ρ q*(d μ i P q+2*targetB μ A i q*Z q)) z+_ -_=_
  rw [H]
  unfold targetB
  ring

private theorem covariantComponent2 (i:Fin 2)
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (Ps:ContDiffAt ℝ ∞ P z)(Zs:ContDiffAt ℝ ∞ Z z):
    let F:=variationFields A P Z s v
    d μ i (fun q=>F.ρ q*C2 μ F i q) z-
      2*B μ F i z*(F.ρ z*C1 μ F i z)+4*F.ρ z*d μ i A.p z*W μ F i z =
      d μ i (fun q=>A.ρ q*BVariation μ A P Z i q) z-
      2*A.ρ z*targetB μ A i z*d μ i P z-
      2*A.ρ z*d μ i A.p z*BVariation μ A P Z i z-
      2*Z z*(d μ i (fun q=>A.ρ q*d μ i A.p q) z+2*A.ρ z*(targetB μ A i z)^2):=by
  let F:=variationFields A P Z s v
  let c:=C2 μ F i
  have Bs:=targetB_smoothAt μ A i ps Ys
  have cs:ContDiffAt ℝ ∞ c z:=(d_smoothAt μ i Zs).sub ((contDiffAt_const.mul Bs).mul Ps)
  have E:(fun q=>A.ρ q*BVariation μ A P Z i q)=fun q=>A.ρ q*(c q+2*d μ i A.p q*Z q):=by
    funext q
    dsimp [c,C2,F,variationFields,BVariation,B,targetB]
    ring
  dsimp only
  rw [E,weighted_sum_scale μ i 2 ρs (d_smoothAt μ i ps) Zs cs]
  dsimp [F,c,variationFields,B,C1,C2,W,BVariation,targetB]
  ring

private theorem targetFluxComponent (i:Fin 2)
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (Ps:ContDiffAt ℝ ∞ P z)(Zs:ContDiffAt ℝ ∞ Z z):
    let F:=variationFields A P Z s v
    d μ i (fun q=>F.ρ q*T μ F i q) z=
      A.ρ z*(d μ i A.p z*d μ i P z+targetB μ A i z*BVariation μ A P Z i z)+
      P z*(d μ i (fun q=>A.ρ q*d μ i A.p q) z+2*A.ρ z*(targetB μ A i z)^2)+
      Z z*(d μ i (fun q=>A.ρ q*targetB μ A i q) z-2*A.ρ z*d μ i A.p z*targetB μ A i z):=by
  let F:=variationFields A P Z s v
  have E:(fun q=>F.ρ q*T μ F i q)=fun q=>A.ρ q*(d μ i A.p q*P q+1*targetB μ A i q*Z q):=by
    funext q
    dsimp [F,variationFields,T,B,targetB]
    ring
  dsimp only
  rw [E,weighted_sum_scale μ i 1 ρs (targetB_smoothAt μ A i ps Ys)
    Zs ((d_smoothAt μ i ps).mul Ps)]
  have E2:(fun q=>A.ρ q*(d μ i A.p q*P q))=
      fun q=>(A.ρ q*d μ i A.p q)*P q:=by funext;ring
  rw [E2,d_product μ i ((ρs.mul (d_smoothAt μ i ps)).differentiableAt (by simp))
    (Ps.differentiableAt (by simp))]
  unfold BVariation
  ring

/-- The exact scalar linearization implies every component in the
covariant divergence-square identity. No sign or modulus terms have
been discarded. -/
theorem direct_to_covariant {z:OrbitPlane}
    (ρ0:0<A.ρ z)(ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    {P Z s v:OrbitPlane→ℝ}(Ps:ContDiffAt ℝ ∞ P z)(Zs:ContDiffAt ℝ ∞ Z z)
    (vs:ContDiffAt ℝ ∞ v z)
    (hbase:TargetEquationsAt μ A z)(h:DirectEquationsAt μ A P Z s v z):
    EquationsAt μ (variationFields A P Z s v) z:=by
  let F:=variationFields A P Z s v
  let B':=targetB μ A
  let DB:=BVariation μ A P Z
  let L:=targetPotential A
  have rd:=ρs.differentiableAt (by simp)
  have vd:=vs.differentiableAt (by simp)
  have Bs(i:Fin 2):ContDiffAt ℝ ∞ (B' i) z:=targetB_smoothAt μ A i ps Ys
  have piS(i:Fin 2):ContDiffAt ℝ ∞ (d μ i A.p) z:=d_smoothAt μ i ps
  have DBs(i:Fin 2):ContDiffAt ℝ ∞ (DB i) z:=
    ((d_smoothAt μ i Zs).add ((contDiffAt_const.mul (piS i)).mul Zs)).sub
      ((contDiffAt_const.mul (Bs i)).mul Ps)
  have decompP(i:Fin 2):
      d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) z =
        v z/A.ρ z*d μ i (fun q=>A.ρ q*d μ i A.p q) z+
        R μ F i z*d μ i A.p z+
        d μ i (fun q=>A.ρ q*d μ i P q) z:=by
    have pD:=(piS i).differentiableAt (by simp)
    have dvp:DifferentiableAt ℝ (fun q=>v q*d μ i A.p q) z:=vd.mul pD
    have dp:DifferentiableAt ℝ (fun q=>A.ρ q*d μ i P q) z:=(ρs.mul (d_smoothAt μ i Ps)).differentiableAt (by simp)
    rw [d_sumTwo μ i dvp dp,radius_product_decompose μ i ρ0.ne' rd vd pD]
    rfl
  have decompB(i:Fin 2):
      d μ i (fun q=>v q*B' i q+A.ρ q*DB i q) z =
        v z/A.ρ z*d μ i (fun q=>A.ρ q*B' i q) z+
        R μ F i z*B' i z+d μ i (fun q=>A.ρ q*DB i q) z:=by
    have bD:=(Bs i).differentiableAt (by simp)
    have dvb:DifferentiableAt ℝ (fun q=>v q*B' i q) z:=vd.mul bD
    have drb:DifferentiableAt ℝ (fun q=>A.ρ q*DB i q) z:=(ρs.mul (DBs i)).differentiableAt (by simp)
    rw [d_sumTwo μ i dvb drb,radius_product_decompose μ i ρ0.ne' rd vd bD]
    rfl
  have hP:=h.2.1
  have hpBase:=hbase.2.1
  have hbBase:=hbase.2.2.1
  have hB:=h.2.2.1
  have A1:=covariantComponent1 μ A (P:=P) (Z:=Z) (s:=s) (v:=v) 0 ρs ps Ys Ps Zs
  have A2:=covariantComponent1 μ A (P:=P) (Z:=Z) (s:=s) (v:=v) 1 ρs ps Ys Ps Zs
  have B1:=covariantComponent2 μ A (P:=P) (Z:=Z) (s:=s) (v:=v) 0 ρs ps Ys Ps Zs
  have B2:=covariantComponent2 μ A (P:=P) (Z:=Z) (s:=s) (v:=v) 1 ρs ps Ys Ps Zs
  have T1:=targetFluxComponent μ A (P:=P) (Z:=Z) (s:=s) (v:=v) 0 ρs ps Ys Ps Zs
  have T2:=targetFluxComponent μ A (P:=P) (Z:=Z) (s:=s) (v:=v) 1 ρs ps Ys Ps Zs
  have Dp:
      (∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) z)=
        v z/A.ρ z*targetDivergence μ A z+(∑i,R μ F i z*d μ i A.p z)+
        ∑i,d μ i (fun q=>A.ρ q*d μ i P q) z:=by
    simp only [Fin.sum_univ_two,decompP,targetDivergence]
    ring
  have Db:
      (∑i,d μ i (fun q=>v q*B' i q+A.ρ q*DB i q) z)=
        v z/A.ρ z*(∑i,d μ i (fun q=>A.ρ q*B' i q) z)+(∑i,R μ F i z*B' i z)+
        ∑i,d μ i (fun q=>A.ρ q*DB i q) z:=by
    simp only [Fin.sum_univ_two,decompB]
    ring
  rw [Dp,hpBase] at hP
  have rhsP:v z/A.ρ z*(-A.ρ z*(2*(∑i,(B' i z)^2)+L z)) =
      -v z*(2*(∑i,(B' i z)^2)+L z):=by field_simp [ρ0.ne']
  rw [rhsP] at hP
  rw [Db,hbBase] at hB
  have rhsB:v z/A.ρ z*(2*A.ρ z*(∑i,d μ i A.p z*B' i z))=
        2*v z*(∑i,d μ i A.p z*B' i z):=by field_simp [ρ0.ne']
  rw [rhsB] at hB
  have hpB:=congrArg (fun t:ℝ=>2*Z z*t) hbBase
  have hpP:=congrArg (fun t:ℝ=>2*Z z*t) hpBase
  have hTP:=congrArg (fun t:ℝ=>P z*t) hpBase
  have hTZ:=congrArg (fun t:ℝ=>Z z*t) hbBase
  have hQ:=h.2.2.2
  change EquationsAt μ F z
  unfold EquationsAt
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Fin.sum_univ_two] at hP hpB ⊢
    dsimp only [F,variationFields,B',DB,L] at A1 A2 hP hpB ⊢
    nlinarith only [hP,A1,A2,hpB]
  · simp only [Fin.sum_univ_two,targetDivergence] at hB hpP ⊢
    dsimp only [F,variationFields,B',DB,L] at B1 B2 hB hpP ⊢
    change _=2*targetPotential A z*A.ρ z*Z z-
      (R μ (variationFields A P Z s v) 0 z*targetB μ A 0 z+R μ (variationFields A P Z s v) 1 z*targetB μ A 1 z)
    dsimp only [variationFields]
    nlinarith only [hB,B1,B2,hpP]
  · unfold divergence
    have hQA:=congrArg (fun t:ℝ=>A.ρ z*t) (show
        laplacian μ s z+2*(∑i:Fin 2,(d μ i A.p z*d μ i P z+B' i z*DB i z))+
          2*L z*(s z-P z)=0 from hQ)
    simp only [Fin.sum_univ_two,targetDivergence] at hQA hTP hTZ ⊢
    dsimp only [F,variationFields,B',DB,L] at T1 T2 hQA hTP hTZ ⊢
    nlinarith only [T1,T2,hQA,hTP,hTZ]
  · have H:=h.1
    dsimp only [F,variationFields]
    linarith only [H]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
