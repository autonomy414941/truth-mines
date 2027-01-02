/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroHolderChart
import Mathlib.Tactic

/-! The actual fixed-spin normalized chart of a spacetime is the
same as that of its equivariantly isometric model when the model
profiles have the equatorial symmetry. Both polar orientations
are handled with the genuine twist pseudoscalar sign. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision

namespace TruthMines.Results.KerrDeSitterUniqueness.Transition

private theorem reflected_eq_of_closed {f g:OrbitPlane→ℝ}
    (hf:IsReflectedEven2D f)(hg:IsReflectedEven2D g)(h:EqOn f g closedOrbitRect2):f=g:=by
  let d:=fun p=>f p-g p
  have hd:IsReflectedEven2D d:=by
    intro x y
    obtain ⟨a,b,c,e⟩:=hf x y
    obtain ⟨a',b',c',e'⟩:=hg x y
    simp only [d,a,b,c,e,a',b',c',e',and_self]
  funext p
  obtain ⟨x,hx,ex⟩:=reflected_fold (f:=fun x=>d (x,p.2))
    (fun x=>(hd x p.2).1) (fun x=>(hd x p.2).2.1) p.1
  obtain ⟨y,hy,ey⟩:=reflected_fold (f:=fun y=>d (x,y))
    (fun y=>(hd x y).2.2.1) (fun y=>(hd x y).2.2.2) p.2
  have H:d p=d (x,y):=ex.symm.trans ey.symm
  change f p-g p=f (x,y)-g (x,y) at H
  have he:f (x,y)=g (x,y):=h (show (x,y)∈closedOrbitRect2 from ⟨hx,hy⟩)
  rw [he,sub_self] at H
  exact sub_eq_zero.mp H

/-- Equatorial model symmetry removes the last polar-reflection
ambiguity: r,a,b are even and W is odd about y=π/2. -/
theorem meanZeroHolderChart_eq_of_transition {S R:Space}{I:Between S R}(E:Extension I)
    (T:GlobalTwist S)(Q:GlobalTwist R)(hJ:T.J=Q.J)(hJne:T.J≠0)
    (hr:∀x y,(nativeRegularFields R Q).r (x,Real.pi-y)=(nativeRegularFields R Q).r (x,y))
    (ha:∀x y,(nativeRegularFields R Q).a (x,Real.pi-y)=(nativeRegularFields R Q).a (x,y))
    (hb:∀x y,(nativeRegularFields R Q).b (x,Real.pi-y)=(nativeRegularFields R Q).b (x,y))
    (hW:∀x y,(nativeRegularFields R Q).W (x,Real.pi-y)= -(nativeRegularFields R Q).W (x,y)):
    TimeScale.meanZeroHolderChart S T=TimeScale.meanZeroHolderChart R Q:=by
  let F:=nativeRegularFields S T
  let G:=nativeRegularFields R Q
  have hE(p:OrbitPlane):affineMap E p=(p.1,p.2) ∨ affineMap E p=(p.1,Real.pi-p.2):=by
    rw [fixedSpin_affineMap E T Q hJ hJne]
    rcases polar_transition_cases E with ⟨hy,hy0⟩|⟨hy,hy0⟩
    · left; simp [hy,hy0]
    · right; simp [hy,hy0,sub_eq_add_neg]
  have hG_r(p:OrbitPlane):G.r (affineMap E p)=G.r p:=by
    rcases hE p with e|e
    · rw [e]
    · rw [e];exact hr p.1 p.2
  have hG_a(p:OrbitPlane):G.a (affineMap E p)=G.a p:=by
    rcases hE p with e|e
    · rw [e]
    · rw [e];exact ha p.1 p.2
  have hG_b(p:OrbitPlane):G.b (affineMap E p)=G.b p:=by
    rcases hE p with e|e
    · rw [e]
    · rw [e];exact hb p.1 p.2
  have hG_W(p:OrbitPlane):sy E*G.W (affineMap E p)=G.W p:=by
    rw [fixedSpin_affineMap E T Q hJ hJne]
    rcases polar_transition_cases E with ⟨hy,hy0⟩|⟨hy,hy0⟩
    · simp [hy,hy0]
    · simp only [hy,hy0,neg_one_mul,←sub_eq_add_neg]
      have hh:G.W (p.1,Real.pi-p.2)= -G.W p:=hW p.1 p.2
      rw [hh,neg_neg]
  have hrS(p:OrbitPlane)(hp:p∈closedOrbitRect2):F.r p=G.r p+Real.log I.s:=by
    have H:=fixedSpin_regular_r E T Q hJ hJne hp
    change F.r p=G.r (affineMap E p)+Real.log I.s at H
    rwa [hG_r] at H
  have haS(p:OrbitPlane)(hp:p∈closedOrbitRect2):F.a p=G.a p:=by
    have H:=transition_regular_a E T Q hp
    change F.a p=G.a (affineMap E p) at H
    rwa [hG_a] at H
  have hbS(p:OrbitPlane)(hp:p∈closedOrbitRect2):F.b p=G.b p:=by
    have H:=fixedSpin_regular_b E T Q hp
    change F.b p=G.b (affineMap E p) at H
    rwa [hG_b] at H
  have hWS(p:OrbitPlane)(hp:p∈closedOrbitRect2):F.W p=G.W p:=by
    have H:=fixedSpin_regular_W E T Q hJ hJne hp
    change F.W p=sy E*G.W (affineMap E p) at H
    rwa [hG_W] at H
  have hmean:(∫p in closedOrbitRect2,F.r p)=(∫p in closedOrbitRect2,G.r p)+Real.pi^2*Real.log I.s:=by
    have hK:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
    have H:=setIntegral_congr_fun (μ:=volume) hK.measurableSet hrS
    have h1:IntegrableOn G.r closedOrbitRect2 volume:=G.r_smooth.continuous.continuousOn.integrableOn_compact hK
    have h2:IntegrableOn (fun _:OrbitPlane=>Real.log I.s) closedOrbitRect2 volume:=
      continuous_const.continuousOn.integrableOn_compact hK
    rw [integral_add h1 h2,rectangleIntegral_const] at H
    exact H
  have hlog:Real.log (TimeScale.meanZeroScale S)=
      Real.log (TimeScale.meanZeroScale R)-Real.log I.s:=by
    unfold TimeScale.meanZeroScale
    rw [Real.log_exp,Real.log_exp]
    change -(∫p in closedOrbitRect2,F.r p)/Real.pi^2=
      -(∫p in closedOrbitRect2,G.r p)/Real.pi^2-Real.log I.s
    rw [hmean]
    field_simp [Real.pi_ne_zero]
    ring
  apply Prod.ext
  · funext i
    apply EvenPeriodic2.ext
    intro p
    have H:EqOn ((TimeScale.meanZeroHolderChart S T).1 i)
      ((TimeScale.meanZeroHolderChart R Q).1 i) closedOrbitRect2:=by
      intro z hz
      obtain ⟨h0,h1,h2,h3⟩:=TimeScale.meanZeroHolderChart_values S T z
      obtain ⟨g0,g1,g2,g3⟩:=TimeScale.meanZeroHolderChart_values R Q z
      fin_cases i
      · change ((TimeScale.meanZeroHolderChart S T).1 0) z=((TimeScale.meanZeroHolderChart R Q).1 0) z
        rw [h0,g0,hlog]
        change F.r z+_=G.r z+_
        rw [hrS z hz]
        ring
      · exact h1.trans ((haS z hz).trans g1.symm)
      · exact h2.trans ((hbS z hz).trans g2.symm)
      · exact h3.trans ((hWS z hz).trans g3.symm)
    exact congrFun (reflected_eq_of_closed (evenPeriodic_reflected _)
      (evenPeriodic_reflected _) H) p
  · change S.μ⁻¹=R.μ⁻¹
    rw [(affine_orbit E).1]

end TruthMines.Results.KerrDeSitterUniqueness.Transition
end
