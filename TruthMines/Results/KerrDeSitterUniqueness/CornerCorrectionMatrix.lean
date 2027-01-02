/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularLapseEquations
import Mathlib.Tactic

/-! # The local corner range-correction matrix

In inward conformal coordinates the genuine radius is `s z H` and
the axial logarithm is `log z + a`. Dividing the two real forcing
equations by their actual axial and horizon zero factors gives the
nonsingular two-by-two system below. Its determinant has the exact
positive corner value `H(0,0)^2/8`. The local solution is by Cramer's
rule on the entire open nonsingular neighborhood, with true smooth
even normal quotients of the corner cutoff. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.CornerCorrection

def m00 (H:OrbitPlane→ℝ) (p:OrbitPlane):ℝ:=
  -(H p+p.1*orbD 0 H p)/4
def m01 (H a:OrbitPlane→ℝ) (p:OrbitPlane):ℝ:=
  p.1*H p*orbD 0 a p/2
def m10 (H:OrbitPlane→ℝ) (p:OrbitPlane):ℝ:=
  (H p+p.2*orbD 1 H p)/4
def m11 (H a:OrbitPlane→ℝ) (p:OrbitPlane):ℝ:=
  -H p*(1+p.2*orbD 1 a p)/2

def determinant (H a:OrbitPlane→ℝ) (p:OrbitPlane):ℝ:=
  m00 H p*m11 H a p-m01 H a p*m10 H p

theorem determinant_corner (H a:OrbitPlane→ℝ):
    determinant H a (0,0)=H (0,0)^2/8:=by
  simp [determinant,m00,m01,m10,m11]
  ring

theorem determinant_smooth {H a:OrbitPlane→ℝ}
    (Hs:ContDiff ℝ ∞ H)(as:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (determinant H a):=by
  have Hx:=orbD_smooth Hs 0
  have Hy:=orbD_smooth Hs 1
  have ax:=orbD_smooth as 0
  have ay:=orbD_smooth as 1
  have c00:ContDiff ℝ ∞ (m00 H):=((Hs.add (contDiff_fst.mul Hx)).neg).div_const _
  have c01:ContDiff ℝ ∞ (m01 H a):=((contDiff_fst.mul Hs).mul ax).div_const _
  have c10:ContDiff ℝ ∞ (m10 H):=(Hs.add (contDiff_snd.mul Hy)).div_const _
  have c11:ContDiff ℝ ∞ (m11 H a):=(Hs.neg.mul (contDiff_const.add (contDiff_snd.mul ay))).div_const _
  exact (c00.mul c11).sub (c01.mul c10)

theorem determinant_positive_near_corner {H a:OrbitPlane→ℝ}
    (Hs:ContDiff ℝ ∞ H)(as:ContDiff ℝ ∞ a)(h0:H (0,0)>0):
    ∃ ε>0,∀ p:OrbitPlane,‖p‖<ε→0<determinant H a p:=by
  have D0:0<determinant H a (0,0):=by rw [determinant_corner];positivity
  have C:= (determinant_smooth Hs as).continuous
  have O: IsOpen {p:OrbitPlane|0<determinant H a p}:=isOpen_Ioi.preimage C
  obtain ⟨ε,hε,hB⟩:=Metric.isOpen_iff.mp O (0,0) D0
  refine ⟨ε,hε,fun p hp=>hB ?_⟩
  change dist p (0:OrbitPlane)<ε
  rw [dist_zero_right]
  exact hp

def Gsolution (H a X Y:OrbitPlane→ℝ) (p:OrbitPlane):ℝ:=
  (X p*m11 H a p-m01 H a p*Y p)/determinant H a p
def Esolution (H a X Y:OrbitPlane→ℝ) (p:OrbitPlane):ℝ:=
  (m00 H p*Y p-X p*m10 H p)/determinant H a p

theorem correction_eqs {H a X Y:OrbitPlane→ℝ} {p:OrbitPlane}
    (hp:determinant H a p≠0):
    m00 H p*Gsolution H a X Y p+m01 H a p*Esolution H a X Y p=X p∧
      m10 H p*Gsolution H a X Y p+m11 H a p*Esolution H a X Y p=Y p:=by
  unfold Gsolution Esolution
  constructor <;> field_simp [hp] <;> unfold determinant <;> ring

/-- Quotients of the derivatives of an actual smooth even cutoff at the
corner, not prescribed right-hand-side boundary values. -/
theorem cutoff_normal_quotients {f:OrbitPlane→ℝ} (fs:ContDiff ℝ ∞ f)
    (evenX:∀x y,f (-x,y)=f (x,y))(evenY:∀x y,f (x,-y)=f (x,y)):
    ∃ qx qy:OrbitPlane→ℝ,ContDiff ℝ ∞ qx∧ContDiff ℝ ∞ qy∧
      (∀p,orbD 0 f p=p.1*qx p)∧(∀p,orbD 1 f p=p.2*qy p):=by
  have x0(y:ℝ):orbD 0 f (0,y)=0:=by
    have H:=orbD_signX fs 1 (by simpa using evenX) 0 0 y
    simp at H
    linarith
  have y0(x:ℝ):orbD 1 f (x,0)=0:=by
    have H:=orbD_signY fs 1 (by simpa using evenY) 1 x 0
    simp at H
    linarith
  obtain ⟨qy,qys,qye,_⟩:=smooth_transverse_division (orbD_smooth fs 1) y0
  let g:=fun p:OrbitPlane=>orbD 0 f (p.2,p.1)
  have gs:ContDiff ℝ ∞ g:=(orbD_smooth fs 0).comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨Q,Qs,Qe,_⟩:=smooth_transverse_division gs (fun y=>x0 y)
  refine ⟨fun p=>Q (p.2,p.1),qy,Qs.comp (contDiff_snd.prodMk contDiff_fst),qys,
    fun p=>Qe (p.2,p.1),qye⟩

/-- Exact unrestricted corner correction for the two normalized forcing
rows, with regular solutions in a fixed open neighborhood. -/
theorem exists_local_correction {H a:OrbitPlane→ℝ}
    (Hs:ContDiff ℝ ∞ H)(as:ContDiff ℝ ∞ a)(h0:H (0,0)>0):
    ∃ ε>0,∀ f:OrbitPlane→ℝ,ContDiff ℝ ∞ f→
      (∀x y,f (-x,y)=f (x,y))→(∀x y,f (x,-y)=f (x,y))→
      ∃ G E:OrbitPlane→ℝ,ContDiffOn ℝ ∞ G (Metric.ball 0 ε)∧
        ContDiffOn ℝ ∞ E (Metric.ball 0 ε)∧∀ p∈Metric.ball 0 ε,
          p.2*(m00 H p*G p+m01 H a p*E p)=-(orbD 1 f p)/2∧
          p.1*(m10 H p*G p+m11 H a p*E p)=(orbD 0 f p)/2:=by
  obtain ⟨ε,hε,hd⟩:=determinant_positive_near_corner Hs as h0
  refine ⟨ε,hε,fun f fs ex ey=>?_⟩
  obtain ⟨qx,qy,qxs,qys,xe,ye⟩:=cutoff_normal_quotients fs ex ey
  let X:=fun p=> -qy p/2
  let Y:=fun p=> qx p/2
  have Xs:ContDiff ℝ ∞ X:=qys.neg.div_const _
  have Ys:ContDiff ℝ ∞ Y:=qxs.div_const _
  have Hx:=orbD_smooth Hs 0
  have Hy:=orbD_smooth Hs 1
  have ax:=orbD_smooth as 0
  have ay:=orbD_smooth as 1
  have c00:ContDiff ℝ ∞ (m00 H):=((Hs.add (contDiff_fst.mul Hx)).neg).div_const _
  have c01:ContDiff ℝ ∞ (m01 H a):=((contDiff_fst.mul Hs).mul ax).div_const _
  have c10:ContDiff ℝ ∞ (m10 H):=(Hs.add (contDiff_snd.mul Hy)).div_const _
  have c11:ContDiff ℝ ∞ (m11 H a):=(Hs.neg.mul (contDiff_const.add (contDiff_snd.mul ay))).div_const _
  have D:=determinant_smooth Hs as
  have nz(p:OrbitPlane)(hp:p∈Metric.ball 0 ε):determinant H a p≠0:=
    (hd p (by simpa [Metric.mem_ball,dist_zero_right] using hp)).ne'
  refine ⟨Gsolution H a X Y,Esolution H a X Y,
    (((Xs.mul c11).sub (c01.mul Ys)).contDiffOn).div D.contDiffOn nz,
    (((c00.mul Ys).sub (Xs.mul c10)).contDiffOn).div D.contDiffOn nz,?_⟩
  intro p hp
  obtain ⟨A,B⟩:=correction_eqs (X:=X) (Y:=Y) (nz p hp)
  rw [A,B,xe p,ye p]
  dsimp [X,Y]
  constructor <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.CornerCorrection
