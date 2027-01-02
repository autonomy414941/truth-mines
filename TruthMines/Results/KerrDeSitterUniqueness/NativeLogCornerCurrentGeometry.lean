/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentBoundary
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerMatchedNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import Mathlib.Tactic

/-! # Conserved currents in the actual matched logarithmic corner

The Piola pullback of a physical current is radius times an orthogonal
matrix.  In two dimensions its divergence is radius squared times the
physical divergence.  With the original density normalization (including
surface gravity) this gives the conserved fields of (4.9)--(4.11).
The edge trace below concerns the actual regular edge, not the corner
vertex.  No uniform annular bound is asserted here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual conformal Piola pullback, with components in (t,θ). -/
def logCornerCurrentPull (μ r0:ℝ)(left north:Bool)
    (F:Fin 2→OrbitPlane→ℝ)(i:Fin 2)(z:OrbitPlane):ℝ :=
  let X:=logCornerX r0 z
  let Y:=logCornerY r0 z
  let a:=F 0 (logCornerMap μ left north r0 z)
  let b:=F 1 (logCornerMap μ left north r0 z)
  if i=0 then -logCornerSign left*(X*a)-logCornerSign north*(Y*b)
  else -logCornerSign left*(Y*a)+logCornerSign north*(X*b)

theorem logCornerCurrentPull_zero (μ r0:ℝ)(left north:Bool)(F:Fin 2→OrbitPlane→ℝ):
    logCornerCurrentPull μ r0 left north F 0=
      fun z=> -logCornerSign left*(logCornerX r0 z*F 0 (logCornerMap μ left north r0 z))+
        (-logCornerSign north)*(logCornerY r0 z*F 1 (logCornerMap μ left north r0 z)):=by
  funext z
  simp [logCornerCurrentPull,sub_eq_add_neg]

theorem logCornerCurrentPull_one (μ r0:ℝ)(left north:Bool)(F:Fin 2→OrbitPlane→ℝ):
    logCornerCurrentPull μ r0 left north F 1=
      fun z=> -logCornerSign left*(logCornerY r0 z*F 0 (logCornerMap μ left north r0 z))+
        logCornerSign north*(logCornerX r0 z*F 1 (logCornerMap μ left north r0 z)):=by
  funext z
  simp [logCornerCurrentPull]

theorem logCornerCurrentPull_smoothAt (μ r0:ℝ)(left north:Bool)
    {F:Fin 2→OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:∀i,ContDiffAt ℝ ∞ (F i) (logCornerMap μ left north r0 z))(i:Fin 2):
    ContDiffAt ℝ ∞ (logCornerCurrentPull μ r0 left north F i) z := by
  have h0:ContDiffAt ℝ ∞ (F 0∘logCornerMap μ left north r0) z:=
    (hf 0).comp z (logCornerMap_smooth μ left north r0).contDiffAt
  have h1:ContDiffAt ℝ ∞ (F 1∘logCornerMap μ left north r0) z:=
    (hf 1).comp z (logCornerMap_smooth μ left north r0).contDiffAt
  have hx:=(logCornerX_smooth r0).contDiffAt (x:=z)
  have hy:=(logCornerY_smooth r0).contDiffAt (x:=z)
  fin_cases i
  · change ContDiffAt ℝ ∞ (logCornerCurrentPull μ r0 left north F 0) z
    rw [logCornerCurrentPull_zero]
    exact (contDiffAt_const.mul (hx.mul h0)).add (contDiffAt_const.mul (hy.mul h1))
  · change ContDiffAt ℝ ∞ (logCornerCurrentPull μ r0 left north F 1) z
    rw [logCornerCurrentPull_one]
    exact (contDiffAt_const.mul (hy.mul h0)).add (contDiffAt_const.mul (hx.mul h1))

private theorem flat_d_eq_orbD (i:Fin 2)(f:OrbitPlane→ℝ)(z:OrbitPlane):
    d 1 i f z=orbD i f z:=by
  fin_cases i
  · change d 1 0 f z=orbD 0 f z
    rw [d0]
    simp only [inv_one,one_mul]
    rfl
  · change d 1 1 f z=orbD 1 f z
    rw [d1]
    rfl

/-- The full differential identity, not only transport of a zero
divergence assumption. -/
theorem logCornerCurrentPull_divergence (μ r0:ℝ)(left north:Bool)
    {F:Fin 2→OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:∀i,ContDiffAt ℝ ∞ (F i) (logCornerMap μ left north r0 z)):
    divergence 1 (logCornerCurrentPull μ r0 left north F) z=
      (logCornerRadius r0 z)^2*divergence μ F (logCornerMap μ left north r0 z):=by
  let m:=logCornerMap μ left north r0
  let X:=logCornerX r0
  let Y:=logCornerY r0
  let sx:=logCornerSign left
  let sy:=logCornerSign north
  let a:=F 0∘m
  let b:=F 1∘m
  have Xs:=logCornerX_smooth r0
  have Ys:=logCornerY_smooth r0
  have as:ContDiffAt ℝ ∞ a z:=(hf 0).comp z (logCornerMap_smooth μ left north r0).contDiffAt
  have bs:ContDiffAt ℝ ∞ b z:=(hf 1).comp z (logCornerMap_smooth μ left north r0).contDiffAt
  have X0:orbD 0 X z= -X z:=(logCornerX_derivatives r0 z).1
  have X1:orbD 1 X z= -Y z:=(logCornerX_derivatives r0 z).2
  have Y0:orbD 0 Y z= -Y z:=(logCornerY_derivatives r0 z).1
  have Y1:orbD 1 Y z=X z:=(logCornerY_derivatives r0 z).2
  have D0:orbD 0 (logCornerCurrentPull μ r0 left north F 0) z=
      -sx*((-X z)*a z+X z*orbD 0 a z)+(-sy)*((-Y z)*b z+Y z*orbD 0 b z):=by
    rw [logCornerCurrentPull_zero]
    change orbD 0 (fun w=>-sx*(X w*a w)+(-sy)*(Y w*b w)) z=_
    rw [corner_orbD_linear
      ((Xs.contDiffAt.mul as).differentiableAt (by simp))
      ((Ys.contDiffAt.mul bs).differentiableAt (by simp)),
      corner_orbD_mul (Xs.differentiable (by simp) z) (as.differentiableAt (by simp)),
      corner_orbD_mul (Ys.differentiable (by simp) z) (bs.differentiableAt (by simp)),X0,Y0]
  have D1:orbD 1 (logCornerCurrentPull μ r0 left north F 1) z=
      -sx*(X z*a z+Y z*orbD 1 a z)+sy*((-Y z)*b z+X z*orbD 1 b z):=by
    rw [logCornerCurrentPull_one]
    change orbD 1 (fun w=>-sx*(Y w*a w)+sy*(X w*b w)) z=_
    rw [corner_orbD_linear
      ((Ys.contDiffAt.mul as).differentiableAt (by simp))
      ((Xs.contDiffAt.mul bs).differentiableAt (by simp)),
      corner_orbD_mul (Ys.differentiable (by simp) z) (as.differentiableAt (by simp)),
      corner_orbD_mul (Xs.differentiable (by simp) z) (bs.differentiableAt (by simp)),Y1,X1]
  obtain ⟨a0,a1⟩:=logCornerPull_gradient μ r0 left north ((hf 0).differentiableAt (by simp))
  obtain ⟨b0,b1⟩:=logCornerPull_gradient μ r0 left north ((hf 1).differentiableAt (by simp))
  change orbD 0 a z= -(sx*X z)*d μ 0 (F 0) (m z)-(sy*Y z)*d μ 1 (F 0) (m z) at a0
  change orbD 1 a z= -(sx*Y z)*d μ 0 (F 0) (m z)+sy*X z*d μ 1 (F 0) (m z) at a1
  change orbD 0 b z= -(sx*X z)*d μ 0 (F 1) (m z)-(sy*Y z)*d μ 1 (F 1) (m z) at b0
  change orbD 1 b z= -(sx*Y z)*d μ 0 (F 1) (m z)+sy*X z*d μ 1 (F 1) (m z) at b1
  unfold divergence
  simp only [Fin.sum_univ_two,flat_d_eq_orbD]
  rw [D0,D1,a0,a1,b0,b1]
  have sx2:sx^2=1:=logCornerSign_sq left
  have sy2:sy^2=1:=logCornerSign_sq north
  have xy:X z^2+Y z^2=(logCornerRadius r0 z)^2:=logCornerRadius_sq r0 z
  calc _=(X z^2+Y z^2)*(sx^2*d μ 0 (F 0) (m z)+sy^2*d μ 1 (F 1) (m z)):=by ring
       _=_:=by rw [sx2,sy2,xy,one_mul,one_mul]

/-- The exact pointwise norm factor of the conformal Piola transform. -/
theorem logCornerCurrentPull_norm (μ:ℝ){r0:ℝ}(hr:0<r0)(left north:Bool)
    (F:Fin 2→OrbitPlane→ℝ)(z:OrbitPlane):
    currentNorm (logCornerCurrentPull μ r0 left north F) z=
      logCornerRadius r0 z*currentNorm F (logCornerMap μ left north r0 z):=by
  rw [currentNorm_eq,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  let X:=logCornerX r0 z
  let Y:=logCornerY r0 z
  let sx:=logCornerSign left
  let sy:=logCornerSign north
  let a:=F 0 (logCornerMap μ left north r0 z)
  let b:=F 1 (logCornerMap μ left north r0 z)
  have hx:X^2+Y^2=(logCornerRadius r0 z)^2:=logCornerRadius_sq r0 z
  have hL:sx^2=1:=logCornerSign_sq left
  have hN:sy^2=1:=logCornerSign_sq north
  rw [congrFun (logCornerCurrentPull_zero μ r0 left north F) z,
    congrFun (logCornerCurrentPull_one μ r0 left north F) z]
  change Real.sqrt ((-sx*(X*a)+(-sy)*(Y*b))^2+(-sx*(Y*a)+sy*(X*b))^2)=_
  rw [show (-sx*(X*a)+(-sy)*(Y*b))^2+(-sx*(Y*a)+sy*(X*b))^2=
    (X^2+Y^2)*(sx^2*a^2+sy^2*b^2) by ring,hx,hL,hN,one_mul,one_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (logCornerRadius_pos hr z).le]

/-- Select the actual conserved physical field appropriate to the edge. -/
def nativeEdgeConserved (S:Space)(T:GlobalTwist S)(north upper:Bool):Fin 2→OrbitPlane→ℝ :=
  if upper then nativeHorizonConserved S T north else nativeAxisConserved S T north

private theorem nativeEdgeConserved_smoothAt (S:Space)(T:GlobalTwist S)(north upper:Bool)
    {p:OrbitPlane}(hp:p∈Exterior)(i:Fin 2):
    ContDiffAt ℝ ∞ (nativeEdgeConserved S T north upper i) p:=by
  cases upper
  · simp only [nativeEdgeConserved,Bool.false_eq_true,ite_false]
    apply ((contDiffAt_const (c:=(-1:ℝ))).mul (nativeHorizonConserved_smooth_interior S T north i hp)).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    simpa using nativeAxisConserved_eq_neg_horizon S T north i hq
  · exact nativeHorizonConserved_smooth_interior S T north i hp

/-- Actual local smoothness on the regular side of the selected edge,
including points beyond it where the same nonvanishing denominators
hold. This is not an assertion at a singular corner vertex. -/
theorem nativeEdgeConserved_smoothAt_regular (S:Space)(T:GlobalTwist S)(north upper:Bool)
    {p:OrbitPlane}(hV:S.v₀ p≠0)(hden:1+relativeAxisSign north*Real.cos p.2≠0)
    (hlog:(if upper then S.V p else S.U p)≠0)(i:Fin 2):
    ContDiffAt ℝ ∞ (nativeEdgeConserved S T north upper i) p:=by
  have hρ:ContDiffAt ℝ ∞ (nativeCurrentDensity S) p:=(nativeCurrentDensity_smooth S).contDiffAt
  have hb:=nativeAxisNormalizedTwist_smoothAt S T north hV hden
  have hT:ContDiffAt ℝ ∞ (nativeCurrentTwist S T i) p:=(nativeCurrentTwist_smooth S T i).contDiffAt
  cases upper
  · have hu:ContDiffAt ℝ ∞ (fun q=>Real.log (S.U q)) p:=(U_smooth S).contDiffAt.log hlog
    change ContDiffAt ℝ ∞ (nativeAxisConserved S T north i) p
    unfold nativeAxisConserved nativeAxisCurrent
    exact (d_smoothAt S.μ i hρ).add
      ((contDiffAt_const.mul (hρ.mul (d_smoothAt S.μ i hu))).add
        (contDiffAt_const.mul ((hρ.mul hb).mul hT)))
  · have hv:ContDiffAt ℝ ∞ (fun q=>Real.log (S.V q)) p:=(V_smooth S).contDiffAt.log hlog
    change ContDiffAt ℝ ∞ (nativeHorizonConserved S T north i) p
    unfold nativeHorizonConserved nativeHorizonCurrent
    exact ((d_smoothAt S.μ i hρ).add (contDiffAt_const.mul (hρ.mul (d_smoothAt S.μ i hv)))).sub
      (contDiffAt_const.mul ((hρ.mul hb).mul hT))

/-- The common density scale includes the original surface gravity. -/
def logCornerCurrentScale (S:Space)(left:Bool)(m:ℝ):ℝ:=
  (logCornerKappa S left*Real.exp m)⁻¹

theorem logCornerCurrentScale_pos (S:Space)(left:Bool)(m:ℝ):
    0<logCornerCurrentScale S left m:=
  inv_pos.mpr (mul_pos (logCornerKappa_pos S left) (Real.exp_pos m))

def logCornerMatchedCurrent (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m:ℝ):Fin 2→OrbitPlane→ℝ :=
  fun i z=>logCornerCurrentScale S left m*
    logCornerCurrentPull S.μ r0 left north (nativeEdgeConserved S T north upper) i z

theorem logCornerMatchedCurrent_smoothAt (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m:ℝ){z:OrbitPlane}
    (hz:logCornerMap S.μ left north r0 z∈Exterior)(i:Fin 2):
    ContDiffAt ℝ ∞ (logCornerMatchedCurrent S T left north upper r0 m i) z:=
  contDiffAt_const.mul
    (logCornerCurrentPull_smoothAt S.μ r0 left north
      (nativeEdgeConserved_smoothAt S T north upper hz) i)

theorem logCornerMatchedCurrent_divergence (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m:ℝ){z:OrbitPlane}
    (hz:logCornerMap S.μ left north r0 z∈Exterior):
    divergence 1 (logCornerMatchedCurrent S T left north upper r0 m) z=0:=by
  unfold logCornerMatchedCurrent
  rw [current_divergence_scale,logCornerCurrentPull_divergence S.μ r0 left north
    (nativeEdgeConserved_smoothAt S T north upper hz)]
  have h:divergence S.μ (nativeEdgeConserved S T north upper)
      (logCornerMap S.μ left north r0 z)=0:=by
    cases upper
    · exact nativeAxisConserved_divergence S T north hz
    · exact nativeHorizonConserved_divergence S T north hz
  rw [h,mul_zero,mul_zero]

theorem logCornerMatchedR_eq_currentScale (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ):
    logCornerMatchedR S T left north r0 m=fun z=>logCornerCurrentScale S left m*
      nativeCurrentDensity S (logCornerMap S.μ left north r0 z):=by
  funext z
  unfold logCornerMatchedR logCornerR logCornerCurrentScale
  rw [nativeCurrentDensity_eq S T]
  rw [mul_inv_rev,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem logCornerMatchedR_smooth (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ):
    ContDiff ℝ ∞ (logCornerMatchedR S T left north r0 m):=by
  unfold logCornerMatchedR
  exact (logCornerR_smooth S T left north r0).div_const _

/-- The actual regular edge: smoothness and the entire transformed
current equal to the gradient of the matched density there. -/
theorem logCornerMatchedCurrent_edge (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(m:ℝ){t:ℝ}(ht:0≤t)(i:Fin 2):
    let z:OrbitPlane:=(t,cornerNormalOffset upper)
    ContDiffAt ℝ ∞ (logCornerMatchedCurrent S T left north upper r0 m i) z ∧
      logCornerMatchedCurrent S T left north upper r0 m i z=
        orbD i (logCornerMatchedR S T left north r0 m) z:=by
  let z:OrbitPlane:=(t,cornerNormalOffset upper)
  let p:=logCornerMap S.μ left north r0 z
  have hp:=logCornerRadius_pos hr z
  have hle:=logCornerRadius_le hr.le (z:=z) ht
  have H:∀j,ContDiffAt ℝ ∞ (nativeEdgeConserved S T north upper j) p ∧
      nativeEdgeConserved S T north upper j p=d S.μ j (nativeCurrentDensity S) p:=by
    intro j
    cases upper
    · have hx:logCornerRadius r0 z/S.μ∈Ioo 0 Real.pi:=
        ⟨div_pos hp S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by linarith [hrx,hle])⟩
      have hx':logCornerSide left+logCornerSign left*(logCornerRadius r0 z/S.μ)∈Ioo 0 Real.pi:=by
        cases left <;> simp [logCornerSide,logCornerSign] <;> constructor <;> linarith [hx.1,hx.2]
      have E:p=((logCornerSide left+logCornerSign left*(logCornerRadius r0 z/S.μ)),
        if north then 0 else Real.pi):=by
        ext <;> simp [p,z,logCornerMap,logCornerX,logCornerY,cornerNormalOffset,logCornerSide]; ring
      rw [E]
      exact ⟨(nativeAxisCurrent_open_axis S T north hx' j).2.1,
        (nativeAxisCurrent_open_axis S T north hx' j).2.2.2⟩
    · have hy:logCornerRadius r0 z∈Ioo 0 Real.pi:=⟨hp,hle.trans_lt hry⟩
      have hy':logCornerSide north+logCornerSign north*logCornerRadius r0 z∈Ioo 0 Real.pi:=by
        cases north <;> simp [logCornerSide,logCornerSign] <;> constructor <;> linarith [hy.1,hy.2]
      have E:p=((if left then 0 else Real.pi),
        logCornerSide north+logCornerSign north*logCornerRadius r0 z):=by
        ext <;> simp [p,z,logCornerMap,logCornerX,logCornerY,cornerNormalOffset,logCornerSide]
      rw [E]
      exact ⟨(nativeHorizonCurrent_open_horizon S T north left hy' j).2.1,
        (nativeHorizonCurrent_open_horizon S T north left hy' j).2.2.2⟩
  refine ⟨contDiffAt_const.mul (logCornerCurrentPull_smoothAt S.μ r0 left north
    (fun j=>(H j).1) i),?_⟩
  have hs:ContDiff ℝ ∞ (nativeCurrentDensity S∘logCornerMap S.μ left north r0):=
    (nativeCurrentDensity_smooth S).comp (logCornerMap_smooth S.μ left north r0)
  change logCornerMatchedCurrent S T left north upper r0 m i z=orbD i (logCornerMatchedR S T left north r0 m) z
  rw [logCornerMatchedR_eq_currentScale]
  change _=orbD i (fun q=>logCornerCurrentScale S left m*(nativeCurrentDensity S∘logCornerMap S.μ left north r0) q) z
  rw [orbD_scale_local i _ (hs.differentiable (by simp) z)]
  obtain ⟨A,D⟩:=logCornerPull_gradient S.μ r0 left north
    ((nativeCurrentDensity_smooth S).differentiable (by simp) p)
  unfold logCornerMatchedCurrent
  fin_cases i
  · change logCornerCurrentScale S left m*logCornerCurrentPull S.μ r0 left north (nativeEdgeConserved S T north upper) 0 z=logCornerCurrentScale S left m*orbD 0 (nativeCurrentDensity S∘logCornerMap S.μ left north r0) z
    rw [congrFun (logCornerCurrentPull_zero S.μ r0 left north _) z,A]
    change logCornerCurrentScale S left m*
      (-logCornerSign left*(logCornerX r0 z*nativeEdgeConserved S T north upper 0 p)+
      -logCornerSign north*(logCornerY r0 z*nativeEdgeConserved S T north upper 1 p))=_
    rw [(H 0).2,(H 1).2]
    ring
  · change logCornerCurrentScale S left m*logCornerCurrentPull S.μ r0 left north (nativeEdgeConserved S T north upper) 1 z=logCornerCurrentScale S left m*orbD 1 (nativeCurrentDensity S∘logCornerMap S.μ left north r0) z
    rw [congrFun (logCornerCurrentPull_one S.μ r0 left north _) z,D]
    change logCornerCurrentScale S left m*
      (-logCornerSign left*(logCornerY r0 z*nativeEdgeConserved S T north upper 0 p)+
      logCornerSign north*(logCornerX r0 z*nativeEdgeConserved S T north upper 1 p))=_
    rw [(H 0).2,(H 1).2]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
