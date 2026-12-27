module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RodSmoothTrace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Cancellation of the pole jets at physical rods and corners

With U=h exp(u), V=j exp(v), and exp(λ)=1+hjB, the four real defect
components admit expressions with *no* division by h or j. Only the
strictly positive boost W occurs in a denominator. This gives the rod
trace hypothesis directly from first jets of the uncombined potentials.
-/
@[expose] public section
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open FourCurrent

private def smoothT (q:RodVariable→ℝ) : ℂ :=
  let h:=q .horizon;let j:=q .axis;let B:=q .gauge;let W:=1+h*j*B
  let F:=q .logVX-q .logUX; let G:=q .logVY-q .logUY
  ⟨q .conformalAxialX+h*j*(q .gaugeX+B*F+B*q .twistY)/W/2,
    q .conformalLapseY+h*j*(q .gaugeY-B*G)/W/2-(1+1/W)*q .twistX/2⟩

private def smoothU (q:RodVariable→ℝ) : ℂ :=
  let h:=q .horizon;let j:=q .axis;let B:=q .gauge;let W:=1+h*j*B
  let F:=q .logVX-q .logUX; let G:=q .logVY-q .logUY
  ⟨q .conformalAxialX+h*j*((q .horizonSlope*j*B^2-q .gaugeX)/W-B*F+B*q .twistY)/2,
    -q .conformalLapseY+h*j*((q .gaugeY-h*q .axisSlope*B^2)/W-B*G)/2-(1+W)*q .twistX/2⟩

set_option maxHeartbeats 600000 in
private theorem remove_poles {b:OrbitFrame} {z:ℂ} {q:RodVariable→ℝ} (e:RodFirstJets b z q) :
    b.T z=smoothT q ∧ b.Udefect z=smoothU q := by
  obtain ⟨h,j,gw,ds⟩:=e
  have nz:1+q .horizon*q .axis*q .gauge≠0:=by rw [←gw]; exact (Real.exp_pos _).ne'
  obtain ⟨hp,rp,fp,xp,yp⟩:=ds I
  obtain ⟨hm,rm,fm,xm,ym⟩:=ds (-I)
  let W:=1+q .horizon*q .axis*q .gauge
  have nW:W≠0:=nz
  constructor
  · simp only [OrbitFrame.T,OrbitFrame.B,OrbitFrame.L,OrbitFrame.A,hp,rm,fm,xm,ym,
      Real.exp_neg,gw,smoothT]
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
        Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
        Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        Complex.div_ofReal_re,Complex.div_ofReal_im,zero_mul,mul_zero,one_mul,mul_one,
        zero_add,add_zero,sub_zero,zero_sub,neg_zero] <;>
      try dsimp only
    all_goals
      rw [show 1+q .horizon*q .axis*q .gauge=W from rfl]
      field_simp [h,j,nW] <;> unfold W <;> ring
  · simp only [OrbitFrame.Udefect,OrbitFrame.B,OrbitFrame.L,OrbitFrame.C,hm,rm,fp,xm,ym,yp,
      gw,smoothU]
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
        Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
        Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        Complex.div_ofReal_re,Complex.div_ofReal_im,zero_mul,mul_zero,one_mul,mul_one,
        zero_add,add_zero,sub_zero,zero_sub,neg_zero] <;>
      try dsimp only
    all_goals
      rw [show 1+q .horizon*q .axis*q .gauge=W from rfl]
      field_simp [h,j,nW] <;> unfold W <;> ring

private theorem mk_smooth {F G:ℂ→ℝ} {z:ℂ} (f:ContDiffAt ℝ 1 F z) (g:ContDiffAt ℝ 1 G z) :
    ContDiffAt ℝ 1 (fun w:ℂ=>(⟨F w,G w⟩:ℂ)) z := by
  change ContDiffAt ℝ 1 (fun w=>equivRealProdCLM.symm (F w,G w)) z
  exact equivRealProdCLM.symm.contDiff.comp_contDiffAt z (f.prodMk g)

private theorem extends_smooth {q:RodVariable→ℂ→ℝ} {z:ℂ}
    (reg:∀i,ContDiffAt ℝ 1 (q i) z)
    (ww:0<1+q .horizon z*q .axis z*q .gauge z) :
    ContDiffAt ℝ 1 (fun w=>smoothT (fun i=>q i w)) z ∧
    ContDiffAt ℝ 1 (fun w=>smoothU (fun i=>q i w)) z := by
  have nz:1+q .horizon z*q .axis z*q .gauge z≠0:=ww.ne'
  have h:=reg .horizon;have j:=reg .axis;have B:=reg .gauge
  have hx:=reg .horizonSlope;have jy:=reg .axisSlope;have bx:=reg .gaugeX;have by':=reg .gaugeY
  have ux:=reg .logUX;have uy:=reg .logUY;have vx:=reg .logVX;have vy:=reg .logVY
  have zx:=reg .conformalAxialX;have zy:=reg .conformalLapseY;have Jx:=reg .twistX;have Jy:=reg .twistY
  constructor <;> apply mk_smooth <;> fun_prop (disch := first | exact nz | norm_num)

/-- Ordinary rod parity and normalized potential traces suffice at all four
edges simultaneously. No bound or zero for a defect is assumed in the input. -/
theorem HasRodProfiles.toTraces {b:OrbitFrame} {a x c y:ℝ} (hp:HasRodProfiles b a x c y) :
    HasRodTrace b.T a x c y ∧ HasRodTrace b.Udefect a x c y := by
  obtain ⟨q,smooth,positive,jet,zero⟩:=hp
  have reg z (iz:z∈equivRealProdCLM ⁻¹' (Icc a x ×ˢ Icc c y)) :=
    extends_smooth (fun i=>smooth i z iz) (positive z iz)
  have bd p (ip:p∈Icc a x ×ˢ Icc c y) (edge:p.1=a ∨ p.1=x ∨ p.2=c ∨ p.2=y) :
      let z:=equivRealProdCLM.symm p
      smoothT (fun i=>q i z)=0 ∧ smoothU (fun i=>q i z)=0 := by
    intro z
    obtain ⟨hj,zx,zy,tx⟩:=zero p ip edge
    constructor <;> apply Complex.ext <;> simp [smoothT,smoothU,hj,zx,zy,tx,z]
  constructor
  · exact hasRodTrace_of_smooth_extension (fun z iz=>(reg z iz).1)
      (fun p ip=>(remove_poles (jet p ip)).1.symm) (fun p ip e=>(bd p ip e).1)
  · exact hasRodTrace_of_smooth_extension (fun z iz=>(reg z iz).2)
      (fun p ip=>(remove_poles (jet p ip)).2.symm) (fun p ip e=>(bd p ip e).2)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
