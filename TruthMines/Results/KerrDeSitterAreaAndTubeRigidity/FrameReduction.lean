module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Curvature
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentIdentity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Recovering the four-current jet from the unreduced Weyl equations

Shift the two Weyl components additively by E. The algebraic Gauss
equation cancels E before the elliptic system is formed, so the argument
applies even when E vanishes. -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent.OrbitFrame

theorem real_chain {f : ℂ→ℝ} {F : ℝ→ℝ} {z : ℂ} {m : ℝ} (s : ℂ)
    (hf : DifferentiableAt ℝ f z) (hF : HasDerivAt F m (f z)) :
    d s (fun x => ((F (f x):ℝ):ℂ)) z=(m:ℂ)*d s (realField f) z := by
  have e:= (Complex.ofRealCLM.hasFDerivAt.comp z (hF.comp_hasFDerivAt z hf.hasFDerivAt)).fderiv
  have h:= (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => ((F (f x):ℝ):ℂ)) z = _ at e
  change fderiv ℝ (realField f) z = _ at h
  unfold d
  rw [e,h]
  simp
  ring

private theorem conj_real_d {f : ℂ→ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    d I (realField f) z=conj (d (-I) (realField f) z) := by
  have cf : DifferentiableAt ℝ (realField f) z := Complex.ofRealCLM.differentiableAt.comp z hf
  have e : (fun x => conj (realField f x))=realField f := funext fun x => Complex.conj_ofReal _
  simpa only [Complex.conj_I,e] using d_conj I cf

private theorem physical_weight {b : OrbitFrame} {z : ℂ} (h : Regular b z)
    (rho : 0<b.U z*b.V z) :
    DifferentiableAt ℝ (realField b.weight) z ∧
    d I (realField b.weight) z=conj (b.L z)*(b.weight z)/2 ∧
    d (-I) (realField b.weight) z=b.L z*(b.weight z)/2 := by
  let f := fun x=> b.U x*b.V x
  have hf : DifferentiableAt ℝ f z := h.u.mul h.v
  have lg : HasDerivAt Real.log (f z)⁻¹ (f z) := Real.hasDerivAt_log rho.ne'
  have sq : HasDerivAt Real.sqrt (1/(2*Real.sqrt (f z))) (f z) := Real.hasDerivAt_sqrt rho.ne'
  have R (s : ℂ) : d s (realField b.weight) z=(b.weight z:ℂ)/2*d s b.logRho z := by
    rw [show b.logRho = (fun x=>((Real.log (f x):ℝ):ℂ)) from rfl,
      show realField b.weight=(fun x=>((Real.sqrt (f x):ℝ):ℂ)) from rfl,
      real_chain s hf lg,real_chain s hf sq]
    have e : (b.weight z:ℂ)^2=(f z:ℂ) := by
      exact_mod_cast Real.sq_sqrt rho.le
    have non : (b.weight z:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr rho).ne'
    change ((1/(2*b.weight z):ℝ):ℂ)*_ = _ * (( (f z)⁻¹ : ℝ) * _)
    push_cast
    rw [←e]
    field_simp [non]
  have lr : DifferentiableAt ℝ (fun x=>Real.log (f x)) z := (lg.comp_hasFDerivAt z hf.hasFDerivAt).differentiableAt
  refine ⟨Complex.ofRealCLM.differentiableAt.comp z (sq.comp_hasFDerivAt z hf.hasFDerivAt).differentiableAt,?_,?_⟩
  · rw [R I,show d I b.logRho z=conj (b.L z) from conj_real_d lr];ring
  · rw [R (-I)]; change (b.weight z:ℂ)/2*b.L z=b.L z*(b.weight z:ℂ)/2; ring

private theorem physical_g {b : OrbitFrame} {z : ℂ} (h : Regular b z) (s : ℂ) :
    d s b.g z=b.H s z*b.g z := by
  let f:=fun x=>2*b.a x
  have hf : DifferentiableAt ℝ f z := (differentiableAt_const _).mul h.a
  have out:=real_chain s hf (Real.hasDerivAt_exp (f z))
  exact out.trans (mul_comm _ _)

private theorem plus_shift {b : OrbitFrame} {z : ℂ} {Λ : ℝ} (h : Regular b z) (e : Equations b Λ z) :
    d I b.Mp z= -(b.H I z+conj (b.B z)+conj (b.L z)/2)*b.Mp z+
      (3/2:ℂ)*b.A z*b.Mm z+b.E z*b.T z := by
  unfold Mp Mm T; rw [d_add I h.plus h.curvature,e.np,e.eI]; ring

private theorem minus_shift {b : OrbitFrame} {z : ℂ} {Λ : ℝ} (h : Regular b z) (e : Equations b Λ z) :
    d (-I) b.Mm z= -(b.H (-I) z+(-b.B z)+b.L z/2)*b.Mm z+
      (3/2:ℂ)*b.C z*b.Mp z+b.E z*b.Udefect z := by
  unfold Mp Mm Udefect; rw [d_add (-I) h.minus h.curvature,e.nm,e.eM]; ring

private theorem defect_derivatives {b : OrbitFrame} {z : ℂ} {Λ : ℝ} (h : Regular b z) (e : Equations b Λ z) :
    d (-I) b.T z=b.P z ∧ d I b.Udefect z=b.Q z := by
  have bc:=Complex.conjCLE.differentiableAt.comp z h.connection
  have lc:=Complex.conjCLE.differentiableAt.comp z h.density
  have spl : ((b.E z).re:ℂ)+I*((b.E z).im:ℂ)=b.E z := by
    rw [mul_comm I,Complex.re_add_im]
  have en : (b.energy Λ z:ℂ)=(Complex.normSq (b.L z):ℂ)+(Λ:ℂ)*b.g z/3 := by
    unfold energy g; push_cast;ring
  have prod:=e.gauss
  rw [en] at prod
  have hA := h.frameA; have hC := h.frameC
  have hH := h.hPlus; have hK := h.hMinus
  have hB := h.connection; have hL := h.density
  have bc' : DifferentiableAt ℝ (fun x=>conj (b.B x)) z := bc
  have lc' : DifferentiableAt ℝ (fun x=>conj (b.L x)) z := lc
  constructor
  · unfold T P Udefect Mp
    simp (disch := first | assumption | fun_prop) only [d_sub,d_add,e.ricciI,e.curlI,e.areaI,e.aM]
    linear_combination (b.g z/2)*spl-prod
  · unfold Udefect Q T Mm
    simp (disch := first | assumption | fun_prop) only [d_sub,e.ricciM,e.curlM,e.areaM,e.cI]
    linear_combination (b.g z/2)*spl-prod

/-- The chiral Dirac system is derived for actual curvature defects
from the unshifted Bianchi and Ricci equations. No type-D/Weyl invertibility
assumption is needed. -/
theorem toJet {b : OrbitFrame} {z : ℂ} {Λ : ℝ} (h : Regular b z) (rho : 0<b.U z*b.V z)
    (e : Equations b Λ z) : Jet (b.fields Λ) z := by
  obtain ⟨wt,w₁,w₂⟩:=physical_weight h rho
  obtain ⟨dt,du⟩:=defect_derivatives h e
  have bc:=Complex.conjCLE.differentiableAt.comp z h.connection
  have lc:=Complex.conjCLE.differentiableAt.comp z h.density
  have T' : DifferentiableAt ℝ b.T z := ((h.hPlus.add bc).sub lc).sub h.frameA
  have U' : DifferentiableAt ℝ b.Udefect z := ((h.hMinus.sub h.connection).sub h.density).sub h.frameC
  have g' : DifferentiableAt ℝ b.g z := Complex.ofRealCLM.differentiableAt.comp z
    (Real.differentiableAt_exp.comp z ((differentiableAt_const _).mul h.a))
  have mp : DifferentiableAt ℝ b.Mp z := h.plus.add h.curvature
  have mm : DifferentiableAt ℝ b.Mm z := h.minus.add h.curvature
  have P' : DifferentiableAt ℝ b.P z := (((differentiableAt_const _).mul g').mul mp).sub (h.frameA.mul U')
  have Q' : DifferentiableAt ℝ b.Q z := (((differentiableAt_const _).mul g').mul mm).sub (h.frameC.mul T')
  refine ⟨wt,T',U',P',Q',h.frameA,h.frameC,w₁,w₂,dt,du,e.aI,e.cM,?_,?_⟩
  · have p:=eliminate_chiral b.g b.Mp b.Mm b.A b.C b.T b.Udefect g' mp h.frameA U'
      (physical_g h I) (plus_shift h e) e.aI du e.gauss
    rw [du] at p
    exact p
  · have c:=e.cM
    rw [show b.B z= -(-b.B z) by ring] at c
    have p:=eliminate_chiral b.g b.Mm b.Mp b.C b.A b.Udefect b.T g' mm h.frameC T'
      (physical_g h (-I)) (minus_shift h e) c dt ((mul_comm _ _).trans e.gauss)
    rw [dt,show -(-b.B z+b.L z/2)=b.B z-b.L z/2 by ring] at p
    exact p

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent.OrbitFrame
