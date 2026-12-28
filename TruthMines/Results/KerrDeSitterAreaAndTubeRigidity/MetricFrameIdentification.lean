module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.MetricFramePotentials
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceIdentification
import Mathlib.Tactic

/-! # Identification of the metric frame, including its two physical defects -/
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial BoyerLindquist

private theorem oriented (F : ℝ×ℝ→ℝ) (R U : ℝ→ℝ) {z : ℂ} {k q : ℝ}
    (D : DifferentiableAt ℝ F (coord R U z))
    (rLine : HasDerivAt R k z.re) (uLine : HasDerivAt U (-q) z.im) :
    let x:=k/2*deriv (fun t=>F (t,U z.im)) (R z.re)
    let y:=q/2*deriv (fun t=>F (R z.re,t)) (U z.im)
    d (-I) (pulled F R U) z=⟨x,y⟩ ∧ d I (pulled F R U) z=⟨x,-y⟩ := by
  dsimp only
  constructor
  · rw [(chiral_partials F R U (-I) D rLine uLine).2]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring
  · rw [(chiral_partials F R U I D rLine uLine).2]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

structure FrameValues (l M a : ℝ) (R U : ℝ→ℝ) (z : ℂ) : Prop where
  hPlus : (metricFrame l M a R U).H I z =
    ⟨R z.re*dr l M a (R z.re)/sig a (R z.re) (U z.im),
      -(a^2*U z.im*polRoot l a (U z.im))/sig a (R z.re) (U z.im)⟩
  hMinus : (metricFrame l M a R U).H (-I) z =
    ⟨R z.re*dr l M a (R z.re)/sig a (R z.re) (U z.im),
      a^2*U z.im*polRoot l a (U z.im)/sig a (R z.re) (U z.im)⟩
  density : (metricFrame l M a R U).L z=physicalL l M a (R z.re) (U z.im)
  connection : (metricFrame l M a R U).B z=coulombConnection l M a (R z.re) (U z.im)
  chiral : ((metricFrame l M a R U).A z,(metricFrame l M a R U).C z)=chiralPair l M a (R z.re) (U z.im)

theorem frame_values {l M a : ℝ} (R U : ℝ→ℝ) {z:ℂ} (hl : 0≤l) (hM : 0≤M)
    (hr : 0<R z.re) (hu : (U z.im)^2<1) (hd : 0<delta l M a (R z.re))
    (rLine : HasDerivAt R (dr l M a (R z.re)) z.re) (uLine : HasDerivAt U (-polRoot l a (U z.im)) z.im) :
    FrameValues l M a R U z := by
  let r:=R z.re;let u:=U z.im;let k:=dr l M a r;let q:=polRoot l a u
  let b:=metricFrame l M a R U
  let A:=fun p:ℝ×ℝ=>axial l M a p.1 p.2
  let G:=fun p:ℝ×ℝ=>rho l M a p.1 p.2
  let S:=fun p:ℝ×ℝ=>sig a p.1 p.2
  let F:=fun p:ℝ×ℝ=>shape l M a p.1 p.2
  let Y:=fun p:ℝ×ℝ=>twist l M a p.1 p.2
  let H:=fun p:ℝ×ℝ=>boost l M a p.1 p.2
  have sm:=smooth_potentials hl hM hr hu hd
  obtain ⟨ap,gp,sp⟩:=exterior_signs hl hM hr hu hd
  have cR : ContinuousAt (fun v : ℂ=>R v.re) z:=rLine.continuousAt.comp Complex.continuous_re.continuousAt
  have cU : ContinuousAt (fun v : ℂ=>U v.im) z:=uLine.continuousAt.comp Complex.continuous_im.continuousAt
  have cD : ContinuousAt (fun v : ℂ=>delta l M a (R v.re)) z:=(Gauge.dRad.continuousAt).comp cR
  have ev : ∀ᶠ v in 𝓝 z, 0<R v.re ∧ (U v.im)^2<1 ∧ 0<delta l M a (R v.re) := by
    filter_upwards [continuousAt_const.eventually_lt cR hr,(cU.pow 2).eventually_lt continuousAt_const hu,continuousAt_const.eventually_lt cD hd] with v h i j
    exact ⟨h,i,j⟩
  have eqR : b.logRho=ᶠ[𝓝 z] pulled (fun p=>Real.log (G p)) R U := by
    filter_upwards [ev] with v h
    exact congrArg (fun t : ℝ=>(t:ℂ)) (metric_logs hl hM h.1 h.2.1 h.2.2).1
  have eqS : b.logRatio=ᶠ[𝓝 z] pulled F R U := by
    filter_upwards [ev] with v h
    exact congrArg (fun t : ℝ=>(t:ℂ)) (metric_logs hl hM h.1 h.2.1 h.2.2).2
  have ps : ∀ᶠ p in 𝓝 (r,u), F p=Real.log (A p/G p) := by
    have x : ContinuousAt (fun p:ℝ×ℝ=>delta l M a p.1) (r,u):=Gauge.dRad.continuousAt.comp continuous_fst.continuousAt
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hr,
      (continuous_snd.continuousAt.pow 2).eventually_lt continuousAt_const hu,continuousAt_const.eventually_lt x hd] with p h i j
    exact shape_eq hl hM h i j
  have dAG : DifferentiableAt ℝ (fun p=>A p/G p) (r,u):=by
    simp only [div_eq_mul_inv];exact sm.axial.mul (sm.rho.inv gp.ne')
  have fs : DifferentiableAt ℝ F (r,u):= (dAG.log (div_ne_zero ap.ne' gp.ne')).congr_of_eventuallyEq ps
  have lf:=oriented (fun p=>Real.log (G p)) R U (sm.rho.log gp.ne') rLine uLine
  have cf:=oriented (fun p=>Real.log (S p)) R U (sm.sig.log sp.ne') rLine uLine
  have ff:=oriented F R U fs rLine uLine
  have yf:=oriented Y R U sm.twist rLine uLine
  have hf:=oriented H R U sm.boost rLine uLine
  have cfEq : (fun v=>((2*b.a v:ℝ):ℂ))=pulled (fun p=>Real.log (S p)) R U := by
    funext v;dsimp [b,metricFrame,pulled,coord,S];ring
  have V2 : (b.V z:ℂ)^2=(A (r,u):ℂ) := by
    exact_mod_cast Real.sq_sqrt ap.le
  have sr:deriv (fun t=>Real.log (sig a t u)) r=2*r/sig a r u:=((sigma_r a r u).log sp.ne').deriv
  have su:deriv (fun t=>Real.log (sig a r t)) u=2*a^2*u/sig a r u:=((sigma_u a r u).log sp.ne').deriv
  have qeq:=polRoot_eq (l:=l) (a:=a) hu
  have Hp : b.H I z=⟨r*k/sig a r u,-(a^2*u*q)/sig a r u⟩ := by
    rw [OrbitFrame.H,cfEq,cf.2];dsimp only [S];rw [sr,su];apply Complex.ext <;> dsimp <;>ring
  have Hm : b.H (-I) z=⟨r*k/sig a r u,a^2*u*q/sig a r u⟩ := by
    rw [OrbitFrame.H,cfEq,cf.1];dsimp only [S];rw [sr,su];apply Complex.ext <;> dsimp <;>ring
  have den : b.L z=physicalL l M a r u := by
    rw [OrbitFrame.L,chiral_congr _ eqR,lf.1,←lapseGradient_eq hl hu hd]
    dsimp only [lapseGradient,G];rw [qeq]
  refine ⟨Hp,Hm,den,?_,?_⟩
  · unfold OrbitFrame.B OrbitFrame.spin
    rw [show OrbitFrame.realField b.Y=pulled Y R U from rfl,
      show OrbitFrame.realField b.boost=pulled H R U from rfl,yf.1,hf.1,V2,qeq]
    apply Complex.ext <;> simp [coulombConnection,H,Y,A,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.div_ofReal_re,Complex.div_ofReal_im] <;> ring
  · unfold OrbitFrame.A OrbitFrame.C OrbitFrame.spin
    rw [chiral_congr _ eqS,chiral_congr _ eqS,show OrbitFrame.realField b.Y=pulled Y R U from rfl,
      ff.1,ff.2,yf.1,yf.2,V2,qeq]
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [chiralPair,b,metricFrame,F,Y,A,r,u,k,q,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
        Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
        Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        Complex.div_ofReal_re,Complex.div_ofReal_im,zero_mul,mul_zero,one_mul,mul_one,
        zero_add,add_zero,sub_zero,zero_sub,neg_zero] <;> ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
