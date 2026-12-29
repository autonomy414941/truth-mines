module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.MetricFrameIdentification
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalWeylTransport
import Mathlib.Tactic

/-! # Splitting the two principal Weyl transport modes into the real frame

The modes are identified using the evaluated derivatives of the metric,
twist and boost. In particular the two defects are not assigned zero in
the definition of the frame. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial

structure ChartPoint (l M a : ℝ) (R U : ℝ→ℝ) (z : ℂ) : Prop where
  radius : 0<R z.re
  axis : (U z.im)^2<1
  radial : 0<delta l M a (R z.re)
  rLine : HasDerivAt R (dr l M a (R z.re)) z.re
  uLine : HasDerivAt U (-polRoot l a (U z.im)) z.im

theorem ChartPoint.polar {l M a R U z} (p : ChartPoint l M a R U z) (hl : 0≤l) :
    0<angular l a (U z.im) := by
  unfold angular
  exact mul_pos (sub_pos.mpr p.axis) (by positivity)

abbrev qMode (l M a t : ℝ) (R U : ℝ→ℝ) (z : ℂ) := principalQuot l M a t (R z.re) (U z.im)

structure ModeValues (l M a : ℝ) (R U : ℝ→ℝ) (z : ℂ) : Prop where
  conformal : (metricFrame l M a R U).g z=(sig a (R z.re) (U z.im):ℂ)
  density : (metricFrame l M a R U).L z=physicalL l M a (R z.re) (U z.im)
  potential : (metricFrame l M a R U).B z=coulombConnection l M a (R z.re) (U z.im)
  chiralP : (metricFrame l M a R U).A z=signedFrame l M a 1 (R z.re) (U z.im)
  chiralM : (metricFrame l M a R U).C z=signedFrame l M a (-1) (R z.re) (U z.im)
  plus : (metricFrame l M a R U).A z=qMode l M a 1 R U z-conj ((metricFrame l M a R U).L z)
  minus : (metricFrame l M a R U).C z=qMode l M a (-1) R U z-(metricFrame l M a R U).L z
  hermitian : (metricFrame l M a R U).H (-I) z=conj ((metricFrame l M a R U).H I z)
  frameP : (metricFrame l M a R U).H I z+conj ((metricFrame l M a R U).B z)=qMode l M a 1 R U z
  frameM : (metricFrame l M a R U).H (-I) z-(metricFrame l M a R U).B z=qMode l M a (-1) R U z

theorem mode_values {l M a R U z} (p : ChartPoint l M a R U z) (hl : 0≤l) (hM : 0≤M) :
    ModeValues l M a R U z := by
  let b:=metricFrame l M a R U; let r:=R z.re; let u:=U z.im
  have fv:=frame_values R U hl hM p.radius p.axis p.radial p.rLine p.uLine
  have ⟨pair,Lp,Lm,_,_⟩:=signed_identification hl hM p.radius p.axis p.radial
  have ap : b.A z=signedFrame l M a 1 r u:=congrArg Prod.fst (fv.chiral.trans pair.symm)
  have cm : b.C z=signedFrame l M a (-1) r u:=congrArg Prod.snd (fv.chiral.trans pair.symm)
  have den : b.L z=physicalL l M a r u:=fv.density
  have bp : b.A z=qMode l M a 1 R U z-conj (b.L z):=by rw [ap,den,signedFrame,Lp];rfl
  have bm : b.C z=qMode l M a (-1) R U z-b.L z:=by rw [cm,den,signedFrame,Lm];rfl
  have herm : b.H (-I) z=conj (b.H I z):=by rw [fv.hMinus,fv.hPlus];apply Complex.ext <;> simp <;> ring
  have h : physicalH l M a r u=b.H (-I) z-b.L z:=by
    rw [physicalH,←polRoot_eq p.axis,fv.hMinus,den]
  have physical:=fv.chiral.trans (chiralPair_eq hl hM p.radius p.axis p.radial)
  have pp:=congrArg Prod.fst physical; have mm:=congrArg Prod.snd physical
  change b.A z=conj (physicalH l M a r u+coulombConnection l M a r u) at pp
  change b.C z=physicalH l M a r u-coulombConnection l M a r u at mm
  rw [h,←fv.connection,herm,map_add,map_sub,Complex.conj_conj] at pp
  rw [h,←fv.connection] at mm
  have sp:0<sig a r u:=(exterior_signs hl hM p.radius p.axis p.radial).2.2
  refine ⟨?_,den,fv.connection,ap,cm,bp,bm,herm,?_,?_⟩
  · change ((Real.exp (2*(Real.log (sig a r u)/2)):ℝ):ℂ)=_
    rw [show 2*(Real.log (sig a r u)/2)=Real.log (sig a r u) by ring,Real.exp_log sp]
  · linear_combination bp-pp
  · linear_combination bm-mm

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
