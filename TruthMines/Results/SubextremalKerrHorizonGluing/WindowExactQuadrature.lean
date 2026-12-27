module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowBalance
public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowGradient
public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyPrincipal

/-!
# Directional quadrature control on a genuine exponential-area window

A pulse and its derivative have zero symmetric optical cross-cost.
The exponentially weighted torsion moment is strictly one-way.
Consequently the derivative of the unknown amplitude does not enter
the linear response, and its exact quadratic remainder is a gradient.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse.Waveform

open TruthMines.BlackHoleUniqueness

theorem cost_quad_zero (f : Waveform) : cost f f.diff=0 := by
  have h := parts 0 f.diff f.diff
  rw [pair_symm 0 f.diff.diff f.diff] at h
  unfold cost
  linarith

theorem flux_quad_forward_zero (f : Waveform) : flux f f.diff=0 := by
  have h := parts (-1) f.diff f.diff
  rw [pair_symm (-1) f.diff.diff f.diff] at h
  unfold flux
  linarith

theorem flux_quad_backward (f : Waveform) :
    flux f.diff f= -flux f f := by
  have h := skew_flux f
  rw [flux_quad_forward_zero] at h
  linarith

theorem quadrature_cost (f : Waveform) (a b : ℝ) :
    cost (mix f f.diff a b) (mix f f.diff a b)=cost f f*a^2+cost f.diff f.diff*b^2 := by
  rw [cost_mix,bill,cost_quad_zero]
  ring

theorem quadrature_flux (f : Waveform) (a b u v : ℝ) :
    flux (mix f f.diff a b) (mix f f.diff u v)=
      flux f f*a*u-flux f f*b*u+flux f.diff f.diff*b*v := by
  rw [flux_mix,potentialD,flux_quad_forward_zero,flux_quad_backward]
  ring

theorem quadrature_flux_delta (f : Waveform) (a b u v : ℝ) :
    flux (mix f f.diff a b) (mix f f.diff u v)-flux (f.scale a) (f.scale u)=
      -flux f f*b*u+flux f.diff f.diff*b*v := by
  rw [quadrature_flux]
  have he : mix f f.diff a 0=f.scale a := by
    apply same
    intro t
    simp [mix,scale,add]
  have hf : mix f f.diff u 0=f.scale u := by
    apply same
    intro t
    simp [mix,scale,add]
  rw [← he,← hf,quadrature_flux]
  ring

lemma mix_zero_moment {f g : Waveform} (hf : f.L (-1)=0) (hg : g.L (-1)=0) (a b : ℝ) :
    (mix f g a b).L (-1)=0 := by rw [mix_L,hf,hg,mul_zero,mul_zero,add_zero]

/-- The full exact weighted impulse, including its nonzero linear divergence moment. -/
theorem impulse_moment_full {u v vx vy : Waveform} (a b X Y : ℝ) :
    (∫ t in (-(1/4):ℝ)..1/4,Real.exp t/2*
      (u.diff t*(v t+2*v.diff t)-a*(vx.diff t+X*u.diff t)-
        b*(vy.diff t+Y*u.diff t)))=flux u v+
      a/2*(vx.L (-1)+X*u.L (-1))+b/2*(vy.L (-1)+Y*u.L (-1)) := by
  let w := (((u.diff.prod v).scale (1/2)).add (u.diff.prod v.diff)).add
    (((vx.diff.add (u.diff.scale X)).scale (-a/2)).add
      ((vy.diff.add (u.diff.scale Y)).scale (-b/2)))
  have he (t : ℝ) : Real.exp t/2*
      (u.diff t*(v t+2*v.diff t)-a*(vx.diff t+X*u.diff t)-
        b*(vy.diff t+Y*u.diff t))=Real.exp (-(-1:ℝ)*t)*w t := by
    simp [w,prod,scale,add]
    ring
  simp_rw [he]
  change w.L (-1)=flux u v+a/2*(vx.L (-1)+X*u.L (-1))+b/2*(vy.L (-1)+Y*u.L (-1))
  have hu' := L_diff u (-1)
  have hx' := L_diff vx (-1)
  have hy' := L_diff vy (-1)
  simp only [w,L_add,L_scale,hu',hx',hy']
  unfold flux pair
  ring

/-- The weighted impulse's linear divergence part cancels exactly;
the remaining mixed product is the full nonlinear flux. -/
theorem impulse_moment {u v vx vy : Waveform} (hu : u.L (-1)=0)
    (hx : vx.L (-1)=0) (hy : vy.L (-1)=0) (a b X Y : ℝ) :
    (∫ t in (-(1/4):ℝ)..1/4,Real.exp t/2*
      (u.diff t*(v t+2*v.diff t)-a*(vx.diff t+X*u.diff t)-
        b*(vy.diff t+Y*u.diff t)))=flux u v := by
  rw [impulse_moment_full,hu,hx,hy]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Pulse.Waveform

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Pulse TruthMines.BlackHoleUniqueness

def mixedPulse (f g : Waveform) (a b : Pt2→ℝ) (o : ℝ) (z : Vec4) :=
  Waveform.mix f g (a (z 2,z 3)) (b (z 2,z 3)) (z 1-o)

lemma mixedPulse_smooth (f g : Waveform) {a b : Pt2→ℝ}
    (ha : ContDiff ℝ smoothOrder a) (hb : ContDiff ℝ smoothOrder b) (o : ℝ) :
    ContDiff ℝ smoothOrder (mixedPulse f g a b o) := by
  have h₀ : ContDiff ℝ smoothOrder (fun w : Vec4=>w 1-o) := (coordCLM4 1).contDiff.sub contDiff_const
  change ContDiff ℝ smoothOrder (fun w=>liftPt2_4 a w*f (w 1-o)+liftPt2_4 b w*g (w 1-o))
  exact ((contDiff_liftPt2_4 ha).mul (f.smooth.comp h₀)).add
    ((contDiff_liftPt2_4 hb).mul (g.smooth.comp h₀))

lemma mixedPulse_time (f g : Waveform) {a b : Pt2→ℝ}
    (ha : ContDiff ℝ smoothOrder a) (hb : ContDiff ℝ smoothOrder b) (o : ℝ) (z : Vec4) :
    pderiv4 1 (mixedPulse f g a b o) z=mixedPulse f.diff g.diff a b o z := by
  have hA : PD 1 z (liftPt2_4 a) 0 :=
    ⟨(contDiff_liftPt2_4 ha).differentiable (by simp [smoothOrder]) z,congrFun (pderiv4_one_liftPt2_4 a) z⟩
  have hB : PD 1 z (liftPt2_4 b) 0 :=
    ⟨(contDiff_liftPt2_4 hb).differentiable (by simp [smoothOrder]) z,congrFun (pderiv4_one_liftPt2_4 b) z⟩
  have ht := (PD.time z).sub (PD.const o)
  have hf := ht.comp (f.derivative (z 1-o))
  have hg := ht.comp (g.derivative (z 1-o))
  have he := ((hA.mul hf).add (hB.mul hg)).eq
  rw [show mixedPulse f g a b o=(fun w=>liftPt2_4 a w*f (w 1-o)+liftPt2_4 b w*g (w 1-o)) from rfl]
  simpa [mixedPulse,Waveform.mix,Waveform.scale,Waveform.add,liftPt2_4] using he

lemma mixedPulse_angle (f g : Waveform) {a b : Pt2→ℝ}
    (ha : ContDiff ℝ smoothOrder a) (hb : ContDiff ℝ smoothOrder b) (o : ℝ) (z : Vec4)
    (i : Fin 4) (hi : i≠1) :
    pderiv4 i (mixedPulse f g a b o) z=
      Waveform.mix f g (pderiv4 i (liftPt2_4 a) z) (pderiv4 i (liftPt2_4 b) z) (z 1-o) := by
  have hA := PD.of_diff i ((contDiff_liftPt2_4 ha).differentiable (by simp [smoothOrder]) z)
  have hB := PD.of_diff i ((contDiff_liftPt2_4 hb).differentiable (by simp [smoothOrder]) z)
  have ht := (PD.angle (z:=z) hi).sub (PD.const o)
  have hf := ht.comp (f.derivative (z 1-o))
  have hg := ht.comp (g.derivative (z 1-o))
  have he := ((hA.mul hf).add (hB.mul hg)).eq
  rw [show mixedPulse f g a b o=(fun w=>liftPt2_4 a w*f (w 1-o)+liftPt2_4 b w*g (w 1-o)) from rfl]
  simpa [mixedPulse,Waveform.mix,Waveform.scale,Waveform.add,liftPt2_4] using he

lemma mixedPulse_lateral (f g : Waveform) {a b : Pt2→ℝ}
    (ha : ContDiff ℝ smoothOrder a) (hb : ContDiff ℝ smoothOrder b) (o : ℝ) (z : Vec4)
    (i : Fin 4) (hi : i≠1) :
    pderiv4 i (pderiv4 1 (mixedPulse f g a b o)) z=
      Waveform.mix f.diff g.diff (pderiv4 i (liftPt2_4 a) z)
        (pderiv4 i (liftPt2_4 b) z) (z 1-o) := by
  rw [show pderiv4 1 (mixedPulse f g a b o)=mixedPulse f.diff g.diff a b o from
    funext (mixedPulse_time f g ha hb o)]
  exact mixedPulse_angle f.diff g.diff ha hb o z i hi

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
