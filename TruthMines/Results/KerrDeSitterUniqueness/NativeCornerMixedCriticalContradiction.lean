/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerFiniteEnergyAngularRecovery
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskTracelessWeakLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerShiftedVirasoro
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualTracelessLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualTracelessLimit
import Mathlib.Tactic

/-! # A genuinely mixed harmonic density cannot satisfy the static constraint

At its actual interior critical point the two exponential modes have
equal size. The two diagonal second derivatives differ by eight
times the positive density. The angular log-axial derivative is one,
so the native polynomial form of the static traceless constraint
gives the impossible positive expression (6+2p_t^2=0).
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerMixedAmplitude (A B s:ℝ):ℝ:=A*Real.exp (2*s)+B*Real.exp (-2*s)
def cornerMixedAmplitudePrime (A B s:ℝ):ℝ:=2*A*Real.exp (2*s)-2*B*Real.exp (-2*s)
def cornerMixedOrbit (A B:ℝ)(p:OrbitPlane):ℝ:=cornerMixedAmplitude A B p.1*Real.sin (2*p.2)

theorem cornerMixedAmplitude_smooth (A B:ℝ):ContDiff ℝ ∞ (cornerMixedAmplitude A B):=by
  unfold cornerMixedAmplitude
  exact (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).add
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))

theorem cornerMixedOrbit_smooth (A B:ℝ):ContDiff ℝ ∞ (cornerMixedOrbit A B):=
  ((cornerMixedAmplitude_smooth A B).comp contDiff_fst).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

private theorem cornerMixedAmplitude_hasDerivAt (A B s:ℝ):
    HasDerivAt (cornerMixedAmplitude A B) (cornerMixedAmplitudePrime A B s) s:=by
  have h1:HasDerivAt (fun t:ℝ=>2*t) 2 s:=by simpa using (hasDerivAt_id s).const_mul 2
  have h2:HasDerivAt (fun t:ℝ=>-2*t) (-2) s:=by simpa using (hasDerivAt_id s).const_mul (-2)
  convert (h1.exp.const_mul A).add (h2.exp.const_mul B) using 1
  · rfl
  · unfold cornerMixedAmplitudePrime
    ring

private theorem cornerMixedAmplitudePrime_hasDerivAt (A B s:ℝ):
    HasDerivAt (cornerMixedAmplitudePrime A B) (4*cornerMixedAmplitude A B s) s:=by
  have h1:HasDerivAt (fun t:ℝ=>2*t) 2 s:=by simpa using (hasDerivAt_id s).const_mul 2
  have h2:HasDerivAt (fun t:ℝ=>-2*t) (-2) s:=by simpa using (hasDerivAt_id s).const_mul (-2)
  convert (h1.exp.const_mul (2*A)).sub (h2.exp.const_mul (2*B)) using 1
  · rfl
  · unfold cornerMixedAmplitude
    ring

theorem cornerMixedOrbit_first (A B s θ:ℝ):
    orbD 0 (cornerMixedOrbit A B) (s,θ)=cornerMixedAmplitudePrime A B s*Real.sin (2*θ)∧
    orbD 1 (cornerMixedOrbit A B) (s,θ)=cornerMixedAmplitude A B s*(2*Real.cos (2*θ)):=by
  have h1:HasDerivAt (fun y:ℝ=>2*y) 2 θ:=by simpa using (hasDerivAt_id θ).const_mul 2
  have h2:HasDerivAt (fun y:ℝ=>cornerMixedAmplitude A B s*Real.sin (2*y))
      (cornerMixedAmplitude A B s*(2*Real.cos (2*θ))) θ:=by
    convert h1.sin.const_mul (cornerMixedAmplitude A B s) using 1
    ring
  have h0:HasDerivAt (fun y=>cornerMixedOrbit A B (y,θ))
      (cornerMixedAmplitudePrime A B s*Real.sin (2*θ)) s:=by
    change HasDerivAt (fun y=>cornerMixedAmplitude A B y*Real.sin (2*θ)) _ s
    exact (cornerMixedAmplitude_hasDerivAt A B s).mul_const _
  exact ⟨(sliceX_hasDeriv (cornerMixedOrbit_smooth A B) s θ).unique h0,
    (sliceY_hasDeriv (cornerMixedOrbit_smooth A B) s θ).unique h2⟩

theorem cornerMixedOrbit_second (A B s θ:ℝ):
    orbD 0 (orbD 0 (cornerMixedOrbit A B)) (s,θ)=4*cornerMixedOrbit A B (s,θ)∧
    orbD 1 (orbD 1 (cornerMixedOrbit A B)) (s,θ)= -4*cornerMixedOrbit A B (s,θ):=by
  have H0:orbD 0 (cornerMixedOrbit A B)=fun p=>cornerMixedAmplitudePrime A B p.1*Real.sin (2*p.2):=
    funext fun p=>(cornerMixedOrbit_first A B p.1 p.2).1
  have H1:orbD 1 (cornerMixedOrbit A B)=fun p=>cornerMixedAmplitude A B p.1*(2*Real.cos (2*p.2)):=
    funext fun p=>(cornerMixedOrbit_first A B p.1 p.2).2
  have D0:=sliceX_hasDeriv (orbD_smooth (cornerMixedOrbit_smooth A B) 0) s θ
  have D1:=sliceY_hasDeriv (orbD_smooth (cornerMixedOrbit_smooth A B) 1) s θ
  rw [H0] at D0
  rw [H1] at D1
  have h0:=D0.unique ((cornerMixedAmplitudePrime_hasDerivAt A B s).mul_const (Real.sin (2*θ)))
  have h1:HasDerivAt (fun y:ℝ=>2*y) 2 θ:=by simpa using (hasDerivAt_id θ).const_mul 2
  have h2:HasDerivAt (fun y:ℝ=>cornerMixedAmplitude A B s*(2*Real.cos (2*y)))
      (-4*cornerMixedOrbit A B (s,θ)) θ:=by
    convert (h1.cos.const_mul 2).const_mul (cornerMixedAmplitude A B s) using 1
    unfold cornerMixedOrbit
    ring
  constructor
  · rw [H0,h0]
    unfold cornerMixedOrbit
    ring
  · rw [H1]
    exact D1.unique h2

/-- The true critical point of the two-mode density lies inside the
principal strip and has positive density. -/
theorem cornerMixedOrbit_critical {A B:ℝ}(hA:0<A)(hB:0<B):
    let s:=(Real.log (B/A))/4
    let θ:=Real.pi/4
    0<cornerMixedOrbit A B (s,θ)∧
      orbD 0 (cornerMixedOrbit A B) (s,θ)=0∧orbD 1 (cornerMixedOrbit A B) (s,θ)=0:=by
  intro s θ
  have hE:Real.exp (4*s)=B/A:=by
    rw [show 4*s=Real.log (B/A) by dsimp [s];ring,Real.exp_log (div_pos hB hA)]
  have hmatch:A*Real.exp (2*s)=B*Real.exp (-2*s):=by
    calc
      _=A*(Real.exp (4*s)*Real.exp (-2*s)):=by rw [←Real.exp_add];congr 2;ring
      _=_:=by rw [hE];field_simp [hA.ne']
  have hsin:Real.sin (2*θ)=1:=by rw [show 2*θ=Real.pi/2 by dsimp [θ];ring,Real.sin_pi_div_two]
  have hcos:Real.cos (2*θ)=0:=by rw [show 2*θ=Real.pi/2 by dsimp [θ];ring,Real.cos_pi_div_two]
  refine ⟨?_ ,?_ ,?_⟩
  · unfold cornerMixedOrbit cornerMixedAmplitude
    rw [hsin,mul_one]
    positivity
  · rw [(cornerMixedOrbit_first A B s θ).1,hsin,mul_one]
    unfold cornerMixedAmplitudePrime
    linarith
  · rw [(cornerMixedOrbit_first A B s θ).2,hcos,mul_zero,mul_zero]

/-- The static trace-free equation and the angular axial derivative
exclude a true mixed harmonic density. The hypotheses are precisely
the pointwise interior outputs of the preceding limit arguments. -/
theorem cornerMixed_static_traceless_impossible {A B:ℝ}(hA:0<A)(hB:0<B)
    (q p σ:E₂→ℝ)
    (hq:ContDiffOn ℝ ∞ q (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 p (nativeCornerStrip 0 (Real.pi/2)))
    (hform:∀s θ:ℝ,θ∈Ioo 0 (Real.pi/2)→
      q (microscopicEuclidean (s,θ))=cornerMixedOrbit A B (s,θ))
    (hpθ:∀s θ:ℝ,θ∈Ioo 0 (Real.pi/2)→
      partialDeriv 1 p (microscopicEuclidean (s,θ))=Real.cos θ/Real.sin θ)
    (htrace:∀z∈nativeCornerStrip 0 (Real.pi/2),
      tracelessSecond q z-2*cornerTracelessFirstPair σ q z-
        2*q z*cornerTracelessFirstPair (fun z=>Real.log (q z)-p z) p z=0):False:=by
  let s:=(Real.log (B/A))/4
  let θ:=Real.pi/4
  let x:=microscopicEuclidean (s,θ)
  let F:=cornerMixedOrbit A B
  let Fc:=cornerNormalizedPull 1 0 F
  have hθ:θ∈Ioo 0 (Real.pi/2):=⟨by dsimp [θ];positivity,by dsimp [θ];linarith [Real.pi_pos]⟩
  have hx:x∈nativeCornerStrip 0 (Real.pi/2):=hθ
  have hU:IsOpen (nativeCornerStrip 0 (Real.pi/2)):=nativeCornerStrip_open _ _
  have hFc(z:E₂):Fc z=F (z 0,z 1):=by
    unfold Fc cornerNormalizedPull
    rw [cornerShiftEquiv_apply,zero_add,div_one]
  have he(z:E₂)(hz:z∈nativeCornerStrip 0 (Real.pi/2)):q z=Fc z:=by
    rw [hFc]
    calc
      q z=q (microscopicEuclidean (z 0,z 1)):=by rw [show microscopicEuclidean (z 0,z 1)=z from microscopicEuclidean_leftInv z]
      _=F (z 0,z 1):=hform _ _ hz
  have hpc(i:Fin 2)(z:E₂)(hz:z∈nativeCornerStrip 0 (Real.pi/2)):
      partialDeriv i q z=partialDeriv i Fc z:=by
    have heq:q=ᶠ[𝓝 z] Fc:=by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact he y hy
    unfold partialDeriv
    rw [heq.fderiv_eq]
  have hdd(i j:Fin 2):partialDeriv i (partialDeriv j q) x=
      partialDeriv i (partialDeriv j Fc) x:=by
    have H:partialDeriv j q=ᶠ[𝓝 x]partialDeriv j Fc:=by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hpc j y hy
    change fderiv ℝ (partialDeriv j q) x (stdBasis i)=fderiv ℝ (partialDeriv j Fc) x (stdBasis i)
    rw [H.fderiv_eq]
  have hxw:cornerShiftEquiv 0 x=(s,θ):=by
    rw [cornerShiftEquiv_apply,zero_add]
    rfl
  have Fsmooth:ContDiff ℝ ∞ F:=cornerMixedOrbit_smooth A B
  have Hcrit:=cornerMixedOrbit_critical hA hB
  change 0<F (s,θ)∧orbD 0 F (s,θ)=0∧orbD 1 F (s,θ)=0 at Hcrit
  have hqx:q x=F (s,θ):=hform s θ hθ
  have hqpos:0<q x:=by rw [hqx];exact Hcrit.1
  have hq0:partialDeriv 0 q x=0:=by
    rw [hpc 0 x hx,cornerNormalizedPull_partial 1 0 (Fsmooth.differentiable (by simp) _),hxw,div_one]
    exact Hcrit.2.1
  have hq1:partialDeriv 1 q x=0:=by
    rw [hpc 1 x hx,cornerNormalizedPull_partial 1 0 (Fsmooth.differentiable (by simp) _),hxw,div_one]
    exact Hcrit.2.2
  have hqdd0:partialDeriv 0 (partialDeriv 0 q) x=4*q x:=by
    rw [hdd 0 0,cornerNormalizedPull_second_partial 1 0 Fsmooth.contDiffAt,hxw,div_one,hqx]
    exact (cornerMixedOrbit_second A B s θ).1
  have hqdd1:partialDeriv 1 (partialDeriv 1 q) x= -4*q x:=by
    rw [hdd 1 1,cornerNormalizedPull_second_partial 1 0 Fsmooth.contDiffAt,hxw,div_one,hqx]
    exact (cornerMixedOrbit_second A B s θ).2
  have hp1:partialDeriv 1 p x=1:=by
    change partialDeriv 1 p (microscopicEuclidean (s,θ))=1
    rw [hpθ s θ hθ]
    dsimp [θ]
    rw [Real.cos_pi_div_four,Real.sin_pi_div_four,div_self]
    positivity
  have hqs:DifferentiableAt ℝ q x:=(hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hps:DifferentiableAt ℝ p x:=(hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have HA(i:Fin 2):partialDeriv i (fun z=>Real.log (q z)-p z) x=
      partialDeriv i q x/q x-partialDeriv i p x:=by
    rw [partialDeriv_sub (hqs.log hqpos.ne') hps,partial_log_at hqs hqpos.ne']
  have H:=htrace x hx
  unfold tracelessSecond cornerTracelessFirstPair at H
  rw [HA 0,HA 1,hqdd0,hqdd1,hq0,hq1,hp1] at H
  have Hbad:q x*(6+2*(partialDeriv 0 p x)^2)=0:=by
    linear_combination (norm := ring) H
  exact (ne_of_gt (mul_pos hqpos (by positivity))) Hbad

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
