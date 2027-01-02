/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ConformalBaseCurvature
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # The genuine harmonic Cauchy contradiction on the reflected strip

For a smooth real harmonic function the complex derivative
u_x-i u_y is holomorphic by the two actual Cauchy--Riemann
equations. Its constant left Cauchy data determine this derivative
on the whole connected strip, and integrating along y=0 contradicts
the other Dirichlet value. No analyticity assumption is added. -/

@[expose] public noncomputable section
open Set Filter Function Complex MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def rescaledHarmonicGradient (u:OrbitPlane→ℝ)(z:ℂ):ℂ:=
  Complex.equivRealProdCLM.symm (orbD 0 u (z.re,z.im),-orbD 1 u (z.re,z.im))

def reflectedComplexStrip (ε:ℝ):Set ℂ:=Complex.reCLM ⁻¹' Ioo (-ε) (1+ε)

theorem rescaledHarmonicGradient_holomorphic {u:OrbitPlane→ℝ}{ε:ℝ}
    (hu:ContDiffOn ℝ ∞ u (Ioo (-ε) (1+ε)×ˢ(univ:Set ℝ)))(hΔ:∀p∈Ioo (-ε) (1+ε)×ˢ(univ:Set ℝ),conformalLaplacian 1 u p=0):
    DifferentiableOn ℂ (rescaledHarmonicGradient u) (reflectedComplexStrip ε):=by
  intro z hz
  let P:=Complex.equivRealProdCLM
  let p:OrbitPlane:=P z
  let A:=orbD 0 u
  let B:=orbD 1 u
  have hp:p∈Ioo (-ε) (1+ε)×ˢ(univ:Set ℝ):=⟨hz,mem_univ _⟩
  have R:=hu.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
  have hA:ContDiffAt ℝ ∞ A p:=(R.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have hB:ContDiffAt ℝ ∞ B p:=(R.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have dA:HasFDerivAt A (fderiv ℝ A p) p:=(hA.differentiableAt (by simp)).hasFDerivAt
  have dB:HasFDerivAt B (fderiv ℝ B p) p:=(hB.differentiableAt (by simp)).hasFDerivAt
  have d:=P.symm.hasFDerivAt.comp z ((dA.comp z P.hasFDerivAt).prodMk ((dB.neg).comp z P.hasFDerivAt))
  change HasFDerivAt (rescaledHarmonicGradient u) _ z at d
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv]
  change P.symm (fderiv ℝ A p (P Complex.I),-(fderiv ℝ B p (P Complex.I)))=
    Complex.I•P.symm (fderiv ℝ A p (P 1),-(fderiv ℝ B p (P 1)))
  have eI:P Complex.I=(0,1):=by ext <;> simp [P]
  have e1:P 1=(1,0):=by ext <;> simp [P]
  rw [eI,e1]
  change P.symm (orbD 1 A p,-orbD 1 B p)=Complex.I•P.symm (orbD 0 A p,-orbD 0 B p)
  have mix:orbD 1 A p=orbD 0 B p:=orbitD_comm_of_C2 (R.of_le (by simp)) 1 0
  have lap:=hΔ p ⟨hz,mem_univ _⟩
  change 1⁻¹^2*orbD 0 A p+orbD 1 B p=0 at lap
  norm_num at lap
  apply Complex.ext
  · simp [P,smul_eq_mul,Complex.mul_re,mix]
  · simp [P,smul_eq_mul,Complex.mul_im]
    linarith only [lap]

/-- Both vertical Dirichlet sides and a positive constant left
normal derivative are incompatible with a smooth harmonic lapse
on the actual reflected infinite strip. -/
theorem rescaledHarmonicCauchy_contradiction_on {u:OrbitPlane→ℝ}{ε c:ℝ}
    (hu:ContDiffOn ℝ ∞ u (Ioo (-ε) (1+ε)×ˢ(univ:Set ℝ)))(hε:0<ε)(hc:0<c)
    (hΔ:∀p∈Ioo (-ε) (1+ε)×ˢ(univ:Set ℝ),conformalLaplacian 1 u p=0)
    (h0:∀y:ℝ,u (0,y)=0)(h1:∀y:ℝ,u (1,y)=0)
    (hderiv:∀y:ℝ,orbD 0 u (0,y)=c):False:=by
  let O:=reflectedComplexStrip ε
  let G:=fun z=>rescaledHarmonicGradient u z-(c:ℂ)
  have Oo:IsOpen O:=isOpen_Ioo.preimage Complex.reCLM.continuous
  have Oc:IsPreconnected O:=((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hO:∀s∈Icc (0:ℝ) 1,(s:ℂ)∈O:=by
    intro s hs
    change s∈Ioo (-ε) (1+ε)
    exact ⟨(neg_lt_zero.mpr hε).trans_le hs.1,hs.2.trans_lt (by linarith)⟩
  have O0:(0:ℂ)∈O:=by simpa using hO 0 ⟨le_rfl,zero_le_one⟩
  have hd:DifferentiableOn ℂ G O:=(rescaledHarmonicGradient_holomorphic hu hΔ).sub (differentiableOn_const (c:ℂ))
  have R(p:OrbitPlane)(hp:p.1∈Icc 0 1):ContDiffAt ℝ ∞ u p:=
    hu.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show p∈Ioo (-ε) (1+ε)×ˢ(univ:Set ℝ) from
        ⟨⟨(neg_lt_zero.mpr hε).trans_le hp.1,hp.2.trans_lt (by linarith)⟩,mem_univ _⟩))
  have hy(y:ℝ):orbD 1 u (0,y)=0:=by
    have D:HasDerivAt (fun t=>u (0,t)) (orbD 1 u (0,y)) y:=
      ((R (0,y) ⟨le_rfl,zero_le_one⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y 0).prodMk (hasDerivAt_id y))
    rw [show (fun t=>u (0,t))=(fun _:ℝ=>0) from funext h0] at D
    exact D.unique (hasDerivAt_const y 0)
  have hz(y:ℝ):G ((y:ℂ)*Complex.I)=0:=by
    unfold G rescaledHarmonicGradient
    simp [Complex.mul_re,Complex.mul_im,hderiv,hy,Complex.equivRealProdCLM_symm_apply]
  have hT:Tendsto (fun y:ℝ=>(y:ℂ)*Complex.I) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · have C:Continuous (fun y:ℝ=>(y:ℂ)*Complex.I):=Complex.continuous_ofReal.mul continuous_const
      have D:=C.continuousAt (x:=(0:ℝ))
      simpa using D.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0:y≠0:=by simpa using hy
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0) Complex.I_ne_zero
  have hf:∃ᶠ z:ℂ in 𝓝[≠] 0,G z=0:=
    hT.frequently (p:=fun z=>G z=0) (Eventually.of_forall hz).frequently
  have eq:EqOn G (fun _=>0) O:=(hd.analyticOnNhd Oo).eqOn_zero_of_preconnected_of_frequently_eq_zero Oc O0 hf
  have dx(s:ℝ)(hs:s∈Icc 0 1):orbD 0 u (s,0)=c:=by
    have E:=eq (hO s hs)
    have H:=congrArg Complex.re E
    exact sub_eq_zero.mp (by simpa [G,rescaledHarmonicGradient,Complex.equivRealProdCLM_symm_apply] using H)
  have C:ContinuousOn (fun s=>u (s,0)) (Icc 0 1):=by
    intro s hs
    have A:ContDiffAt ℝ ∞ (fun r=>u (r,0)) s:=(R (s,0) hs).comp s (contDiffAt_id.prodMk contDiffAt_const)
    exact A.continuousAt.continuousWithinAt
  have D(s:ℝ)(hs:s∈Icc 0 1):HasDerivAt (fun t=>u (t,0)) c s:=by
    rw [←dx s hs]
    exact ((R (s,0) hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C
    (fun s hs=>D s (Ioo_subset_Icc_self hs)) (intervalIntegrable_const (c:=c))
  rw [h0 0,h1 0] at I
  norm_num at I
  linarith

theorem rescaledHarmonicCauchy_contradiction {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {ε c:ℝ}(hε:0<ε)(hc:0<c)
    (hΔ:∀p∈Ioo (-ε) (1+ε)×ˢ(univ:Set ℝ),conformalLaplacian 1 u p=0)
    (h0:∀y:ℝ,u (0,y)=0)(h1:∀y:ℝ,u (1,y)=0)
    (hderiv:∀y:ℝ,orbD 0 u (0,y)=c):False:=
  rescaledHarmonicCauchy_contradiction_on hu.contDiffOn hε hc hΔ h0 h1 hderiv

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
