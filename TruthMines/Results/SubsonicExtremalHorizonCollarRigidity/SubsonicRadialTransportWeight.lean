/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWeightedTransportPoincare
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanConjugation
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicParallelFrameGauge

/-!
# Weighted radial transport on a local density

The true radial derivative in logarithmic coordinates is the
constant coordinate vector. On a compact test only its local
stationary density matters: a global positive extension need
not be stationary away from the support. The skew derivative
equals the ordinary radial derivative where the test is nonzero,
so the already verified skew integration-by-parts identity
gives the actual radial mass estimate without a mean-zero
condition on transported fields.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian

lemma cylDirection_e (i:I) (f:E→ℝ) (z:E):
    cylDirection (fun _=>e i) f z=D i f z:=by
  unfold cylDirection
  simp [e,Pi.single_apply]

lemma cylHalfDiv_radial_zero {U:Set E} (hU:IsOpen U) (μ:E→ℝ) {z:E} (hz:z∈U)
    (hsm:ContDiffOn ℝ ∞ μ U) (hpos:∀ y∈U,0<μ y)
    (hμ:∀ y∈U,μ y=μ (radialScale 0 y)):
    cylHalfDiv μ (fun _=>e 1) z=0:=by
  have hc(a:I):D a (fun _ :E=>e 1 a) z=0:=Coordinate.partialAlong_const e a _ z
  have hD:D 1 (fun y=>Real.log (μ y)) z=0:=by
    let f:=fun y=>Real.log (μ y)
    have hs:ContDiffOn ℝ ∞ f U:=hsm.log (fun y hy=>(hpos y hy).ne')
    have hd:HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • e 1):=by
      simpa only [zero_smul,add_zero] using
        ((hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline:=hd.comp_hasDerivAt 0 (affineLine_hasDerivAt z (e 1) 0)
    have ht:∀ᶠ t:ℝ in 𝓝 0,z+t • e 1∈U:=by
      have hnear:Continuous (fun t:ℝ=>z+t • e 1):=continuous_const.add (continuous_id.smul continuous_const)
      have hn:U∈𝓝 (z+(0:ℝ) • e 1):=by
        simpa only [zero_smul,add_zero] using hU.mem_nhds hz
      exact hnear.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (z+(0:ℝ) • e 1),y∈U from hn)
    have he:(fun t:ℝ=>f (z+t • e 1))=ᶠ[𝓝 0](fun _=>f z):=by
      filter_upwards [ht] with t ht
      unfold f
      rw [hμ _ ht,NormalChart4.radialScale_zero_add_radial,←hμ z hz]
    exact hline.unique ((hasDerivAt_const (0:ℝ) (f z)).congr_of_eventuallyEq he)
  unfold cylHalfDiv cylDiv cylPlainDiv
  rw [cylDirection_e,hD]
  simp [hc]

theorem radialTransport_weighted {P α β ε:ℝ} (hP:0<P) (hα:0≤α) (hβ:0<β) (hε:0≤ε)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (u:CylTestFn P)
    (hdiv:∀ z:E,u z≠0→cylHalfDiv μ (fun _=>e 1) z=0):
    let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
    cylIntegral P (fun z=>μ z*(a z)^2*(u z)^2)≤
      cylIntegral P (fun z=>μ z*(D 1 u z-a z*u z)^2) :=by
  intro a
  have ha:CylCoeff P a:=cylLogSlope_coeff hε
  let X:E→E:=fun _=>e 1
  have hX(i:I):CylCoeff P (fun z=>X z i):=⟨contDiff_const,fun _ _=>rfl⟩
  have ha1(z:E):0≤cylDirection X a z:=by
    rw [cylRadialFunction_direction (show X z 1=1 by simp [X,e])
      (subsonicLogSlope_hasDerivAt α β ε (z 1) hε)]
    exact (subsonicLogSlope_bounds (t:=z 1) hα hβ hε).2.1
  have h:=cylTransport_weighted_lower hP μ hμ hpos X hX a ha ha1 u
  have he(z:E):cylSkewDerivative μ X u z=D 1 u z:=by
    unfold cylSkewDerivative X
    rw [cylDirection_e]
    by_cases hz:u z=0
    · rw [hz,mul_zero,add_zero]
    · rw [hdiv z hz,zero_mul,add_zero]
  change cylIntegral P (fun z=>μ z*(a z)^2*(u z)^2)≤
    cylIntegral P (fun z=>μ z*(cylSkewDerivative μ X u z-a z*u z)*
      (cylSkewDerivative μ X u z-a z*u z)) at h
  exact h.trans_eq (by
    congr 1
    funext z
    rw [he]
    ring)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
