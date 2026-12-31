/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWeightedWaveIdentity
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicGeneratorPoincare

/-!
# The two actual cylindrical lower-order estimates

The generator Poincaré inequality is integrated over the
remaining chart coordinates with a stationary nonnegative
weight. The radial transport inequality uses the exact skew
pairing and the slope derivative; it needs no generator
zero-mean assumption on the transported variables.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma cylIntegral_nonneg (P:ℝ) {f:E→ℝ} (h:∀ z,0≤f z) : 0≤cylIntegral P f :=
  integral_nonneg (fun z=>h (embed4 z.1 z.2))

lemma cylIntegral_mono {P:ℝ} {f g:E→ℝ}
    (hf:CylTest P f) (hg:CylTest P g) (h:∀ z,f z≤g z) :
    cylIntegral P f≤cylIntegral P g :=
  integral_mono hf.integrable hg.integrable (fun z=>h (embed4 z.1 z.2))

/-- A time-independent multiplier may include the exact x²
factor, section density, and radial Carleman slope. -/
theorem cylWeighted_generator_poincare {P:ℝ} (hP:0<P)
    {b:E→ℝ} (hb:CylCoeff P b) (hbp:∀ z,0≤b z)
    (hstat:∀ v:ℝ,∀ y:E4,b (embed4 v y)=b (embed4 0 y))
    {u:E→ℝ} (hu:CylTest P u)
    (hmean:∀ y:E4,∫ v in (0:ℝ)..P,u (embed4 v y)=0) :
    cylIntegral P (fun z=>b z*(u z)^2)≤
      P^2*cylIntegral P (fun z=>b z*(D 0 u z)^2) := by
  have h1:CylTest P (fun z=>b z*(u z)^2) := by
    simpa only [pow_two] using (hu.mul_coeff hu.coeff).coeff_mul hb
  have h2:CylTest P (fun z=>b z*(D 0 u z)^2) := by
    simpa only [pow_two] using
      ((hu.coordinateDerivative 0).mul_coeff (hu.coordinateDerivative 0).coeff).coeff_mul hb
  have h1I:=h1.integrable.swap
  have h2I:=h2.integrable.swap
  unfold cylIntegral cylMeasure
  have hswap1: (∫ z:ℝ×E4,b (embed4 z.1 z.2)*(u (embed4 z.1 z.2))^2
        ∂(volume.restrict (Icc (0:ℝ) P)).prod volume)=
      ∫ z:E4×ℝ,b (embed4 z.2 z.1)*(u (embed4 z.2 z.1))^2
        ∂volume.prod (volume.restrict (Icc (0:ℝ) P)) :=
    (integral_prod_swap (μ:=volume.restrict (Icc (0:ℝ) P)) (ν:=volume)
      (fun z:ℝ×E4=>b (embed4 z.1 z.2)*(u (embed4 z.1 z.2))^2)).symm
  have hswap2: (∫ z:ℝ×E4,b (embed4 z.1 z.2)*(D 0 u (embed4 z.1 z.2))^2
        ∂(volume.restrict (Icc (0:ℝ) P)).prod volume)=
      ∫ z:E4×ℝ,b (embed4 z.2 z.1)*(D 0 u (embed4 z.2 z.1))^2
        ∂volume.prod (volume.restrict (Icc (0:ℝ) P)) :=
    (integral_prod_swap (μ:=volume.restrict (Icc (0:ℝ) P)) (ν:=volume)
      (fun z:ℝ×E4=>b (embed4 z.1 z.2)*(D 0 u (embed4 z.1 z.2))^2)).symm
  change (∫ z:ℝ×E4,b (embed4 z.1 z.2)*(u (embed4 z.1 z.2))^2
    ∂(volume.restrict (Icc (0:ℝ) P)).prod volume)≤P^2*
    (∫ z:ℝ×E4,b (embed4 z.1 z.2)*(D 0 u (embed4 z.1 z.2))^2
      ∂(volume.restrict (Icc (0:ℝ) P)).prod volume)
  change Integrable (fun z:E4×ℝ=>b (embed4 z.2 z.1)*(u (embed4 z.2 z.1))^2)
    (volume.prod (volume.restrict (Icc (0:ℝ) P))) at h1I
  change Integrable (fun z:E4×ℝ=>b (embed4 z.2 z.1)*(D 0 u (embed4 z.2 z.1))^2)
    (volume.prod (volume.restrict (Icc (0:ℝ) P))) at h2I
  rw [hswap1,hswap2,integral_prod _ h1I,integral_prod _ h2I]
  rw [←integral_const_mul]
  apply integral_mono
  · exact h1I.integral_prod_left
  · exact h2I.integral_prod_left.const_mul _
  intro y
  have hder(v:ℝ):HasDerivAt (fun s=>u (embed4 s y)) (D 0 u (embed4 v y)) v :=
    (hu.smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v
      (NormalChart4.generatorLine_hasDerivAt y v)
  have hcont:Continuous (fun v:ℝ=>D 0 u (embed4 v y)) :=
    (hu.coordinateDerivative 0).smooth.continuous.comp
      (contDiff_embed4.continuous.comp (continuous_id.prodMk continuous_const))
  have h:=generatorPeriod_poincare hP hder hcont (hmean y)
  simp_rw [hstat,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hP.le]
  calc
    _≤b (embed4 0 y)*(P^2*∫ v in (0:ℝ)..P,(D 0 u (embed4 v y))^2) :=
      mul_le_mul_of_nonneg_left h (hbp _)
    _=_:=by ring

/-- Exact radial transport energy after exponential conjugation:
the slope square is controlled without imposing zero mean. -/
theorem cylTransport_weighted_lower {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (a:E→ℝ) (ha:CylCoeff P a)
    (ha1:∀ z,0≤cylDirection X a z) (u:CylTestFn P) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let A0:=cylMultiplicationEnd a ha
    cylMass P μ (fun z=>a z^2) u≤B ((Dm-A0) u) ((Dm-A0) u) := by
  intro B Dm A0
  let A1:=cylMultiplicationEnd (cylDirection X a) (ha.direction hX)
  have hB:=cylWeightedPair_symm μ hμ
  have hD (f g:CylTestFn P):B (Dm f) g= -B f (Dm g):=
    cylWeightedPair_skew hP μ hμ hpos X hX f g
  have hA (f g:CylTestFn P):B (A0 f) g=B f (A0 g):=
    cylWeightedPair_mul_symm μ hμ a ha f g
  have hC : Dm (A0 u)=A0 (Dm u)+A1 u :=
    congrArg (fun L:Module.End ℝ (CylTestFn P)=>L u) (cylSkewEnd_mul μ hμ hpos X hX a ha)
  have hmix : 2*B (Dm u) (A0 u)= -B (A1 u) u := by
    have hh:=hD u (A0 u)
    rw [hC,map_add,←hA,hB u (A0 (Dm u)),hA,hB u (A1 u)] at hh
    linarith
  have hAA:B (A0 u) (A0 u)=cylMass P μ (fun z=>a z^2) u := by
    change cylPair P μ (fun z=>a z*u z) (fun z=>a z*u z)=_
    rw [←cylPair_mul_left_transfer,show (fun z=>a z*(a z*u z))=(fun z=>a z^2*u z)
      by funext z;ring,cylPair_mul_mass]
  have hA1:B (A1 u) u=cylMass P μ (cylDirection X a) u:=
    cylPair_mul_mass P μ (cylDirection X a) u
  have hnonneg : 0≤B (Dm u) (Dm u):=
    cylWeightedPair_self_nonneg μ hμ (fun z=>(hpos z).le) (Dm u)
  have hA1p:0≤B (A1 u) u := by
    rw [hA1]
    apply cylIntegral_nonneg
    intro z
    exact mul_nonneg (mul_nonneg (hpos z).le (ha1 z)) (sq_nonneg _)
  have he:B ((Dm-A0) u) ((Dm-A0) u)=
      B (Dm u) (Dm u)+B (A0 u) (A0 u)-2*B (Dm u) (A0 u) := by
    simp only [LinearMap.sub_apply,map_sub]
    rw [hB (A0 u) (Dm u)]
    ring
  rw [he,hmix,hAA]
  linarith

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
