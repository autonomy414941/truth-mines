/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearClosure5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The second radial lapse coefficient is exactly the differentiated
vacuum horizon equation in the native Gaussian-null belt chart. -/
lemma horizonLapseQuad_belt_at
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) (θ₁ θ₂ : ℝ) :
    S.horizonLapseQuad5 g (embed4_5 0 (S.chart y θ₁ θ₂))=
      (1/2:ℝ)*(divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) (mkVec3 y θ₁ θ₂)+
        ∑ c : Fin 3,horizonTwist3 S g (mkVec3 y θ₁ θ₂) c*horizonTwistUpper3 S g (mkVec3 y θ₁ θ₂) c) := by
  let z := mkVec5 0 0 y θ₁ θ₂
  let G := collarBeltMetric5 S g
  have hz : z∈collarBeltBox5 S := ⟨by simpa [z] using (show (0:ℝ)∈Ioo (-S.r₀) S.r₀ from
    ⟨neg_lt_zero.mpr S.hr₀,S.hr₀⟩),hy⟩
  have hz1 : z 1=0 := by simp [z]
  have hreg : z∈collarBeltRegSet5 S g := horizon_mem_collarBeltRegSet5 D hz hz1
  have hzΦ : collarBeltChart5 S z=embed4_5 0 (S.chart y θ₁ θ₂) := by simp [z,collarBeltChart5,mkVec5]
  have hproj : projBelt5_3 z=mkVec3 y θ₁ θ₂ := by simp [z,projBelt5_3,mkVec5]
  have hfirst : ∀ w∈collarBeltBox5 S,
      pderiv5 1 (fun w => G w 0 0) w=
        radialDeriv5 S (fun x => g x 0 0) (collarBeltChart5 S w) := by
    intro w hw
    have hev : (fun u => G u 0 0)=ᶠ[𝓝 w] fun u => g (collarBeltChart5 S u) 0 0 := by
      filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu
      exact collarBeltMetric5_zero_zero_eq hu
    rw [pderiv5_congr_nhds hev 1,pderiv5_one_comp_collarBeltChart5 S (D.vacuum.smooth 0 0) hw]
  have hev : pderiv5 1 (fun w => G w 0 0)=ᶠ[𝓝 z]
      fun u => radialDeriv5 S (fun x => g x 0 0) (collarBeltChart5 S u) := by
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hz] with u hu
    exact hfirst u hu
  have h := pderiv5_one_sq_collarBeltMetric5_zero_zero_horizon D hreg hz1
  rw [pderiv5_congr_nhds hev 1,pderiv5_one_comp_collarBeltChart5 S
    (contDiffOn_radialDeriv5 S (D.vacuum.smooth 0 0)) hz,hzΦ,hproj] at h
  unfold CompactT2HorizonShell3.horizonLapseQuad5
  change (1/2:ℝ)*radialDeriv5 S (radialDeriv5 S (fun x=>g x 0 0)) (embed4_5 0 (S.chart y θ₁ θ₂))=_
  rw [h]

lemma horizonLapseQuad_belt
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) :
    S.horizonLapseQuad5 g (embed4_5 0 (S.chart y 0 0))=
      (1/2:ℝ)*(divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) (mkVec3 y 0 0)+
        ∑ c : Fin 3,horizonTwist3 S g (mkVec3 y 0 0) c*horizonTwistUpper3 S g (mkVec3 y 0 0) c) :=
  horizonLapseQuad_belt_at D hy 0 0

/-- Exact vector pairing of the intrinsic torus block with the stationary
rotation, on a principal orbit. -/
lemma horizonTwist_torus_belt
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) :
    S.horizonTwistForm5 g (embed4_5 0 (S.chart y 0 0))
      (torusLinGen5 Ω₁ Ω₂ (embed4_5 0 (S.chart y 0 0))) =
      Ω₁*horizonTwist3 S g (mkVec3 y 0 0) 1+Ω₂*horizonTwist3 S g (mkVec3 y 0 0) 2 := by
  let x := embed4_5 0 (S.chart y 0 0)
  have hx : x∈S.collarDomain5 := embedSection_maps S (S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ 0 0).1
  have h₁ := chartTorus_derivative_eq S hy 0 0 0
  have h₂ := chartTorus_derivative_eq S hy 0 0 1
  have he : torusLinGen5 Ω₁ Ω₂ x=
      Ω₁ • embed4_5 0 (orbitGenerator4 0 (proj4 x))+Ω₂ • embed4_5 0 (orbitGenerator4 1 (proj4 x)) := by
    rw [orbitGenerator4_coord,orbitGenerator4_coord]
    ext i; fin_cases i <;> simp [torusLinGen5_eq_embed,stationaryTorusGen4,mkVec4,embed4_5,mkVec5]
  have htw (a b : Vec5) (c d : ℝ) :
      S.horizonTwistForm5 g x (c • a+d • b)=c*S.horizonTwistForm5 g x a+d*S.horizonTwistForm5 g x b := by
    simp_rw [horizonTwistForm_coeff D.vacuum hx]
    simp [Fin.sum_univ_five,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [he,htw,show proj4 x=S.chart y 0 0 from proj4_embed4_5 _ _,←h₁,←h₂]
  simp [horizonTwist3,beltTwist1Jet,mkVec3]
  rfl

/-- The pointwise two-dimensional inverse-Gram Cauchy inequality with
the exact determinant denominator. -/
lemma torusQuadratic_cauchy {a b c p q x y : ℝ}
    (hdet : 0<a*c-b^2) :
    (p*x+q*y)^2≤(a*x^2+2*b*x*y+c*y^2)*((c*p^2-2*b*p*q+a*q^2)/(a*c-b^2)) := by
  -- Explicit positive residual, using only the determinant and a completed square.
  have he : (a*x^2+2*b*x*y+c*y^2)*((c*p^2-2*b*p*q+a*q^2)/(a*c-b^2))-(p*x+q*y)^2=
      ((a*x^2+2*b*x*y+c*y^2)*(c*p^2-2*b*p*q+a*q^2)-(a*c-b^2)*(p*x+q*y)^2)/(a*c-b^2) := by
    field_simp [hdet.ne']
  have hnum : (a*x^2+2*b*x*y+c*y^2)*(c*p^2-2*b*p*q+a*q^2)-(a*c-b^2)*(p*x+q*y)^2=
      (a*x*q-b*x*p+b*y*q-c*y*p)^2 := by ring
  rw [hnum] at he
  linarith [div_nonneg (sq_nonneg (a*x*q-b*x*p+b*y*q-c*y*p)) hdet.le]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
