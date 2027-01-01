/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCoupledTailIntegrals
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanEstimate

/-!
# Smoothness and exact compact support of the physical test densities

The actual normalized wave and signed defect are smooth on the
true open logarithmic chart, and vanish outside the compact
spatial support regardless of the global extensions of the metric.
This justifies the finite-band integrals used to sum the estimates.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian NormalChart4

lemma coordinateScalarWave_smooth {V:Set E} (ho:IsOpen V) {M:MetricField}
    (hm:∀ i j,ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z=>M z i j) V)
    (hd:∀ z∈V,(M z).det≠0)
    {u:E→ℝ} (hu:ContDiffOn ℝ (↑(⊤ : ℕ∞)) u V):
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (coordinateScalarWave M u) V:=by
  unfold coordinateScalarWave
  exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
    (Coordinate.smooth_inv hm hd i j).mul ((D_smooth ho (D_smooth ho hu j) i).sub
      (ContDiffOn.sum fun k _=>(Coordinate.smooth_christoffel e ho hm hd k i j).mul (D_smooth ho hu k)))

lemma coordinateScalarWave_zero_of_locally_zero {V:Set E} (ho:IsOpen V)
    {u:E→ℝ} (hu:∀ z∈V,u z=0) (M:MetricField) {z:E} (hz:z∈V):
    coordinateScalarWave M u z=0:=by
  have hD(i:I)(y:E)(hy:y∈V):D i u y=0:=D_const_on_open ho hu hy i
  have hD2(i j:I):D i (D j u) z=0:=D_const_on_open ho (hD j) hz i
  unfold coordinateScalarWave
  simp [hD2,fun i=>hD i z hz]

lemma cylQuadratic_smooth_local {V:Set E} (ho:IsOpen V) {Q:MetricField}
    (hQ:∀ i j,ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z=>Q z i j) V) {u:E→ℝ} (hu:ContDiffOn ℝ (↑(⊤ : ℕ∞)) u V):
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (cylQuadratic Q u) V:=by
  unfold cylQuadratic
  exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
    ((hQ i j).mul (D_smooth ho hu j)).mul (D_smooth ho hu i)

lemma cylLogFullEnergy_smooth_local {V:Set E} (ho:IsOpen V) {μ a u:E→ℝ}
    (hμ:ContDiffOn ℝ (↑(⊤ : ℕ∞)) μ V) (ha:ContDiffOn ℝ (↑(⊤ : ℕ∞)) a V) (hu:ContDiffOn ℝ (↑(⊤ : ℕ∞)) u V):
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (cylLogFullEnergy μ a u) V:=by
  unfold cylLogFullEnergy cylScaledPartial
  exact (hμ.mul ha).mul ((ContDiffOn.sum fun j _=>
    ((cylScale_smooth j).contDiffOn.mul (D_smooth ho hu j)).pow 2).add
    ((ha.pow 2).mul (hu.pow 2)))

lemma cylTwistDefect_smooth_local {V:Set E} (ho:IsOpen V) {μ a u:E→ℝ}
    {Q:MetricField} {K:E→E} {δ η:ℝ}
    (hμ:ContDiffOn ℝ (↑(⊤ : ℕ∞)) μ V) (ha:ContDiffOn ℝ (↑(⊤ : ℕ∞)) a V)
    (hQ:∀ i j,ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z=>Q z i j) V)
    (hK:∀ i,ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z=>K z i) V)
    (hu:ContDiffOn ℝ (↑(⊤ : ℕ∞)) u V):
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (cylTwistDefect μ a Q K δ η u) V:=by
  have hV:ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z:E=>Real.exp (z 1)*D 0 u z) V:=
    (cylScale_smooth 0).contDiffOn.mul (D_smooth ho hu 0)
  unfold cylTwistDefect
  exact hμ.mul ((contDiffOn_const.mul ha).mul
    (((cylDirection_smooth ho hK hu).pow 2).sub
      ((contDiffOn_const.mul (cylQuadratic_smooth_local ho hQ hu)).add
        (contDiffOn_const.mul ((hV.pow 2).add ((ha.pow 2).mul (hu.pow 2)))))))

lemma cylLogFullEnergy_zero_of_locally_zero {V:Set E} (ho:IsOpen V)
    {μ a u:E→ℝ} (hu:∀ z∈V,u z=0) {z:E} (hz:z∈V):
    cylLogFullEnergy μ a u z=0:=by
  have hD(i:I):D i u z=0:=D_const_on_open ho hu hz i
  simp [cylLogFullEnergy,cylScaledPartial,hD,hu z hz]

lemma cylTwistDefect_zero_of_locally_zero {V:Set E} (ho:IsOpen V)
    {μ a u:E→ℝ} {Q:MetricField} {K:E→E} {δ η:ℝ} (hu:∀ z∈V,u z=0) {z:E} (hz:z∈V):
    cylTwistDefect μ a Q K δ η u z=0:=by
  have hD(i:I):D i u z=0:=D_const_on_open ho hu hz i
  simp [cylTwistDefect,cylDirection,cylQuadratic,hD,hu z hz]

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

lemma compactTest_open_exterior {T N:ℝ}:IsOpen (proj4 ⁻¹' (A.spatialBand T N)ᶜ):=
  (A.spatialBand_compact T N).isClosed.isOpen_compl.preimage continuous_proj4

lemma compactTest_outside_band {T N:ℝ} {z:E} (hz:z∈cylStrip (HorizonShell4.period Ω))
    (hn:z∉A.bandRegion T N):z∈proj4 ⁻¹' (A.spatialBand T N)ᶜ:=by
  intro h
  exact hn ((A.bandRegion_strip T N).symm ▸ ⟨hz,h⟩)

theorem compact_curvature_carleman_to_band {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {α β ε η:ℝ} (hε:0<ε)
    (T:ℝ) (N:ℕ)
    (hp:∀ z∈radialCylinder A.U A.R,0<((p.chart i).chartScaledBlock g Γ z)⁻¹ 1 1)
    (hdom:A.bandRegion T N⊆(p.chart i).chartLogDomain Γ A.U A.R)
    (us:CurvatureIndex→CylTestFn (HorizonShell4.period Ω))
    (hz:∀ q z,proj4 z∉A.spatialBand T N→us q z=0)
    (m:ℝ)
    (hcarleman:
      let P:=HorizonShell4.period Ω
      let c:=p.chart i
      let μ:=c.chartSectionDensity g
      let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
      let f:=fun z:E=>subsonicLogPhase α β ε (z 1)
      let M:=c.chartLogMetric g Γ sgn
      m*(∑ q:CurvatureIndex,cylIntegral P (cylLogFullEnergy μ a (us q)))≤
        2*(∑ q:CurvatureIndex,cylIntegral P (fun z=>μ z*(Real.exp (f z)*
          (coordinateScalarWave M (fun y=>Real.exp (-f y)*us q y) z/(M z)⁻¹ 1 1))^2))+
        ∑ q:CurvatureIndex,cylIntegral P (cylTwistDefect μ a (c.chartLeadingAngularPrincipal g Γ)
          (c.chartLeadingDrift k) δ η (us q))):
    let c:=p.chart i
    let μ:=c.chartSectionDensity g
    let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
    let f:=fun z:E=>subsonicLogPhase α β ε (z 1)
    let M:=c.chartLogMetric g Γ sgn
    m*(∫ z in A.bandRegion T N,∑ q:CurvatureIndex,cylLogFullEnergy μ a (us q) z)≤
      2*(∫ z in A.bandRegion T N,∑ q:CurvatureIndex,μ z*(Real.exp (f z)*
        (coordinateScalarWave M (fun y=>Real.exp (-f y)*us q y) z/(M z)⁻¹ 1 1))^2)+
      (∫ z in A.bandRegion T N,∑ q:CurvatureIndex,cylTwistDefect μ a (c.chartLeadingAngularPrincipal g Γ)
        (c.chartLeadingDrift k) δ η (us q) z):=by
  let c:=p.chart i
  let V:=c.chartLogDomain Γ A.U A.R
  have hsub:=A.sub.trans A.P.W_sub
  have ho:=c.chartLogDomain_open hg.smooth_Γ A.R_pos A.open_U hsub
  have htrans:∀ s:ℝ,∀ x:E,x∈A.U↔HorizonShell4.vTranslationFlow s x∈A.U:=by
    intro s x;rw [congrFun (HorizonShell4.vTranslationFlow_eq_add s) x]
    exact A.time_invariant x s
  have hM:=c.chartLogMetric_smooth hg A.R_pos A.open_U hsub htrans hs
  have hmd(z:E)(hz:z∈V):((c.chartLogMetric g Γ sgn) z).det≠0:=
    (c.chartLogMetric_det_neg hg A.R_pos hsub htrans hs hz).ne
  have hinv:=Coordinate.smooth_inv hM hmd
  have hV:V⊆c.chartHorizonDomain:=fun z hz=>c.chartLogDomain_horizonDomain A.R_pos hsub hz
  have hμ:= (c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).mono hV
  have hQ:=fun i j=>(c.chartLeadingAngularPrincipal_smooth hg i j).mono hV
  have hK:=fun i=>(c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k) i).mono hV
  have ha:ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z:E=>subsonicLogSlope α β ε (z 1)) V:=
    (cylLogSlope_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε.le).smooth.contDiffOn
  have hf:ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z:E=>subsonicLogPhase α β ε (z 1)) V:=
    (cylLogPhase_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε).smooth.contDiffOn
  have hu(q:CurvatureIndex):ContDiffOn ℝ (↑(⊤ : ℕ∞)) (us q:E→ℝ) V:=
    (cylTestFn_property (us q)).smooth.contDiffOn
  let W:=proj4 ⁻¹' (A.spatialBand T N)ᶜ
  have hWo:IsOpen W:=A.compactTest_open_exterior
  have hout(q:CurvatureIndex)(z:E)(hy:z∈W):us q z=0:=hz q z hy
  let μ:=c.chartSectionDensity g
  let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
  let f:=fun z:E=>subsonicLogPhase α β ε (z 1)
  let M:=c.chartLogMetric g Γ sgn
  let P:=HorizonShell4.period Ω
  let Efull:=fun q:CurvatureIndex=>cylLogFullEnergy μ a (us q)
  let Src:=fun q:CurvatureIndex=>fun z:E=>μ z*(Real.exp (f z)*
      (coordinateScalarWave M (fun y=>Real.exp (-f y)*us q y) z/(M z)⁻¹ 1 1))^2
  let Def:=fun q:CurvatureIndex=>cylTwistDefect μ a (c.chartLeadingAngularPrincipal g Γ)
        (c.chartLeadingDrift k) δ η (us q)
  have hfullcont(q:CurvatureIndex):ContinuousOn (Efull q) (A.bandRegion T N):=
    (cylLogFullEnergy_smooth_local ho hμ ha (hu q)).continuousOn.mono hdom
  have hsrccont(q:CurvatureIndex):ContinuousOn (Src q) (A.bandRegion T N):=by
    have hw:ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun y=>Real.exp (-f y)*us q y) V:=
      (hf.neg.exp).mul (hu q)
    have hn(z:E)(hz:z∈V):0<(M z)⁻¹ 1 1:=
      c.chartLogMetric_radialInverse_pos hg A.R_pos hsub htrans hp hs hz
    exact ((hμ.mul ((hf.exp.mul ((coordinateScalarWave_smooth ho hM hmd hw).div
      (hinv 1 1) (fun z hz=>(hn z hz).ne'))).pow 2)).continuousOn.mono hdom)
  have hdefcont(q:CurvatureIndex):ContinuousOn (Def q) (A.bandRegion T N):=
    (cylTwistDefect_smooth_local ho hμ ha hQ hK (hu q)).continuousOn.mono hdom
  have hfullzero(q:CurvatureIndex)(z:E)(hzS:z∈cylStrip P)(hzB:z∉A.bandRegion T N):Efull q z=0:=
    cylLogFullEnergy_zero_of_locally_zero hWo (hout q) (A.compactTest_outside_band hzS hzB)
  have hdefzero(q:CurvatureIndex)(z:E)(hzS:z∈cylStrip P)(hzB:z∉A.bandRegion T N):Def q z=0:=
    cylTwistDefect_zero_of_locally_zero hWo (hout q) (A.compactTest_outside_band hzS hzB)
  have hsrczero(q:CurvatureIndex)(z:E)(hzS:z∈cylStrip P)(hzB:z∉A.bandRegion T N):Src q z=0:=by
    unfold Src
    rw [coordinateScalarWave_zero_of_locally_zero hWo
      (fun y hy=>by rw [hout q y hy,mul_zero]) M (A.compactTest_outside_band hzS hzB)]
    simp
  change m*(∑ q:CurvatureIndex,cylIntegral P (Efull q))≤
    2*(∑ q:CurvatureIndex,cylIntegral P (Src q))+∑ q:CurvatureIndex,cylIntegral P (Def q) at hcarleman
  rw [A.cylIntegral_sum_band Efull hfullcont hfullzero,A.cylIntegral_sum_band Src hsrccont hsrczero,
    A.cylIntegral_sum_band Def hdefcont hdefzero] at hcarleman
  exact hcarleman

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
