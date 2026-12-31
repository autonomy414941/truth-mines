/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanDivergence
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanReferenceError

/-!
# True stationary section density and regular logarithmic density gradient

The normalized scalar wave differs from the fixed section-density
divergence by the derivative of its actual metric-density ratio.
All coefficients of this derivative are smooth regularized
affine functions, uniformly bounded on compact affine strips.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma AllGeneratorFlat.prod {U:Set E} (ho:IsOpen U) {ι:Type*} (s:Finset ι)
    {f:ι→E→ℝ} (hf:∀ i∈s,AllGeneratorFlat U (f i)) :
    AllGeneratorFlat U (fun z=>∏ i∈s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using AllGeneratorFlat.const ho (1:ℝ)
  | @insert i s hi ih=>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul ho
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

lemma allGeneratorFlat_det {U:Set E} (ho:IsOpen U) {J:MetricField}
    (hJ:∀ i j,AllGeneratorFlat U (fun z=>J z i j)) :
    AllGeneratorFlat U (fun z=>(J z).det) := by
  classical
  simp_rw [Matrix.det_apply']
  apply AllGeneratorFlat.sum ho univ
  intro σ _
  exact (AllGeneratorFlat.const ho _).mul ho
    (AllGeneratorFlat.prod ho univ (fun i _=>hJ (σ i) i))

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

/-- The fixed positive section density on the projected chart. -/
def chartSectionDensity (g:MetricField) (z:E) : ℝ :=
  cylMetricDensity (c.chartLeadingAuxMetric g) z

lemma chartSectionDensity_pos {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    {z:E} (hz:z∈c.chartHorizonDomain) : 0<c.chartSectionDensity g z :=
  Real.sqrt_pos.mpr (abs_pos.mpr (c.chartLeadingAuxMetric_det_ne_zero hg hz))

lemma chartSectionDensity_smooth {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g) :
    ContDiffOn ℝ ∞ (c.chartSectionDensity g) c.chartHorizonDomain :=
  coordinateDensity_smooth (c.chartLeadingAuxMetric_smooth hg)
    (fun _ hz=>c.chartLeadingAuxMetric_det_ne_zero hg hz)

lemma chartSectionDensity_shift {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    (hΩ:Ω≠0) {z:E} (hz:z∈c.chartHorizonDomain) (s:ℝ) (i:I) (hi:i=0∨i=1) :
    c.chartSectionDensity g (z+s • e i)=c.chartSectionDensity g z := by
  unfold chartSectionDensity cylMetricDensity
  rw [c.chartLeadingAuxMetric_shift hg hΩ hz s i hi]

lemma chartSectionDensity_log_flat {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    (hΩ:Ω≠0) {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>Real.log (c.chartSectionDensity g z)) := by
  have ho:=radialCylinder_open hU R
  have hsubset:=c.radialCylinder_subset_chartHorizonDomain hsub
  have hs:ContDiffOn ℝ ∞ (fun z=>Real.log (c.chartSectionDensity g z)) (radialCylinder U R) :=
    ((c.chartSectionDensity_smooth hg).mono hsubset).log
      (fun z hz=>(c.chartSectionDensity_pos hg (hsubset hz)).ne')
  refine allGeneratorFlat_of_stationary ho hs (fun z hz=>D_zero_of_line_const
    ((hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) 0 ?_)
  intro s
  rw [c.chartSectionDensity_shift hg hΩ (hsubset hz) s 0 (Or.inl rfl)]

/-- Projection has no dependence on the time coordinate. -/
lemma chartHorizonDomain_time_shift_iff (z:E) (s:ℝ) :
    z+s • e 0∈c.chartHorizonDomain ↔ z∈c.chartHorizonDomain := by
  change proj4 (horizonProjectCLM (z+s • e 0))∈c.coord.target ↔
    proj4 (horizonProjectCLM z)∈c.coord.target
  rw [horizonProject_time]
  have he:proj4 (horizonProjectCLM z+s • e 0)=proj4 (horizonProjectCLM z) := by
    funext i
    change horizonProjectCLM z i.succ+s*e 0 i.succ=_
    simp [e,proj4]
  rw [he]

lemma chartLogDomain_horizonDomain {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain) {Γ:E4→ℝ} {z:E}
    (hz:z∈c.chartLogDomain Γ U R) : z∈c.chartHorizonDomain := by
  change horizonProjectCLM z∈c.spacetimeDomain
  rw [←radialScale_zero_eq_horizonProject]
  apply hsub
  exact ⟨by simpa only [radialScale_zero_scale] using hz.1,by simpa using hR⟩

lemma chartSectionDensity_log_comp {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    (hΩ:Ω≠0) {Γ:E4→ℝ} {z:E} (hz:z∈c.chartHorizonDomain) (sgn:ℝ) :
    c.chartSectionDensity g (c.chartAffineFromLog Γ sgn z)=c.chartSectionDensity g z := by
  unfold chartAffineFromLog
  rw [c.chartSectionDensity_shift hg hΩ
    ((c.chartHorizonDomain_time_shift_iff z ((sgn-1)*z 0)).mpr hz) _ 1 (Or.inr rfl)]
  exact c.chartSectionDensity_shift hg hΩ hz _ 0 (Or.inl rfl)

def chartAffineDensityDet (g:MetricField) (Γ:E4→ℝ) (z:E) : ℝ :=
  -(c.chartScaledBlock g Γ z).det

def chartAffineRadialInverse (g:MetricField) (Γ:E4→ℝ) (z:E) : ℝ :=
  (c.chartScaledBlock g Γ z)⁻¹ 1 1

/-- The scaled gradient of the genuine wave-density ratio. The
minus radial term is exactly the logarithmic coordinate Jacobian. -/
def regularDensityGradient (g:MetricField) (Γ:E4→ℝ) (i:I) (z:E) : ℝ :=
  (1/2:ℝ)*(c.chartAffineDensityDet g Γ z)⁻¹*
    c.regularScaledDerivative Γ i (c.chartAffineDensityDet g Γ) z+
  (c.chartAffineRadialInverse g Γ z)⁻¹*
    c.regularScaledDerivative Γ i (c.chartAffineRadialInverse g Γ) z-
  c.regularScaledDerivative Γ i (fun y=>Real.log (c.chartSectionDensity g y)) z-
  (if i=1 then 1 else 0)

theorem regularDensityGradient_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (hp:∀ z∈radialCylinder U R,0<c.chartAffineRadialInverse g Γ z) (i:I) :
    AllGeneratorFlat (radialCylinder U R) (c.regularDensityGradient g Γ i) := by
  have ho:=radialCylinder_open hU R
  have hblock:=c.chartScaledBlock_allGeneratorFlat hg hΩ hU hsub
  have hd:AllGeneratorFlat (radialCylinder U R) (c.chartAffineDensityDet g Γ):=
    (allGeneratorFlat_det ho hblock).neg ho
  have hr:AllGeneratorFlat (radialCylinder U R) (c.chartAffineRadialInverse g Γ):=
    allGeneratorFlat_matrix_inverse ho hblock
      (fun z hz=>(c.chartScaledBlock_det_neg hg hsub hz).ne) 1 1
  have hμ:=c.chartSectionDensity_log_flat hg.toGaussianNullVacuumData4 hΩ hU hsub
  have hdInv:=hd.inv ho (fun z hz=>neg_ne_zero.mpr (c.chartScaledBlock_det_neg hg hsub hz).ne)
  have hrInv:=hr.inv ho (fun z hz=>(hp z hz).ne')
  exact (((((AllGeneratorFlat.const ho (1/2)).mul ho hdInv).mul ho
    (c.regularScaledDerivative_flat hg hU hsub hd i)).add ho
    (hrInv.mul ho (c.regularScaledDerivative_flat hg hU hsub hr i))).sub ho
    (c.regularScaledDerivative_flat hg hU hsub hμ i)).sub ho
    (AllGeneratorFlat.const ho _)

def chartLogDensityRatio (g:MetricField) (Γ:E4→ℝ) (sgn:ℝ) (z:E) : ℝ :=
  Real.log (cylMetricDensity (c.chartLogMetric g Γ sgn) z*
    (c.chartLogMetric g Γ sgn z)⁻¹ 1 1/c.chartSectionDensity g z)

theorem chartLogDensityRatio_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    (hp:∀ y∈radialCylinder U R,0<c.chartAffineRadialInverse g Γ y)
    {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    let w:=c.chartAffineFromLog Γ sgn z
    c.chartLogDensityRatio g Γ sgn z= -z 1+
      (1/2:ℝ)*Real.log (c.chartAffineDensityDet g Γ w)+
      Real.log (c.chartAffineRadialInverse g Γ w)-Real.log (c.chartSectionDensity g w) := by
  intro w
  have hw:=c.chartAffineFromLog_maps hg hR hsub htrans hs hz
  have hdet:0<c.chartAffineDensityDet g Γ w:=neg_pos.mpr (c.chartScaledBlock_det_neg hg hsub hw)
  have hrad:0<c.chartAffineRadialInverse g Γ w:=hp w hw
  have hdom:=c.chartLogDomain_horizonDomain hR hsub hz
  have hμ:=c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 hdom
  have hradEq:(c.chartLogMetric g Γ sgn z)⁻¹ 1 1=c.chartAffineRadialInverse g Γ w := by
    rw [c.chartLogMetric_inverse hg hR hsub htrans hs hz]
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,logBasisScale,chartAffineRadialInverse,
      show (1:I)≠0 by decide,w]
  have hdetEq: |(c.chartLogMetric g Γ sgn z).det|=
      Real.exp (-2*z 1)*c.chartAffineDensityDet g Γ w := by
    rw [c.chartLogMetric_det,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_neg (c.chartScaledBlock_det_neg hg hsub hw)]
    rfl
  have hρ:0<cylMetricDensity (c.chartLogMetric g Γ sgn) z := by
    unfold cylMetricDensity
    rw [hdetEq]
    positivity
  unfold chartLogDensityRatio
  rw [hradEq,Real.log_div (mul_ne_zero hρ.ne' hrad.ne') hμ.ne',
    Real.log_mul hρ.ne' hrad.ne',cylMetricDensity,hdetEq,
    Real.log_sqrt (by positivity),Real.log_mul (Real.exp_pos _).ne' hdet.ne',
    Real.log_exp,c.chartSectionDensity_log_comp hg.toGaussianNullVacuumData4 hΩ hdom sgn]
  ring

/-- No logarithmic growth of the unscaled density enters the
scaled first-order wave coefficients. -/
theorem regularDensityGradient_log_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    (hp:∀ y∈radialCylinder U R,0<c.chartAffineRadialInverse g Γ y)
    {z:E} (hz:z∈c.chartLogDomain Γ U R) (i:I) :
    cylScaledPartial i (c.chartLogDensityRatio g Γ sgn) z=
      c.regularDensityGradient g Γ i (c.chartAffineFromLog Γ sgn z) := by
  let W:=c.chartLogDomain Γ U R
  let F:=c.chartAffineFromLog Γ sgn
  let d:=c.chartAffineDensityDet g Γ
  let r:=c.chartAffineRadialInverse g Γ
  let l:=fun y=>Real.log (c.chartSectionDensity g y)
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hA:=radialCylinder_open hU R
  have hblock:=c.chartScaledBlock_allGeneratorFlat hg hΩ hU hsub
  have hd:AllGeneratorFlat (radialCylinder U R) d :=
    (allGeneratorFlat_det hA hblock).neg hA
  have hr:AllGeneratorFlat (radialCylinder U R) r :=
    allGeneratorFlat_matrix_inverse hA hblock
      (fun y hy=>(c.chartScaledBlock_det_neg hg hsub hy).ne) 1 1
  have hl:=c.chartSectionDensity_log_flat hg.toGaussianNullVacuumData4 hΩ hU hsub
  have hmaps:MapsTo F W (radialCylinder U R):=fun _ hy=>
    c.chartAffineFromLog_maps hg hR hsub htrans hs hy
  have hF:ContDiffOn ℝ ∞ F W:=(c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn).mono
    (fun _ hy=>hy.1)
  have hdSmooth:=((allGeneratorFlat_iff hA).mp hd).1.comp hF hmaps
  have hrSmooth:=((allGeneratorFlat_iff hA).mp hr).1.comp hF hmaps
  have hlSmooth:=((allGeneratorFlat_iff hA).mp hl).1.comp hF hmaps
  have hdPos(y:E)(hy:y∈W):0<d (F y):=neg_pos.mpr (c.chartScaledBlock_det_neg hg hsub (hmaps hy))
  have hrPos(y:E)(hy:y∈W):0<r (F y):=hp _ (hmaps hy)
  let f1:E→ℝ:=fun y=> -y 1
  let f2:E→ℝ:=fun y=>(1/2:ℝ)*Real.log (d (F y))
  let f3:E→ℝ:=fun y=>Real.log (r (F y))
  let f4:E→ℝ:=l∘F
  have hf1:ContDiffOn ℝ ∞ f1 W:=
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.neg.contDiffOn
  have hf2:ContDiffOn ℝ ∞ f2 W:=
    contDiffOn_const.mul (hdSmooth.log (fun y hy=>(hdPos y hy).ne'))
  have hf3:ContDiffOn ℝ ∞ f3 W:=hrSmooth.log (fun y hy=>(hrPos y hy).ne')
  have he:c.chartLogDensityRatio g Γ sgn=ᶠ[𝓝 z]
      (fun y=>f1 y+f2 y+f3 y-f4 y) := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact c.chartLogDensityRatio_eq hg hΩ hR hsub htrans hs hp hy
  unfold cylScaledPartial
  rw [D_congr_nhds he i]
  have hdiff {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f W):DifferentiableAt ℝ f z :=
    (hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have heD:D i (fun y=>f1 y+f2 y+f3 y-f4 y) z=
      D i f1 z+D i f2 z+D i f3 z-D i f4 z := by
    unfold D
    rw [Coordinate.partialAlong_sub e (hdiff ((hf1.add hf2).add hf3)) (hdiff hlSmooth),
      Coordinate.partialAlong_add e (hdiff (hf1.add hf2)) (hdiff hf3),
      Coordinate.partialAlong_add e (hdiff hf1) (hdiff hf2)]
  rw [heD,mul_sub,mul_add,mul_add]
  have hf1D:D i f1 z= -(if i=1 then 1 else 0) := by
    unfold f1
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) (z 1) := (hasDerivAt_id (z 1)).neg
    rw [cylRadialFunction_D hneg i]
    split <;> simp
  have hf2D:D i f2 z=(1/2:ℝ)*((d (F z))⁻¹*D i (d∘F) z) := by
    unfold f2 D Coordinate.partialAlong
    change fderiv ℝ (fun y=>(1/2:ℝ)*Real.log ((d∘F) y)) z (e i)=_
    rw [((hdiff hdSmooth).hasFDerivAt.log (hdPos z hz).ne' |>.const_mul (1/2:ℝ)).fderiv]
    rfl
  have hf3D:D i f3 z=(r (F z))⁻¹*D i (r∘F) z := by
    unfold f3 D Coordinate.partialAlong
    change fderiv ℝ (fun y=>Real.log ((r∘F) y)) z (e i)=_
    rw [((hdiff hrSmooth).hasFDerivAt.log (hrPos z hz).ne').fderiv]
    rfl
  have h1:=c.regularScaledIter_log_comp hg hR hU hsub htrans hs hd [i] hz
  have h2:=c.regularScaledIter_log_comp hg hR hU hsub htrans hs hr [i] hz
  have h3:=c.regularScaledIter_log_comp hg hR hU hsub htrans hs hl [i] hz
  change logBasisScale z i*D i (d∘F) z=c.regularScaledDerivative Γ i d (F z) at h1
  change logBasisScale z i*D i (r∘F) z=c.regularScaledDerivative Γ i r (F z) at h2
  change logBasisScale z i*D i (l∘F) z=c.regularScaledDerivative Γ i l (F z) at h3
  rw [hf1D,hf2D,hf3D]
  change _-logBasisScale z i*D i (l∘F) z=_
  rw [h3]
  have hs1:logBasisScale z i*(if i=1 then (1:ℝ) else 0)=(if i=1 then 1 else 0) := by
    by_cases hi:i=1
    · subst i;simp [logBasisScale,show (1:I)≠0 by decide]
    · simp [hi]
  change _=(1/2:ℝ)*(d (F z))⁻¹*c.regularScaledDerivative Γ i d (F z)+(r (F z))⁻¹*c.regularScaledDerivative Γ i r (F z)-c.regularScaledDerivative Γ i l (F z)-(if i=1 then 1 else 0)
  simp only [mul_neg,hs1,←mul_assoc]
  nlinarith only [h1,h2,
    congrArg (fun x:ℝ=>(1/2:ℝ)*(d (F z))⁻¹*x) h1,
    congrArg (fun x:ℝ=>(r (F z))⁻¹*x) h2]

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
