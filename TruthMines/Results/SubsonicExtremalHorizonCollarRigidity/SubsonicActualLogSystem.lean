/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedPeriodicity
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogMetric
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFlatTailMomentsSigned

/-!
# The real curvature wave and transport system in signed log coordinates

The actual differentiations are transferred through the verified
signed diffeomorphism. The ordinary logarithmic radial derivative
is the affine radial scaled field; the logarithmic generator
derivative carries the exact exponential scale and its sign is
included in the coordinate map. Scalar waves are transferred
through the true pulled-back metric. Every independently
differentiated variable has the full polynomial moments by its
actual radial-flat extension.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

def logDomain (Γ:E4→ℝ):Set E := c.chartLogDomain Γ P.U P.R

lemma log_open {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ):IsOpen (P.logDomain Γ) :=
  c.chartLogDomain_open hg.smooth_Γ P.pos_R P.open_U P.W_sub

lemma U_time {Ω:ℝ} (hP:P.Periodic Ω):
    ∀ s:ℝ,∀ x:E,x∈P.U↔HorizonShell4.vTranslationFlow s x∈P.U := by
  intro s x
  rw [HorizonShell4.vTranslationFlow_eq_add]
  exact hP.1 x s

lemma log_maps {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) :
    MapsTo (c.chartAffineFromLog Γ sgn) (P.logDomain Γ) P.V := by
  intro z hz
  have h:=c.chartAffineFromLog_maps hg P.pos_R P.W_sub (P.U_time hP) hs hz
  have hp:=c.chartLogDomain_gamma_pos hg P.pos_R P.W_sub hz
  refine ⟨h,?_⟩
  change c.chartAffineFromLog Γ sgn z 1≠0
  rw [c.chartAffineFromLog_radial]
  exact mul_ne_zero (mul_ne_zero (by rcases hs with rfl|rfl <;> norm_num) hp.ne') (Real.exp_pos _).ne'

lemma logMap_smooth {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (sgn:ℝ):
    ContDiffOn ℝ ∞ (c.chartAffineFromLog Γ sgn) (P.logDomain Γ) :=
  (c.chartAffineFromLog_smooth hg.smooth_Γ P.pos_R P.W_sub sgn).mono (fun _ hz=>hz.1)

lemma log_direction {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f P.V)
    {z:E} (hz:z∈P.logDomain Γ) (i:I):
    logBasisScale z i*D i (f∘c.chartAffineFromLog Γ sgn) z=
      cylDirection (fun y=>c.chartScaledFrame Γ y i) f (c.chartAffineFromLog Γ sgn z) := by
  let F:=c.chartAffineFromLog Γ sgn
  have hd: DifferentiableAt ℝ F z:=((P.logMap_smooth hg sgn).contDiffAt
    ((P.log_open hg).mem_nhds hz)).differentiableAt (by simp)
  have hfd: DifferentiableAt ℝ f (F z):=(hf.contDiffAt
    (P.V_open.mem_nhds (P.log_maps hg hP hs hz))).differentiableAt (by simp)
  rw [cylDirection_eq_fderiv]
  unfold D Coordinate.partialAlong
  rw [fderiv_comp z hfd hd,ContinuousLinearMap.comp_apply]
  have h:=c.chartAffineFromLog_frame hg P.pos_R P.open_U P.W_sub (P.U_time hP) hs hz i
  change fderiv ℝ F z (logBasisScale z i • e i)=c.chartScaledFrame Γ (F z) i at h
  rw [←h,map_smul,map_smul,smul_eq_mul]

lemma log_scalar_wave {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f P.V)
    {z:E} (hz:z∈P.logDomain Γ):
    coordinateScalarWave (c.chartLogMetric g Γ sgn) (f∘c.chartAffineFromLog Γ sgn) z=
      coordinateScalarWave (c.metric g) f (c.chartAffineFromLog Γ sgn z) :=
  coordinateScalarWave_pullback (P.log_open hg) P.V_open (P.logMap_smooth hg sgn)
    (P.log_maps hg hP hs)
    (fun i j=>(c.metric_smooth hg.toGaussianNullVacuumData4 i j).mono (fun _ hy=>P.W_sub hy.1))
    (fun _ hy=>c.metric_symmetric hg.toGaussianNullVacuumData4 (P.W_sub hy.1))
    (fun _ hy=>c.metric_det_ne_zero hg.toGaussianNullVacuumData4 (P.W_sub hy.1))
    (fun _ hy=>(c.chartLogMetric_det_neg hg P.pos_R P.W_sub (P.U_time hP) hs hy).ne)
    (fun _ hy=>c.chartLogMetric_pullback hg P.pos_R P.open_U P.W_sub (P.U_time hP) hs hy)
    hf hz

def logVariation (Γ:E4→ℝ) (sgn:ℝ) (s:SubsonicVariationIndex) (z:E):ℝ :=
  P.variation Γ (c.chartAffineFromLog Γ sgn z) s

lemma variation_smoothOn {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:SubsonicVariationIndex):
    ContDiffOn ℝ ∞ (fun y=>P.variation Γ y s) P.V := by
  obtain ⟨f,hf,he⟩:=P.variation_flat_extension hg hΩ s
  exact (hf.smooth P.W_open |>.mono inter_subset_left).congr (fun y hy=>(he y hy).symm)

lemma logVariation_smooth {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (s:SubsonicVariationIndex):
    ContDiffOn ℝ ∞ (P.logVariation Γ sgn s) (P.logDomain Γ) :=
  (P.variation_smoothOn hg hΩ s).comp (P.logMap_smooth hg sgn) (P.log_maps hg hP hs)

lemma logVariation_curvD {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈P.logDomain Γ)
    (a i:I) (j:Fin 3→I):
    logBasisScale z a*D a (P.logVariation Γ sgn (.curv i j)) z=
      P.logVariation Γ sgn (.curvD a i j) z := by
  let f:=P.generatorCurvature Γ i j
  have hf:AllGeneratorFlat P.W f:=(P.curv_flat hg hΩ i j).D P.W_open 0
  have hv:=P.log_maps hg hP hs hz
  change logBasisScale z a*D a (f∘c.chartAffineFromLog Γ sgn) z=
    c.regularScaledDerivative Γ a f (c.chartAffineFromLog Γ sgn z)
  rw [P.log_direction hg hP hs (((allGeneratorFlat_iff P.W_open).mp hf).1.mono inter_subset_left) hz a,
    c.regularScaledDerivative_eq P.open_U hf hv.1 hv.2 a]

theorem logSystem_pointwise_bounds {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W):
    ∃ C≥1,∀ sgn:ℝ,sgn=1∨sgn= -1→∀ z∈P.logDomain Γ,
      c.chartAffineFromLog Γ sgn z∈K→
      (∀ i:I,∀ j:Fin 3→I,
        |coordinateScalarWave (c.chartLogMetric g Γ sgn) (P.logVariation Γ sgn (.curv i j)) z|≤
          C*(∑ s:SubsonicVariationIndex,|P.logVariation Γ sgn s z|)) ∧
      (∀ q:TransportedIndex,|D 1 (P.logVariation Γ sgn q.toVariation) z|≤
          C*(∑ s:SubsonicVariationIndex,|P.logVariation Γ sgn s z|)) := by
  obtain ⟨A,hA,hAb⟩:=P.transported_radial_bound hg hΩ hK hKW
  have hW (q:I×(Fin 3→I)):∃ B≥0,∀ y∈K∩P.V,
      |coordinateScalarWave (c.metric g) (P.generatorCurvature Γ q.1 q.2) y|≤
        B*P.variationWeight Γ y:=by
    obtain ⟨B,hB,h⟩:=P.generatorCurvature_scalarWave_bound hg hΩ hK hKW q.1 q.2
    exact ⟨B,by linarith,fun y hy=>h y hy.1 hy.2⟩
  obtain ⟨B,hB,hBb⟩:=finite_family_bound (w:=P.variationWeight Γ)
    (fun y _=>P.variationWeight_nonneg Γ y) hW
  refine ⟨A+B,by linarith,?_⟩
  intro sgn hs z hz hk
  let y:=c.chartAffineFromLog Γ sgn z
  have hv:y∈P.V:=P.log_maps hg hP hs hz
  have hw:=P.variationWeight_nonneg Γ y
  refine ⟨?_,?_⟩
  · intro i j
    change |coordinateScalarWave (c.chartLogMetric g Γ sgn)
      (P.generatorCurvature Γ i j∘c.chartAffineFromLog Γ sgn) z|≤(A+B)*P.variationWeight Γ y
    have hf:ContDiffOn ℝ ∞ (P.generatorCurvature Γ i j) P.V:=P.variation_smoothOn hg hΩ (.curv i j)
    rw [P.log_scalar_wave hg hP hs hf hz]
    exact (hBb (i,j) y ⟨hk,hv⟩).trans (mul_le_mul_of_nonneg_right (by linarith) hw)
  · intro q
    change |D 1 (P.transported Γ q∘c.chartAffineFromLog Γ sgn) z|≤(A+B)*P.variationWeight Γ y
    have hf:ContDiffOn ℝ ∞ (P.transported Γ q) P.V:=P.variation_smoothOn hg hΩ q.toVariation
    have hd:=P.log_direction hg hP hs hf hz 1
    simp only [logBasisScale,show (1:I)≠0 by decide,ite_false,one_mul] at hd
    rw [hd]
    exact (hAb q y hk hv).trans (mul_le_mul_of_nonneg_right (by linarith) hw)

theorem logVariation_polynomial_moments {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {α:Type*} [MeasurableSpace α] (ν:Measure α) [IsFiniteMeasure ν]
    {t₀:ℝ} (ht₀:0≤t₀) {K₀:Set E} (hK₀:IsCompact K₀)
    (hK₀V:K₀⊆P.W) (b:α→E) (hb:Measurable b)
    (hbK:∀ a,b a∈K₀) (hb0:∀ a,b a 1=0)
    {sgn:ℝ} (hs:|sgn|=1) {K:Set E} (hK:IsCompact K) (hKV:K⊆P.W)
    (hφ:∀ t≥t₀,∀ a,c.chartAffineFromLog Γ sgn (b a+t • e 1)∈K)
    (s:SubsonicVariationIndex) (n:ℕ):
    (∫⁻ p:ℝ×α,ENNReal.ofReal ((1+Real.exp p.1)^n)*
      ENNReal.ofReal ((P.logVariation Γ sgn s (b p.2+p.1 • e 1))^2)
      ∂((volume.restrict (Ici t₀)).prod ν))<(⊤:ℝ≥0∞) :=by
  obtain ⟨f,hf,he⟩:=P.variation_flat_extension hg hΩ s
  exact c.chartAffineFromLog_flat_moments hg P.open_U P.W_sub hf
    (fun y hy hr=>he y ⟨hy,hr⟩) ν ht₀ hK₀ hK₀V b hb hbK hb0 hs hK hKV hφ n

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
