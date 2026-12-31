/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualWaveVariation

/-!
# Uniform differentiated curvature-wave estimate

On the actual regular compact tube the generator derivative
commutes with every scaled field. Differentiating the precise
curvature wave equation contributes a derivative of the true
principal coefficients times the bounded second derivative of
the undifferentiated curvature. The scalar Hessian subtraction is
then restored. The full right hand side is controlled by the
actual first-order independent differentiated variables.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma finite_family_bound {ι:Type*} [Fintype ι] {K:Set E} {w:E→ℝ} {f:ι→E→ℝ}
    (hw:∀ z∈K,0≤w z)
    (h:∀ i:ι,∃ C≥0,∀ z∈K,|f i z|≤C*w z) :
    ∃ C≥1,∀ i:ι,∀ z∈K,|f i z|≤C*w z := by
  choose C hC hb using h
  let M:=1+∑ i:ι,C i
  have hsum:0≤∑ i:ι,C i:=Finset.sum_nonneg fun i _=>hC i
  have hM:1≤M:=by unfold M;linarith
  refine ⟨M,hM,?_⟩
  intro i z hz
  have h0:C i≤M:=by
    have hh:=Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ i)
    unfold M
    linarith
  exact (hb i z hz).trans (mul_le_mul_of_nonneg_right h0 (hw z hz))

lemma finite_continuous_uniform_bound {ι:Type*} [Fintype ι] {K:Set E} (hK:IsCompact K)
    {f:ι→E→ℝ} (h:∀ i,ContinuousOn (f i) K) :
    ∃ C≥1,∀ i:ι,∀ z∈K,|f i z|≤C := by
  have hb(i:ι):∃ C≥0,∀ z∈K,|f i z|≤C*1 := by
    obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn (h i)
    refine ⟨max C 0,le_max_right _ _,fun z hz=>?_⟩
    rw [mul_one,←Real.norm_eq_abs]
    exact (hC z hz).trans (le_max_left _ _)
  obtain ⟨C,hC,hb⟩:=finite_family_bound (w:=fun _=>1) (fun _ _=>zero_le_one) hb
  exact ⟨C,hC,fun i z hz=>by simpa only [mul_one] using hb i z hz⟩

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

lemma regularSecond_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {f:E→ℝ} (hf:AllGeneratorFlat P.W f)
    {z:E} (hz:z∈P.V) (a b:I) :
    c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b f) z=
      cylDirection (fun y=>c.chartScaledFrame Γ y a)
        (cylDirection (fun y=>c.chartScaledFrame Γ y b) f) z := by
  rw [c.regularScaledDerivative_eq P.open_U
    (c.regularScaledDerivative_flat hg P.open_U P.W_sub hf b) hz.1 hz.2 a]
  unfold cylDirection
  have hEq:c.regularScaledDerivative Γ b f=ᶠ[𝓝 z]
      (fun y=>∑ l:I,c.chartScaledFrame Γ y b l*D l f y) := by
    filter_upwards [P.V_open.mem_nhds hz] with y hy
    exact c.regularScaledDerivative_eq P.open_U hf hy.1 hy.2 b
  simp_rw [D_congr_nhds hEq]

lemma regularSecond_D0 {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {f:E→ℝ} (hf:AllGeneratorFlat P.W f)
    {z:E} (hz:z∈P.V) (a b:I) :
    D 0 (c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b f)) z=
      c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b (D 0 f)) z := by
  rw [c.generator_regularScaledDerivative_commute hg P.open_U P.W_sub
    (c.regularScaledDerivative_flat hg P.open_U P.W_sub hf b) hz.1 hz.2 a]
  rw [c.regularScaledDerivative_eq P.open_U
    ((c.regularScaledDerivative_flat hg P.open_U P.W_sub hf b).D P.W_open 0) hz.1 hz.2 a,
    c.regularScaledDerivative_eq P.open_U
      (c.regularScaledDerivative_flat hg P.open_U P.W_sub (hf.D P.W_open 0) b) hz.1 hz.2 a]
  have he:D 0 (c.regularScaledDerivative Γ b f)=ᶠ[𝓝 z]
      c.regularScaledDerivative Γ b (D 0 f):=by
    filter_upwards [P.V_open.mem_nhds hz] with y hy
    exact c.generator_regularScaledDerivative_commute hg P.open_U P.W_sub hf hy.1 hy.2 b
  unfold cylDirection
  simp_rw [D_congr_nhds he]

def generatorCurvature (Γ:E4→ℝ) (k:I) (j:Fin 3→I) : E→ℝ :=
  D 0 (fun z=>P.curv Γ z k j)

theorem generatorCurvature_principal_wave {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V)
    (i:I) (j:Fin 3→I) :
    (∑ a:I,∑ b:I,(P.jet Γ z).Q a b*
      c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b (P.generatorCurvature Γ i j)) z)=
      D 0 (fun y=>(P.jet Γ y).waveRhs i j) z-
      ∑ a:I,∑ b:I,D 0 (fun y=>(P.jet Γ y).Q a b) z*
        c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b (fun y=>P.curv Γ y i j)) z := by
  let f:=fun y=>P.curv Γ y i j
  let Q:=fun y=>(P.jet Γ y).Q
  let F:=fun a b=>c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b f)
  have hf:=P.curv_flat hg hΩ i j
  have hF(a b:I):AllGeneratorFlat P.W (F a b):=
    c.regularScaledDerivative_flat hg P.open_U P.W_sub
      (c.regularScaledDerivative_flat hg P.open_U P.W_sub hf b) a
  have he:(fun y=>∑ a:I,∑ b:I,Q y a b*F a b y)=ᶠ[𝓝 z]
      (fun y=>(P.jet Γ y).waveRhs i j) := by
    filter_upwards [P.V_open.mem_nhds hz] with y hy
    have h:=P.preparedCurvature_wave hg hΩ hy i j
    change (∑ a:I,∑ b:I,Q y a b*F a b y)=(P.jet Γ y).waveRhs i j
    rw [←h]
    refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
    congr 1
    exact P.regularSecond_eq hg hf hy a b
  have hQ(a b:I):ContDiffOn ℝ ∞ (fun y=>Q y a b) P.W:=
    (SubsonicWaveJet.Q_smooth a b).contDiffOn.comp (P.jet_smooth hg hΩ) (fun _ _=>mem_univ _)
  have hsd(a b:I):DifferentiableAt ℝ (fun y=>Q y a b) z:=
    ((hQ a b).contDiffAt (P.W_open.mem_nhds hz.1)).differentiableAt (by simp)
  have hFd(a b:I):DifferentiableAt ℝ (F a b) z:=
    (((allGeneratorFlat_iff P.W_open).mp (hF a b)).1.contDiffAt
      (P.W_open.mem_nhds hz.1)).differentiableAt (by simp)
  have hd:=D_congr_nhds he 0
  rw [show D 0 (fun y=>∑ a:I,∑ b:I,Q y a b*F a b y) z=
      ∑ a:I,D 0 (fun y=>∑ b:I,Q y a b*F a b y) z from
        Coordinate.partialAlong_sum e univ (f:=fun a y=>∑ b:I,Q y a b*F a b y)
          (fun a _=>DifferentiableAt.fun_sum
            fun b _=>(hsd a b).fun_mul (hFd a b)) 0] at hd
  have hinner(a:I):D 0 (fun y=>∑ b:I,Q y a b*F a b y) z=
      ∑ b:I,(D 0 (fun y=>Q y a b) z*F a b z+Q z a b*D 0 (F a b) z) := by
    rw [show D 0 (fun y=>∑ b:I,Q y a b*F a b y) z=
      ∑ b:I,D 0 (fun y=>Q y a b*F a b y) z from
        Coordinate.partialAlong_sum e univ (f:=fun b y=>Q y a b*F a b y) (fun b _=>(hsd a b).fun_mul (hFd a b)) 0]
    exact Finset.sum_congr rfl fun b _=>Coordinate.partialAlong_mul e (hsd a b) (hFd a b) 0
  simp only [hinner,Finset.sum_add_distrib] at hd
  have hD(a b:I):D 0 (F a b) z=
      c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b (P.generatorCurvature Γ i j)) z:=
    P.regularSecond_D0 hg hf hz a b
  simp only [hD] at hd
  change _=D 0 (fun y=>(P.jet Γ y).waveRhs i j) z-∑ a:I,∑ b:I,D 0 (fun y=>Q y a b) z*F a b z
  linarith only [hd]

/-- Actual scalar wave of the ordinary generator derivative,
with a uniform linear bound in the finite independent variation.
The bound is on the punctured part of a compact regular tube,
with constants supplied by its smooth fields, not by any choice
of cutoff or Carleman weight. -/
theorem generatorCurvature_scalarWave_bound {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (i:I) (j:Fin 3→I) :
    ∃ C≥1,∀ z∈K,z∈P.V→
      |coordinateScalarWave (c.metric g) (P.generatorCurvature Γ i j) z|≤
        C*SubsonicVariation.l1 (P.variation Γ z) := by
  let Q:=fun y=>(P.jet Γ y).Q
  let F:=fun a b=>c.regularScaledDerivative Γ a
    (c.regularScaledDerivative Γ b (fun y=>P.curv Γ y i j))
  let L:=fun z=>SubsonicVariation.l1 (P.variation Γ z)
  have hL(z:E):0≤L z:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hf:=P.curv_flat hg hΩ i j
  have hF(a b:I):AllGeneratorFlat P.W (F a b):=
    c.regularScaledDerivative_flat hg P.open_U P.W_sub
      (c.regularScaledDerivative_flat hg P.open_U P.W_sub hf b) a
  obtain ⟨M,hM,hFb⟩:=finite_continuous_uniform_bound hK
    (f:=fun ab:I×I=>F ab.1 ab.2)
    (fun ab=>(((allGeneratorFlat_iff P.W_open).mp (hF ab.1 ab.2)).1.continuousOn).mono hKW)
  obtain ⟨N,hN,hQb⟩:=finite_continuous_uniform_bound hK
    (f:=fun ab:I×I=>fun y=>Q y ab.1 ab.2)
    (fun ab=>((SubsonicWaveJet.Q_smooth ab.1 ab.2).continuous.continuousOn.comp
      (P.jet_smooth hg hΩ).continuousOn (fun _ _=>mem_univ _)).mono hKW)
  obtain ⟨A,hA,hAb⟩:=finite_continuous_uniform_bound hK
    (f:=fun ab:I×I×I=>fun y=>c.regularScaledConnection g Γ ab.1 y ab.2.1 ab.2.2)
    (fun ab=>(((allGeneratorFlat_iff P.W_open).mp
      (c.regularScaledConnection_allGeneratorFlat hg hΩ P.open_U P.W_sub
        ab.1 ab.2.1 ab.2.2)).1.continuousOn).mono hKW)
  obtain ⟨C,hC,hCb⟩:=P.preparedWaveSource_D0_bound hg hΩ hK hKW i j
  let K':=K∩P.V
  obtain ⟨J,hJ,hJb⟩:=SubsonicVariation.linearizedJet_compact_bound
    (hK.image_of_continuousOn ((P.jet_smooth hg hΩ).continuousOn.mono hKW))
  have hDQ (ab:I×I):∃ C≥0,∀ z∈K',|D 0 (fun y=>Q y ab.1 ab.2) z|≤C*L z := by
    obtain ⟨B,hB,hb⟩:=finiteWaveJet_derivative_bound P.W_open hK hKW (P.jet_smooth hg hΩ)
      (SubsonicWaveJet.Q_smooth ab.1 ab.2)
    refine ⟨B*J,mul_nonneg hB hJ,?_⟩
    intro z hz
    have hh:=hb z hz.1
    change |D 0 (fun y=>Q y ab.1 ab.2) z|≤B*‖fderiv ℝ (P.jet Γ) z (e 0)‖ at hh
    rw [P.variation_jet_D0 hg hΩ hz.2] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hJb _ ⟨z,hz.1,rfl⟩ _) hB).trans_eq (by ring))
  obtain ⟨B,hB,hDb⟩:=finite_family_bound (K:=K') (w:=L) (fun z _=>hL z) hDQ
  let H:=1+C+25*B*M+125*N*A
  have hH:1≤H:=by
    unfold H
    have h1:0≤25*B*M:=by positivity
    have h2:0≤125*N*A:=by positivity
    linarith
  refine ⟨H,hH,?_⟩
  intro z hz hzV
  have hu:=hf.D P.W_open 0
  let u:=P.generatorCurvature Γ i j
  have hS:=coordinateScalarWave_frame P.V_open (c.metric g)
    (c.scaledFrameMatrix_smooth hg P.W_sub P.open_U)
    (fun y hy=>c.metric_det_ne_zero hg.toGaussianNullVacuumData4 (P.W_sub hy.1))
    (fun y hy=>c.scaledFrameMatrix_det_ne_zero hy.2 (c.chartCalibration_pos hg P.W_sub hy.1).ne')
    (((allGeneratorFlat_iff P.W_open).mp hu).1.mono inter_subset_left) hzV
  rw [show movingGram (c.metric g) (c.scaledFrameMatrix Γ) z=c.chartScaledBlock g Γ z from
    c.scaledFrameMatrix_gram hg P.open_U P.W_sub hzV.1 hzV.2,←P.jet_principal hg hzV] at hS
  have hE(s:I):cylDirection (frameColumn (c.scaledFrameMatrix Γ) s) u z=
    c.regularScaledDerivative Γ s u z:=
    (c.regularScaledDerivative_eq P.open_U hu hzV.1 hzV.2 s).symm
  have hE2(a b:I):cylDirection (frameColumn (c.scaledFrameMatrix Γ) a)
    (cylDirection (frameColumn (c.scaledFrameMatrix Γ) b) u) z=
      c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b u) z:=
    (P.regularSecond_eq hg hu hzV a b).symm
  have hSC:coordinateScalarWave (c.metric g) u z=
      ∑ a:I,∑ b:I,Q z a b*
        (c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b u) z-
          ∑ s:I,c.regularScaledConnection g Γ a z s b*c.regularScaledDerivative Γ s u z) :=by
    change coordinateScalarWave (c.metric g) u z=∑ a:I,∑ b:I,Q z a b*
      (cylDirection (frameColumn (c.scaledFrameMatrix Γ) a)
        (cylDirection (frameColumn (c.scaledFrameMatrix Γ) b) u) z-
        ∑ s:I,directionalMovingConnection (c.metric g) (c.scaledFrameMatrix Γ) a z s b*
          cylDirection (frameColumn (c.scaledFrameMatrix Γ) s) u z) at hS
    rw [hS]
    refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
    congr 1
    rw [hE2 a b]
    congr 1
    refine Finset.sum_congr rfl fun s _=>?_
    rw [hE s,c.regularScaledConnection_eq hg hΩ P.open_U P.W_sub hzV.1 hzV.2 a]
  simp only [mul_sub,Finset.sum_sub_distrib] at hSC
  have hPr:(∑ a:I,∑ b:I,Q z a b*
      c.regularScaledDerivative Γ a (c.regularScaledDerivative Γ b u) z)=
      D 0 (fun y=>(P.jet Γ y).waveRhs i j) z-
        ∑ a:I,∑ b:I,D 0 (fun y=>Q y a b) z*F a b z:=
    P.generatorCurvature_principal_wave hg hΩ hzV i j
  rw [hPr] at hSC
  have huv (s:I):|c.regularScaledDerivative Γ s u z|≤L z := by
    change |P.variation Γ z (.curvD s i j)|≤∑ r:SubsonicVariationIndex,|P.variation Γ z r|
    exact Finset.single_le_sum (f:=fun r:SubsonicVariationIndex=>|P.variation Γ z r|)
      (fun _ _=>abs_nonneg _) (Finset.mem_univ (SubsonicVariationIndex.curvD s i j))
  have hDterm (a b:I):|D 0 (fun y=>Q y a b) z*F a b z|≤B*M*L z := by
    rw [abs_mul]
    have h1:=mul_le_mul_of_nonneg_right (hDb (a,b) z ⟨hz,hzV⟩) (abs_nonneg (F a b z))
    have h2:=mul_le_mul_of_nonneg_left (hFb (a,b) z hz) (mul_nonneg (show 0≤B by linarith) (hL z))
    exact h1.trans (h2.trans_eq (by ring))
  have hCterm(a b s:I):
      |Q z a b*c.regularScaledConnection g Γ a z s b*c.regularScaledDerivative Γ s u z|≤
        N*A*L z := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul
      (mul_le_mul (hQb (a,b) z hz) (hAb (a,s,b) z hz) (abs_nonneg _) (by linarith))
      (huv s) (abs_nonneg _) (by positivity)
  have hsumD:
      |∑ a:I,∑ b:I,D 0 (fun y=>Q y a b) z*F a b z|≤25*B*M*L z := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ a:I,∑ b:I,B*M*L z:=Finset.sum_le_sum fun a _=>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _=>hDterm a b)
      _=_:=by simp;ring
  have hsumC:
      |∑ a:I,∑ b:I,Q z a b*(∑ s:I,c.regularScaledConnection g Γ a z s b*
        c.regularScaledDerivative Γ s u z)|≤125*N*A*L z := by
    simp only [Finset.mul_sum,←mul_assoc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ a:I,∑ b:I,∑ s:I,N*A*L z:=Finset.sum_le_sum fun a _=>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _=>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _=>hCterm a b s))
      _=_:=by simp;ring
  change coordinateScalarWave (c.metric g) u z=
    D 0 (fun y=>(P.jet Γ y).waveRhs i j) z-
      (∑ a:I,∑ b:I,D 0 (fun y=>Q y a b) z*F a b z)-
      (∑ a:I,∑ b:I,Q z a b*(∑ s:I,c.regularScaledConnection g Γ a z s b*
        c.regularScaledDerivative Γ s u z)) at hSC
  rw [hSC]
  have ha (x y:ℝ):|x-y|≤|x|+|y|:=by simpa only [←sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  exact (ha _ _).trans ((add_le_add ((ha _ _).trans
    (add_le_add (hCb z hz hzV) hsumD)) hsumC).trans (by
      unfold H
      nlinarith only [hL z]))

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
