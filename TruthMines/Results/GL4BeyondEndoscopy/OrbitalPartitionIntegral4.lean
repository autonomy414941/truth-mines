-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CyclicPartition4
public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalCompactSupport4
public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceEntryShell4

/-! # Genuine finite chart integral decomposition with a common compact frame support -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal NNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V3" => Fin 3→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ

theorem orbitChart4_as_conj (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4) :
    orbitChart4 j b c hc u=(gridChange4 j*unitsOfMatrix4 (freeFrame4 u))*quarticCompanionGL4 b c hc*
      (gridChange4 j*unitsOfMatrix4 (freeFrame4 u))⁻¹ := by
  unfold orbitChart4 companionFrameOrbit4
  group

theorem orbitChart4_det (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4) :
    (orbitChart4 j b c hc u).val.det=c := by
  rw [orbitChart4_as_conj,Units.val_mul,Units.val_mul,Matrix.det_units_conj,quarticCompanionGL4_val,companionMatrix4_det]
  change -(-c)=c
  ring

theorem measurable_orbitChart4 (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) :
    Measurable (orbitChart4 j b c hc) := by
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  exact (measurable_const.mul (measurable_companionFrameOrbit4 b c hc)).mul measurable_const

def recoverGridFrame4 (j : Fin 13) (A : M4) : U4 :=
  fun k i=>krylovFrame4 ((gridChange4 j)⁻¹.val*A*(gridChange4 j).val) i k.succ

theorem recoverGridFrame4_continuous (j : Fin 13) : Continuous (recoverGridFrame4 j) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  exact (((continuous_const.mul continuous_id).mul continuous_const).pow k.succ.val).matrix_elem i 0

theorem recoverGridFrame4_orbitChart (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4)
    (hu : (freeFrame4 u).det≠0) : recoverGridFrame4 j (orbitChart4 j b c hc u).val=u := by
  have h : ((gridChange4 j)⁻¹.val*(orbitChart4 j b c hc u).val*(gridChange4 j).val)=
      (companionFrameOrbit4 b c hc u).val := by
    simp only [←Units.val_mul,orbitChart4]
    congr 1
    group
  unfold recoverGridFrame4
  rw [h,companionFrameOrbit4_krylov b c hc u hu]
  rfl

/-- Both the matrix entries and all chart coordinates of any nonzero test
value on the determinant-one slice belong to compact sets independent
of the characteristic coefficients. -/
theorem exists_orbitChart4_compactSupport (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (c : ℝ) (hc : c≠0) (hdet : |c|=1) :
    ∃ L : Set M4,IsCompact L ∧ L⊆{A|A.det=c} ∧
      ∃ K : Set U4,IsCompact K ∧ ∀ (j : Fin 13) (b : V3) (u : U4),
        (freeFrame4 u).det≠0→f (orbitChart4 j b c hc u)≠0→
        (orbitChart4 j b c hc u).val∈L ∧ u∈K := by
  obtain ⟨L,hL,hfL⟩ := admissibleArchTest4_compact_detOne f hf
  let S := L∩{A : M4|A.det=c}
  have hS : IsCompact S := hL.inter_right (isClosed_eq continuous_id.matrix_det continuous_const)
  let K := ⋃ j : Fin 13,recoverGridFrame4 j '' S
  refine ⟨S,hS,inter_subset_right,K,isCompact_iUnion (fun j=>hS.image (recoverGridFrame4_continuous j)),?_⟩
  intro j b u hu hn
  have hG := orbitChart4_det j b c hc u
  have hL' : (orbitChart4 j b c hc u).val∈S :=
    ⟨hfL _ (hG.symm ▸ hdet) hn,hG⟩
  exact ⟨hL',mem_iUnion.mpr ⟨j,_,hL',recoverGridFrame4_orbitChart j b c hc u hu⟩⟩

def weightedChartTest4 (f : RealGL4→ℂ) (N : ℕ) (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4) : ℂ :=
  (|(freeFrame4 u).det|⁻¹^3 : ℝ) • ((cyclicWeight4 N j (orbitChart4 j b c hc u).val : ℂ)*f (orbitChart4 j b c hc u))

theorem weightedChartTest4_measurable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) (N : ℕ) (j : Fin 13)
    (b : V3) (c : ℝ) (hc : c≠0) : Measurable (weightedChartTest4 f N j b c hc) := by
  unfold weightedChartTest4
  have hG := measurable_orbitChart4 j b c hc
  have hval : Measurable (fun g : RealGL4=>g.val) := (realGL_chart 4).measurableEmbedding.measurable
  exact (continuous_freeFrame4.matrix_det.abs.measurable.inv.pow_const 3).smul
    ((Complex.continuous_ofReal.measurable.comp ((cyclicWeight4_measurable N j).comp (hval.comp hG))).mul
    ((admissibleArchTest4_continuous f hf).measurable.comp hG))

/-- The actual chart integrands are absolutely integrable. The determinant
power in the numerator absorbs the singular density, on a single compact
frame set, with the denominator uniformly controlled from below. -/
theorem weightedChartTest4_integrable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (N : ℕ) (hN : 2≤N) (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0)
    (hdet : |c|=1) (hD : quarticDiscPoly b c≠0) :
    Integrable (weightedChartTest4 f N j b c hc) := by
  obtain ⟨L,hL,hLdet,K,hK,hSupp⟩ := exists_orbitChart4_compactSupport f hf c hc hdet
  obtain ⟨F,hF,hFF⟩ := hf.smooth_ext
  have hLc : L⊆{A : M4|A.det≠0} := fun A hA=>by change A.det≠0; rw [show A.det=c from hLdet hA]; exact hc
  obtain ⟨M,hM⟩ := hL.bddAbove_image ((hF.continuousOn.mono hLc).norm)
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_freeFrame4.matrix_det.abs.continuousOn
  obtain ⟨δ,hδ,hLB⟩ := exists_cyclicWeightDen4_lower
  let d := δ^(2*N)*|quarticDiscPoly b c|^N
  have hd : 0<d := mul_pos (pow_pos hδ _) (pow_pos (abs_pos.mpr hD) _)
  let C := (max 1 R)^(2*N-3)/d*max 1 M
  have hC : 0≤C := by unfold C; positivity
  have hI : Integrable (K.indicator (fun _:U4=>C)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  apply hI.mono' (weightedChartTest4_measurable f hf N j b c hc).aestronglyMeasurable
  filter_upwards with u
  by_cases hu : (freeFrame4 u).det=0
  · simp only [weightedChartTest4,hu,abs_zero,_root_.inv_zero,zero_pow (by decide : (3:ℕ)≠0),zero_smul,norm_zero]
    exact Set.indicator_nonneg (fun _ _=>hC) u
  by_cases ht : f (orbitChart4 j b c hc u)=0
  · simp only [weightedChartTest4,ht,mul_zero,smul_zero,norm_zero]
    exact Set.indicator_nonneg (fun _ _=>hC) u
  obtain ⟨hL',hK'⟩ := hSupp j b u hu ht
  rw [Set.indicator_of_mem hK']
  let G := orbitChart4 j b c hc u
  let q := |(freeFrame4 u).det|
  have hq : 0<q := abs_pos.mpr hu
  have hDen : d≤cyclicWeightDen4 N G.val := by
    rw [show G=orbitChart4 j b c hc u from rfl,orbitChart4_as_conj]
    exact hLB N b c hc hD _
  have hpos : 0<cyclicWeightDen4 N G.val := hd.trans_le hDen
  have hFbound : ‖f G‖≤max 1 M := by
    rw [hFF G]
    exact (hM ⟨_,hL',rfl⟩).trans (le_max_right _ _)
  have hdetB : q≤max 1 R := (hR ⟨u,hK',rfl⟩).trans (le_max_right _ _)
  have hPow : |(freeFrame4 u).det^(2*N)|=q^(2*N) := by rw [abs_pow]
  have hExp : q⁻¹^3*q^(2*N)=q^(2*N-3) := by
    have he : 2*N=3+(2*N-3) := by omega
    calc
      _ = q⁻¹^3*(q^3*q^(2*N-3)) := by rw [←pow_add,←he]
      _ = _ := by rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq.ne'),one_mul]
  have hW : ‖(cyclicWeight4 N j G.val:ℂ)‖=q^(2*N)/cyclicWeightDen4 N G.val := by
    rw [Complex.norm_real,Real.norm_eq_abs,cyclicWeight4,abs_div,
      show cyclicDet4 j G.val=(freeFrame4 u).det from orbitChart4_cyclicDet j b c hc u hu,
      hPow,abs_of_pos hpos]
  calc
    ‖weightedChartTest4 f N j b c hc u‖ = q⁻¹^3*(q^(2*N)/cyclicWeightDen4 N G.val*‖f G‖) := by
      change ‖(q⁻¹^3:ℝ) • ((cyclicWeight4 N j G.val:ℂ)*f G)‖=_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul,hW]
    _ = (q^(2*N-3)/cyclicWeightDen4 N G.val)*‖f G‖ := by rw [←hExp]; ring
    _ ≤ C := by
      unfold C
      apply mul_le_mul _ hFbound (norm_nonneg _) (by positivity)
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hq.le hdetB _) hpos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hd hDen)

/-- Every term is an absolutely convergent genuine orbit integral;
conjugation of each fixed chart preserves the original normalized measure. -/
theorem archNormalizedOrbital4_partition (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (N : ℕ) (hN : 2≤N) (b : V3) (c : ℝ) (hc : c≠0)
    (hdet : |c|=1) (hD : quarticDiscPoly b c≠0) :
    archNormalizedOrbital4 f c b=∑ j : Fin 13,∫ u : U4,weightedChartTest4 f N j b c hc u := by
  let μ := companionOrbitMeasure4 b c hc
  let hρ : U4→ℝ≥0 := fun u=>⟨|(freeFrame4 u).det|⁻¹^3,by positivity⟩
  have hρm : Measurable hρ := by
    exact (continuous_freeFrame4.matrix_det.abs.measurable.inv.pow_const 3).subtype_mk
  have hρeq : frameHaarMeasure4=volume.withDensity (fun u=>(hρ u:ℝ≥0∞)) := by
    unfold frameHaarMeasure4
    congr 1
    funext u
    exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
  have hfM := (admissibleArchTest4_continuous f hf).measurable
  have hval : Measurable (fun g : RealGL4=>g.val) := (realGL_chart 4).measurableEmbedding.measurable
  let φ (j : Fin 13) (A : RealGL4) := (cyclicWeight4 N j A.val:ℂ)*f A
  have hφ (j : Fin 13) : Measurable (φ j) :=
    (Complex.continuous_ofReal.measurable.comp ((cyclicWeight4_measurable N j).comp hval)).mul hfM
  have hmap (j : Fin 13) : frameHaarMeasure4.map (orbitChart4 j b c hc)=μ := by
    let G := (gridChange4 j)⁻¹
    have hG : Measurable (fun A : RealGL4=>G⁻¹*A*G) := ((continuous_const.mul continuous_id).mul continuous_const).measurable
    rw [show orbitChart4 j b c hc=(fun A : RealGL4=>G⁻¹*A*G) ∘ companionFrameOrbit4 b c hc from by funext u; simp [G,orbitChart4],
      ←Measure.map_map hG (measurable_companionFrameOrbit4 b c hc),←companionOrbitMeasure4]
    exact companionOrbitMeasure4_conj b c hc hD G
  have hI (j : Fin 13) : Integrable (φ j) μ := by
    rw [←hmap j,integrable_map_measure (hφ j).aestronglyMeasurable (measurable_orbitChart4 j b c hc).aemeasurable,hρeq,
      integrable_withDensity_iff_integrable_smul hρm]
    exact weightedChartTest4_integrable f hf N hN j b c hc hdet hD
  have hInt (j : Fin 13) : (∫ A,φ j A ∂μ)=∫ u,weightedChartTest4 f N j b c hc u := by
    rw [←hmap j,integral_map (measurable_orbitChart4 j b c hc).aemeasurable (hφ j).aestronglyMeasurable,
      hρeq,integral_withDensity_eq_integral_smul hρm]
    rfl
  have hEq : (fun A=>∑ j : Fin 13,φ j A) =ᵐ[μ] f := by
    apply (ae_map_iff (measurable_companionFrameOrbit4 b c hc).aemeasurable
      (measurableSet_eq_fun (Finset.measurable_sum _ fun j _=>hφ j) hfM)).mpr
    filter_upwards with u
    let G := unitsOfMatrix4 (freeFrame4 u)
    let A := companionFrameOrbit4 b c hc u
    have hD' : cyclicWeightDen4 N A.val≠0 := (cyclicWeightDen4_pos N b c hc hD G).ne'
    unfold φ
    rw [←Finset.sum_mul,←Complex.ofReal_sum,cyclicWeight4_sum N A.val hD',Complex.ofReal_one,one_mul]
  rw [archNormalizedOrbital4_eq_frameIntegral f hfM b c hc hD]
  calc
    _ = ∫ A,f A ∂μ := by
      unfold companionFrameIntegral4
      rw [show μ=frameHaarMeasure4.map (companionFrameOrbit4 b c hc) from rfl,
        integral_map (measurable_companionFrameOrbit4 b c hc).aemeasurable hfM.aestronglyMeasurable]
    _ = ∫ A,∑ j : Fin 13,φ j A ∂μ := integral_congr_ae hEq.symm
    _ = _ := by rw [integral_finsetSum _ fun j _=>hI j]; exact Finset.sum_congr rfl fun j _=>hInt j

end TruthMines.Results.GL4BeyondEndoscopy
