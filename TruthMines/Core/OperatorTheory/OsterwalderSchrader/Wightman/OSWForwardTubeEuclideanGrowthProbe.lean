module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeEuclideanDensityProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCollisionTaylorProbe

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeRayGeometry
open OSWForwardTubeBoundarySupport OSWForwardTubeActualTemporalTransport OSWForwardTubeTemporalMatching
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeEuclideanDirections OSWForwardTubeEuclideanChart
open OSWForwardTubeEuclideanDensity OSWForwardTubeCollisionTaylor

namespace OSWForwardTubeEuclideanGrowth

abbrev Pairs (n : ℕ) := {ij : Fin n × Fin n // ij.1≠ij.2}

def depthSet {n : ℕ} (X : Tuples n) : Finset ℝ := by
  classical
  exact insert 1 (Finset.univ.image fun ij : Pairs n=>‖X ij.val.2-X ij.val.1‖)

theorem one_mem_depthSet {n : ℕ} (X : Tuples n) : 1∈depthSet X := by
  classical
  simp [depthSet]

def depth {n : ℕ} (X : Tuples n) : ℝ :=
  (depthSet X).min' ⟨1,one_mem_depthSet X⟩

theorem depth_cases {n : ℕ} (X : Tuples n) :
    depth X=1 ∨ ∃ ij : Pairs n,depth X=‖X ij.val.2-X ij.val.1‖ := by
  classical
  have H := Finset.min'_mem (depthSet X) ⟨1,one_mem_depthSet X⟩
  change depth X∈depthSet X at H
  simp only [depthSet,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at H
  exact H.imp id (fun ⟨ij,h⟩=>⟨ij,h.symm⟩)

theorem depth_le_one {n : ℕ} (X : Tuples n) : depth X≤1 :=
  Finset.min'_le _ _ (one_mem_depthSet X)

theorem depth_le_distance {n : ℕ} (X : Tuples n) (i j : Fin n) (h : i≠j) :
    depth X≤‖X j-X i‖ := by
  classical
  let ij : Pairs n := ⟨(i,j),h⟩
  have hI : ‖X j-X i‖∈(Finset.univ : Finset (Pairs n)).image (fun t=>‖X t.val.2-X t.val.1‖) := by
    exact Finset.mem_image.mpr ⟨ij,Finset.mem_univ ij,rfl⟩
  have hM : ‖X j-X i‖∈depthSet X := Finset.mem_insert_of_mem hI
  exact Finset.min'_le _ _ hM

theorem depth_pos {n : ℕ} (X : Tuples n) (hX : Function.Injective X) : 0<depth X := by
  rcases depth_cases X with h₁|⟨ij,hij⟩
  · rw [h₁]; positivity
  · rw [hij,norm_pos_iff,sub_ne_zero]
    exact hX.ne ij.property.symm

theorem OrderedEuclideanChart.norm_map {n : ℕ} (c : OrderedEuclideanChart n) (X : Tuples n) :
    ‖c.map X‖=‖X‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i=>by rw [c.map_apply,c.rotation.norm_map]; exact norm_le_pi_norm X _)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h := norm_le_pi_norm (c.map X) (c.perm.symm i)
    simpa only [c.map_apply,c.rotation.norm_map,Equiv.apply_symm_apply] using h

private theorem timeGaps_abs_le {k : ℕ} (X : Tuples (k+1)) (i : Fin k) :
    ‖timeGaps X i‖≤2*‖X‖ := by
  have h := (absoluteWickGapChart k).read.le_opNorm X
  change ‖((fun j : Fin k=>-(X j.succ 0-X j.castSucc 0)),spaceGaps X)‖ ≤ _ at h
  have hi := norm_le_pi_norm (fun j : Fin k=>-(X j.succ 0-X j.castSucc 0)) i
  have hπ : ‖(fun j : Fin k=>-(X j.succ 0-X j.castSucc 0))‖≤
        ‖((fun j : Fin k=>-(X j.succ 0-X j.castSucc 0)),spaceGaps X)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hi' : ‖timeGaps X i‖≤‖(fun j : Fin k=>-(X j.succ 0-X j.castSucc 0))‖ := by
    simpa only [timeGaps,←Complex.ofReal_sub,Complex.norm_real,norm_neg] using hi
  exact hi'.trans (hπ.trans (h.trans (mul_le_mul_of_nonneg_right (absolute_gap_read_norm k) (norm_nonneg _))))

private theorem spaceGaps_norm_le {k : ℕ} (X : Tuples (k+1)) :
    ‖spaceGaps X‖≤2*‖X‖ := by
  have h := (absoluteWickGapChart k).read.le_opNorm X
  change ‖((fun j : Fin k=>-(X j.succ 0-X j.castSucc 0)),spaceGaps X)‖ ≤ _ at h
  have hP : ‖spaceGaps X‖≤‖((fun j : Fin k=>-(X j.succ 0-X j.castSucc 0)),spaceGaps X)‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  exact hP.trans (h.trans (mul_le_mul_of_nonneg_right (absolute_gap_read_norm k) (norm_nonneg _)))

/-- Uniform control over all (not just a chosen finite subfamily of)
Euclidean ordered charts. The only singularity is a polynomial inverse
power of the true nearest collision distance. -/
theorem wickEuclideanDensity_growth {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (k : ℕ) :
    ∃ m : ℕ,∃ C : ℝ,0≤C ∧ ∀ X : Tuples (k+1),X∈nonCollision (k+1) →
      ‖wickEuclideanDensity W X‖≤C*(1+‖X‖)^(2*m)*(depth X)⁻¹^m := by
  obtain ⟨δ,hδ,hCharts⟩ := exists_uniform_ordered_rotation (k+1)
  obtain ⟨M,A,B,_,hA,_,hGrowth⟩ := K.linear_tube_growth
  let C := A*Real.exp (B*(k:ℝ)^2)*(2*(1+2*(k:ℝ))*(1+(k:ℝ)*δ⁻¹))^(M*k)
  refine ⟨M*k,C,by dsimp [C]; positivity,fun X hX=>?_⟩
  obtain ⟨R,p,hR,hP,hSep⟩ := hCharts X hX
  let c : OrderedEuclideanChart (k+1) := ⟨R,hR,p⟩
  let Y := c.map X
  have hCy : X∈c.domain := by simpa only [OrderedEuclideanChart.domain,Set.mem_setOf_eq,OrderedEuclideanChart.map_apply,c] using hP
  change StrictMono (fun i=>Y i 0) at hCy
  let z (i : Fin k) : ℂ := timeGaps Y i
  have hz (i : Fin k) : 0<(z i).re := by exact sub_pos.mpr (hCy ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))
  have hδσ (i : Fin k) : δ*depth X≤(z i).re := by
    have hne : p i.castSucc≠p i.succ := p.injective.ne ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    exact (mul_le_mul_of_nonneg_left (depth_le_distance X _ _ hne) hδ.le).trans
      (by simpa [z,timeGaps,Y,c,OrderedEuclideanChart.map_apply] using
        hSep _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  have hs := depth_pos X hX
  have hs₁ := depth_le_one X
  have hn : ‖Y‖=‖X‖ := OrderedEuclideanChart.norm_map c X
  have hSpace : 1+‖spaceGaps Y‖≤2*(1+‖X‖) := by
    linarith [spaceGaps_norm_le Y]
  have hTime : 1+(∑ i,‖z i‖)≤(1+2*(k:ℝ))*(1+‖X‖) := by
    have H : (∑ i,‖z i‖)≤∑ _ : Fin k,2*‖X‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [z,hn] using (timeGaps_abs_le Y i).trans_eq (by rw [hn])
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    nlinarith [norm_nonneg X]
  have hDist : 1+(∑ i,(z i).re⁻¹)≤(1+(k:ℝ)*δ⁻¹)*(depth X)⁻¹ := by
    have H : (∑ i,(z i).re⁻¹)≤∑ _ : Fin k,δ⁻¹*(depth X)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_inv]
      exact inv_anti₀ (mul_pos hδ hs) (hδσ i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    have hOne : 1≤(depth X)⁻¹ := by simpa using inv_anti₀ hs hs₁
    linarith [show (1+(k:ℝ)*δ⁻¹)*(depth X)⁻¹=(depth X)⁻¹+(k:ℝ)*(δ⁻¹*(depth X)⁻¹) by ring]
  have hP' : z∈positiveProductTube k := hz
  have hNN : 0≤1+(∑ i,(z i).re⁻¹) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le)
  have hBase : 0≤(1+‖spaceGaps Y‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) := by positivity
  have hprod := mul_le_mul (mul_le_mul hSpace hTime (by positivity) (by positivity)) hDist hNN (by positivity)
  rw [wickEuclideanDensity_chart h hW hInv c hCy,chartKernel,canonicalFullKernel_centeredWick hW hInv _ hCy]
  change ‖K.eval k z (spaceGaps Y)‖ ≤ _
  refine (hGrowth k z hP' _).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBase hprod (M*k)) (by positivity)).trans_eq ?_)
  dsimp [C]
  rw [show (2*(1+‖X‖))*((1+2*(k:ℝ))*(1+‖X‖))*((1+(k:ℝ)*δ⁻¹)*(depth X)⁻¹)=
    (2*(1+2*(k:ℝ))*(1+(k:ℝ)*δ⁻¹))*((1+‖X‖)^2*(depth X)⁻¹) by ring]
  simp only [mul_pow,pow_mul]
  ring

end OSWForwardTubeEuclideanGrowth
