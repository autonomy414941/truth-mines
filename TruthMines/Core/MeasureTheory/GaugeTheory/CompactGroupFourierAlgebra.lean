module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactFourierTraceNorm
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupBochner
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupVonNeumann
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Fourier algebra of a compact Hausdorff group

For normalized left Haar probability on a compact Hausdorff group, a
continuous function has summable dimension-weighted trace norms of its Haar
Fourier blocks exactly when it is a single coefficient of the right regular
representation on Haar L². The weighted sum is the minimum product of the
two vector norms, attained by balanced factors. The Fourier series then
converges absolutely in the uniform norm. The same blocks give the trace
pairing with the genuine right Haar von Neumann representation.

See Hewitt–Ross, Abstract Harmonic Analysis II, 34.14–34.16 and
Alaghmandan–Spronk, Illinois J. Math. 60 (2016), p. 508.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Module MeasureTheory
open scoped InnerProductSpace Matrix ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph FiniteFourierTrace

variable {G : Type*} [Group G] [TopologicalSpace G]

def inverseFourierBlockL (a : IrrepClass G) :
    (IrrepCarrier a →L[ℂ] IrrepCarrier a) →ₗ[ℂ] C(G, ℂ) where
  toFun := inverseFourierBlock a
  map_add' A B := by
    ext g
    simp [inverseFourierBlock, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp [inverseFourierBlock, smul_smul, Finset.smul_sum]

private theorem irrepActionCLM_toMatrix_inv (a : IrrepClass G) (g : G) :
    LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a)
        (irrepActionCLM a g⁻¹).toLinearMap = (a.representative.matrices g).1ᴴ := by
  have hh : (a.representative.matrices g⁻¹).1 = (a.representative.matrices g).1ᴴ := by
    rw [map_inv]
    rfl
  rw [← hh]
  ext i j
  rw [LinearMap.toMatrix_apply]
  change irrepActionCLM a g⁻¹ (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i =
    (a.representative.matrices g⁻¹).1 i j
  rw [irrepActionCLM_apply_coordinates]
  simp [EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']

theorem inverseFourierBlock_rankOne_apply (a : IrrepClass G) (u v : IrrepCarrier a) (g : G) :
    inverseFourierBlock a (rankOne ℂ v u) g =
      (a.dimension : ℂ) * ⟪u, irrepActionCLM a g⁻¹ v⟫_ℂ := by
  rw [inverseFourierBlock_apply, ← irrepActionCLM_toMatrix_inv a g,
    ← LinearMap.toMatrix_comp, ← LinearMap.trace_eq_matrix_trace, LinearMap.trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, comp_rankOne, trace_rankOne]

variable [CompactSpace G]

theorem inverseFourierBlock_rankOne_norm_le (a : IrrepClass G) (u v : IrrepCarrier a) :
    ‖inverseFourierBlock a (rankOne ℂ v u)‖ ≤ (a.dimension : ℝ) * (‖u‖ * ‖v‖) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun g => ?_)
  rw [inverseFourierBlock_rankOne_apply, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq
    (by rw [norm_irrepActionCLM_apply])) (Nat.cast_nonneg _)

theorem norm_inverseFourierBlock_le_traceSize (a : IrrepClass G) (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    ‖inverseFourierBlock a A‖ ≤ (a.dimension : ℝ) * finiteTraceNorm A := by
  obtain ⟨u,v,he,hu,hv⟩ := exists_balancedTraceDecomposition A
  let L := inverseFourierBlockL a
  have hall (i) : ‖u i‖ * ‖v i‖ = A.toLinearMap.singularValues i := by
    have hm : ‖u i‖ = ‖v i‖ := by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
        using congrArg Real.sqrt ((hu i).trans (hv i).symm)
    rw [hm, ← pow_two, hv]
  change ‖L A‖ ≤ _
  nth_rw 1 [← he]
  rw [map_sum]
  calc
    _ ≤ ∑ i, ‖L (rankOne ℂ (v i) (u i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, (a.dimension : ℝ) * (‖u i‖ * ‖v i‖) :=
      Finset.sum_le_sum (fun i _ => inverseFourierBlock_rankOne_norm_le a (u i) (v i))
    _ = _ := by simp only [hall, ← Finset.mul_sum, finiteTraceNorm]

private def rowMagnitude {ι : Type*} {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] (x : lp W 2) : lp (fun _ : ι => ℝ) 2 := by
  refine ⟨fun i => ‖x i‖, memℓp_gen ?_⟩
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact ((lp.memℓp x).summable hp).congr (fun i => by
    change ‖x i‖ ^ (2 : ℝ≥0∞).toReal = ‖‖x i‖‖ ^ (2 : ℝ≥0∞).toReal
    rw [Real.norm_of_nonneg (norm_nonneg _)])

private theorem rowMagnitude_norm {ι : Type*} {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] (x : lp W 2) : ‖rowMagnitude x‖ = ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hr : ‖rowMagnitude x‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    refine tsum_congr (fun i => ?_)
    change ‖‖x i‖‖ ^ (2 : ℝ≥0∞).toReal = ‖x i‖ ^ (2 : ℝ≥0∞).toReal
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo, Real.rpow_two, Real.rpow_two] at hr
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using congrArg Real.sqrt hr

private theorem row_norm_products {ι : Type*} {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] (x y : lp W 2) :
    Summable (fun i => ‖x i‖ * ‖y i‖) ∧ ∑' i, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
  let X := rowMagnitude x
  let Y := rowMagnitude y
  have hs : HasSum (fun i => ‖x i‖ * ‖y i‖) ⟪X,Y⟫_ℝ := by
    convert lp.hasSum_inner (𝕜 := ℝ) X Y using 1
    ext i
    change ‖x i‖ * ‖y i‖ = ⟪‖x i‖, ‖y i‖⟫_ℝ
    simp [mul_comm]
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  exact (real_inner_le_norm X Y).trans_eq (by rw [rowMagnitude_norm, rowMagnitude_norm])

variable [IsTopologicalGroup G]

private def rowCoefficient (a : IrrepClass G) (u v : IrrepCarrier a) : C(G, ℂ) :=
  ⟨fun g => ⟪u, irrepActionCLM a g⁻¹ v⟫_ℂ,
   continuous_const.inner (((continuous_irrepActionCLM a).comp continuous_inv).clm_apply continuous_const)⟩

private theorem rowCoefficient_norm_le (a : IrrepClass G) (u v : IrrepCarrier a) :
    ‖rowCoefficient a u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun g => ?_)
  change ‖⟪u, irrepActionCLM a g⁻¹ v⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_irrepActionCLM_apply])

/-- The bounded Fourier symbol of right translation by g. -/
def irrepTranslationBlocks (g : G) : CompactDualLinf G :=
  ⟨fun a => irrepActionCLM a g, memℓp_infty_iff.mpr ⟨1, by
    rintro _ ⟨a,rfl⟩
    exact norm_irrepActionCLM_le_one a g⟩⟩

variable [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

omit [Measure.IsMulLeftInvariant μ] in
def rightHaarCoefficient [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] (u v : HaarL2 μ) : C(G, ℂ) :=
  ⟨fun g => ⟪u, rightRegular μ g⁻¹ v⟫_ℂ,
    continuous_const.inner ((continuous_rightRegular μ v).comp continuous_inv)⟩

/-- The same inverse right Haar coefficient, with regularity and right
invariance inferred from normalized left Haar measure. -/
abbrev compactHaarCoefficient [T2Space G] (u v : HaarL2 μ) : C(G, ℂ) :=
  let _ : μ.WeaklyRegular := inferInstance
  let _ : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  rightHaarCoefficient μ u v

section Regular

variable [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular]
variable (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))

omit [μ.WeaklyRegular] in
private theorem fourierBlocksRepresentation_irrepTranslationBlocks (g : G) :
    (rightRegular μ g).toContinuousLinearMap =
      fourierBlocksRepresentation μ h (irrepTranslationBlocks g) := by
  apply haarFourierRows_ext μ h
  intro r x
  rw [fourierBlocksRepresentation_apply_row]
  exact rightRegular_haarFourierEmbed μ r g x

omit [μ.WeaklyRegular] in
private theorem haarFourierCoordinates_rightRegular
    (g : G) (v : HaarL2 μ) (r : HaarFourierRow G) :
    h.linearIsometryEquiv (rightRegular μ g v) r =
      irrepActionCLM r.1 g (h.linearIsometryEquiv v r) := by
  change h.linearIsometryEquiv ((rightRegular μ g).toContinuousLinearMap v) r = _
  rw [fourierBlocksRepresentation_irrepTranslationBlocks μ h]
  change h.linearIsometryEquiv (h.linearIsometryEquiv.symm
    (blockOperator (repeatFourierBlocks (irrepTranslationBlocks g)) (h.linearIsometryEquiv v))) r = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem rightHaarCoefficient_hasSum_rows (u v : HaarL2 μ) :
    HasSum (fun r : HaarFourierRow G =>
      rowCoefficient r.1 (h.linearIsometryEquiv u r) (h.linearIsometryEquiv v r))
      (rightHaarCoefficient μ u v) := by
  let U := h.linearIsometryEquiv u
  let V := h.linearIsometryEquiv v
  let R := fun r : HaarFourierRow G => rowCoefficient r.1 (U r) (V r)
  have hs : Summable R := (row_norm_products U V).1.of_norm_bounded
    (fun r => rowCoefficient_norm_le r.1 (U r) (V r))
  suffices he : (∑' r, R r) = rightHaarCoefficient μ u v by
    rw [← he]
    exact hs.hasSum
  ext g
  let ev : C(G, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ g
  have h1 := hs.hasSum.map ev.toLinearMap.toAddMonoidHom ev.continuous
  have h2 : HasSum (fun r => R r g) (rightHaarCoefficient μ u v g) := by
    unfold R U V rowCoefficient rightHaarCoefficient
    simpa only [ContinuousMap.coe_mk, haarFourierCoordinates_rightRegular μ h,
      h.linearIsometryEquiv.inner_map_map] using
      lp.hasSum_inner (𝕜 := ℂ) (h.linearIsometryEquiv u)
        (h.linearIsometryEquiv (rightRegular μ g⁻¹ v))
  exact h1.unique h2

private def coefficientBlock (a : IrrepClass G) (u v : lp (HaarFourierRowSpace (G := G)) 2) :
    IrrepCarrier a →L[ℂ] IrrepCarrier a :=
  (a.dimension : ℂ)⁻¹ • ∑ i : Fin a.dimension, rankOne ℂ (v ⟨a,i⟩) (u ⟨a,i⟩)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem inverseFourierBlock_coefficientBlock (a : IrrepClass G)
    (u v : lp (HaarFourierRowSpace (G := G)) 2) :
    inverseFourierBlock a (coefficientBlock a u v) =
      ∑ i : Fin a.dimension, rowCoefficient a (u ⟨a,i⟩) (v ⟨a,i⟩) := by
  let L := inverseFourierBlockL a
  change L ((a.dimension : ℂ)⁻¹ • ∑ i : Fin a.dimension, rankOne ℂ (v ⟨a,i⟩) (u ⟨a,i⟩)) = _
  rw [map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ext g
  change (a.dimension : ℂ)⁻¹ * inverseFourierBlock a (rankOne ℂ (v ⟨a,i⟩) (u ⟨a,i⟩)) g =
    ⟪u ⟨a,i⟩, irrepActionCLM a g⁻¹ (v ⟨a,i⟩)⟫_ℂ
  have hn : a.dimension ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_succ _)
  have hc : (a.dimension : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [inverseFourierBlock_rankOne_apply, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private theorem rightHaarCoefficient_hasSum_blocks (u v : HaarL2 μ) :
    HasSum (fun a => inverseFourierBlock a
      (coefficientBlock a (h.linearIsometryEquiv u) (h.linearIsometryEquiv v)))
      (rightHaarCoefficient μ u v) := by
  apply (rightHaarCoefficient_hasSum_rows μ h u v).sigma
  intro a
  rw [inverseFourierBlock_coefficientBlock]
  exact hasSum_fintype _

private theorem fourierBlock_rightHaarCoefficient (u v : HaarL2 μ) (a : IrrepClass G) :
    fourierIrrepBlock μ (rightHaarCoefficient μ u v) a =
      coefficientBlock a (h.linearIsometryEquiv u) (h.linearIsometryEquiv v) := by
  classical
  let V := fun b => coefficientBlock b (h.linearIsometryEquiv u) (h.linearIsometryEquiv v)
  let F := fourierIrrepBlockCLM μ a
  have hs := (rightHaarCoefficient_hasSum_blocks μ h u v).map F.toLinearMap.toAddMonoidHom F.continuous
  have he (b : IrrepClass G) : F (inverseFourierBlock b (V b)) = if b = a then V a else 0 := by
    by_cases hb : b = a
    · subst b
      rw [ite_eq_left rfl]
      exact fourierIrrepBlockCLM_inverseFourierBlock_self μ a (V a)
    · rw [ite_eq_right hb]
      exact fourierIrrepBlockCLM_inverseFourierBlock_ne μ (Ne.symm hb) (V b)
  change HasSum (fun b => F (inverseFourierBlock b (V b))) (F (rightHaarCoefficient μ u v)) at hs
  have hs' : HasSum (fun b => if b = a then V a else 0) (F (rightHaarCoefficient μ u v)) := by
    simpa only [he] using hs
  exact hs'.unique (hasSum_ite_eq a (V a))

private theorem rankOne_real_smul_twice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : ℝ) (u v : E) :
    rankOne ℂ ((t : ℂ) • v) ((t : ℂ) • u) =
      ((t ^ 2 : ℝ) : ℂ) • rankOne ℂ v u := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [rankOne_apply, smul_apply, inner_smul_left, Complex.conj_ofReal, smul_smul]
  congr 1
  push_cast
  ring

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem coefficientBlock_weighted_traceSize_le (a : IrrepClass G)
    (u v : lp (HaarFourierRowSpace (G := G)) 2) :
    (a.dimension : ℝ) * finiteTraceNorm (coefficientBlock a u v) ≤
      ∑ i : Fin a.dimension, ‖u ⟨a,i⟩‖ * ‖v ⟨a,i⟩‖ := by
  let d := (a.dimension : ℝ)
  let t := Real.sqrt d⁻¹
  have hd0 : 0 < a.dimension := Nat.zero_lt_succ _
  have hd : 0 < d := Nat.cast_pos.mpr hd0
  have ht : t ^ 2 = d⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hd.le)
  let x (i : Fin a.dimension) : IrrepCarrier a := (t : ℂ) • u ⟨a,i⟩
  let y (i : Fin a.dimension) : IrrepCarrier a := (t : ℂ) • v ⟨a,i⟩
  have he : (∑ i, rankOne ℂ (y i) (x i)) = coefficientBlock a u v := by
    simp only [x, y, rankOne_real_smul_twice, ht, d, Complex.ofReal_inv, Complex.ofReal_natCast,
      coefficientBlock, Finset.smul_sum]
  have hle := finiteTraceNorm_le_sum_norm_products (coefficientBlock a u v) x y he
  have hterm (i : Fin a.dimension) : ‖x i‖ * ‖y i‖ = d⁻¹ * (‖u ⟨a,i⟩‖ * ‖v ⟨a,i⟩‖) := by
    simp only [x, y, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ t from Real.sqrt_nonneg _)]
    calc
      _ = t ^ 2 * (‖u ⟨a,i⟩‖ * ‖v ⟨a,i⟩‖) := by ring
      _ = _ := by rw [ht]
  simp_rw [hterm, ← Finset.mul_sum] at hle
  calc
    _ ≤ d * (d⁻¹ * ∑ i : Fin a.dimension, ‖u ⟨a,i⟩‖ * ‖v ⟨a,i⟩‖) :=
      mul_le_mul_of_nonneg_left hle hd.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

omit [μ.WeaklyRegular] [Measure.IsMulRightInvariant μ] in
def weightedFourierTraceSize (f : C(G, ℂ)) (a : IrrepClass G) : ℝ :=
  (a.dimension : ℝ) * finiteTraceNorm (fourierIrrepBlock μ f a)

omit [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsProbabilityMeasure μ]
  [μ.WeaklyRegular] [Measure.IsMulRightInvariant μ] [Measure.IsMulLeftInvariant μ] in
theorem weightedFourierTraceSize_nonneg (f : C(G, ℂ)) (a : IrrepClass G) :
    0 ≤ weightedFourierTraceSize μ f a := by
  exact mul_nonneg (Nat.cast_nonneg _) (finiteTraceNorm_nonneg _)

include h in
private theorem weightedFourierTraceSize_rightHaarCoefficient (u v : HaarL2 μ) :
    Summable (weightedFourierTraceSize μ (rightHaarCoefficient μ u v)) ∧
      ∑' a, weightedFourierTraceSize μ (rightHaarCoefficient μ u v) a ≤ ‖u‖ * ‖v‖ := by
  let U := h.linearIsometryEquiv u
  let V := h.linearIsometryEquiv v
  let R := fun r : HaarFourierRow G => ‖U r‖ * ‖V r‖
  let S (a : IrrepClass G) := ∑ i : Fin a.dimension, R ⟨a,i⟩
  have hR := (row_norm_products U V).1
  have hS : Summable S := by simpa only [S, tsum_fintype] using hR.sigma
  let Z := weightedFourierTraceSize μ (rightHaarCoefficient μ u v)
  have hz (a) : Z a ≤ S a := by
    unfold Z weightedFourierTraceSize
    rw [fourierBlock_rightHaarCoefficient μ h]
    exact coefficientBlock_weighted_traceSize_le a U V
  have hZ : Summable Z := hS.of_norm_bounded (fun a => by
    rw [Real.norm_of_nonneg (weightedFourierTraceSize_nonneg μ _ _)]
    exact hz a)
  refine ⟨hZ, ?_⟩
  calc
    _ ≤ ∑' a, S a := hZ.tsum_le_tsum hz hS
    _ = ∑' r, R r := by simpa only [S, tsum_fintype] using hR.tsum_sigma.symm
    _ ≤ ‖U‖ * ‖V‖ := (row_norm_products U V).2
    _ = _ := by simp only [U,V,h.linearIsometryEquiv.norm_map]

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem block_balancedTraceDecomposition (a : IrrepClass G)
    (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    ∃ u v : Fin a.dimension → IrrepCarrier a,
      (∑ i, rankOne ℂ (v i) (u i)) = A ∧
      (∑ i, ‖u i‖ ^ 2) = finiteTraceNorm A ∧
      (∑ i, ‖v i‖ ^ 2) = finiteTraceNorm A := by
  obtain ⟨u,v,hA,hu,hv⟩ := exists_balancedTraceDecomposition A
  have hd : Module.finrank ℂ (IrrepCarrier a) = a.dimension := by simp [IrrepCarrier]
  let e := finCongr hd.symm
  refine ⟨u ∘ e, v ∘ e, ?_, ?_, ?_⟩
  · rw [← hA]
    exact e.sum_comp (fun i => rankOne ℂ (v i) (u i))
  · calc
      _ = ∑ i, ‖u i‖ ^ 2 := e.sum_comp (fun i => ‖u i‖ ^ 2)
      _ = _ := by simp [finiteTraceNorm, hu]
  · calc
      _ = ∑ i, ‖v i‖ ^ 2 := e.sum_comp (fun i => ‖v i‖ ^ 2)
      _ = _ := by simp [finiteTraceNorm, hv]

omit [μ.WeaklyRegular] [Measure.IsMulRightInvariant μ] in
private theorem compactFourier_eq_of_blocks_eq [T2Space G] {f g : C(G, ℂ)}
    (he : ∀ a, fourierIrrepBlock μ f a = fourierIrrepBlock μ g a) : f = g := by
  let k := f - g
  have hk (a : IrrepClass G) : fourierIrrepBlock μ k a = 0 := by
    change fourierIrrepBlockCLM μ a (f - g) = 0
    rw [map_sub, fourierIrrepBlockCLM_apply, fourierIrrepBlockCLM_apply, he, sub_self]
  have hb := compactHausdorffGroupBochner μ k
  have hp : IsPositiveType k := hb.1.mpr (fun a => (hk a) ▸ ContinuousLinearMap.isPositive_zero)
  have hs := (hb.2 hp).2.2.1
  have hz (a : IrrepClass G) : bochnerFourierTerm μ k a = 0 := by
    rw [bochnerFourierTerm, hk]
    simp [inverseFourierBlock]
  have hzeq : bochnerFourierTerm μ k = (fun _ : IrrepClass G => (0 : C(G, ℂ))) := funext hz
  have hsz : HasSum (bochnerFourierTerm μ k) (0 : C(G, ℂ)) := by
    rw [hzeq]
    exact hasSum_zero
  exact sub_eq_zero.mp (hs.unique hsz)

include h in
private theorem exists_balancedHaarCoefficient_of_weightedTrace [T2Space G] (f : C(G, ℂ))
    (hf : Summable (weightedFourierTraceSize μ f)) :
    ∃ u v : HaarL2 μ, f = rightHaarCoefficient μ u v ∧
      ‖u‖ ^ 2 = ∑' a, weightedFourierTraceSize μ f a ∧
      ‖v‖ ^ 2 = ∑' a, weightedFourierTraceSize μ f a := by
  classical
  let A := fourierIrrepBlock μ f
  let d (a : IrrepClass G) : ℝ := a.dimension
  let s (a : IrrepClass G) := Real.sqrt (d a)
  choose X Y hA hX hY using fun a : IrrepClass G => block_balancedTraceDecomposition a (A a)
  let x (r : HaarFourierRow G) : HaarFourierRowSpace r := (s r.1 : ℂ) • X r.1 r.2
  let y (r : HaarFourierRow G) : HaarFourierRowSpace r := (s r.1 : ℂ) • Y r.1 r.2
  have hs (a) : s a ^ 2 = d a := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs0 (a) : 0 ≤ s a := Real.sqrt_nonneg _
  have hx (a) : (∑ i, ‖x ⟨a,i⟩‖ ^ 2) = weightedFourierTraceSize μ f a := by
    simp only [x, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs0 _),
      mul_pow, hs, ← Finset.mul_sum, hX]
    rfl
  have hy (a) : (∑ i, ‖y ⟨a,i⟩‖ ^ 2) = weightedFourierTraceSize μ f a := by
    simp only [y, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs0 _),
      mul_pow, hs, ← Finset.mul_sum, hY]
    rfl
  have hsx : Summable (fun r => ‖x r‖ ^ 2) :=
    (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype, hx] using hf⟩
  have hsy : Summable (fun r => ‖y r‖ ^ 2) :=
    (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype, hy] using hf⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  let U : lp (HaarFourierRowSpace (G := G)) 2 :=
    ⟨x, memℓp_gen (by simpa only [h2, Real.rpow_two] using hsx)⟩
  let V : lp (HaarFourierRowSpace (G := G)) 2 :=
    ⟨y, memℓp_gen (by simpa only [h2, Real.rpow_two] using hsy)⟩
  let u := h.linearIsometryEquiv.symm U
  let v := h.linearIsometryEquiv.symm V
  have hu : h.linearIsometryEquiv u = U := h.linearIsometryEquiv.apply_symm_apply U
  have hv : h.linearIsometryEquiv v = V := h.linearIsometryEquiv.apply_symm_apply V
  have hB (a) : coefficientBlock a U V = A a := by
    unfold coefficientBlock
    have hrank : (∑ i : Fin a.dimension, rankOne ℂ (V ⟨a,i⟩) (U ⟨a,i⟩)) =
        (d a : ℂ) • A a := by
      change (∑ i : Fin a.dimension, rankOne ℂ ((s a : ℂ) • Y a i) ((s a : ℂ) • X a i)) = _
      simp only [rankOne_real_smul_twice, hs, ← Finset.smul_sum, hA]
    have hd0 : 0 < a.dimension := Nat.zero_lt_succ _
    have hd1 : (a.dimension : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [hrank]
    change ((a.dimension : ℂ)⁻¹) • ((a.dimension : ℂ) • A a) = _
    rw [smul_smul, inv_mul_cancel₀ hd1, one_smul]
  refine ⟨u,v, ?_, ?_, ?_⟩
  · apply compactFourier_eq_of_blocks_eq μ
    intro a
    rw [fourierBlock_rightHaarCoefficient μ h u v a, hu,hv, hB]
  · have he : ‖U‖ ^ 2 = ∑' r, ‖x r‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) U
    rw [(h.linearIsometryEquiv.symm).norm_map, he]
    simpa only [tsum_fintype, hx] using hsx.tsum_sigma
  · have he : ‖V‖ ^ 2 = ∑' r, ‖y r‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) V
    rw [(h.linearIsometryEquiv.symm).norm_map, he]
    simpa only [tsum_fintype, hy] using hsy.tsum_sigma

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem trace_pair_coefficientBlock (a : IrrepClass G)
    (u v : lp (HaarFourierRowSpace (G := G)) 2) (B : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    (a.dimension : ℂ) *
        (LinearMap.trace ℂ (IrrepCarrier a)) ((coefficientBlock a u v).toLinearMap ∘ₗ B.toLinearMap) =
      ∑ i : Fin a.dimension, ⟪u ⟨a,i⟩, B (v ⟨a,i⟩)⟫_ℂ := by
  have hc : B.comp (coefficientBlock a u v) =
      (a.dimension : ℂ)⁻¹ • ∑ i : Fin a.dimension, rankOne ℂ (B (v ⟨a,i⟩)) (u ⟨a,i⟩) := by
    apply ContinuousLinearMap.ext
    intro x
    change B ((coefficientBlock a u v) x) = _
    simp only [coefficientBlock, smul_apply, sum_apply, rankOne_apply, map_smul, map_sum]
  have hn : a.dimension ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_succ _)
  have hd : (a.dimension : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LinearMap.trace_comp_comm', ← ContinuousLinearMap.toLinearMap_comp, hc,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd,
    one_mul, ContinuousLinearMap.toLinearMap_sum, map_sum]
  simp only [trace_rankOne]

omit [μ.WeaklyRegular] [Measure.IsMulRightInvariant μ] in
def weightedFourierTracePair (f : C(G, ℂ)) (B : CompactDualLinf G) (a : IrrepClass G) : ℂ :=
  (a.dimension : ℂ) * (LinearMap.trace ℂ (IrrepCarrier a))
    ((fourierIrrepBlock μ f a).toLinearMap ∘ₗ (B a).toLinearMap)

theorem weightedFourierTracePair_hasSum (u v : HaarL2 μ) (B : CompactDualLinf G) :
    HasSum (weightedFourierTracePair μ (rightHaarCoefficient μ u v) B)
      ⟪u, fourierBlocksRepresentation μ h B v⟫_ℂ := by
  let U := h.linearIsometryEquiv u
  let V := h.linearIsometryEquiv v
  let W := h.linearIsometryEquiv (fourierBlocksRepresentation μ h B v)
  have hw (r : HaarFourierRow G) : W r = B r.1 (V r) := by
    change h.linearIsometryEquiv (h.linearIsometryEquiv.symm (blockOperator (repeatFourierBlocks B) V)) r = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hs : HasSum (fun r : HaarFourierRow G => ⟪U r, B r.1 (V r)⟫_ℂ)
      ⟪u, fourierBlocksRepresentation μ h B v⟫_ℂ := by
    simpa only [hw, U, W, h.linearIsometryEquiv.inner_map_map] using lp.hasSum_inner (𝕜 := ℂ) U W
  apply hs.sigma
  intro a
  rw [weightedFourierTracePair, fourierBlock_rightHaarCoefficient μ h, trace_pair_coefficientBlock]
  exact hasSum_fintype _

end Regular

/-- The compact Fourier algebra in the actual right Haar convention:
trace-norm summability, optimal two-vector coefficients, and
absolute uniform Fourier inversion, all from normalized left Haar measure. -/
theorem compactHausdorffFourierAlgebra [T2Space G] (f : C(G, ℂ)) :
    (Summable (weightedFourierTraceSize μ f) ↔
      ∃ u v : HaarL2 μ, f = compactHaarCoefficient μ u v) ∧
    (∀ u v : HaarL2 μ, f = compactHaarCoefficient μ u v →
      ∑' a, weightedFourierTraceSize μ f a ≤ ‖u‖ * ‖v‖) ∧
    (Summable (weightedFourierTraceSize μ f) →
      (∃ u v : HaarL2 μ, f = compactHaarCoefficient μ u v ∧
        ‖u‖ ^ 2 = ∑' a, weightedFourierTraceSize μ f a ∧
        ‖v‖ ^ 2 = ∑' a, weightedFourierTraceSize μ f a) ∧
      Summable (fun a => ‖inverseFourierBlock a (fourierIrrepBlock μ f a)‖) ∧
      HasSum (fun a => inverseFourierBlock a (fourierIrrepBlock μ f a)) f) := by
  let _ : μ.WeaklyRegular := inferInstance
  let _ : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  let H := isHilbertSum_haarFourier_of_dense μ (dense_irrepCoefficientSpan_compactHausdorff μ)
  constructor
  · constructor
    · intro hs
      obtain ⟨u,v,hf,_,_⟩ := exists_balancedHaarCoefficient_of_weightedTrace μ H f hs
      exact ⟨u,v,hf⟩
    · rintro ⟨u,v,rfl⟩
      exact (weightedFourierTraceSize_rightHaarCoefficient μ H u v).1
  constructor
  · rintro u v rfl
    exact (weightedFourierTraceSize_rightHaarCoefficient μ H u v).2
  · intro hs
    obtain ⟨u,v,hf,hu,hv⟩ := exists_balancedHaarCoefficient_of_weightedTrace μ H f hs
    refine ⟨⟨u,v,hf,hu,hv⟩, ?_, ?_⟩
    · exact hs.of_norm_bounded (fun a => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_inverseFourierBlock_le_traceSize a _)
    · have hB (a) : coefficientBlock a (H.linearIsometryEquiv u) (H.linearIsometryEquiv v) =
          fourierIrrepBlock μ f a := by
        rw [hf, fourierBlock_rightHaarCoefficient μ H]
      simpa only [hB, ← hf] using rightHaarCoefficient_hasSum_blocks μ H u v

/-- In the trace pairing the translation symbol at g evaluates the coefficient at g⁻¹.
This checks the inversion against the actual right regular action. -/
theorem weightedFourierTracePair_hasSum_translation [T2Space G] (u v : HaarL2 μ) (g : G) :
    HasSum (weightedFourierTracePair μ (compactHaarCoefficient μ u v) (irrepTranslationBlocks g))
      (compactHaarCoefficient μ u v g⁻¹) := by
  let _ : μ.WeaklyRegular := inferInstance
  let _ : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  let H := isHilbertSum_haarFourier_of_dense μ (dense_irrepCoefficientSpan_compactHausdorff μ)
  have hh := weightedFourierTracePair_hasSum μ H u v (irrepTranslationBlocks g)
  rw [← fourierBlocksRepresentation_irrepTranslationBlocks μ H] at hh
  change HasSum _ ⟪u, rightRegular μ g v⟫_ℂ at hh
  simpa only [compactHaarCoefficient, rightHaarCoefficient, ContinuousMap.coe_mk, inv_inv] using hh

theorem isLeast_HaarCoefficient_norm_product [T2Space G] (f : C(G, ℂ))
    (hf : Summable (weightedFourierTraceSize μ f)) :
    IsLeast {m : ℝ | ∃ u v : HaarL2 μ, f = compactHaarCoefficient μ u v ∧ m = ‖u‖ * ‖v‖}
      (∑' a, weightedFourierTraceSize μ f a) := by
  have hh := compactHausdorffFourierAlgebra μ f
  obtain ⟨⟨u,v,he,hu,hv⟩,_,_⟩ := hh.2.2 hf
  have hUV : ‖u‖ = ‖v‖ := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      using congrArg Real.sqrt (hu.trans hv.symm)
  refine ⟨⟨u,v,he,?_⟩, ?_⟩
  · rw [← hu, ← hUV, pow_two]
  · rintro m ⟨u',v',he',hm⟩
    rw [hm]
    exact hh.2.1 u' v' he'

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
