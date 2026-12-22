module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarFourierLp
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactFourierTraceNorm
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactWeightedInterpolation
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The compact-group Hausdorff–Young inequality

For any compact Hausdorff group with normalized left Borel Haar measure,
its Fourier transform maps Lᵖ to the dimension-weighted Schatten ℓᑫ
space contractively for 1 < p ≤ 2 and q = p/(p−1). At p = 1 the
operator-norm bound for the same block is proved in
CompactGroupConvolutionSymbol. This is the compact case of Kunze,
*Lᵖ Fourier transforms on locally compact unimodular groups* (1958).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FourierInterpolation

variable {X I : Type*} [MeasurableSpace X] [DecidableEq I]
variable {μ : Measure X}

abbrev fiberIndex (s : SimpleFunc X I) := ↥s.range

def fiberSet (s : SimpleFunc X I) (i : fiberIndex s) : Set X := (s : X → I) ⁻¹' {i.val}

def fiberApply (s : SimpleFunc X I) (g : X) : fiberIndex s := ⟨s g, s.mem_range_self g⟩

omit [DecidableEq I] in
theorem fiberSet_measurable (s : SimpleFunc X I) (i : fiberIndex s) :
    MeasurableSet (fiberSet s i) :=
  s.measurableSet_preimage _

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [SMulCommClass ℝ 𝕜 E]

omit [CompleteSpace E] [DecidableEq I] in
theorem integral_fiberApply_smul (s : SimpleFunc X I) (c : fiberIndex s → 𝕜)
    {k : X → E} (hk : Integrable k μ) :
    (∫ g, c (fiberApply s g) • k g ∂μ) =
      ∑ i, c i • ∫ g in fiberSet s i, k g ∂μ := by
  classical
  have he (g : X) :
      c (fiberApply s g) • k g = ∑ i : fiberIndex s, c i • (fiberSet s i).indicator k g := by
    rw [Finset.sum_eq_single (fiberApply s g)]
    · rw [Set.indicator_of_mem (show g ∈ fiberSet s (fiberApply s g) from rfl)]
    · intro i _ hi
      rw [Set.indicator_of_notMem, smul_zero]
      intro hm
      apply hi
      apply Subtype.ext
      exact hm.symm
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  simp_rw [he]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_smul, integral_indicator (fiberSet_measurable s i)]
  · intro i _
    exact (hk.indicator (fiberSet_measurable s i)).smul (c i)

omit [DecidableEq I] in
theorem integral_fiberMoment [IsFiniteMeasure μ] (s : SimpleFunc X I) (c : fiberIndex s → ℂ) (p : ℝ) :
    (∫ g, ‖c (fiberApply s g)‖ ^ p ∂μ) =
      ∑ i, μ.real (fiberSet s i) * ‖c i‖ ^ p := by
  have he := integral_fiberApply_smul s (𝕜 := ℝ) (fun i => ‖c i‖ ^ p)
    (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) μ)
  simpa [mul_comm] using he

theorem memLp_fiberApply [IsFiniteMeasure μ] (s : SimpleFunc X I) (c : fiberIndex s → ℂ) (p : ℝ≥0∞) :
    MemLp (fun g => c (fiberApply s g)) p μ := by
  let t : SimpleFunc X ℂ := s.map (fun x => if h : x ∈ s.range then c ⟨x,h⟩ else 0)
  have ht : MemLp t p μ := t.memLp_of_isFiniteMeasure p μ
  refine ht.ae_eq (Filter.Eventually.of_forall (fun g => ?_))
  change (if h : s g ∈ s.range then c ⟨s g,h⟩ else 0) = _
  rw [dite_eq_left (s.mem_range_self g)]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.FourierInterpolation

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open MeasureTheory Module InnerProductSpace
open scoped InnerProductSpace ENNReal ComplexConjugate
open CompactGraph FiniteFourierTrace
open FourierInterpolation

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

variable (s : Finset (IrrepClass G))
variable (v : ∀ a : s, OrthonormalBasis (Fin a.val.dimension) ℂ (IrrepCarrier a.val))
variable (u : ∀ a : s, Fin a.val.dimension → IrrepCarrier a.val)

def sliceKernel (k : FourierSlice s) (g : G) : ℂ :=
  ⟪u k.1 k.2, irrepActionCLM k.1.val g (v k.1 k.2)⟫_ℂ

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_sliceKernel (k : FourierSlice s) : Continuous (sliceKernel s v u k) :=
  continuous_const.inner ((continuous_irrepActionCLM k.1.val).clm_apply continuous_const)

omit [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
theorem integrable_sliceKernel (k : FourierSlice s) : Integrable (sliceKernel s v u k) μ :=
  (continuous_sliceKernel s v u k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
theorem sliceFourier_eq_integral {f : G → ℂ} (hf : Integrable f μ) (k : FourierSlice s) :
    sliceFourier μ s v u f k = ∫ g, f g * sliceKernel s v u k g ∂μ := by
  let E := (innerSL ℂ (u k.1 k.2)).comp
    (ContinuousLinearMap.apply ℂ (IrrepCarrier k.1.val) (v k.1 k.2))
  change E (∫ g, f g • irrepActionCLM k.1.val g ∂μ) = _
  rw [← E.integral_comp_comm (integrable_fourierIrrepKernel μ hf k.1.val)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun g => ?_)
  change E (f g • irrepActionCLM k.1.val g) = f g * sliceKernel s v u k g
  rw [map_smul]
  rfl

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
theorem haarL2_norm_sq_eq_integral {f : G → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ g, ‖f g‖^2 ∂μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

private theorem weighted_cauchy_complex {κ : Type*} [Fintype κ] (b : κ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (x y : κ → ℂ) :
    ‖∑ j, (b j : ℂ) * (x j * y j)‖ ≤
      Real.sqrt (∑ j, b j * ‖x j‖^2) * Real.sqrt (∑ j, b j * ‖y j‖^2) := by
  let R (j : κ) := b j * (‖x j‖ * ‖y j‖)
  let X (j : κ) := b j * ‖x j‖ ^ 2
  let Y (j : κ) := b j * ‖y j‖ ^ 2
  have hX j : 0 ≤ X j := mul_nonneg (hb j) (sq_nonneg _)
  have hY j : 0 ≤ Y j := mul_nonneg (hb j) (sq_nonneg _)
  have hR (j) : R j ^ 2 = X j * Y j := by unfold R X Y; ring
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun j _ => hX j) (fun j _ => hY j) (fun j _ => (hR j).le)
  refine (norm_sum_le _ _).trans ?_
  have he (j : κ) : ‖(b j : ℂ) * (x j * y j)‖ = R j := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb j), norm_mul]
  simp_rw [he]
  have hh' := Real.le_sqrt_of_sq_le hh
  rw [Real.sqrt_mul (Finset.sum_nonneg (fun j _ => hX j))] at hh'
  exact hh'

omit [CompactSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
theorem sliceFourier_pair_L1 {f : G → ℂ} (hf : Integrable f μ)
    (hu : ∀ a i, ‖u a i‖ ≤ 1) (y : FourierSlice s → ℂ) :
    ‖∑ j, (sliceWeight s j : ℂ) * (sliceFourier μ s v u f j * y j)‖ ≤
      (∫ g, ‖f g‖ ∂μ) * ∑ j, sliceWeight s j * ‖y j‖ := by
  classical
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ sliceWeight s j := Nat.cast_nonneg _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, norm_mul]
  calc
    _ ≤ sliceWeight s j * ((∫ g, ‖f g‖ ∂μ) * ‖y j‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_sliceFourier_le μ s v u hf hu j)
        (norm_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem sliceFourier_pair_L2 {f : G → ℂ} (hf : MemLp f 2 μ)
    (hu : ∀ a i, ‖u a i‖ ≤ 1) (y : FourierSlice s → ℂ) :
    ‖∑ j, (sliceWeight s j : ℂ) * (sliceFourier μ s v u f j * y j)‖ ≤
      Real.sqrt (∫ g, ‖f g‖^2 ∂μ) * Real.sqrt (∑ j, sliceWeight s j * ‖y j‖^2) := by
  classical
  refine (weighted_cauchy_complex (sliceWeight s) (fun _ => Nat.cast_nonneg _) _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact (sq_sum_sliceFourier_le μ s v u hf hu).trans_eq (haarL2_norm_sq_eq_integral μ hf)

variable (F : SimpleFunc G ℂ)

def sliceFiberMatrix (i : fiberIndex F) (j : FourierSlice s) : ℂ :=
  ∫ g in fiberSet F i, sliceKernel s v u j g ∂μ

omit [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
theorem sliceFiberMatrix_transform (c : fiberIndex F → ℂ) (j : FourierSlice s) :
    finiteTransform (sliceFiberMatrix μ s v u F) c j =
      sliceFourier μ s v u (fun g => c (fiberApply F g)) j := by
  have hf := (memLp_fiberApply (μ := μ) F c 1).integrable le_rfl
  rw [sliceFourier_eq_integral μ s v u hf j]
  change (∑ i : fiberIndex F, (∫ g in fiberSet F i, sliceKernel s v u j g ∂μ) * c i) = _
  simpa only [smul_eq_mul, mul_comm] using
    (integral_fiberApply_smul F c (integrable_sliceKernel μ s v u j)).symm

theorem sliceFourier_HY_simple
    (hu : ∀ a i, ‖u a i‖ ≤ 1)
    (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2) :
    let q := p / (p - 1)
    (∑ j, sliceWeight s j * ‖sliceFourier μ s v u F j‖^q)^q⁻¹ ≤
      (∫ g, ‖F g‖^p ∂μ)^p⁻¹ := by
  classical
  let M := sliceFiberMatrix μ s v u F
  let a (i : fiberIndex F) := μ.real (fiberSet F i)
  let b := sliceWeight s
  let c (i : fiberIndex F) : ℂ := i.val
  have ha (i : fiberIndex F) : 0 ≤ a i := ENNReal.toReal_nonneg
  have hb (j : FourierSlice s) : 0 ≤ b j := Nat.cast_nonneg _
  have he (c' : fiberIndex F → ℂ) (j : FourierSlice s) :
      finiteTransform M c' j = sliceFourier μ s v u (fun g => c' (fiberApply F g)) j :=
    sliceFiberMatrix_transform μ s v u F c' j
  have hLp (c' : fiberIndex F → ℂ) (r : ℝ≥0∞) := memLp_fiberApply (μ := μ) F c' r
  have hmom (c' : fiberIndex F → ℂ) (r : ℝ) :
      (∫ g, ‖c' (fiberApply F g)‖^r ∂μ) = ∑ i, a i * ‖c' i‖^r :=
    integral_fiberMoment (μ := μ) F c' r
  have h1 (x : fiberIndex F → ℂ) (y : FourierSlice s → ℂ) :
      ‖∑ j, (b j : ℂ) * (finiteTransform M x j * y j)‖ ≤
        (∑ i, a i * ‖x i‖) * (∑ j, b j * ‖y j‖) := by
    have H := sliceFourier_pair_L1 μ s v u ((hLp x 1).integrable le_rfl) hu y
    have Hm : (∫ g, ‖x (fiberApply F g)‖ ∂μ) = ∑ i, a i * ‖x i‖ := by
      simpa only [Real.rpow_one] using hmom x 1
    rw [Hm] at H
    simpa only [he] using H
  have h2 (x : fiberIndex F → ℂ) (y : FourierSlice s → ℂ) :
      ‖∑ j, (b j : ℂ) * (finiteTransform M x j * y j)‖ ≤
        Real.sqrt (∑ i, a i * ‖x i‖^2) * Real.sqrt (∑ j, b j * ‖y j‖^2) := by
    have H := sliceFourier_pair_L2 μ s v u (hLp x 2) hu y
    have Hm : (∫ g, ‖x (fiberApply F g)‖^2 ∂μ) = ∑ i, a i * ‖x i‖^2 := by
      simpa only [Real.rpow_two] using hmom x 2
    rw [Hm] at H
    simpa only [he] using H
  simpa only [he, ← hmom c p, b, c, fiberApply] using
    weightedFiniteHausdorffYoung M a b ha hb h1 h2 p hp hp₂ c

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open MeasureTheory Module InnerProductSpace
open scoped InnerProductSpace ENNReal ComplexConjugate
open CompactGraph FiniteFourierTrace

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

section Density

variable (s : Finset (IrrepClass G))
variable (v : ∀ a : s, OrthonormalBasis (Fin a.val.dimension) ℂ (IrrepCarrier a.val))
variable (u : ∀ a : s, Fin a.val.dimension → IrrepCarrier a.val)

variable (p₀ : ℝ≥0∞) [Fact (1 ≤ p₀)]

def sliceLp (f : Lp ℂ p₀ μ) (j : FourierSlice s) : ℂ :=
  ⟪u j.1 j.2, fourierIrrepBlockLp μ p₀ j.1.val f (v j.1 j.2)⟫_ℂ

omit [CompactSpace G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
theorem continuous_sliceLp (j : FourierSlice s) :
    Continuous (fun f : Lp ℂ p₀ μ => sliceLp μ s v u p₀ f j) :=
  continuous_const.inner (((fourierIrrepBlockLp μ p₀ j.1.val).continuous).clm_apply continuous_const)

omit [CompactSpace G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
theorem sliceLp_toLp {f : G → ℂ} (hf : MemLp f p₀ μ) (j : FourierSlice s) :
    sliceLp μ s v u p₀ (hf.toLp f) j = sliceFourier μ s v u f j := by
  unfold sliceLp sliceFourier
  rw [fourierIrrepBlockLp_toLp]

theorem sliceFourier_HY_all
    (hu : ∀ a i, ‖u a i‖ ≤ 1)
    (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2) (hp₀ : p₀ = ENNReal.ofReal p)
    (f : Lp ℂ p₀ μ) :
    let q := p / (p - 1)
    (∑ j, sliceWeight s j * ‖sliceLp μ s v u p₀ f j‖^q)^q⁻¹ ≤ ‖f‖ := by
  classical
  intro q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  let H (x : Lp ℂ p₀ μ) := (∑ j, sliceWeight s j * ‖sliceLp μ s v u p₀ x j‖^q)^q⁻¹
  let S := {x : Lp ℂ p₀ μ | H x ≤ ‖x‖}
  have hH : Continuous H := by
    apply Continuous.rpow_const
    · apply continuous_finsetSum
      intro j _
      exact continuous_const.mul ((continuous_sliceLp μ s v u p₀ j).norm.rpow_const
        (fun _ => Or.inr hq0.le))
    · intro _
      exact Or.inr (inv_nonneg.mpr hq0.le)
  have hClosed : IsClosed S := isClosed_le hH continuous_norm
  have hsub : (Lp.simpleFunc ℂ p₀ μ : Set (Lp ℂ p₀ μ)) ⊆ S := by
    intro x hx
    let y : Lp.simpleFunc ℂ p₀ μ := ⟨x,hx⟩
    let F := Lp.simpleFunc.toSimpleFunc y
    have hf := Lp.simpleFunc.memLp y
    have he : hf.toLp F = x := Lp.ext (hf.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun y))
    change H x ≤ ‖x‖
    rw [← he]
    simp only [H, sliceLp_toLp]
    have hreal : p₀.toReal = p := by rw [hp₀, ENNReal.toReal_ofReal hp0.le]
    rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
      (by rw [hp₀]; exact (ENNReal.ofReal_pos.mpr hp0).ne')
      (by rw [hp₀]; exact ENNReal.ofReal_ne_top) hf.aestronglyMeasurable,
      hreal]
    exact sliceFourier_HY_simple μ s v u F hu p hp hp₂
  have hd := Lp.simpleFunc.dense (E := ℂ) (μ := μ) (p := p₀)
    (hp₀.trans_ne ENNReal.ofReal_ne_top)
  have hf : f ∈ closure (Lp.simpleFunc ℂ p₀ μ : Set (Lp ℂ p₀ μ)) := by
    rw [hd.closure_eq]
    trivial
  exact closure_minimal hsub hClosed hf

end Density

section Final

def weightedSchattenPower (f : G → ℂ) (q : ℝ) (a : IrrepClass G) : ℝ :=
  (a.dimension : ℝ) * ∑ j : Fin a.dimension, (fourierIrrepBlockOfFunction μ f a).toLinearMap.singularValues j ^ q

theorem compactHausdorffGroupHausdorffYoung (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2)
    {f : G → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    let q := p / (p - 1)
    Summable (weightedSchattenPower μ f q) ∧
      (∑' a, weightedSchattenPower μ f q a) ^ q⁻¹ ≤ lpNorm f (ENNReal.ofReal p) μ := by
  classical
  intro q
  let p₀ := ENNReal.ofReal p
  have hq0 : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  let _ : Fact (1 ≤ p₀) := ⟨by simpa [p₀, ENNReal.ofReal_le_ofReal_iff] using hp.le⟩
  have hnorm : ‖hf.toLp f‖ = lpNorm f p₀ μ := Lp.norm_toLp _ _
  have hpos (a : IrrepClass G) : 0 ≤ weightedSchattenPower μ f q a := by
    unfold weightedSchattenPower
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ =>
      Real.rpow_nonneg ((fourierIrrepBlockOfFunction μ f a).toLinearMap.singularValues_nonneg _) _))
  have hfin (s : Finset (IrrepClass G)) :
      (∑ a ∈ s, weightedSchattenPower μ f q a)^q⁻¹ ≤ lpNorm f p₀ μ := by
    choose v u huv huEq using fun a : s =>
      finiteSingularDirections (fourierIrrepBlockOfFunction μ f a.val)
        (show finrank ℂ (IrrepCarrier a.val) = a.val.dimension by simp [IrrepCarrier])
    have hSlice := sliceFourier_HY_all μ s v u p₀ huv p hp hp₂ rfl (hf.toLp f)
    rw [hnorm] at hSlice
    have hEq (j : FourierSlice s) : sliceLp μ s v u p₀ (hf.toLp f) j =
        ((fourierIrrepBlockOfFunction μ f j.1.val).toLinearMap.singularValues j.2 : ℂ) := by
      rw [sliceLp_toLp]
      exact huEq j.1 j.2
    have hsum : (∑ j, sliceWeight s j * ‖sliceLp μ s v u p₀ (hf.toLp f) j‖^q) =
        ∑ a ∈ s, weightedSchattenPower μ f q a := by
      have hnormEq (j : FourierSlice s) : ‖sliceLp μ s v u p₀ (hf.toLp f) j‖ =
          (fourierIrrepBlockOfFunction μ f j.1.val).toLinearMap.singularValues j.2 := by
        rw [hEq j, Complex.norm_real, Real.norm_of_nonneg
          ((fourierIrrepBlockOfFunction μ f j.1.val).toLinearMap.singularValues_nonneg _)]
      simp only [hnormEq]
      rw [Fintype.sum_sigma]
      have hsub : (∑ a : s, weightedSchattenPower μ f q a.val) =
          ∑ a ∈ s, weightedSchattenPower μ f q a := by
        symm
        exact Finset.sum_subtype s (fun a => Finset.mem_coe) _
      rw [← hsub]
      simp only [sliceWeight, weightedSchattenPower, Finset.mul_sum]
    rw [← hsum]
    exact hSlice
  have hFin (s : Finset (IrrepClass G)) : ∑ a ∈ s, weightedSchattenPower μ f q a ≤ (lpNorm f p₀ μ)^q := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg (fun a _ => hpos a)) _) (hfin s) hq0.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg (fun a _ => hpos a)), inv_mul_cancel₀ hq0.ne', Real.rpow_one] at h
  have hs := summable_of_sum_le hpos hFin
  refine ⟨hs, ?_⟩
  have h := Real.rpow_le_rpow (tsum_nonneg hpos) (hs.tsum_le_of_sum_le hFin) (inv_nonneg.mpr hq0.le)
  rwa [← Real.rpow_mul lpNorm_nonneg, mul_inv_cancel₀ hq0.ne', Real.rpow_one] at h

end Final

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
