module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSliceObservables
public import TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.List.OfFn

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

local notation "Cfg" => SliceSpace S N
local notation "Gg" => SliceGaugeGroup (S := S) (N := N)
local notation "νg" => vertexHaar S N

private def endpointPull (K : C(Cfg × Cfg, ℂ)) (g : Gg × Gg) : C(Cfg × Cfg, ℂ) :=
  K.comp ⟨fun z => (sliceGauge g.1 z.1, sliceGauge g.2 z.2),
    (continuous_sliceGauge_pair.comp (continuous_const.prodMk continuous_fst)).prodMk
      (continuous_sliceGauge_pair.comp (continuous_const.prodMk continuous_snd))⟩

private theorem continuous_endpointPull (K : C(Cfg × Cfg, ℂ)) :
    Continuous (endpointPull K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact K.continuous.comp
    ((continuous_sliceGauge_pair.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (continuous_sliceGauge_pair.comp (continuous_fst.snd.prodMk continuous_snd.snd)))

private theorem integrable_endpointPull (K : C(Cfg × Cfg, ℂ)) :
    Integrable (endpointPull K) (Measure.prod νg νg) :=
  (continuous_endpointPull K).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_endpointPull_le (K : C(Cfg × Cfg, ℂ)) (g : Gg × Gg) :
    ‖endpointPull K g‖ ≤ ‖K‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z =>
    K.norm_coe_le_norm (sliceGauge g.1 z.1, sliceGauge g.2 z.2)

/-- Haar-average the two endpoint actions with the kernel kept in the
continuous-function space. The averaging is bounded in kernel norm. -/
@[no_expose] def gaussKernel :
    C(Cfg × Cfg, ℂ) →L[ℂ] C(Cfg × Cfg, ℂ) := by
  let ρ := Measure.prod νg νg
  let A : C(Cfg × Cfg, ℂ) →ₗ[ℂ] C(Cfg × Cfg, ℂ) :=
    { toFun := fun K => ∫ g, endpointPull K g ∂ρ
      map_add' K L := by
        have hp : endpointPull (K + L) = fun g => endpointPull K g + endpointPull L g :=
          funext fun g => ContinuousMap.ext fun z => rfl
        change (∫ g, endpointPull (K + L) g ∂ρ) = _
        rw [hp, integral_add (integrable_endpointPull K) (integrable_endpointPull L)]
      map_smul' c K := by
        have hp : endpointPull (c • K) = fun g => c • endpointPull K g :=
          funext fun g => ContinuousMap.ext fun z => rfl
        change (∫ g, endpointPull (c • K) g ∂ρ) = _
        rw [hp, integral_smul]
        rfl }
  refine A.mkContinuous 1 fun K => ?_
  change ‖∫ g, endpointPull K g ∂ρ‖ ≤ _
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, one_mul] using
    (norm_integral_le_of_norm_le_const (μ := ρ)
      (Filter.Eventually.of_forall (norm_endpointPull_le K)))

theorem gaussKernel_apply (K : C(Cfg × Cfg, ℂ)) (U V : Cfg) :
    gaussKernel K (U, V) =
      ∫ g : Gg × Gg, K (sliceGauge g.1 U, sliceGauge g.2 V) ∂(Measure.prod νg νg) :=
  ((ContinuousMap.evalCLM ℂ (U, V)).integral_comp_comm (integrable_endpointPull K)).symm

theorem gaussKernel_firstGauge (K : C(Cfg × Cfg, ℂ)) (U V : Cfg) (g : Gg) :
    gaussKernel K (sliceGauge g U, V) = gaussKernel K (U, V) := by
  let e := leftRightMulPiEquiv (fun _ : Site4D (sliceLengths S) => (1 : SUN N)) g
  have he : MeasurePreserving e νg νg := measurePreserving_leftRightMulPiEquiv _ _
  have heq (h : Gg) : e h = h * g := by
    funext i
    change 1 * h i * g i = h i * g i
    rw [one_mul]
  let eP := e.prodCongr (MeasurableEquiv.refl Gg)
  have hp : MeasurePreserving eP (Measure.prod νg νg) (Measure.prod νg νg) :=
    he.prod (MeasurePreserving.id νg)
  have hInt := hp.integral_comp'
    (fun z : Gg × Gg => K (sliceGauge z.1 U, sliceGauge z.2 V))
  rw [gaussKernel_apply, gaussKernel_apply, ← hInt]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change K (sliceGauge z.1 (sliceGauge g U), sliceGauge z.2 V) =
      K (sliceGauge (e z.1) U, sliceGauge z.2 V)
    rw [heq, sliceGauge_mul]

/-- Simultaneous gauge invariance turns the two endpoint Haar averages
into the single genuine temporal vertex field of a slab. -/
theorem gaussKernel_eq_temporal_integral (K : C(Cfg × Cfg, ℂ))
    (hK : ∀ g U V, K (sliceGauge g U, sliceGauge g V) = K (U, V)) (U V : Cfg) :
    gaussKernel K (U, V) = ∫ W : Gg, K (U, sliceGauge W V) ∂νg := by
  rw [gaussKernel_apply]
  have hi : Integrable (fun z : Gg × Gg => K (sliceGauge z.1 U, sliceGauge z.2 V))
      (Measure.prod νg νg) := by
    change Integrable (fun z : Gg × Gg => endpointPull K z (U, V)) _
    exact ((ContinuousMap.evalCLM ℂ (U, V)).continuous.comp
      (continuous_endpointPull K)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  trans ∫ _ : Gg, (∫ W : Gg, K (U, sliceGauge W V) ∂νg) ∂νg
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun g => ?_
    let e := leftRightMulPiEquiv g⁻¹ (fun _ : Site4D (sliceLengths S) => (1 : SUN N))
    have he : MeasurePreserving e νg νg := measurePreserving_leftRightMulPiEquiv _ _
    have heq (h : Gg) : e h = g⁻¹ * h := by
      funext i
      change (g i)⁻¹ * h i * 1 = (g i)⁻¹ * h i
      rw [mul_one]
    rw [← he.integral_comp' (fun W => K (U, sliceGauge W V))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun h => by
      change K (sliceGauge g U, sliceGauge h V) = K (U, sliceGauge (e h) V)
      rw [heq]
      have hOne (Z : Cfg) : sliceGauge (1 : Gg) Z = Z := sliceGauge_one Z
      simpa only [← sliceGauge_mul, inv_mul_cancel, hOne] using
        (hK g⁻¹ (sliceGauge g U) (sliceGauge h V)).symm
  · simp

theorem gaussKernel_pairKernel (a b : C(Cfg, ℂ)) :
    gaussKernel (FiniteKernelTrace.pairedOuterKernel a b) = FiniteKernelTrace.pairedOuterKernel (gaussContinuous a) (gaussContinuous b) := by
  apply ContinuousMap.ext
  intro z
  rcases z with ⟨U, V⟩
  rw [gaussKernel_apply]
  change (∫ h : Gg × Gg, a (sliceGauge h.1 U) * star (b (sliceGauge h.2 V))
    ∂(Measure.prod νg νg)) = gaussContinuous a U * star (gaussContinuous b V)
  rw [integral_prod_mul (fun h : Gg => a (sliceGauge h U)) (fun h : Gg => star (b (sliceGauge h V))),
    gaussContinuous_apply, gaussContinuous_apply]
  simp only [Complex.star_def, integral_conj]

/-- The genuine spatial Wilson kernel before averaging the temporal
links. The boundary multipliers are the actual spatial half-actions. -/
def rawWilsonSlabKernel (β : ℝ) : C(Cfg × Cfg, ℂ) := by
  have hE : Continuous (fun z : Cfg × Cfg => wilsonKernelEnergy z.1 z.2) := by
    unfold wilsonKernelEnergy
    refine continuous_finsetSum _ fun e _ => continuous_const.sub ?_
    exact (continuous_sun_trace_re.comp (((continuous_apply e).comp continuous_fst).mul
      (((continuous_apply e).comp continuous_snd).inv))).div_const _
  exact ⟨fun z => (Real.exp (-β * wilsonKernelEnergy z.1 z.2) : ℂ) *
      (sliceWeight β z.1 * star (sliceWeight β z.2)),
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hE))).mul
      (((sliceWeight β).continuous.comp continuous_fst).mul
        (continuous_star.comp ((sliceWeight β).continuous.comp continuous_snd)))⟩

theorem rawWilsonSlabKernel_apply (β : ℝ) (U V : Cfg) :
    rawWilsonSlabKernel β (U, V) =
      (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) * (sliceWeight β U * star (sliceWeight β V)) :=
  rfl

theorem rawWilsonSlabKernel_gaugeBoth (β : ℝ) (g : Gg) (U V : Cfg) :
    rawWilsonSlabKernel β (sliceGauge g U, sliceGauge g V) = rawWilsonSlabKernel β (U, V) := by
  have hM (Z : Cfg) : sliceWeight β (sliceGauge g Z) = sliceWeight β Z := by
    rw [sliceWeight_apply, sliceWeight_apply, spatialActionOnSlice_sliceGauge]
  simp only [rawWilsonSlabKernel_apply, wilsonKernelEnergy_gaugeBoth, hM]

theorem rawWilsonSlabKernel_withLinks (β : ℝ) (U V : Cfg) (W : Gg) :
    rawWilsonSlabKernel β (U, sliceGauge W V) = (slabWilsonWeight β U V W : ℂ) := by
  rw [rawWilsonSlabKernel_apply, scalarWilsonKernel_eq_slab]

set_option maxHeartbeats 1000000 in
/-- The canonical raw kernel has an absolutely norm-summable expansion
using the same words as the Wilson transfer. -/
theorem rawWilsonSlabKernel_hasSum_square {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (I : Type) (a : I → ℝ) (b : I → C(Cfg, ℂ)), (∀ i, 0 ≤ a i) ∧
      Summable (fun i => a i * ‖b i‖ ^ 2) ∧
      HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (b i) (b i))
        (rawWilsonSlabKernel (S := S) (N := N) β) := by
  obtain ⟨I, a, b, ha, hb, _, hp⟩ := wilsonKernelSquareExpansion (E := SliceLink S) (N := N)
    hβ (sliceWeight (S := S) (N := N) β)
  let F (i : I) : C(Cfg × Cfg, ℂ) := (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (b i) (b i)
  have hBound (i : I) : ‖F i‖ ≤ a i * ‖b i‖ ^ 2 := by
    dsimp only [F]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i)]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    refine (ContinuousMap.norm_le _ (sq_nonneg _)).2 fun z => ?_
    change ‖b i z.1 * star (b i z.2)‖ ≤ ‖b i‖ ^ 2
    rw [norm_mul, norm_star, pow_two]
    exact mul_le_mul ((b i).norm_coe_le_norm z.1) ((b i).norm_coe_le_norm z.2)
      (norm_nonneg _) (norm_nonneg _)
  have hSum : Summable F := Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound hb)
  have hEq : (∑' i, F i) = rawWilsonSlabKernel β := by
    apply ContinuousMap.ext
    intro z
    have hz := (ContinuousMap.evalCLM ℂ z).hasSum hSum.hasSum
    rw [rawWilsonSlabKernel_apply]
    refine HasSum.unique ?_ (hp z.1 z.2)
    simpa only [Function.comp_apply, ContinuousMap.evalCLM_apply, F, smul_apply,
      FiniteKernelTrace.pairedOuterKernel, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul] using hz
  exact ⟨I, a, b, ha, hb, hEq ▸ hSum.hasSum⟩

/-- The inserted kernel is averaged at both endpoints on the physical
space. For simultaneous-invariant insertions this is exactly the original
temporal-link Haar integral, not a temporal gauge shortcut. -/
def projectedWilsonSlabKernel (β : ℝ) (Q : C(Cfg × Cfg, ℂ)) : C(Cfg × Cfg, ℂ) :=
  gaussKernel (Q * rawWilsonSlabKernel β)

theorem projectedWilsonSlabKernel_firstGauge (β : ℝ) (Q : C(Cfg × Cfg, ℂ)) (U V : Cfg) (g : Gg) :
    projectedWilsonSlabKernel β Q (sliceGauge g U, V) = projectedWilsonSlabKernel β Q (U, V) :=
  gaussKernel_firstGauge _ U V g

theorem projectedWilsonSlabKernel_eq_integral (β : ℝ) (Q : C(Cfg × Cfg, ℂ))
    (hQ : ∀ g U V, Q (sliceGauge g U, sliceGauge g V) = Q (U, V)) (U V : Cfg) :
    projectedWilsonSlabKernel β Q (U, V) =
      ∫ W : Gg, Q (U, sliceGauge W V) * (slabWilsonWeight β U V W : ℂ) ∂νg := by
  unfold projectedWilsonSlabKernel
  rw [gaussKernel_eq_temporal_integral]
  · simp only [ContinuousMap.mul_apply, rawWilsonSlabKernel_withLinks]
  · intro g U V
    simp only [ContinuousMap.mul_apply, hQ, rawWilsonSlabKernel_gaugeBoth]

/-- The continuous kernel to physical-operator map uses exactly the
orthogonal projection of the existing Gauss-fixed Haar-L² subspace. -/
@[no_expose] def physicalWilsonKernel :
    C(Cfg × Cfg, ℂ) →L[ℂ]
      (gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N)) := by
  let H := WilsonLinkL2 N (SliceLink S)
  let G := gaugeFixed (S := S) (N := N)
  let A : (H →L[ℂ] H) →L[ℂ] (G →L[ℂ] H) :=
    { toFun := fun f => f.comp G.subtypeL
      map_add' := fun f g => ContinuousLinearMap.ext fun x => rfl
      map_smul' := fun c f => ContinuousLinearMap.ext fun x => rfl
      cont := continuous_id.clm_comp_const G.subtypeL }
  let B : (G →L[ℂ] H) →L[ℂ] (G →L[ℂ] G) := ContinuousLinearMap.compL ℂ G H G G.orthogonalProjectionOnto
  exact (B.comp A).comp (ContinuousSlabIntegralKernel.kernelToL2 (sunProductHaar N (SliceLink S)))

theorem physicalWilsonKernel_toLp (K : C(Cfg × Cfg, ℂ))
    (hK : ∀ g U V, K (sliceGauge g U, V) = K (U, V))
    (f : gaugeFixed (S := S) (N := N)) :
    (physicalWilsonKernel K f).1 =
      sliceToLp (ContinuousSlabIntegralKernel.kernelToContinuous (sunProductHaar N (SliceLink S)) K f.1) := by
  let μ := sunProductHaar N (SliceLink S)
  let q := ContinuousSlabIntegralKernel.kernelToContinuous μ K f.1
  change gaussProjection (sliceToLp q) = sliceToLp q
  rw [gaussProjection_toLp]
  apply congrArg (sliceToLp (S := S) (N := N))
  apply ContinuousMap.ext
  intro U
  rw [gaussContinuous_apply]
  have hq (g : Gg) : q (sliceGauge g U) = q U := by
    dsimp only [q]
    simp only [ContinuousSlabIntegralKernel.kernelToContinuous_apply, hK]
  simp only [hq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private theorem compress_pairedRankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : Submodule ℂ H) [G.HasOrthogonalProjection] (u v : H) :
    G.orthogonalProjectionOnto.comp ((rankOne ℂ u v).comp G.subtypeL) =
      rankOne ℂ (G.orthogonalProjectionOnto u) (G.orthogonalProjectionOnto v) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, Submodule.subtypeL_apply, map_smul,
    G.inner_orthogonalProjectionOnto_eq_of_mem_right]

set_option maxHeartbeats 650000 in
theorem physicalWilsonKernel_pairedOuterKernel (φ ψ : C(Cfg, ℂ)) :
    physicalWilsonKernel (FiniteKernelTrace.pairedOuterKernel φ ψ) =
      rankOne ℂ (gaussHilbertFeature φ) (gaussHilbertFeature ψ) := by
  let G := gaugeFixed (S := S) (N := N)
  let μ := sunProductHaar N (SliceLink S)
  let comp (T : WilsonLinkL2 N (SliceLink S) →L[ℂ] WilsonLinkL2 N (SliceLink S)) :
      G →L[ℂ] G :=
    G.orthogonalProjectionOnto.comp (T.comp G.subtypeL)
  change comp (ContinuousSlabIntegralKernel.kernelToL2 μ (FiniteKernelTrace.pairedOuterKernel φ ψ)) = _
  exact (congrArg comp (ContinuousSlabIntegralKernel.kernelToL2_pairedKernel μ φ ψ)).trans
    (compress_pairedRankOne G (sliceToLp φ) (sliceToLp ψ))

/-- The physical transfer with a genuine continuous observable weight
in its original Wilson slab. -/
def insertedWilsonSlabTransfer (β : ℝ) (Q : C(Cfg × Cfg, ℂ)) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  physicalWilsonKernel (projectedWilsonSlabKernel β Q)

/-- A single separated observable weight on the raw pair of fields. -/
def separatedSlabObservable (f g : C(Cfg, ℂ)) : C(Cfg × Cfg, ℂ) :=
  f.comp ⟨Prod.fst, continuous_fst⟩ * g.comp ⟨Prod.snd, continuous_snd⟩

omit [∀ j, NeZero (S j)] in
theorem separatedSlabObservable_apply (f g : C(Cfg, ℂ)) (U V : Cfg) :
    separatedSlabObservable f g (U, V) = f U * g V :=
  rfl

private theorem gaussHilbertFeature_gaussContinuous (f : C(Cfg, ℂ)) :
    gaussHilbertFeature (gaussContinuous f) = gaussHilbertFeature f := by
  apply Subtype.ext
  rw [gaussHilbertFeature_apply, gaussHilbertFeature_apply]
  apply congrArg (sliceToLp (S := S) (N := N))
  apply ContinuousMap.ext
  intro U
  rw [gaussContinuous_apply]
  simp only [gaussContinuous_sliceGauge, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]

set_option maxHeartbeats 2400000 in
/-- A separated weight has joint continuous and physical paired rank-one
expansions, using the same projected left and right features. No
positivity of the inserted observable is required. -/
theorem insertedWilsonSlabTransfer_separatedExpansion {β : ℝ} (hβ : 0 ≤ β)
    (f g : C(Cfg, ℂ)) :
    ∃ (I : Type) (a : I → ℝ) (φ ψ : I → C(Cfg, ℂ))
      (u v : I → gaugeFixed (S := S) (N := N)),
      (∀ i, 0 ≤ a i) ∧
      Summable (fun i => a i * ‖u i‖ ^ 2) ∧ Summable (fun i => a i * ‖v i‖ ^ 2) ∧
      HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (φ i) (ψ i))
        (projectedWilsonSlabKernel β (separatedSlabObservable f g)) ∧
      HasSum (fun i => (a i : ℂ) • rankOne ℂ (u i) (v i))
        (insertedWilsonSlabTransfer β (separatedSlabObservable f g)) ∧
      (∀ i, (u i : WilsonLinkL2 N (SliceLink S)) = sliceToLp (φ i)) ∧
      (∀ i, (v i : WilsonLinkL2 N (SliceLink S)) = sliceToLp (ψ i)) := by
  obtain ⟨I, a, b, ha, hb, hRaw⟩ :=
    rawWilsonSlabKernel_hasSum_square (S := S) (N := N) hβ
  let φ := fun i => gaussContinuous (f * b i)
  let ψ := fun i => gaussContinuous (star g * b i)
  let u := fun i => gaussHilbertFeature (f * b i)
  let v := fun i => gaussHilbertFeature (star g * b i)
  let A : C(Cfg × Cfg, ℂ) →L[ℂ] C(Cfg × Cfg, ℂ) :=
    gaussKernel.comp (ContinuousLinearMap.mul ℂ C(Cfg × Cfg, ℂ) (separatedSlabObservable f g))
  have hTerm (i : I) :
      A ((a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (b i) (b i)) =
        (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (φ i) (ψ i) := by
    rw [map_smul]
    have hM : separatedSlabObservable f g * FiniteKernelTrace.pairedOuterKernel (b i) (b i) =
        FiniteKernelTrace.pairedOuterKernel (f * b i) (star g * b i) := by
      apply ContinuousMap.ext
      intro z
      change (f z.1 * g z.2) * (b i z.1 * star (b i z.2)) =
        (f z.1 * b i z.1) * star (star (g z.2) * b i z.2)
      rw [star_mul, star_star]
      ring
    change (a i : ℂ) •
      gaussKernel (separatedSlabObservable f g * FiniteKernelTrace.pairedOuterKernel (b i) (b i)) = _
    rw [hM, gaussKernel_pairKernel]
  have hK : HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (φ i) (ψ i))
      (projectedWilsonSlabKernel β (separatedSlabObservable f g)) := by
    change HasSum _ (A (rawWilsonSlabKernel β))
    simpa only [Function.comp_apply, hTerm] using A.hasSum hRaw
  let T' := physicalWilsonKernel (S := S) (N := N)
  have hP (i : I) :
      T' ((a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (φ i) (ψ i)) =
        (a i : ℂ) • rankOne ℂ (u i) (v i) := by
    calc
      _ = (a i : ℂ) • T' (FiniteKernelTrace.pairedOuterKernel (φ i) (ψ i)) := T'.map_smul _ _
      _ = (a i : ℂ) • rankOne ℂ (gaussHilbertFeature (φ i)) (gaussHilbertFeature (ψ i)) :=
        congrArg ((a i : ℂ) • ·) (physicalWilsonKernel_pairedOuterKernel (φ i) (ψ i))
      _ = _ := by simp only [φ, ψ, u, v, gaussHilbertFeature_gaussContinuous]
  have ht : HasSum (fun i => (a i : ℂ) • rankOne ℂ (u i) (v i))
      (insertedWilsonSlabTransfer β (separatedSlabObservable f g)) := by
    change HasSum _ (T' (projectedWilsonSlabKernel β (separatedSlabObservable f g)))
    simpa only [Function.comp_apply, hP] using T'.hasSum hK
  have hWeight (m : C(Cfg, ℂ)) : Summable (fun i => a i * ‖m * b i‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (sq_nonneg _)) ?_
      (hb.mul_left (‖m‖ ^ 2))
    intro i
    calc
      _ ≤ a i * (‖m‖ * ‖b i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) _) (ha i)
      _ = _ := by ring
  exact ⟨I, a, φ, ψ, u, v, ha,
    summable_gaussHilbertFeature a (fun i => f * b i) ha (hWeight f),
    summable_gaussHilbertFeature a (fun i => star g * b i) ha (hWeight (star g)), hK, ht,
    fun i => gaussHilbertFeature_apply (f * b i), fun i => gaussHilbertFeature_apply (star g * b i)⟩

/-- A finite sum of separated two-slice weights. The condition includes
the actual time-like Wilson plaquettes and their finite products. -/
def IsSeparatedSlabObservable (Q : C(Cfg × Cfg, ℂ)) : Prop :=
  ∃ (m : ℕ) (p q : Fin m → C(Cfg, ℂ)), Q = ∑ i, separatedSlabObservable (p i) (q i)

/-- The ordered product of the full one-step observation transfers,
including the Wilson action in every step. -/
def orderedWilsonSlabTransfer {r : ℕ} [NeZero r] (β : ℝ)
    (Q : ZMod r → C(Cfg × Cfg, ℂ)) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (List.ofFn fun t : Fin r => insertedWilsonSlabTransfer β (Q (ZMod.finEquiv r t))).prod

set_option maxHeartbeats 2600000 in
/-- The Hilbert trace of ordered observation transfers equals the closed
periodic path of their actual temporal-link integrals. On a one-slice
torus the separated closing expansion is still nuclear. -/
theorem orderedWilsonSlabTransfer_hasSum_periodicKernel {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (Q : ZMod (n + 1) → C(Cfg × Cfg, ℂ))
    (hDiag : ∀ t (g : Gg) U V, Q t (sliceGauge g U, sliceGauge g V) = Q t (U, V))
    (hSep : IsSeparatedSlabObservable (Q (ZMod.finEquiv (n + 1) (Fin.last n))))
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, orderedWilsonSlabTransfer β Q (e j)⟫_ℂ)
      (∫ V : ZMod (n + 1) → Cfg, ∏ t : ZMod (n + 1),
        (∫ W : Gg, Q t (V t, sliceGauge W (V (t + 1))) *
          (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂νg)
        ∂(Measure.pi fun _ : ZMod (n + 1) => sunProductHaar N (SliceLink S))) := by
  let X := Cfg
  let μ := sunProductHaar N (SliceLink S)
  let G := gaugeFixed (S := S) (N := N)
  let r := ZMod.finEquiv (n + 1)
  let tlast := r (Fin.last n)
  let K (t : ZMod (n + 1)) : C(X × X, ℂ) := projectedWilsonSlabKernel β (Q t)
  let O (i : Fin n) : G →L[ℂ] G := insertedWilsonSlabTransfer β (Q (r i.castSucc))
  let B : G →L[ℂ] G := (List.ofFn O).prod
  let A (i : Fin n) (f : C(X, ℂ)) : C(X, ℂ) :=
    ContinuousSlabIntegralKernel.kernelToContinuous μ (K (r i.castSucc)) (sliceToLp f)
  have hA (i : Fin n) (f : C(X, ℂ)) (x : X) :
      A i f x = ∫ y, K (r i.castSucc) (x, y) * f y ∂μ := by
    change ContinuousSlabIntegralKernel.kernelToContinuous μ (K (r i.castSucc)) (sliceToLp f) x = _
    rw [ContinuousSlabIntegralKernel.kernelToContinuous_apply]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) f] with y hy
    rw [hy]
  have hO (i : Fin n) (f : G) (q : C(X, ℂ)) (hf : f.1 = sliceToLp q) :
      (O i f).1 = sliceToLp (A i q) := by
    change (physicalWilsonKernel (K (r i.castSucc)) f).1 = _
    rw [physicalWilsonKernel_toLp _ (fun g U V => projectedWilsonSlabKernel_firstGauge β (Q _) U V g), hf]
  obtain ⟨m, f, g, hq⟩ := hSep
  let R (a : Fin m) : C(X × X, ℂ) := separatedSlabObservable (f a) (g a)
  let Ks (a : Fin m) : C(X × X, ℂ) := projectedWilsonSlabKernel β (R a)
  let Os (a : Fin m) : G →L[ℂ] G := insertedWilsonSlabTransfer β (R a)
  have hQ : Q tlast = ∑ a : Fin m, R a := hq
  have hKs : K tlast = ∑ a : Fin m, Ks a := by
    simp only [K, Ks, projectedWilsonSlabKernel]
    rw [hQ, Finset.sum_mul, map_sum]
  have hOs : insertedWilsonSlabTransfer β (Q tlast) = ∑ a : Fin m, Os a := by
    change physicalWilsonKernel (K tlast) = ∑ a, physicalWilsonKernel (Ks a)
    rw [← map_sum, ← hKs]
  have hEach (a : Fin m) :
      HasSum (fun j => ⟪e j, B (Os a (e j))⟫_ℂ)
        (∫ z : Fin (n + 1) → X, (∏ i : Fin n, K (r i.castSucc) (z i.castSucc, z i.succ)) *
          Ks a (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) := by
    obtain ⟨I, c, φ, ψ, u, v, hc, hu, hv, hsK, hsT, hU, hV⟩ :=
      insertedWilsonSlabTransfer_separatedExpansion (S := S) (N := N) hβ (f a) (g a)
    have hPair (i : I) : ⟪v i, B (u i)⟫_ℂ =
        ∫ x, star (ψ i x) * ((List.ofFn A).foldr (fun C q => C q) (φ i)) x ∂μ := by
      have hB :
          (B (u i)).1 = sliceToLp ((List.ofFn A).foldr (fun C q => C q) (φ i)) :=
        orderedProduct_toLp O A hO (u i) (φ i) (hU i)
      rw [G.coe_inner, hV i, hB, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) (ψ i),
        ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ)
          ((List.ofFn A).foldr (fun C q => C q) (φ i))] with x hx hy
      rw [hx, hy, RCLike.inner_apply]
      exact mul_comm _ _
    have h := FiniteKernelTrace.closedPath_hasSum_diagonal_of_pairedSteps μ
      (fun i => K (r i.castSucc)) A hA 1 (Ks a) c φ ψ u v hc hu hv hsK (Os a) B hsT
      (by intro i; simpa only [one_mul] using hPair i) e
    simpa only [ContinuousMap.one_apply, mul_one] using h
  let P (z : Fin (n + 1) → X) := ∏ i : Fin n, K (r i.castSucc) (z i.castSucc, z i.succ)
  let F (a : Fin m) (z : Fin (n + 1) → X) := P z * Ks a (z (Fin.last n), z 0)
  let μV := Measure.pi fun _ : Fin (n + 1) => μ
  have hSum (s : Finset (Fin m)) :
      HasSum (fun j => ∑ a ∈ s, ⟪e j, B (Os a (e j))⟫_ℂ)
        (∑ a ∈ s, ∫ z, F a z ∂μV) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasSum_zero : HasSum (fun _ : J => (0 : ℂ)) 0)
    | insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using (hEach a).add ih
  have hOrd : orderedWilsonSlabTransfer β Q = B * insertedWilsonSlabTransfer β (Q tlast) := by
    simp only [orderedWilsonSlabTransfer, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, B, O, tlast, r]
  have hDiagSum (j : J) : ⟪e j, orderedWilsonSlabTransfer β Q (e j)⟫_ℂ =
      ∑ a : Fin m, ⟪e j, B (Os a (e j))⟫_ℂ := by
    rw [hOrd, hOs]
    simp only [mul_apply_eq_comp, sum_apply, map_sum, inner_sum]
  have hInt (a : Fin m) : Integrable (F a) μV := by
    have hp : Continuous P := continuous_finsetProd _ fun i _ =>
      (K (r i.castSucc)).continuous.comp ((continuous_apply _).prodMk (continuous_apply _))
    exact (hp.mul ((Ks a).continuous.comp ((continuous_apply _).prodMk (continuous_apply _)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFin : (∑ a : Fin m, ∫ z, F a z ∂μV) =
      ∫ z, P z * K tlast (z (Fin.last n), z 0) ∂μV := by
    rw [← integral_finsetSum (Finset.univ : Finset (Fin m)) (fun a _ => hInt a)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => ?_
    change (∑ i : Fin m, P z * Ks i (z (Fin.last n), z 0)) = P z * K tlast (z (Fin.last n), z 0)
    rw [hKs, ContinuousMap.sum_apply, Finset.mul_sum]
  have hCycle :
      (∫ z, P z * K tlast (z (Fin.last n), z 0) ∂μV) =
        ∫ z : ZMod (n + 1) → X, ∏ t : ZMod (n + 1), K t (z t, z (t + 1))
          ∂(Measure.pi fun _ => μ) :=
    (FiniteKernelTrace.integral_zmod_closedPath_family μ n (fun t => ⇑(K t))).symm
  rw [show (fun j => ⟪e j, orderedWilsonSlabTransfer β Q (e j)⟫_ℂ) =
    (fun j => ∑ a : Fin m, ⟪e j, B (Os a (e j))⟫_ℂ) from funext hDiagSum]
  have hResult : HasSum (fun j => ∑ a : Fin m, ⟪e j, B (Os a (e j))⟫_ℂ)
      (∫ z : ZMod (n + 1) → X, ∏ t : ZMod (n + 1), K t (z t, z (t + 1)) ∂(Measure.pi fun _ => μ)) :=
    (hFin.trans hCycle) ▸ hSum Finset.univ
  have hKernel (t : ZMod (n + 1)) (U V : X) :
      K t (U, V) =
        ∫ W : Gg, Q t (U, sliceGauge W V) * (slabWilsonWeight β U V W : ℂ) ∂νg :=
    projectedWilsonSlabKernel_eq_integral β (Q t) (hDiag t) U V
  simpa only [hKernel] using hResult

/-- An observable depending only on the starting spatial slice gives
exactly the previously constructed physical multiplier followed by the
Wilson transfer, rather than a second representation of that operator. -/
theorem insertedWilsonSlabTransfer_eq_spatial {β : ℝ} (hβ : 0 ≤ β) (F : C(Cfg, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) :
    insertedWilsonSlabTransfer β (separatedSlabObservable F 1) =
      physicalSliceMultiplier F hF * spatialPhysicalWilsonTransfer β := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  let μ := sunProductHaar N (SliceLink S)
  let Q := separatedSlabObservable F 1
  let K := projectedWilsonSlabKernel β Q
  let q := gaussContinuous (wilsonTransferContinuous β (sliceWeight β) f.1)
  have hDiag (g : Gg) (U V : Cfg) :
      Q (sliceGauge g U, sliceGauge g V) = Q (U, V) := by
    simp only [Q, separatedSlabObservable_apply, ContinuousMap.one_apply, mul_one, hF]
  have hK (U V : Cfg) :
      K (U, V) = F U * ∫ W : Gg, (slabWilsonWeight β U V W : ℂ) ∂νg := by
    change projectedWilsonSlabKernel β Q (U, V) = _
    rw [projectedWilsonSlabKernel_eq_integral β Q hDiag]
    simp only [Q, separatedSlabObservable_apply, ContinuousMap.one_apply, mul_one, integral_const_mul]
  have hl := physicalWilsonKernel_toLp K (fun g U V => projectedWilsonSlabKernel_firstGauge β Q U V g) f
  have hr := physicalSliceMultiplier_toLp F q hF (spatialPhysicalWilsonTransfer β f)
    (coe_spatialPhysicalWilsonTransfer β f)
  change (physicalWilsonKernel K f).1 =
    (physicalSliceMultiplier F hF (spatialPhysicalWilsonTransfer β f)).1
  rw [hl, hr]
  apply congrArg (sliceToLp (S := S) (N := N))
  apply ContinuousMap.ext
  intro U
  change ContinuousSlabIntegralKernel.kernelToContinuous μ K f.1 U = (F * q) U
  rw [ContinuousSlabIntegralKernel.kernelToContinuous_apply, ContinuousMap.mul_apply]
  change _ = F U * gaussContinuous (wilsonTransferContinuous β (sliceWeight β) f.1) U
  rw [gaussContinuous_wilsonTransfer_integral hβ, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun V => by simp only [hK, mul_assoc]

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
