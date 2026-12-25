module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFiniteSpatialVacuum
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# The normalized marked Wilson slab law at fixed spatial volume
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

noncomputable section

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
local notation "Cfg" => SliceSpace S N
local notation "Gg" => SliceGaugeGroup (S := S) (N := N)
local notation "μs" => sunProductHaar N (SliceLink S)
local notation "νg" => vertexHaar S N
local notation "H" => (gaugeFixed (S := S) (N := N))
local notation "A" => spatialPhysicalWilsonTransfer (S := S) (N := N)

private theorem wilsonKernelEnergy_swap (U V : Cfg) :
    wilsonKernelEnergy U V = wilsonKernelEnergy V U := by
  unfold wilsonKernelEnergy
  apply Finset.sum_congr rfl
  intro e _
  have h := re_trace_sun_inv (U e * (V e)⁻¹)
  rw [mul_inv_rev, inv_inv] at h
  rw [h]

private theorem rawWilsonSlabKernel_swap (β : ℝ) (U V : Cfg) :
    rawWilsonSlabKernel β (U,V) = rawWilsonSlabKernel β (V,U) := by
  rw [rawWilsonSlabKernel_apply, rawWilsonSlabKernel_apply, wilsonKernelEnergy_swap U V]
  simp only [sliceWeight_apply, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Reversing a slab exchanges its spatial ends and inverts the actual
temporal vertex links. This is an equality before any Haar averaging. -/
theorem reverse_WilsonSlab (β : ℝ) (U V : Cfg) (W : Gg) :
    slabWilsonWeight β U V W = slabWilsonWeight β V U W⁻¹ := by
  apply Complex.ofReal_inj.mp
  rw [← rawWilsonSlabKernel_withLinks, ← rawWilsonSlabKernel_withLinks]
  have h : sliceGauge W⁻¹ (sliceGauge W V) = V := by
    rw [← sliceGauge_mul, inv_mul_cancel]
    exact sliceGauge_one V
  calc
    _ = rawWilsonSlabKernel β (sliceGauge W V,U) := rawWilsonSlabKernel_swap β U (sliceGauge W V)
    _ = rawWilsonSlabKernel β (sliceGauge W⁻¹ (sliceGauge W V),sliceGauge W⁻¹ U) :=
      (rawWilsonSlabKernel_gaugeBoth β W⁻¹ (sliceGauge W V) U).symm
    _ = _ := by rw [h]

private theorem vertexHaar_measurePreserving_inverse :
    MeasurePreserving (MeasurableEquiv.inv Gg) νg νg := by
  change MeasurePreserving (fun (g : Gg) i => (g i)⁻¹) νg νg
  refine measurePreserving_pi
    (μ := fun _ : Site4D (sliceLengths S) => sunHaar N)
    (ν := fun _ : Site4D (sliceLengths S) => sunHaar N)
    (f := fun (_ : Site4D (sliceLengths S)) (g : SUN N) => g⁻¹) fun _ => ?_
  exact Measure.measurePreserving_inv (sunHaar N)

theorem vacuumKernel_swap (β : ℝ) (U V : Cfg) :
    vacuumKernel β (U,V) = vacuumKernel β (V,U) := by
  rw [vacuumKernel_eq_ofReal_slab, vacuumKernel_eq_ofReal_slab]
  apply congrArg Complex.ofReal
  calc
    _ = ∫ W : Gg, slabWilsonWeight β V U W⁻¹ ∂νg :=
      integral_congr_ae (Filter.Eventually.of_forall fun W => reverse_WilsonSlab β U V W)
    _ = _ := vertexHaar_measurePreserving_inverse.integral_comp' (slabWilsonWeight β V U)

/-- Joint continuity of the original, unaveraged marked Wilson slab weight. -/
theorem continuous_unaveragedSlab (β : ℝ) :
    Continuous (fun z : Cfg × (Cfg × Gg) => slabWilsonWeight β z.1 z.2.1 z.2.2) := by
  have hpair : Continuous (fun z : Cfg × (Cfg × Gg) => (z.1, sliceGauge z.2.2 z.2.1)) :=
    continuous_fst.prodMk ((continuous_sliceGauge_pair (S := S) (N := N)).comp
      (continuous_snd.snd.prodMk continuous_snd.fst))
  have h := Complex.continuous_re.comp ((rawWilsonSlabKernel β).continuous.comp hpair)
  simpa only [Function.comp_def, rawWilsonSlabKernel_withLinks, Complex.ofReal_re] using h

/-- The real integral equation of the strictly positive physical Wilson ground state. -/
theorem real_ground_vacuumKernel {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ))
    (hRep : ω.1 = sliceToLp (realSlice r)) (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (U : Cfg) : (∫ V, (vacuumKernel β (U,V)).re * r V ∂μs) = ‖A β‖ * r U := by
  have hT : transferRepresentative β (sliceToLp (realSlice r)) = (‖A β‖ : ℂ) • realSlice r := by
    apply ContinuousMap.toLp_injective μs (p := (2 : ℝ≥0∞)) (𝕜 := ℂ)
    change sliceToLp (transferRepresentative β (sliceToLp (realSlice r))) =
      sliceToLp ((‖A β‖ : ℂ) • realSlice r)
    rw [← hRep, ← transferRepresentative_toLp, hω, map_smul]
    exact congrArg (fun q => (‖A β‖ : ℂ) • q) hRep
  apply Complex.ofReal_injective
  rw [← transferRepresentative_apply_real hβ r U, hT, ContinuousMap.smul_apply,
    realSlice_apply, Complex.ofReal_mul]
  rfl

/-- The normalized original slab density for the outgoing spatial
configuration and its temporal vertex links. -/
def vacuumSlabDensity (β top : ℝ) (r : C(Cfg, ℝ)) (U : Cfg) (z : Cfg × Gg) : ℝ :=
  slabWilsonWeight β U z.1 z.2 * r z.1 / (top * r U)

/-- The real vacuum slab density is jointly continuous in the current slice
and next slice-mark pair. -/
theorem continuous_vacuumSlabDensity (β top : ℝ) (r : C(Cfg, ℝ))
    (htop : 0 < top) (hr : ∀ U, 0 < r U) :
    Continuous (fun p : Cfg × (Cfg × Gg) => vacuumSlabDensity β top r p.1 p.2) :=
  ((continuous_unaveragedSlab β).mul (r.continuous.comp continuous_snd.fst)).div
    (continuous_const.mul (r.continuous.comp continuous_fst))
    (fun p => (mul_pos htop (hr p.1)).ne')

/-- Keeping the original Haar link and spatial measures, integrate the next vacuum factor. -/
theorem integral_originalSlab_mul_ground (β : ℝ) (r : C(Cfg, ℝ)) (U : Cfg) :
    (∫ z : Cfg × Gg, slabWilsonWeight β U z.1 z.2 * r z.1 ∂(Measure.prod μs νg)) =
    ∫ V, (vacuumKernel β (U,V)).re * r V ∂μs := by
  have hC : Continuous (fun z : Cfg × Gg => slabWilsonWeight β U z.1 z.2 * r z.1) :=
    ((continuous_unaveragedSlab β).comp (continuous_const.prodMk continuous_id)).mul
      (r.continuous.comp continuous_fst)
  rw [integral_prod _ (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun V => by
    change (∫ W : Gg, slabWilsonWeight β U V W * r V ∂νg) =
      (vacuumKernel β (U,V)).re * r V
    rw [integral_mul_const, vacuumKernel_eq_ofReal_slab, Complex.ofReal_re]

/-- The original temporal-link Haar distribution tilted by the physical
vacuum density is a genuine Markov kernel on the fixed spatial torus. -/
def vacuumSlabKernel (β top : ℝ) (r : C(Cfg, ℝ)) : Kernel Cfg (Cfg × Gg) :=
  (Kernel.const Cfg (Measure.prod μs νg)).withDensity fun U z => ENNReal.ofReal (vacuumSlabDensity β top r U z)

/-- Explicit density characterization of the one-slab Markov kernel at
every starting spatial slice. -/
theorem vacuumSlabKernel_apply (β top : ℝ) (r : C(Cfg, ℝ))
    (htop : 0 < top) (hr : ∀ U, 0 < r U) (U : Cfg) :
    vacuumSlabKernel β top r U =
      (Measure.prod μs νg).withDensity (fun z => ENNReal.ofReal (vacuumSlabDensity β top r U z)) := by
  have hMeas : Measurable (Function.uncurry (fun U z =>
      ENNReal.ofReal (vacuumSlabDensity β top r U z))) :=
    (ENNReal.continuous_ofReal.comp (continuous_vacuumSlabDensity β top r htop hr)).measurable
  unfold vacuumSlabKernel
  rw [ProbabilityTheory.Kernel.withDensity_apply _ hMeas, ProbabilityTheory.Kernel.const_apply]

private theorem normalized_density_isMarkovKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    (d : X → Y → ℝ) (hd : Measurable (Function.uncurry d))
    (hI : ∀ x, Integrable (d x) ρ) (hPos : ∀ x y, 0 ≤ d x y)
    (hMass : ∀ x, (∫ y, d x y ∂ρ) = 1) :
    IsMarkovKernel ((Kernel.const X ρ).withDensity fun x y => ENNReal.ofReal (d x y)) := by
  have hMeas : Measurable (Function.uncurry (fun x y => ENNReal.ofReal (d x y))) :=
    ENNReal.measurable_ofReal.comp hd
  refine ⟨fun x => ⟨?_⟩⟩
  rw [Kernel.withDensity_apply' _ hMeas, Measure.restrict_univ, Kernel.const_apply,
    ← ofReal_integral_eq_lintegral_ofReal (hI x) (Filter.Eventually.of_forall (hPos x)),
    hMass x, ENNReal.ofReal_one]

set_option maxHeartbeats 950000 in
theorem vacuumSlabKernel_isMarkov {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hω : A β ω = (‖A β‖ : ℂ) • ω) :
    IsMarkovKernel (vacuumSlabKernel β ‖A β‖ r) := by
  have ht : 0 < ‖A β‖ := (norm_pos_iff (a := (A β : H →L[ℂ] H))).mpr
    (spatialPhysicalWilsonTransfer_ne_zero (S := S) (N := N) hβ)
  have hC := continuous_vacuumSlabDensity β ‖A β‖ r ht hr
  have hI (U : Cfg) : Integrable (vacuumSlabDensity β ‖A β‖ r U) (Measure.prod μs νg) :=
    (hC.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPos (U : Cfg) (V : Cfg × Gg) : 0 ≤ vacuumSlabDensity β ‖A β‖ r U V :=
    div_nonneg (mul_nonneg (slabWilsonWeight_pos β U V.1 V.2).le (hr V.1).le) (mul_pos ht (hr U)).le
  have hMass (U : Cfg) : (∫ z, vacuumSlabDensity β ‖A β‖ r U z ∂(Measure.prod μs νg)) = 1 := by
    simp only [vacuumSlabDensity, div_eq_mul_inv]
    rw [integral_mul_const, integral_originalSlab_mul_ground, real_ground_vacuumKernel hβ ω r hRep hω U,
      mul_inv_cancel₀ (mul_pos ht (hr U)).ne']
  exact normalized_density_isMarkovKernel (Measure.prod μs νg) _ hC.measurable hI hPos hMass

/-- The spatial vacuum law is the square of the real continuous
vacuum representative against the original spatial Haar probability. -/
def vacuumSpatialMeasure (r : C(Cfg, ℝ)) : Measure Cfg :=
  Measure.withDensity μs fun U => ENNReal.ofReal (r U ^ 2)

theorem vacuumSpatialMeasure_isProbability (ω : H) (r : C(Cfg, ℝ))
    (hr : ∀ U, 0 < r U) (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1) :
    IsProbabilityMeasure (vacuumSpatialMeasure r) := by
  have hi : (((∫ U, r U ^ 2 ∂μs : ℝ)) : ℂ) = ⟪ω,ω⟫_ℂ := by
    change _ = ⟪ω.1,ω.1⟫_ℂ
    rw [hRep, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μs (𝕜 := ℂ) (realSlice r)] with U hU
    change ((r U ^ 2 : ℝ) : ℂ) = ⟪(sliceToLp (realSlice r)) U,(sliceToLp (realSlice r)) U⟫_ℂ
    rw [hU, realSlice_apply, Complex.ofReal_pow, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      Complex.norm_real, Real.norm_of_nonneg (hr U).le]
    rfl
  have hSelf : ⟪ω,ω⟫_ℂ = 1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ω).trans (by
    rw [hNorm]; norm_num)
  have hMass : (∫ U, r U ^ 2 ∂μs) = 1 :=
    Complex.ofReal_injective (hi.trans (hSelf.trans Complex.ofReal_one.symm))
  have hC := r.continuous.pow 2
  have hI : Integrable (fun U => r U ^ 2) μs :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  unfold vacuumSpatialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun U => sq_nonneg (r U)),
    hMass, ENNReal.ofReal_one]

local notation "Triple" => (Cfg × (Cfg × Gg))
local notation "ρref" => (Measure.prod μs (Measure.prod μs νg))

def reverseWilsonEdge : Triple ≃ᵐ Triple :=
  let P : (Cfg × Cfg) × Gg ≃ᵐ Triple := MeasurableEquiv.prodAssoc
  let Sx : Cfg × Cfg ≃ᵐ Cfg × Cfg := MeasurableEquiv.prodComm
  P.symm.trans ((Sx.prodCongr (MeasurableEquiv.inv Gg)).trans P)

omit [∀ j, NeZero (S j)] in
theorem reverseWilsonEdge_apply (z : Triple) :
    reverseWilsonEdge z = (z.2.1,(z.1,z.2.2⁻¹)) := rfl

private theorem reverseWilsonEdge_measurePreserving :
    MeasurePreserving (reverseWilsonEdge (S := S) (N := N)) ρref ρref :=
  let h := measurePreserving_prodAssoc μs μs νg
  have hS : MeasurePreserving (MeasurableEquiv.prodComm : Cfg × Cfg ≃ᵐ Cfg × Cfg)
      (Measure.prod μs μs) (Measure.prod μs μs) := Measure.measurePreserving_swap
  h.symm.trans ((hS.prod vertexHaar_measurePreserving_inverse).trans h)

/-- The one-edge joint law with the spatial vacuum law as input. -/
def vacuumWilsonEdgeLaw (β top : ℝ) (r : C(Cfg, ℝ)) : Measure Triple :=
  (vacuumSpatialMeasure r).compProd (vacuumSlabKernel β top r)

/-- Explicit Haar-density characterization of the stationary one-edge Wilson law. -/
theorem vacuumWilsonEdgeLaw_density {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U) (hRep : ω.1 = sliceToLp (realSlice r))
    (hω : A β ω = (‖A β‖ : ℂ) • ω) :
    vacuumWilsonEdgeLaw β ‖A β‖ r = Measure.withDensity ρref (fun z =>
      ENNReal.ofReal (r z.1 * r z.2.1 * slabWilsonWeight β z.1 z.2.1 z.2.2 / ‖A β‖)) := by
  have ht : 0 < ‖A β‖ := (norm_pos_iff (a := (A β : H →L[ℂ] H))).mpr
    (spatialPhysicalWilsonTransfer_ne_zero (S := S) (N := N) hβ)
  have hC := continuous_vacuumSlabDensity β ‖A β‖ r ht hr
  have hMeas : Measurable (Function.uncurry (fun U z => ENNReal.ofReal
      (vacuumSlabDensity β ‖A β‖ r U z))) := (ENNReal.continuous_ofReal.comp hC).measurable
  have hF : Measurable (fun (U : Cfg) => ENNReal.ofReal (r U ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (r.continuous.pow 2)).measurable
  let _ : IsMarkovKernel (vacuumSlabKernel β ‖A β‖ r) := vacuumSlabKernel_isMarkov hβ ω r hr hRep hω
  have : IsSFiniteKernel ((Kernel.const Cfg (Measure.prod μs νg)).withDensity
      (fun U z => ENNReal.ofReal (vacuumSlabDensity β ‖A β‖ r U z))) := by
    change IsSFiniteKernel (vacuumSlabKernel β ‖A β‖ r)
    infer_instance
  unfold vacuumWilsonEdgeLaw vacuumSpatialMeasure vacuumSlabKernel
  rw [Measure.withDensity_compProd_withDensity hF hMeas, Measure.compProd_const]
  congr 1
  funext z
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  unfold vacuumSlabDensity
  field_simp [(hr z.1).ne', ht.ne']

/-- Detailed balance of the actual stationary slab measure, including
reversal of the original temporal gauge links. -/
theorem vacuumWilsonEdgeLaw_reversible {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U) (hRep : ω.1 = sliceToLp (realSlice r))
    (hω : A β ω = (‖A β‖ : ℂ) • ω) :
    MeasurePreserving (reverseWilsonEdge (S := S) (N := N))
      (vacuumWilsonEdgeLaw β ‖A β‖ r) (vacuumWilsonEdgeLaw β ‖A β‖ r) := by
  rw [vacuumWilsonEdgeLaw_density hβ ω r hr hRep hω]
  let d : Triple → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (r z.1 * r z.2.1 * slabWilsonWeight β z.1 z.2.1 z.2.2 / ‖A β‖)
  have hd : Measurable d :=
    (ENNReal.continuous_ofReal.comp
      ((((r.continuous.comp continuous_fst).mul (r.continuous.comp continuous_snd.fst)).mul
        (continuous_unaveragedSlab β)).div_const _)).measurable
  have hInv : d ∘ reverseWilsonEdge (S := S) (N := N) = d := by
    funext z
    change ENNReal.ofReal (r z.2.1 * r z.1 * slabWilsonWeight β z.2.1 z.1 z.2.2⁻¹ / ‖A β‖) = _
    congr 1
    rw [← reverse_WilsonSlab β z.1 z.2.1 z.2.2, mul_comm (r z.2.1) (r z.1)]
  simpa only [hInv] using
    measurePreserving_withDensity_pullback (reverseWilsonEdge_measurePreserving (S := S) (N := N)) hd

/-- In the reversible joint law, the outgoing spatial field has exactly
the original vacuum marginal. -/
theorem vacuumWilsonEdgeLaw_outgoing {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U) (hRep : ω.1 = sliceToLp (realSlice r))
    (hNorm : ‖ω‖ = 1) (hω : A β ω = (‖A β‖ : ℂ) • ω) :
    Measure.map (fun p : Triple => p.2.1) (vacuumWilsonEdgeLaw β ‖A β‖ r) =
      vacuumSpatialMeasure r := by
  let _ : IsMarkovKernel (vacuumSlabKernel β ‖A β‖ r) := vacuumSlabKernel_isMarkov hβ ω r hr hRep hω
  let _ : IsProbabilityMeasure (vacuumSpatialMeasure r) := vacuumSpatialMeasure_isProbability ω r hr hRep hNorm
  have hFirst : Measure.map Prod.fst (vacuumWilsonEdgeLaw β ‖A β‖ r) = vacuumSpatialMeasure r :=
    Measure.fst_compProd _ _
  have hRev := vacuumWilsonEdgeLaw_reversible hβ ω r hr hRep hω
  calc
    _ = Measure.map Prod.fst (Measure.map reverseWilsonEdge (vacuumWilsonEdgeLaw β ‖A β‖ r)) := by
      rw [Measure.map_map measurable_fst (reverseWilsonEdge (S := S) (N := N)).measurable]
      congr 1
    _ = _ := by rw [hRev.map_eq, hFirst]

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
