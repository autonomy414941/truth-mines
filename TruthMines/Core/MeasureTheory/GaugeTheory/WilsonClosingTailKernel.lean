module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabMarkov

/-!
# Uniform Wilson kernels for the unobserved closing steps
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

private theorem vacuumKernel_firstGauge (β : ℝ) (U V : Cfg) (g : Gg) :
    vacuumKernel β (sliceGauge g U,V) = vacuumKernel β (U,V) :=
  projectedWilsonSlabKernel_firstGauge β 1 U V g

private theorem vacuumKernel_secondGauge (β : ℝ) (U V : Cfg) (g : Gg) :
    vacuumKernel β (U,sliceGauge g V) = vacuumKernel β (U,V) := by
  calc
    _ = vacuumKernel β (sliceGauge g V,U) := vacuumKernel_swap β _ _
    _ = vacuumKernel β (V,U) := vacuumKernel_firstGauge β V U g
    _ = _ := vacuumKernel_swap β _ _

private def vacuumContinuousRow (β : ℝ) (U : Cfg) : C(Cfg, ℂ) :=
  ⟨fun V => vacuumKernel β (U,V), (vacuumKernel β).continuous.comp
    (continuous_const.prodMk continuous_id)⟩

/-- The Wilson kernel row as a Gauss-fixed square-integrable vector. -/
@[no_expose] def vacuumRowVector (β : ℝ) (U : Cfg) : H :=
  ⟨sliceToLp (vacuumContinuousRow β U),
    sliceToLp_mem_gaugeFixed_of_invariant _ fun g V => vacuumKernel_secondGauge β U V g⟩

private theorem continuous_vacuumRowVector (β : ℝ) :
    Continuous (vacuumRowVector (S := S) (N := N) β) := by
  have hc : Continuous (vacuumContinuousRow (S := S) (N := N) β) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (vacuumKernel β).continuous
  exact ((sliceToLp (S := S) (N := N)).continuous.comp hc).subtype_mk _

private theorem norm_vacuumRowVector_le (β : ℝ) (U : Cfg) :
    ‖vacuumRowVector β U‖ ≤ ‖sliceToLp (S := S) (N := N)‖ *
      ‖vacuumKernel (S := S) (N := N) β‖ := by
  have h : ‖vacuumContinuousRow β U‖ ≤ ‖vacuumKernel β‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg (vacuumKernel β))).2 fun V =>
      (vacuumKernel β).norm_coe_le_norm (U,V)
  exact (sliceToLp.le_opNorm (vacuumContinuousRow β U)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg (sliceToLp (S := S) (N := N))))

/-- Encode a bounded physical operator by its matrix coefficients on the
continuous Wilson kernel rows, with output in the uniform kernel norm. -/
@[no_expose] def vacuumOperatorKernel (β : ℝ) :
    (H →L[ℂ] H) →L[ℂ] C(Cfg × Cfg, ℂ) := by
  let row := vacuumRowVector (S := S) (N := N) β
  let c := ‖sliceToLp (S := S) (N := N)‖ * ‖vacuumKernel (S := S) (N := N) β‖
  let K (B : H →L[ℂ] H) : C(Cfg × Cfg, ℂ) :=
    ⟨fun z => ⟪row z.1,B (row z.2)⟫_ℂ,
      (continuous_vacuumRowVector β).comp continuous_fst |>.inner
        (B.continuous.comp ((continuous_vacuumRowVector β).comp continuous_snd))⟩
  let L : (H →L[ℂ] H) →ₗ[ℂ] C(Cfg × Cfg, ℂ) :=
    { toFun := K
      map_add' B D := by
        apply ContinuousMap.ext
        intro z
        change ⟪row z.1, B (row z.2) + D (row z.2)⟫_ℂ =
          ⟪row z.1,B (row z.2)⟫_ℂ + ⟪row z.1,D (row z.2)⟫_ℂ
        exact inner_add_right (row z.1) (B (row z.2)) (D (row z.2))
      map_smul' a B := by
        apply ContinuousMap.ext
        intro z
        change ⟪row z.1, a • B (row z.2)⟫_ℂ = a * ⟪row z.1,B (row z.2)⟫_ℂ
        exact inner_smul_right (𝕜 := ℂ) (row z.1) (B (row z.2)) a }
  refine LinearMap.mkContinuous (E := (H →L[ℂ] H)) (F := C(Cfg × Cfg, ℂ))
    (σ := RingHom.id ℂ) L (c ^ 2) fun B => ?_
  change ‖K B‖ ≤ c ^ 2 * ‖B‖
  apply (ContinuousMap.norm_le _ (mul_nonneg (sq_nonneg _) (norm_nonneg B))).2
  intro z
  have h1 := norm_vacuumRowVector_le β z.1
  have h2 := norm_vacuumRowVector_le β z.2
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  change ‖⟪row z.1,B (row z.2)⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖row z.1‖ * ‖B (row z.2)‖ := norm_inner_le_norm _ _
    _ ≤ c * (‖B‖ * c) := mul_le_mul h1
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg B)))
      (norm_nonneg _) hc
    _ = _ := by ring

theorem vacuumOperatorKernel_apply (β : ℝ) (B : H →L[ℂ] H) (U V : Cfg) :
    vacuumOperatorKernel β B (U,V) =
      ⟪vacuumRowVector β U,B (vacuumRowVector β V)⟫_ℂ := by
  unfold vacuumOperatorKernel
  rfl

open Filter
open scoped Topology

/-- Operator-norm convergence on the physical space implies the uniform
kernel convergence after composing with one Wilson row on each end. -/
theorem vacuumOperatorKernel_uniform_limit {β : ℝ}
    {B : ℕ → (H →L[ℂ] H)} {T : H →L[ℂ] H} (hB : Tendsto B atTop (𝓝 T)) :
    Tendsto (fun n => vacuumOperatorKernel β (B n)) atTop (𝓝 (vacuumOperatorKernel β T)) :=
  (vacuumOperatorKernel β).continuous.continuousAt.tendsto.comp hB

/-- Pairing with a real Wilson row is integration against that row in
the existing slice Haar measure. -/
theorem inner_vacuumRowVector_eq_integral (β : ℝ) (U : Cfg)
    (v : H) (q : C(Cfg, ℂ)) (hv : v.1 = sliceToLp q) :
    ⟪vacuumRowVector β U,v⟫_ℂ = ∫ V, vacuumKernel β (U,V) * q V ∂μs := by
  change ⟪sliceToLp (vacuumContinuousRow β U),v.1⟫_ℂ = _
  rw [hv, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μs (𝕜 := ℂ) (vacuumContinuousRow β U),
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μs (𝕜 := ℂ) q] with V hV hq
  change ⟪(sliceToLp (vacuumContinuousRow β U)) V,(sliceToLp q) V⟫_ℂ =
    vacuumKernel β (U,V) * q V
  rw [hV, hq, RCLike.inner_apply']
  change (starRingEnd ℂ) (vacuumKernel β (U,V)) * q V = _
  rw [vacuumKernel_eq_ofReal_slab, Complex.conj_ofReal]

private theorem inner_vacuumRowVector_ground {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hRep : ω.1 = sliceToLp (realSlice r))
    (hω : A β ω = (‖A β‖ : ℂ) • ω) (U : Cfg) :
    ⟪vacuumRowVector β U,ω⟫_ℂ = ((‖A β‖ * r U : ℝ) : ℂ) := by
  rw [inner_vacuumRowVector_eq_integral β U ω (realSlice r) hRep,
    ← real_ground_vacuumKernel hβ ω r hRep hω U, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with V
  rw [realSlice_apply, Complex.ofReal_mul, vacuumKernel_real]

/-- The exact rank-one kernel represented by the physical ground projection. -/
theorem vacuumOperatorKernel_groundProjection {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hUnit : ‖ω‖ = 1)
    (hRep : ω.1 = sliceToLp (realSlice r))
    (hω : A β ω = (‖A β‖ : ℂ) • ω) (U V : Cfg) :
    vacuumOperatorKernel β ((ℂ ∙ ω).starProjection) (U,V) =
      ((‖A β‖ ^ 2 * r U * r V : ℝ) : ℂ) := by
  rw [vacuumOperatorKernel_apply, Submodule.starProjection_unit_singleton ℂ hUnit,
    inner_smul_right, inner_vacuumRowVector_ground hβ ω r hRep hω U,
    ← inner_conj_symm (ω) (vacuumRowVector β V),
    inner_vacuumRowVector_ground hβ ω r hRep hω V]
  change (starRingEnd ℂ) (((‖A β‖ * r V : ℝ)) : ℂ) * _ = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  ring

/-- A column of the iterated Wilson kernel before its final integration.
For `n = 0` this is a single slab; each successor adds one slab. -/
@[no_expose] def vacuumTailColumn (β : ℝ) (V : Cfg) : ℕ → C(Cfg, ℂ)
  | 0 => vacuumContinuousRow β V
  | n + 1 => transferRepresentative β (sliceToLp (vacuumTailColumn β V n))

theorem vacuumTailColumn_zero (β : ℝ) (V U : Cfg) :
    vacuumTailColumn β V 0 U = vacuumKernel β (U,V) := vacuumKernel_swap β V U

theorem vacuumTailColumn_succ {β : ℝ} (hβ : 0 ≤ β) (V U : Cfg) (n : ℕ) :
    vacuumTailColumn β V (n+1) U =
      ∫ Y, vacuumKernel β (U,Y) * vacuumTailColumn β V n Y ∂μs := by
  change transferRepresentative β (sliceToLp (vacuumTailColumn β V n)) U = _
  exact transferRepresentative_apply hβ _ _

private theorem vacuumTailColumn_rep (β : ℝ) (V : Cfg) (n : ℕ) :
    (((A β) ^ n) (vacuumRowVector β V)).1 = sliceToLp (vacuumTailColumn β V n) := by
  induction n with
  | zero =>
      simp only [pow_zero, one_apply_eq_self]
      rfl
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, transferRepresentative_toLp, ih]
      rfl

/-- Two end rows identify the scalar integral kernel of the exact
`n + 2` slab transfer with its physical Hilbert matrix coefficient. -/
theorem vacuumOperatorKernel_pow (β : ℝ) (U V : Cfg) (n : ℕ) :
    vacuumOperatorKernel β ((A β) ^ n) (U,V) =
      ∫ Y, vacuumKernel β (U,Y) * vacuumTailColumn β V n Y ∂μs := by
  rw [vacuumOperatorKernel_apply]
  exact inner_vacuumRowVector_eq_integral β U _ _ (vacuumTailColumn_rep β V n)

/-- Normalize the continuous kernel of the unobserved `n + 2` steps
by the full ground eigenvalue of those steps. -/
def normalizedVacuumTailKernel (β : ℝ) (n : ℕ) : C(Cfg × Cfg, ℂ) :=
  (((‖A β‖ : ℂ) ^ 2)⁻¹) • vacuumOperatorKernel β ((((‖A β‖ : ℂ)⁻¹) • A β) ^ n)

private theorem smul_powers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (a : ℂ) (n : ℕ) :
    (a • T) ^ n = a ^ n • T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      apply ContinuousLinearMap.ext
      intro x
      calc
        ((a • T) ^ (n + 1)) x = (a • T) (a ^ n • ((T ^ n) x)) := by
          rw [pow_succ' (a • T), mul_apply_eq_comp, ih]
          rfl
        _ = (a ^ (n+1)) • T ((T ^ n) x) := by
          change a • T (a ^ n • ((T ^ n) x)) = _
          rw [map_smul, smul_smul, pow_succ' a]
        _ = _ := by
          rw [pow_succ' T]
          rfl

private theorem inverse_power_scale (t : ℂ) (n : ℕ) :
    (t ^ 2)⁻¹ * t⁻¹ ^ n = (t ^ (n+2))⁻¹ := by
  rw [inv_pow, pow_add t n 2]
  by_cases ht : t = 0
  · simp [ht]
  · field_simp

set_option maxHeartbeats 550000 in
theorem normalizedVacuumTailKernel_apply (β : ℝ) (n : ℕ) (U V : Cfg) :
    normalizedVacuumTailKernel β n (U,V) =
      (((‖A β‖ : ℂ) ^ (n + 2))⁻¹) * vacuumOperatorKernel β (A β ^ n) (U,V) := by
  unfold normalizedVacuumTailKernel
  rw [smul_powers, map_smul, smul_smul, ContinuousMap.smul_apply]
  let t : ℂ := ‖A β‖
  change (t ^ 2)⁻¹ * t⁻¹ ^ n * _ = (t ^ (n+2))⁻¹ * _
  rw [inverse_power_scale]

/-- The rank-one limiting kernel in the spatial endpoint sup norm. -/
def groundDensityKernel (r : C(Cfg, ℝ)) : C(Cfg × Cfg, ℂ) :=
  ⟨fun z => ((r z.1 * r z.2 : ℝ) : ℂ), Complex.continuous_ofReal.comp
    ((r.continuous.comp continuous_fst).mul (r.continuous.comp continuous_snd))⟩

/-- Norm convergence after sandwiching the transfer powers by the two
continuous Wilson rows, with no exclusion of any spatial endpoint. -/
theorem normalizedVacuumTailKernel_tendsto {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hUnit : ‖ω‖ = 1)
    (hRep : ω.1 = sliceToLp (realSlice r))
    (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (hPowers : Tendsto (fun n : ℕ => ((((‖A β‖ : ℂ)⁻¹) • A β) ^ n)) atTop
      (𝓝 (ℂ ∙ ω).starProjection)) :
    Tendsto (normalizedVacuumTailKernel β) atTop (𝓝 (groundDensityKernel r)) := by
  let t : ℂ := ‖A β‖
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((norm_ne_zero_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ))
  have h := (vacuumOperatorKernel_uniform_limit (β := β) hPowers).const_smul ((t ^ 2)⁻¹)
  change Tendsto (normalizedVacuumTailKernel β) atTop
    (𝓝 ((t ^ 2)⁻¹ • vacuumOperatorKernel β ((ℂ ∙ ω).starProjection))) at h
  convert h using 2
  apply ContinuousMap.ext
  intro z
  rw [ContinuousMap.smul_apply, vacuumOperatorKernel_groundProjection hβ ω r hUnit hRep hω]
  change ((r z.1 * r z.2 : ℝ) : ℂ) = (t ^ 2)⁻¹ * ((‖A β‖ ^ 2 * r z.1 * r z.2 : ℝ) : ℂ)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  change _ = (t ^ 2)⁻¹ * (t ^ 2 * (r z.1 : ℂ) * (r z.2 : ℂ))
  field_simp

private theorem foldr_vacuumTailColumn (β : ℝ) (V : Cfg) (m : ℕ) :
    (List.ofFn (fun _ : Fin m =>
      fun q : C(Cfg, ℂ) => transferRepresentative β (sliceToLp q))).foldr
        (fun B q => B q) (vacuumContinuousRow β V) = vacuumTailColumn β V m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [List.ofFn_succ, List.foldr_cons]
      change transferRepresentative β (sliceToLp _) =
        transferRepresentative β (sliceToLp (vacuumTailColumn β V m))
      rw [ih]

/-- The kernel of the actual unobserved open tail, integrated over
every internal spatial slice after the independent temporal Haar integrals. -/
theorem integral_vacuumEndpointKernel_eq_pow {β : ℝ} (hβ : 0 ≤ β) (U V : Cfg) (n : ℕ) :
    (∫ x : Fin (n + 1) → Cfg,
      (let z : Fin (n + 2) → Cfg := Fin.cons U x
       (∏ i : Fin (n + 1), vacuumKernel β (z i.castSucc,z i.succ)) *
         vacuumKernel β (z (Fin.last (n+1)),V))
      ∂(Measure.pi fun _ : Fin (n + 1) => μs)) =
        vacuumOperatorKernel β (A β ^ n) (U,V) := by
  have h := FiniteKernelTrace.integral_openPath_eq_orderedContinuous μs (n+1)
    (fun _ => vacuumKernel β) (fun _ q => transferRepresentative β (sliceToLp q))
    (fun _ q u => transferRepresentative_apply hβ q u) (vacuumContinuousRow β V) U
  calc
    _ = vacuumTailColumn β V (n+1) U := by
      rw [← foldr_vacuumTailColumn]
      convert h using 1
      apply integral_congr_ae
      filter_upwards with x
      simp only
      congr 1
      exact vacuumKernel_swap β _ _
    _ = _ := (vacuumTailColumn_succ hβ V U n).trans (vacuumOperatorKernel_pow β U V n).symm

section MarkedTailFormula

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev TailFields (X Y : Type*) (n : ℕ) := (Fin (n+1) → X) × (Fin (n+2) → Y)

private def markedTailWeight (W : C(X × (X × Y), ℝ)) (U V : X) (n : ℕ)
    (z : TailFields X Y n) : ℝ :=
  let p : Fin (n+3) → X := Fin.snoc (Fin.cons U z.1) V
  ∏ j : Fin (n+2), W (p j.castSucc,p j.succ,z.2 j)

private theorem continuous_markedTailWeight_uncurry (W : C(X × (X × Y), ℝ)) (n : ℕ) :
    Continuous (fun z : (X × X) × TailFields X Y n => markedTailWeight W z.1.1 z.1.2 n z.2) := by
  let P := (X × X) × TailFields X Y n
  have hp (j : Fin (n+3)) : Continuous
      (fun z : P => (Fin.snoc (Fin.cons z.1.1 z.2.1) z.1.2 : Fin (n+3) → X) j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using (continuous_fst.snd : Continuous (fun z : P => z.1.2))
    · simp only [Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun l => ?_) i
      · simpa only [Fin.cons_zero] using (continuous_fst.fst : Continuous (fun z : P => z.1.1))
      · simpa only [Fin.cons_succ, Function.comp_def] using
          ((continuous_apply l).comp (continuous_snd.fst : Continuous (fun z : P => z.2.1)))
  unfold markedTailWeight
  refine continuous_finsetProd _ fun j _ => ?_
  exact W.continuous.comp ((hp j.castSucc).prodMk
    ((hp j.succ).prodMk ((continuous_apply j).comp
      (continuous_snd.snd : Continuous (fun z : P => z.2.2)))))

variable [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]

private theorem integrable_markedTailWeight (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : C(X × (X × Y), ℝ)) (U V : X) (n : ℕ) :
    Integrable (markedTailWeight W U V n)
      ((Measure.pi fun _ : Fin (n+1) => μ).prod (Measure.pi fun _ : Fin (n+2) => ν)) := by
  have hC : Continuous (markedTailWeight W U V n) :=
    (continuous_markedTailWeight_uncurry W n).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun z : TailFields X Y n => ((U,V),z)))
  exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_markedTailWeight (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : C(X × (X × Y), ℝ)) (K : C(X × X, ℂ))
    (hK : ∀ U V, K (U,V) = ((∫ y, W (U,V,y) ∂ν : ℝ) : ℂ))
    (U V : X) (n : ℕ) :
    ((∫ z, markedTailWeight W U V n z
      ∂((Measure.pi fun _ : Fin (n+1) => μ).prod
        (Measure.pi fun _ : Fin (n+2) => ν)) : ℝ) : ℂ) =
      (∫ x : Fin (n+1) → X,
        (let z : Fin (n+2) → X := Fin.cons U x
         (∏ i : Fin (n+1), K (z i.castSucc,z i.succ)) * K (z (Fin.last (n+1)),V))
         ∂(Measure.pi fun _ : Fin (n+1) => μ)) := by
  have hC : Continuous (markedTailWeight W U V n) :=
    (continuous_markedTailWeight_uncurry W n).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun z : TailFields X Y n => ((U,V),z)))
  have hI : Integrable (markedTailWeight W U V n)
      ((Measure.pi fun _ : Fin (n+1) => μ).prod (Measure.pi fun _ : Fin (n+2) => ν)) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hI, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  let z : Fin (n+2) → X := Fin.cons U x
  let p : Fin (n+3) → X := Fin.snoc z V
  have hprod : (∫ w, markedTailWeight W U V n (x,w)
        ∂(Measure.pi fun _ : Fin (n+2) => ν)) =
      ∏ i : Fin (n+2), ∫ w, W (p i.castSucc,p i.succ,w) ∂ν :=
    integral_fintype_prod_eq_prod
      (fun (i : Fin (n+2)) (w : Y) => W (p i.castSucc,p i.succ,w)) (μ := fun _ => ν)
  rw [hprod, Complex.ofReal_prod]
  simp_rw [← hK]
  rw [Fin.prod_univ_castSucc]
  change (∏ i : Fin (n+1), K (p i.castSucc.castSucc, p i.castSucc.succ)) *
      K (p (Fin.last (n+1)).castSucc, p (Fin.last (n+1)).succ) =
    (∏ i : Fin (n+1), K (z i.castSucc,z i.succ)) * K (z (Fin.last (n+1)),V)
  have hcast (i : Fin (n+1)) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp only [hcast, p, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

end MarkedTailFormula

/-- The actual continuous Wilson weight of one fully marked time slab. -/
def markedWilsonSlab (β : ℝ) : C(Cfg × (Cfg × Gg), ℝ) :=
  ⟨fun z => slabWilsonWeight β z.1 z.2.1 z.2.2, continuous_unaveragedSlab β⟩

/-- Unaveraged closing weight retaining all the original temporal
vertex links until their own product-Haar integration. -/
@[no_expose] def rawClosingTailWeight (β : ℝ) (U V : Cfg) (n : ℕ)
    (z : (Fin (n+1) → Cfg) × (Fin (n+2) → Gg)) : ℝ :=
  markedTailWeight (markedWilsonSlab β) U V n z

theorem continuous_rawClosingTailWeight_uncurry (β : ℝ) (n : ℕ) :
    Continuous (fun z : (Cfg × Cfg) × ((Fin (n+1) → Cfg) × (Fin (n+2) → Gg)) =>
      rawClosingTailWeight β z.1.1 z.1.2 n z.2) := by
  unfold rawClosingTailWeight
  exact continuous_markedTailWeight_uncurry (markedWilsonSlab β) n

/-- Integrating the actual unobserved spatial fields and temporal links
gives the true physical closing kernel. -/
theorem integral_rawClosingTailWeight_eq_physical {β : ℝ} (hβ : 0 ≤ β) (U V : Cfg) (n : ℕ) :
    ((∫ z, rawClosingTailWeight β U V n z
        ∂((Measure.pi fun _ : Fin (n+1) => μs).prod
          (Measure.pi fun _ : Fin (n+2) => νg)) : ℝ) : ℂ) =
      vacuumOperatorKernel β (A β ^ n) (U,V) := by
  unfold rawClosingTailWeight
  exact (integral_markedTailWeight μs νg (markedWilsonSlab β) (vacuumKernel β)
    (vacuumKernel_eq_ofReal_slab β) U V n).trans (integral_vacuumEndpointKernel_eq_pow hβ U V n)

/-- The original marked tail consists of its consecutive slab weights before integration. -/
theorem rawClosingTailWeight_apply (β : ℝ) (U V : Cfg) (n : ℕ)
    (z : (Fin (n+1) → Cfg) × (Fin (n+2) → Gg)) :
    rawClosingTailWeight β U V n z =
      (let p : Fin (n+3) → Cfg := Fin.snoc (Fin.cons U z.1) V
       ∏ j : Fin (n+2), slabWilsonWeight β (p j.castSucc) (p j.succ) (z.2 j)) := by
  unfold rawClosingTailWeight markedTailWeight markedWilsonSlab
  rfl

/-- The actual unobserved closing weight is integrable in the original independent Haar variables. -/
theorem integrable_rawClosingTailWeight (β : ℝ) (U V : Cfg) (n : ℕ) :
    Integrable (rawClosingTailWeight β U V n)
      ((Measure.pi fun _ : Fin (n+1) => μs).prod (Measure.pi fun _ : Fin (n+2) => νg)) := by
  unfold rawClosingTailWeight
  exact integrable_markedTailWeight μs νg (markedWilsonSlab β) U V n

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
