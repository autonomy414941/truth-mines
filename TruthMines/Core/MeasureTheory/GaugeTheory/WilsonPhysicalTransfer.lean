module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransferKernel
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# The finite pure-gauge Wilson transfer on the physical Hilbert space

The original plaquette holonomies define the spatial half-actions.
The genuine vertex Gauge action comes from the existing Wilson
gauge transformation. On continuous fields its Haar average equals
the Mathlib orthogonal projection onto the Gauss-invariant Haar-L²
subspace. The compressed transfer is positive, self-adjoint and compact
and its quadratic form is strictly positive at positive coupling.
Its continuous kernel is exactly the Wilson slab integral over the
temporal vertex links (Lüscher, Les Houches, Eqs. (2.7)–(2.12)).
No assertion about a periodic Hilbert trace or a uniform gap is made.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

section GenuineSpatialSlice

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped Matrix

abbrev sliceLengths (S : Fin 3 → ℕ) : Fin 4 → ℕ := Fin.cons 1 S
abbrev SliceLink (S : Fin 3 → ℕ) := {e : Link4D (sliceLengths S) // e.2 ≠ 0}
abbrev SliceSpace (S : Fin 3 → ℕ) (N : ℕ) := SliceLink S → SUN N

instance instNeZeroSliceLengths (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (i : Fin 4) :
    NeZero (sliceLengths S i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change NeZero 1
    infer_instance
  · change NeZero (S j)
    infer_instance

/-- Embed a spatial link field into the original four-dimensional one-time geometry. -/
def sliceLift {S : Fin 3 → ℕ} {N : ℕ} (V : SliceSpace S N) :
    GaugeConfig N (sliceLengths S) :=
  fun e => if h : e.2 ≠ 0 then V ⟨e, h⟩ else 1

theorem continuous_sliceLift {S : Fin 3 → ℕ} {N : ℕ} :
    Continuous (sliceLift (S := S) (N := N)) := by
  refine continuous_pi fun e => ?_
  by_cases h : e.2 ≠ 0
  · simpa only [sliceLift, dite_eq_left h] using
      (continuous_apply (⟨e, h⟩ : SliceLink S) : Continuous (fun V : SliceSpace S N => V ⟨e, h⟩))
  · simp only [sliceLift, dite_eq_right h]
    exact continuous_const

/-- Restrict the existing plaquette action to spatial plaquettes. -/
def spatialActionOnSlice {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (β : ℝ) (V : GaugeConfig N (sliceLengths S)) : ℝ :=
  β * ∑ p : {p : Plaquette4D (sliceLengths S) // p.1.2.1 ≠ 0},
    (1 - (plaquetteHolonomy V p.1).1.trace.re / (N : ℝ))

theorem continuous_spatialActionOnSlice {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (β : ℝ) : Continuous (spatialActionOnSlice (S := S) (N := N) β) := by
  unfold spatialActionOnSlice
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_const.sub ?_)
  have h : Continuous (fun V : GaugeConfig N (sliceLengths S) =>
      (plaquetteHolonomy V p.1).1.trace) := by
    unfold Matrix.trace
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).comp ((continuous_apply i).comp
      (continuous_plaquetteHolonomy p.1).subtype_val)
  exact (Complex.continuous_re.comp h).div_const _

theorem spatialActionOnSlice_congr {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ} (β : ℝ)
    (V V' : GaugeConfig N (sliceLengths S)) (hV : ∀ e, e.2 ≠ 0 → V e = V' e) :
    spatialActionOnSlice β V = spatialActionOnSlice β V' := by
  unfold spatialActionOnSlice
  refine congrArg (β * ·) (Finset.sum_congr rfl fun ⟨⟨⟨x, i, j⟩, hij⟩, hi⟩ _ => ?_)
  change i ≠ 0 at hi
  have hj : j ≠ 0 := by
    intro h0
    subst j
    exact (Fin.not_lt_zero _ hij)
  simp only [plaquetteHolonomy]
  rw [hV (x, i) hi, hV (shiftSite x i, j) hj, hV (shiftSite x j, i) hi, hV (x, j) hj]

def sliceGauge {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (g : Site4D (sliceLengths S) → SUN N) (V : SliceSpace S N) : SliceSpace S N :=
  fun e => gaugeTransform g (sliceLift V) e.1

theorem sliceGauge_apply {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (g : Site4D (sliceLengths S) → SUN N) (V : SliceSpace S N) (e : SliceLink S) :
    sliceGauge g V e = g e.1.1 * V e * (g (shiftSite e.1.1 e.1.2))⁻¹ := by
  simp only [sliceGauge, gaugeTransform, sliceLift, dite_eq_left e.2]

private theorem spatialActionOnSlice_sliceGauge {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (β : ℝ) (g : Site4D (sliceLengths S) → SUN N) (V : SliceSpace S N) :
    spatialActionOnSlice β (sliceLift (sliceGauge g V)) = spatialActionOnSlice β (sliceLift V) := by
  have he (e : Link4D (sliceLengths S)) (hne : e.2 ≠ 0) :
      sliceLift (sliceGauge g V) e = gaugeTransform g (sliceLift V) e := by
    simp only [sliceLift, dite_eq_left hne]
    rfl
  rw [spatialActionOnSlice_congr β _ _ he]
  unfold spatialActionOnSlice
  simp only [trace_plaquetteHolonomy_gaugeTransform]

def sliceWeight {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ} (β : ℝ) :
    C(SliceSpace S N, ℂ) :=
  ⟨fun V => (Real.exp (-(spatialActionOnSlice β (sliceLift V) / 2)) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (((continuous_spatialActionOnSlice β).comp continuous_sliceLift).div_const 2).neg)⟩

theorem sliceWeight_apply {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ} (β : ℝ)
    (V : SliceSpace S N) :
    sliceWeight β V = (Real.exp (-(spatialActionOnSlice β (sliceLift V) / 2)) : ℂ) :=
  rfl

theorem sliceWeight_nonzero {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ} (β : ℝ)
    (U : SliceSpace S N) : sliceWeight β U ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- The normalized temporal plaquette energy with the original temporal links. -/
def temporalEnergyWithLinks {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (U V : SliceSpace S N) (W : Site4D (sliceLengths S) → SUN N) : ℝ :=
  ∑ e : SliceLink S, (1 -
    ((W e.1.1 * V e * (W (shiftSite e.1.1 e.1.2))⁻¹ * (U e)⁻¹).1.trace).re / (N : ℝ))

private theorem wilsonKernelEnergy_sliceGauge {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (U V : SliceSpace S N) (W : Site4D (sliceLengths S) → SUN N) :
    wilsonKernelEnergy U (sliceGauge W V) = temporalEnergyWithLinks U V W := by
  classical
  unfold wilsonKernelEnergy temporalEnergyWithLinks
  refine Finset.sum_congr rfl fun e _ => ?_
  have hG : sliceGauge W V e = W e.1.1 * V e * (W (shiftSite e.1.1 e.1.2))⁻¹ := by
    simp only [sliceGauge, gaugeTransform, sliceLift, dite_eq_left e.2]
  have hIn : (U e * (sliceGauge W V e)⁻¹)⁻¹ = sliceGauge W V e * (U e)⁻¹ := by simp
  rw [← hG, ← hIn, re_trace_sun_inv]

/-- The Wilson slab weight with half of each spatial boundary action. -/
def slabWilsonWeight {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ} (β : ℝ)
    (U V : SliceSpace S N) (W : Site4D (sliceLengths S) → SUN N) : ℝ :=
  Real.exp (-(β * temporalEnergyWithLinks U V W +
    spatialActionOnSlice β (sliceLift U) / 2 + spatialActionOnSlice β (sliceLift V) / 2))

/-- The slab action in the original Wilson plaquette and half-action conventions. -/
theorem slabWilsonWeight_formula {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ} (β : ℝ)
    (V V' : SliceSpace S N) (W : Site4D (sliceLengths S) → SUN N) :
    slabWilsonWeight β V V' W = Real.exp (-(β *
      (∑ q : SliceLink S,
        (1 - ((W q.1.1 * V' q * (W (shiftSite q.1.1 q.1.2))⁻¹ *
            (V q)⁻¹).1.trace).re / (N : ℝ))) +
      spatialActionOnSlice β (sliceLift V) / 2 +
      spatialActionOnSlice β (sliceLift V') / 2)) := by
  rw [slabWilsonWeight, temporalEnergyWithLinks]

theorem slabWilsonWeight_pos {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ} (β : ℝ)
    (V V' : SliceSpace S N) (W : Site4D (sliceLengths S) → SUN N) :
    0 < slabWilsonWeight β V V' W :=
  Real.exp_pos _

private theorem scalarWilsonKernel_eq_slab {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (β : ℝ) (U V : SliceSpace S N) (W : Site4D (sliceLengths S) → SUN N) :
    (Real.exp (-β * wilsonKernelEnergy U (sliceGauge W V)) : ℂ) *
      (sliceWeight β U * star (sliceWeight β (sliceGauge W V))) = (slabWilsonWeight β U V W : ℂ) := by
  rw [wilsonKernelEnergy_sliceGauge]
  change (Real.exp (-β * temporalEnergyWithLinks U V W) : ℂ) *
    ((Real.exp (-(spatialActionOnSlice β (sliceLift U) / 2)) : ℂ) *
     star (Real.exp (-(spatialActionOnSlice β (sliceLift (sliceGauge W V)) / 2)) : ℂ)) = _
  rw [spatialActionOnSlice_sliceGauge]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  unfold slabWilsonWeight
  congr 2
  ring

/-- The genuine transfer on a finite spatial torus is strictly positive in temporal
gauge. The physical periodic theory additionally integrates the temporal vertex links. -/
theorem spatialWilson_transfer_quadratic_pos {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    [NeZero N] {β : ℝ} (hβ : 0 < β) {f : WilsonLinkL2 N (SliceLink S)} (hf : f ≠ 0) :
    0 < (⟪f, wilsonTransferL2 β (sliceWeight β) f⟫_ℂ).re :=
  wilsonTransferL2_quadratic_pos hβ (sliceWeight β) (sliceWeight_nonzero β) hf

theorem sliceGauge_one {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (V : SliceSpace S N) : sliceGauge (fun _ => 1) V = V := by
  funext e
  simp [sliceGauge, gaugeTransform, sliceLift, e.2]

/-- Pointwise equality with the original temporal-link slab in the identity temporal gauge. -/
theorem spatialWilson_transfer_integral {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (f : WilsonLinkL2 N (SliceLink S)) (U : SliceSpace S N) :
    wilsonTransferContinuous β (sliceWeight β) f U =
      ∫ V, (slabWilsonWeight β U V (fun _ => 1) : ℂ) * f V ∂(sunProductHaar N (SliceLink S)) := by
  rw [wilsonTransferContinuous_eq_integral hβ]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun V => ?_
  have h := scalarWilsonKernel_eq_slab β U V (fun _ => 1)
  rw [sliceGauge_one] at h
  change (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) *
      (sliceWeight β U * star (sliceWeight β V) * f V) =
    (slabWilsonWeight β U V (fun _ => 1) : ℂ) * f V
  rw [← mul_assoc, h]

end GenuineSpatialSlice

section PhysicalProjection

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped Matrix

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

abbrev SliceGaugeGroup := Site4D (sliceLengths S) → SUN N

abbrev vertexHaar (S : Fin 3 → ℕ) (N : ℕ) [∀ j, NeZero (S j)] :
    Measure (SliceGaugeGroup (S := S) (N := N)) :=
  Measure.pi (fun _ : Site4D (sliceLengths S) => sunHaar N)

theorem measurePreserving_sliceGauge (g : SliceGaugeGroup (S := S) (N := N)) :
    MeasurePreserving (sliceGauge g) (sunProductHaar N (SliceLink S))
      (sunProductHaar N (SliceLink S)) := by
  have h := measurePreserving_leftRightMulPiEquiv
    (fun e : SliceLink S => g e.1.1) (fun e => (g (shiftSite e.1.1 e.1.2))⁻¹)
  convert h using 1
  funext V e
  simp only [sliceGauge, gaugeTransform, sliceLift, dite_eq_left e.2]
  rfl

private theorem sliceGauge_mul (g h : SliceGaugeGroup (S := S) (N := N)) (V : SliceSpace S N) :
    sliceGauge (g * h) V = sliceGauge g (sliceGauge h V) := by
  funext e
  simp only [sliceGauge, gaugeTransform, sliceLift, dite_eq_left e.2, Pi.mul_apply, mul_inv_rev]
  group

theorem continuous_sliceGauge_pair :
    Continuous (fun z : SliceGaugeGroup (S := S) (N := N) × SliceSpace S N =>
      sliceGauge z.1 z.2) := by
  refine continuous_pi fun e => ?_
  simp only [sliceGauge, gaugeTransform, sliceLift, dite_eq_left e.2]
  exact (((continuous_apply e.1.1).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd)).mul
    (((continuous_apply (shiftSite e.1.1 e.1.2)).comp continuous_fst).inv)

def gaugePullLp (g : SliceGaugeGroup (S := S) (N := N)) :
    WilsonLinkL2 N (SliceLink S) →ₗᵢ[ℂ] WilsonLinkL2 N (SliceLink S) :=
  Lp.compMeasurePreservingₗᵢ ℂ (sliceGauge g) (measurePreserving_sliceGauge g)

theorem gaugePullLp_apply_ae (g : SliceGaugeGroup (S := S) (N := N))
    (f : WilsonLinkL2 N (SliceLink S)) :
    (gaugePullLp g f : SliceSpace S N → ℂ) =ᵐ[sunProductHaar N (SliceLink S)]
      ⇑f ∘ sliceGauge g :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sliceGauge g)

def gaugePullContinuous
    (g : SliceGaugeGroup (S := S) (N := N)) (f : C(SliceSpace S N, ℂ)) :
    C(SliceSpace S N, ℂ) :=
  f.comp ⟨sliceGauge g, (continuous_sliceGauge_pair (S := S) (N := N)).comp
    (continuous_const.prodMk continuous_id)⟩

theorem gaugePullContinuous_apply (g : SliceGaugeGroup (S := S) (N := N))
    (f : C(SliceSpace S N, ℂ)) (U : SliceSpace S N) :
    gaugePullContinuous g f U = f (sliceGauge g U) :=
  rfl

private theorem continuous_gaugePullContinuous (f : C(SliceSpace S N, ℂ)) :
    Continuous (fun g => gaugePullContinuous g f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_sliceGauge_pair (S := S) (N := N))

abbrev sliceToLp :
    C(SliceSpace S N, ℂ) →L[ℂ] WilsonLinkL2 N (SliceLink S) :=
  ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N (SliceLink S)) ℂ

theorem gaugePullLp_toLp (g : SliceGaugeGroup (S := S) (N := N))
    (f : C(SliceSpace S N, ℂ)) :
    gaugePullLp g (sliceToLp f) = sliceToLp (gaugePullContinuous g f) := by
  let μ := sunProductHaar N (SliceLink S)
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (sliceToLp f) (measurePreserving_sliceGauge g)
  have h2 := (measurePreserving_sliceGauge g).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) f)
  have h3 := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) (gaugePullContinuous g f)
  exact h1.trans (h2.trans h3.symm)

/-- The physical Hilbert subspace fixed by all spatial vertex gauge transformations. -/
def gaugeFixed : Submodule ℂ (WilsonLinkL2 N (SliceLink S)) :=
  ⨅ g : SliceGaugeGroup (S := S) (N := N),
    ((gaugePullLp g).toContinuousLinearMap - ContinuousLinearMap.id ℂ _).ker

theorem mem_gaugeFixed {f : WilsonLinkL2 N (SliceLink S)} :
    f ∈ gaugeFixed ↔ ∀ g : SliceGaugeGroup (S := S) (N := N), gaugePullLp g f = f := by
  rw [gaugeFixed, Submodule.mem_iInf]
  exact forall_congr' fun g => by
    change gaugePullLp g f - f = 0 ↔ _
    exact sub_eq_zero

/-- Invariant continuous observables represent actual vectors of the Gauss-fixed space. -/
theorem sliceToLp_mem_gaugeFixed_of_invariant (f : C(SliceSpace S N, ℂ))
    (hf : ∀ g U, f (sliceGauge g U) = f U) :
    sliceToLp f ∈ gaugeFixed (S := S) (N := N) := by
  refine mem_gaugeFixed.2 fun g => ?_
  rw [gaugePullLp_toLp]
  exact congrArg (sliceToLp (S := S) (N := N))
    (ContinuousMap.ext fun U => (gaugePullContinuous_apply g f U).trans (hf g U))

theorem isClosed_gaugeFixed :
    IsClosed (gaugeFixed (S := S) (N := N) : Set (WilsonLinkL2 N (SliceLink S))) := by
  rw [gaugeFixed, Submodule.coe_iInf]
  exact isClosed_iInter fun g => ((gaugePullLp g).toContinuousLinearMap -
    ContinuousLinearMap.id ℂ _).isClosed_ker

instance instCompleteSpaceGaugeFixed : CompleteSpace (gaugeFixed (S := S) (N := N)) :=
  isClosed_gaugeFixed.completeSpace_coe

/-- The ambient orthogonal projection onto the Gauss-invariant Hilbert subspace. -/
def gaussProjection :
    WilsonLinkL2 N (SliceLink S) →L[ℂ] WilsonLinkL2 N (SliceLink S) :=
  (gaugeFixed (S := S) (N := N)).starProjection

theorem gaussProjection_eq_starProjection :
    gaussProjection (S := S) (N := N) = (gaugeFixed (S := S) (N := N)).starProjection :=
  rfl

theorem gaussProjection_mem_gaugeFixed (f : WilsonLinkL2 N (SliceLink S)) :
    gaussProjection f ∈ gaugeFixed (S := S) (N := N) :=
  ((gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto f).2

def gaussContinuous (f : C(SliceSpace S N, ℂ)) : C(SliceSpace S N, ℂ) :=
  ∫ g : SliceGaugeGroup (S := S) (N := N), gaugePullContinuous g f ∂(vertexHaar S N)

private theorem integrable_gaugePullContinuous (f : C(SliceSpace S N, ℂ)) :
    Integrable (fun g => gaugePullContinuous g f) (vertexHaar S N) :=
  (continuous_gaugePullContinuous f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem gaussContinuous_apply (f : C(SliceSpace S N, ℂ)) (U : SliceSpace S N) :
    gaussContinuous f U =
      ∫ g : SliceGaugeGroup (S := S) (N := N), f (sliceGauge g U) ∂(vertexHaar S N) :=
  ((ContinuousMap.evalCLM ℂ U).integral_comp_comm (integrable_gaugePullContinuous f)).symm

private theorem gaussContinuous_sliceGauge (f : C(SliceSpace S N, ℂ))
    (h : SliceGaugeGroup (S := S) (N := N)) (U : SliceSpace S N) :
    gaussContinuous f (sliceGauge h U) = gaussContinuous f U := by
  rw [gaussContinuous_apply, gaussContinuous_apply]
  simp_rw [← sliceGauge_mul]
  let e := leftRightMulPiEquiv (fun _ : Site4D (sliceLengths S) => (1 : SUN N)) h
  have he : MeasurePreserving e (vertexHaar S N) (vertexHaar S N) :=
    measurePreserving_leftRightMulPiEquiv _ _
  have heq (g : SliceGaugeGroup (S := S) (N := N)) : e g = g * h := by
    funext i
    change 1 * g i * h i = g i * h i
    rw [one_mul]
  have hmap := he.integral_comp' (fun g : SliceGaugeGroup (S := S) (N := N) => f (sliceGauge g U))
  simpa only [Function.comp_apply, heq] using hmap

/-- Vertex Haar averaging on continuous fields coincides with the Hilbert
orthogonal projection onto invariant states; no operator-norm integration
of the representation is assumed. -/
theorem gaussProjection_toLp (f : C(SliceSpace S N, ℂ)) :
    gaussProjection (sliceToLp f) = sliceToLp (gaussContinuous f) := by
  apply (gaugeFixed (S := S) (N := N)).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [mem_gaugeFixed]
    intro g
    rw [gaugePullLp_toLp]
    congr 1
    apply ContinuousMap.ext
    intro U
    exact gaussContinuous_sliceGauge f g U
  · intro w hw
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero]
    let L : C(SliceSpace S N, ℂ) →L[ℂ] ℂ := (innerSL ℂ w).comp sliceToLp
    change ⟪w, sliceToLp f⟫_ℂ = L (∫ g, gaugePullContinuous g f ∂(vertexHaar S N))
    rw [← L.integral_comp_comm (integrable_gaugePullContinuous f)]
    have he (g : SliceGaugeGroup (S := S) (N := N)) :
        L (gaugePullContinuous g f) = ⟪w, sliceToLp f⟫_ℂ := by
      change ⟪w, sliceToLp (gaugePullContinuous g f)⟫_ℂ = _
      rw [← gaugePullLp_toLp]
      have hwg := (mem_gaugeFixed.mp hw) g
      calc
        _ = ⟪gaugePullLp g w, gaugePullLp g (sliceToLp f)⟫_ℂ := by rw [hwg]
        _ = _ := (gaugePullLp g).inner_map_map w (sliceToLp f)
    rw [show (fun g => L (gaugePullContinuous g f)) =
      (fun _ : SliceGaugeGroup (S := S) (N := N) => ⟪w, sliceToLp f⟫_ℂ) from funext he]
    simp

/-- Compress the compact finite Wilson transfer to its physical Hilbert space. -/
def spatialPhysicalWilsonTransfer (β : ℝ) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto.comp
    ((wilsonTransferL2 β (sliceWeight β)).comp (gaugeFixed (S := S) (N := N)).subtypeL)

/-- The compact transfer on the actual Gauss-invariant Hilbert subspace is strictly
positive, with no lower spectral bound assumed. -/
theorem spatialPhysicalWilsonTransfer_strict {β : ℝ} [NeZero N] (hβ : 0 < β)
    {f : gaugeFixed (S := S) (N := N)} (hf : f ≠ 0) :
    0 < (⟪f, spatialPhysicalWilsonTransfer β f⟫_ℂ).re := by
  change 0 < (⟪f, (gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto
    (wilsonTransferL2 β (sliceWeight β) (f : WilsonLinkL2 N (SliceLink S)))⟫_ℂ).re
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact spatialWilson_transfer_quadratic_pos hβ (fun h => hf (Subtype.ext h))

theorem spatialPhysicalWilsonTransfer_positive {β : ℝ} (hβ : 0 ≤ β) :
    (spatialPhysicalWilsonTransfer (S := S) (N := N) β).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).1
  apply (LinearMap.isPositive_iff_complex _).2
  intro f
  change ((⟪(gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto
      (wilsonTransferL2 β (sliceWeight β) (f : WilsonLinkL2 N (SliceLink S))), f⟫_ℂ).re : ℂ) =
    ⟪(gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto
      (wilsonTransferL2 β (sliceWeight β) (f : WilsonLinkL2 N (SliceLink S))), f⟫_ℂ ∧
    0 ≤ (⟪(gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto
      (wilsonTransferL2 β (sliceWeight β) (f : WilsonLinkL2 N (SliceLink S))), f⟫_ℂ).re
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact (LinearMap.isPositive_iff_complex _).1
    (wilsonTransferL2_isPositive hβ (sliceWeight (S := S) (N := N) β)).toLinearMap f

theorem spatialPhysicalWilsonTransfer_compact {β : ℝ} (hβ : 0 ≤ β) :
    IsCompactOperator (spatialPhysicalWilsonTransfer (S := S) (N := N) β) :=
  ((wilsonTransferL2_isCompactOperator hβ (sliceWeight (S := S) (N := N) β)).comp_clm
    (gaugeFixed (S := S) (N := N)).subtypeL).clm_comp
      (gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto

theorem coe_spatialPhysicalWilsonTransfer (β : ℝ) (f : gaugeFixed (S := S) (N := N)) :
    (spatialPhysicalWilsonTransfer β f : WilsonLinkL2 N (SliceLink S)) =
      sliceToLp (gaussContinuous (wilsonTransferContinuous β (sliceWeight β) f)) :=
  gaussProjection_toLp _

private theorem continuous_sun_trace_re : Continuous (fun a : SUN N => a.1.trace.re) := by
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_slab_right (β : ℝ) (U : SliceSpace S N) :
    Continuous (fun p : SliceGaugeGroup (S := S) (N := N) × SliceSpace S N =>
      slabWilsonWeight β U p.2 p.1) := by
  have hT : Continuous (fun p : SliceGaugeGroup (S := S) (N := N) × SliceSpace S N =>
      temporalEnergyWithLinks U p.2 p.1) := by
    unfold temporalEnergyWithLinks
    refine continuous_finsetSum _ fun e _ => continuous_const.sub <|
      (continuous_sun_trace_re.comp ?_).div_const _
    exact ((((continuous_apply e.1.1).comp continuous_fst).mul
        ((continuous_apply e).comp continuous_snd)).mul
      (((continuous_apply (shiftSite e.1.1 e.1.2)).comp continuous_fst).inv)).mul
        continuous_const
  have hV : Continuous (fun p : SliceGaugeGroup (S := S) (N := N) × SliceSpace S N =>
      spatialActionOnSlice β (sliceLift p.2)) :=
    ((continuous_spatialActionOnSlice β).comp continuous_sliceLift).comp continuous_snd
  exact Real.continuous_exp.comp
    ((((continuous_const.mul hT).add continuous_const).add (hV.div_const 2)).neg)

private theorem trace_re_sun_conj (g U : SUN N) : ((g * U * g⁻¹).1.trace).re = U.1.trace.re := by
  change ((g.1 * U.1 * (g⁻¹).1).trace).re = _
  rw [Matrix.trace_mul_cycle]
  have h : ((g⁻¹).1 * g.1) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    change (g⁻¹ * g).1 = _
    rw [inv_mul_cancel]
    rfl
  rw [h, one_mul]

private theorem wilsonKernelEnergy_gaugeBoth (U V : SliceSpace S N)
    (g : SliceGaugeGroup (S := S) (N := N)) :
    wilsonKernelEnergy (sliceGauge g U) (sliceGauge g V) = wilsonKernelEnergy U V := by
  unfold wilsonKernelEnergy
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : sliceGauge g U e * (sliceGauge g V e)⁻¹ =
      g e.1.1 * (U e * (V e)⁻¹) * (g e.1.1)⁻¹ := by
    simp only [sliceGauge, gaugeTransform, sliceLift, dite_eq_left e.2]
    group
  rw [he, trace_re_sun_conj]

theorem slabWilsonWeight_firstGauge (β : ℝ) (U V : SliceSpace S N)
    (g : SliceGaugeGroup (S := S) (N := N)) :
    slabWilsonWeight β (sliceGauge g U) V (fun _ => 1) =
      slabWilsonWeight β U V g⁻¹ := by
  have h0 := scalarWilsonKernel_eq_slab β (sliceGauge g U) V (fun _ => 1)
  rw [sliceGauge_one] at h0
  have h1 := scalarWilsonKernel_eq_slab β U V g⁻¹
  have hV : sliceGauge g (sliceGauge g⁻¹ V) = V := by
    rw [← sliceGauge_mul, mul_inv_cancel]
    exact sliceGauge_one V
  have hE : wilsonKernelEnergy (sliceGauge g U) V =
      wilsonKernelEnergy U (sliceGauge g⁻¹ V) := by
    calc
      _ = wilsonKernelEnergy (sliceGauge g U) (sliceGauge g (sliceGauge g⁻¹ V)) := by rw [hV]
      _ = _ := wilsonKernelEnergy_gaugeBoth _ _ _
  apply Complex.ofReal_inj.mp
  rw [← h0, ← h1, hE]
  simp only [sliceWeight, ContinuousMap.coe_mk, spatialActionOnSlice_sliceGauge]

set_option maxHeartbeats 1000000 in
/-- The physical continuous transfer kernel integrates the original
auxiliary temporal vertex fields of the Wilson slab. -/
theorem gaussContinuous_wilsonTransfer_integral {β : ℝ} (hβ : 0 ≤ β)
    (f : WilsonLinkL2 N (SliceLink S)) (U : SliceSpace S N) :
    gaussContinuous (wilsonTransferContinuous β (sliceWeight β) f) U =
      ∫ V, (∫ W : SliceGaugeGroup (S := S) (N := N),
        (slabWilsonWeight β U V W : ℂ) ∂(vertexHaar S N)) * f V
        ∂(sunProductHaar N (SliceLink S)) := by
  let μG := vertexHaar S N
  let μV := sunProductHaar N (SliceLink S)
  let E := MeasurableEquiv.inv (SliceGaugeGroup (S := S) (N := N))
  have hInv : MeasurePreserving E μG μG := by
    change MeasurePreserving (fun (g : SliceGaugeGroup (S := S) (N := N)) i => (g i)⁻¹)
      (vertexHaar S N) (vertexHaar S N)
    refine measurePreserving_pi
      (μ := fun _ : Site4D (sliceLengths S) => sunHaar N)
      (ν := fun _ : Site4D (sliceLengths S) => sunHaar N)
      (f := fun (_ : Site4D (sliceLengths S)) (g : SUN N) => g⁻¹) fun _ => ?_
    exact Measure.measurePreserving_inv (sunHaar N)
  let K : C(SliceGaugeGroup (S := S) (N := N) × SliceSpace S N, ℂ) :=
    ⟨fun p => (slabWilsonWeight β U p.2 p.1 : ℂ),
      Complex.continuous_ofReal.comp (continuous_slab_right β U)⟩
  have hf : Integrable (⇑f) μV := (Lp.memLp f).integrable (by norm_num)
  have hprod : Integrable (fun p => K p * f p.2) (μG.prod μV) :=
    (hf.comp_snd μG).bdd_mul K.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm K))
  rw [gaussContinuous_apply]
  simp only [spatialWilson_transfer_integral hβ, slabWilsonWeight_firstGauge]
  have hchange := hInv.integral_comp' (fun W => ∫ V, (slabWilsonWeight β U V W : ℂ) * f V ∂μV)
  change (∫ W : SliceGaugeGroup (S := S) (N := N), ∫ V,
    (slabWilsonWeight β U V W⁻¹ : ℂ) * f V ∂μV ∂μG) = _ at hchange
  rw [hchange]
  have hs := integral_integral_swap (f := fun W V => K (W,V) * f V) hprod
  change (∫ W, ∫ V, K (W,V) * f V ∂μV ∂μG) = _
  rw [hs]
  simp_rw [integral_mul_const]
  rfl

end PhysicalProjection

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
