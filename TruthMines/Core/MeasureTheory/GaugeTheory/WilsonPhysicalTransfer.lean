module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransferKernel
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphHaar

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
The kernel expansion also identifies the Hilbert diagonal sum with the
corresponding periodic slab integral. No uniform gap is claimed.
-/

@[expose] public section

set_option autoImplicit false

open InnerProductSpace MeasureTheory Set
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

theorem spatialActionOnSlice_sliceGauge {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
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

theorem scalarWilsonKernel_eq_slab {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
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

theorem sliceGauge_mul (g h : SliceGaugeGroup (S := S) (N := N)) (V : SliceSpace S N) :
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

/-- The source of a spatial edge in the original finite slice graph. -/
def sliceGraphSource (e : SliceLink S) : Site4D (sliceLengths S) := e.1.1

/-- The original periodic target of a spatial edge, retaining wrap-around. -/
def sliceGraphTarget (e : SliceLink S) : Site4D (sliceLengths S) :=
  shiftSite e.1.1 e.1.2

theorem edgeAction_eq_sliceGauge (g : SliceGaugeGroup (S := S) (N := N)) :
    CompactGraph.edgeAction (sliceGraphSource (S := S)) sliceGraphTarget g = sliceGauge g := by
  funext u e
  simp only [CompactGraph.edgeAction, sliceGraphSource, sliceGraphTarget, sliceGauge,
    gaugeTransform, sliceLift, dite_eq_left e.2]

theorem edgePullL2_eq_WilsonGaugePull (g : SliceGaugeGroup (S := S) (N := N)) :
    CompactGraph.edgePullL2 (sunHaar N) (sliceGraphSource (S := S)) sliceGraphTarget g =
      gaugePullLp g := by
  change Lp.compMeasurePreservingₗᵢ ℂ
    (CompactGraph.edgeAction sliceGraphSource sliceGraphTarget g) _ =
    Lp.compMeasurePreservingₗᵢ ℂ (sliceGauge g) _
  congr 1
  exact edgeAction_eq_sliceGauge g

theorem graphGaugeFixed_eq_WilsonGaugeFixed :
    CompactGraph.graphGaugeFixed (sunHaar N) (sliceGraphSource (S := S)) sliceGraphTarget =
      gaugeFixed (S := S) (N := N) := by
  ext f
  rw [CompactGraph.mem_graphGaugeFixed, mem_gaugeFixed]
  simp_rw [edgePullL2_eq_WilsonGaugePull]

theorem graphProjection_eq_WilsonGaussProjection :
    (CompactGraph.graphGaugeFixed (sunHaar N)
      (sliceGraphSource (S := S)) sliceGraphTarget).starProjection =
        gaussProjection (S := S) (N := N) := by
  have hProj (K L : Submodule ℂ (WilsonLinkL2 N (SliceLink S)))
      [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : K = L) :
      K.starProjection = L.starProjection := by
    subst L
    rfl
  exact (hProj _ _ graphGaugeFixed_eq_WilsonGaugeFixed).trans gaussProjection_eq_starProjection.symm

/-- Average over the unchanged vertex Haar measure on the original
finite spatial slice. -/
def gaussContinuous (f : C(SliceSpace S N, ℂ)) : C(SliceSpace S N, ℂ) :=
  CompactGraph.vertexAverage (sunHaar N) (sliceGraphSource (S := S)) sliceGraphTarget f

theorem gaussContinuous_apply (f : C(SliceSpace S N, ℂ)) (U : SliceSpace S N) :
    gaussContinuous f U =
      ∫ g : SliceGaugeGroup (S := S) (N := N), f (sliceGauge g U) ∂(vertexHaar S N) := by
  rw [gaussContinuous, CompactGraph.vertexAverage_apply]
  simp_rw [edgeAction_eq_sliceGauge]

theorem gaussContinuous_sliceGauge (f : C(SliceSpace S N, ℂ))
    (h : SliceGaugeGroup (S := S) (N := N)) (U : SliceSpace S N) :
    gaussContinuous f (sliceGauge h U) = gaussContinuous f U := by
  rw [← edgeAction_eq_sliceGauge, gaussContinuous]
  exact CompactGraph.vertexAverage_invariant (sunHaar N) sliceGraphSource sliceGraphTarget f h U

/-- Vertex Haar averaging on continuous fields coincides with the Hilbert
orthogonal projection onto invariant states; no operator-norm integration
of the representation is assumed. -/
theorem gaussProjection_toLp (f : C(SliceSpace S N, ℂ)) :
    gaussProjection (sliceToLp f) = sliceToLp (gaussContinuous f) := by
  rw [← graphProjection_eq_WilsonGaussProjection]
  exact CompactGraph.vertexAverage_eq_graphProjection (sunHaar N) sliceGraphSource sliceGraphTarget f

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

theorem wilsonKernelEnergy_gaugeBoth (U V : SliceSpace S N)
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

private theorem norm_gaussContinuous_le (f : C(SliceSpace S N, ℂ)) :
    ‖gaussContinuous f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le (gaussContinuous f) (norm_nonneg _)).2 fun U => ?_
  rw [gaussContinuous_apply]
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := vertexHaar S N)
      (Filter.Eventually.of_forall fun g => ContinuousMap.norm_coe_le_norm f (sliceGauge g U)))

private def pairGaugePath (U V : SliceSpace S N) :
    C((SliceGaugeGroup (S := S) (N := N) × SliceGaugeGroup (S := S) (N := N)),
      (SliceSpace S N × SliceSpace S N)) :=
  ⟨fun z => (sliceGauge z.1 U, sliceGauge z.2 V),
    (continuous_sliceGauge_pair.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_sliceGauge_pair.comp (continuous_snd.prodMk continuous_const))⟩

/-- Independently Haar-average both endpoints of the continuous raw kernel. -/
private def endpointHaarAverage (U V : SliceSpace S N) :
    C((SliceSpace S N × SliceSpace S N), ℂ) →L[ℂ] ℂ :=
  let μ := (vertexHaar S N).prod (vertexHaar S N)
  (L1.integralCLM' ℂ (μ := μ)).comp
    ((ContinuousMap.toLp 1 μ ℂ).comp (ContinuousMap.compCLM ℂ ℂ (pairGaugePath U V)))

private theorem endpointHaarAverage_apply (U V : SliceSpace S N)
    (K : C((SliceSpace S N × SliceSpace S N), ℂ)) :
    endpointHaarAverage U V K = ∫ g, K (sliceGauge g.1 U, sliceGauge g.2 V)
      ∂((vertexHaar S N).prod (vertexHaar S N)) := by
  let μ := (vertexHaar S N).prod (vertexHaar S N)
  let f := K.comp (pairGaugePath U V)
  change L1.integralCLM' ℂ ((ContinuousMap.toLp 1 μ ℂ) f) = _
  rw [← L1.integral_eq' ℂ, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) μ (𝕜 := ℂ) f)

private abbrev projectedOuter (b : C(SliceSpace S N, ℂ)) :
    C((SliceSpace S N × SliceSpace S N), ℂ) :=
  FiniteKernelTrace.outerKernel b

private theorem endpointHaarAverage_outer (U V : SliceSpace S N) (b : C(SliceSpace S N, ℂ)) :
    endpointHaarAverage U V (projectedOuter b) = gaussContinuous b U * star (gaussContinuous b V) := by
  rw [endpointHaarAverage_apply, gaussContinuous_apply, gaussContinuous_apply]
  change (∫ z, b (sliceGauge z.1 U) * star (b (sliceGauge z.2 V))
    ∂((vertexHaar S N).prod (vertexHaar S N))) = _
  rw [integral_prod_mul (fun g => b (sliceGauge g U)) (fun h => star (b (sliceGauge h V)))]
  simp only [Complex.star_def, integral_conj]

set_option maxHeartbeats 700000 in
private theorem endpointHaarAverage_eq_slab {β : ℝ}
    (K : C((SliceSpace S N × SliceSpace S N), ℂ))
    (hK : ∀ U V, K (U,V) = (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) *
      (sliceWeight β U * star (sliceWeight β V)))
    (U V : SliceSpace S N) :
    endpointHaarAverage U V K =
      ∫ W : SliceGaugeGroup (S := S) (N := N),
        (slabWilsonWeight β U V W : ℂ) ∂(vertexHaar S N) := by
  let μ := vertexHaar S N
  rw [endpointHaarAverage_apply]
  have hi : Integrable (fun g => K (sliceGauge g.1 U, sliceGauge g.2 V)) (μ.prod μ) :=
    (K.comp (pairGaugePath U V)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  trans ∫ _ : SliceGaugeGroup (S := S) (N := N),
      (∫ W, (slabWilsonWeight β U V W : ℂ) ∂μ) ∂μ
  · refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    let e := leftRightMulPiEquiv g⁻¹ (fun _ : Site4D (sliceLengths S) => (1 : SUN N))
    have he : MeasurePreserving e μ μ := measurePreserving_leftRightMulPiEquiv _ _
    have heq (h : SliceGaugeGroup (S := S) (N := N)) : e h = g⁻¹ * h := by
      funext i
      change (g i)⁻¹ * h i * 1 = (g i)⁻¹ * h i
      rw [mul_one]
    rw [← he.integral_comp' (fun W => (slabWilsonWeight β U V W : ℂ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    change K (sliceGauge g U, sliceGauge h V) = (slabWilsonWeight β U V (e h) : ℂ)
    rw [hK]
    rw [show (Real.exp (-β * wilsonKernelEnergy (sliceGauge g U) (sliceGauge h V)) : ℂ) *
        (sliceWeight β (sliceGauge g U) * star (sliceWeight β (sliceGauge h V))) =
        (slabWilsonWeight β (sliceGauge g U) (sliceGauge h V) (fun _ => 1) : ℂ) by
          rw [← scalarWilsonKernel_eq_slab, sliceGauge_one]]
    rw [slabWilsonWeight_firstGauge, ← scalarWilsonKernel_eq_slab, ← sliceGauge_mul, heq,
      scalarWilsonKernel_eq_slab]
  · simp [μ]

private theorem compress_rank_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) [V.HasOrthogonalProjection] (b : H) :
    V.orthogonalProjectionOnto.comp ((rankOne ℂ b b).comp V.subtypeL) =
      rankOne ℂ (V.orthogonalProjectionOnto b) (V.orthogonalProjectionOnto b) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, Submodule.subtypeL_apply, map_smul,
    V.inner_orthogonalProjectionOnto_eq_of_mem_right]

private theorem hasSum_compress_rank_ones {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    {I : Type*} (a : I → ℝ) (b : I → H) (T : H →L[ℂ] H)
    (h : HasSum (fun i => (a i : ℂ) • rankOne ℂ (b i) (b i)) T) :
    HasSum (fun i => (a i : ℂ) • rankOne ℂ
      (V.orthogonalProjectionOnto (b i)) (V.orthogonalProjectionOnto (b i)))
      (V.orthogonalProjectionOnto.comp (T.comp V.subtypeL)) := by
  let A : (H →L[ℂ] H) →L[ℂ] (V →L[ℂ] H) :=
    { toFun := fun f => f.comp V.subtypeL
      map_add' := fun f g => ContinuousLinearMap.ext fun x => rfl
      map_smul' := fun c f => ContinuousLinearMap.ext fun x => rfl
      cont := continuous_id.clm_comp_const V.subtypeL }
  let B : (V →L[ℂ] H) →L[ℂ] (V →L[ℂ] V) :=
    ContinuousLinearMap.compL ℂ V H V V.orthogonalProjectionOnto
  let C : (H →L[ℂ] H) →L[ℂ] (V →L[ℂ] V) := B.comp A
  have hC (f : H →L[ℂ] H) : C f = V.orthogonalProjectionOnto.comp (f.comp V.subtypeL) := rfl
  have hc (i : I) : C ((a i : ℂ) • rankOne ℂ (b i) (b i)) =
      (a i : ℂ) • rankOne ℂ (V.orthogonalProjectionOnto (b i))
        (V.orthogonalProjectionOnto (b i)) := by
    rw [map_smul, hC, compress_rank_one]
  simpa only [Function.comp_apply, hc, hC] using C.hasSum h

private theorem summable_squareOuter {I : Type*} (a : I → ℝ) (b : I → C(SliceSpace S N, ℂ))
    (ha : ∀ i, 0 ≤ a i) (hb : Summable (fun i => a i * ‖b i‖ ^ 2)) :
    Summable (fun i => (a i : ℂ) • projectedOuter (b i)) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hb
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i)]
  apply mul_le_mul_of_nonneg_left _ (ha i)
  refine (ContinuousMap.norm_le _ (sq_nonneg _)).2 fun p => ?_
  change ‖b i p.1 * star (b i p.2)‖ ≤ _
  rw [norm_mul, norm_star, pow_two]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
    (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 950000 in
private theorem endpointProjectedExpansion {β : ℝ} {W : Type*}
    (a : W → ℝ) (b : W → C(SliceSpace S N, ℂ)) (ha : ∀ w, 0 ≤ a w)
    (hb : Summable (fun w => a w * ‖b w‖ ^ 2))
    (hu : ∀ U V, HasSum (fun w => (a w : ℂ) * (b w U * star (b w V)))
      ((Real.exp (-β * wilsonKernelEnergy U V) : ℂ) *
        (sliceWeight β U * star (sliceWeight β V)))) :
    ∃ K : C((SliceSpace S N × SliceSpace S N), ℂ),
      HasSum (fun w => (a w : ℂ) • projectedOuter (gaussContinuous (b w))) K ∧
      ∀ U V, K (U,V) = ∫ W : SliceGaugeGroup (S := S) (N := N),
        (slabWilsonWeight β U V W : ℂ) ∂(vertexHaar S N) := by
  let φ : W → C(SliceSpace S N, ℂ) := fun w => gaussContinuous (b w)
  have hφ : Summable (fun w => a w * ‖φ w‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun w => mul_nonneg (ha w) (sq_nonneg _))
      (fun w => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_gaussContinuous_le (b w)) _) (ha w)) hb
  let Kraw : C((SliceSpace S N × SliceSpace S N), ℂ) :=
    ∑' w, (a w : ℂ) • projectedOuter (b w)
  let K : C((SliceSpace S N × SliceSpace S N), ℂ) :=
    ∑' w, (a w : ℂ) • projectedOuter (φ w)
  have hRaw : HasSum (fun w => (a w : ℂ) • projectedOuter (b w)) Kraw :=
    (summable_squareOuter a b ha hb).hasSum
  have hProj : HasSum (fun w => (a w : ℂ) • projectedOuter (φ w)) K :=
    (summable_squareOuter a φ ha hφ).hasSum
  have hUn (U V) : Kraw (U,V) = (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) *
      (sliceWeight β U * star (sliceWeight β V)) := by
    have hEval := (ContinuousMap.evalCLM ℂ (U,V)).hasSum hRaw
    have hh : HasSum (fun w => (a w : ℂ) * (b w U * star (b w V))) (Kraw (U,V)) := by
      simpa only [Function.comp_apply, map_smul, ContinuousMap.evalCLM_apply,
        projectedOuter, FiniteKernelTrace.outerKernel, ContinuousMap.coe_mk, smul_eq_mul] using hEval
    exact hh.unique (hu U V)
  have hKavg (U V) : K (U,V) = endpointHaarAverage U V Kraw := by
    have hEval := (ContinuousMap.evalCLM ℂ (U,V)).hasSum hProj
    have hAvg := (endpointHaarAverage U V).hasSum hRaw
    have hSame (w : W) :
        (ContinuousMap.evalCLM ℂ (U,V)) ((a w : ℂ) • projectedOuter (φ w)) =
          endpointHaarAverage U V ((a w : ℂ) • projectedOuter (b w)) := by
      rw [map_smul, map_smul, endpointHaarAverage_outer]
      rfl
    change HasSum (fun w => (ContinuousMap.evalCLM ℂ (U,V)) ((a w : ℂ) • projectedOuter (φ w)))
      (K (U,V)) at hEval
    simp only [hSame] at hEval
    exact hEval.unique hAvg
  exact ⟨K, hProj, fun U V => (hKavg U V).trans (endpointHaarAverage_eq_slab Kraw hUn U V)⟩

def gaussHilbertFeature :
    C(SliceSpace S N, ℂ) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (gaugeFixed (S := S) (N := N)).orthogonalProjectionOnto.comp sliceToLp

theorem gaussHilbertFeature_apply (b : C(SliceSpace S N, ℂ)) :
    (gaussHilbertFeature b : WilsonLinkL2 N (SliceLink S)) =
      sliceToLp (gaussContinuous b) := by
  exact gaussProjection_toLp b

private theorem physicalRankExpansion {β : ℝ} {W : Type*}
    (a : W → ℝ) (b : W → C(SliceSpace S N, ℂ))
    (ht : HasSum (fun w => (a w : ℂ) • rankOne ℂ (sliceToLp (b w)) (sliceToLp (b w)))
      (wilsonTransferL2 β (sliceWeight (S := S) (N := N) β))) :
    HasSum (fun w => (a w : ℂ) • rankOne ℂ (gaussHilbertFeature (b w)) (gaussHilbertFeature (b w)))
      (spatialPhysicalWilsonTransfer (S := S) (N := N) β) := by
  have h := hasSum_compress_rank_ones (gaugeFixed (S := S) (N := N)) a (fun w => sliceToLp (b w))
    (wilsonTransferL2 β (sliceWeight (S := S) (N := N) β)) ht
  simpa only [gaussHilbertFeature, ContinuousLinearMap.comp_apply, spatialPhysicalWilsonTransfer] using h

theorem summable_gaussHilbertFeature {I : Type*} (a : I → ℝ)
    (b : I → C(SliceSpace S N, ℂ)) (ha : ∀ w, 0 ≤ a w)
    (hb : Summable (fun w => a w * ‖b w‖ ^ 2)) :
    Summable (fun w => a w * ‖gaussHilbertFeature (b w)‖ ^ 2) := by
  let J : C(SliceSpace S N, ℂ) →L[ℂ] gaugeFixed (S := S) (N := N) := gaussHilbertFeature
  change Summable (fun w => a w * ‖J (b w)‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (ha w) (sq_nonneg _)) ?_
    (hb.mul_left (‖J‖ ^ 2))
  intro w
  calc
    _ ≤ a w * (‖J‖ * ‖b w‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm (b w)) _) (ha w)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
/-- Simultaneously expand the physical operator and its continuous Wilson
slab kernel using the same projected Haar-L² features. -/
theorem spatialPhysicalWilsonTransfer_squareExpansion {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (I : Type) (a : I → ℝ) (φ : I → C(SliceSpace S N, ℂ))
      (v : I → gaugeFixed (S := S) (N := N)) (K : C(SliceSpace S N × SliceSpace S N, ℂ)),
      (∀ i, 0 ≤ a i) ∧ Summable (fun i => a i * ‖v i‖ ^ 2) ∧
      HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.outerKernel (φ i)) K ∧
      HasSum (fun i => (a i : ℂ) • rankOne ℂ (v i) (v i))
        (spatialPhysicalWilsonTransfer (S := S) (N := N) β) ∧
      (∀ i, (v i : WilsonLinkL2 N (SliceLink S)) = sliceToLp (φ i)) ∧
      (∀ U V, K (U,V) = ∫ W : SliceGaugeGroup (S := S) (N := N),
        (slabWilsonWeight β U V W : ℂ) ∂(vertexHaar S N)) := by
  have hSeed := wilsonKernelSquareExpansion (E := SliceLink S) (N := N) (β := β)
    hβ (sliceWeight (S := S) (N := N) β)
  rcases hSeed with ⟨I, a, b, ha, hb, ht, hu⟩
  obtain ⟨K, hK, hs⟩ := endpointProjectedExpansion (S := S) (N := N) (β := β) a b ha hb hu
  refine ⟨I, a, fun i => gaussContinuous (b i), fun i => gaussHilbertFeature (b i), K,
    ha, ?_, hK, ?_, ?_, hs⟩
  · exact summable_gaussHilbertFeature (S := S) (N := N) a b ha hb
  · exact physicalRankExpansion (S := S) (N := N) (β := β) a b ht
  · intro i
    exact gaussHilbertFeature_apply (S := S) (N := N) (b i)

set_option maxHeartbeats 800000 in
private theorem diagonalSeries_of_physicalWilsonFeatures {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) {ι : Type*} {I : Type*} (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N)))
    (a : I → ℝ) (φ : I → C(SliceSpace S N, ℂ)) (v : I → gaugeFixed (S := S) (N := N))
    (K : C((SliceSpace S N × SliceSpace S N), ℂ))
    (ha : ∀ w, 0 ≤ a w) (hm : Summable (fun w => a w * ‖v w‖ ^ 2))
    (hKseries : HasSum (fun w => (a w : ℂ) • projectedOuter (φ w)) K)
    (hT : HasSum (fun w => (a w : ℂ) • rankOne ℂ (v w) (v w))
      (spatialPhysicalWilsonTransfer (S := S) (N := N) β))
    (hv : ∀ w, (v w : WilsonLinkL2 N (SliceLink S)) = sliceToLp (φ w))
    (hSlab : ∀ U V, K (U,V) = ∫ W : SliceGaugeGroup (S := S) (N := N),
      (slabWilsonWeight β U V W : ℂ) ∂(vertexHaar S N)) :
    HasSum (fun j => ⟪e j, (spatialPhysicalWilsonTransfer β ^ (n + 1)) (e j)⟫_ℂ)
      (∫ V : ZMod (n + 1) → SliceSpace S N, ∏ t : ZMod (n + 1),
        (∫ W : SliceGaugeGroup (S := S) (N := N), (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ)
          ∂(vertexHaar S N)) ∂(Measure.pi fun _ : ZMod (n + 1) => sunProductHaar N (SliceLink S))) := by
  let μ := sunProductHaar N (SliceLink S)
  let G := gaugeFixed (S := S) (N := N)
  let H : Type := WilsonLinkL2 N (SliceLink S)
  let T : G →L[ℂ] G := spatialPhysicalWilsonTransfer β
  let A : C(SliceSpace S N, ℂ) → C(SliceSpace S N, ℂ) :=
    fun f => gaussContinuous (wilsonTransferContinuous β (sliceWeight β) (sliceToLp f))
  have hA (f : C(SliceSpace S N, ℂ)) (u : SliceSpace S N) :
      A f u = ∫ x, K (u,x) * f x ∂μ := by
    change gaussContinuous (wilsonTransferContinuous β (sliceWeight β) (sliceToLp f)) u = _
    rw [gaussContinuous_wilsonTransfer_integral hβ]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) f] with x hx
    rw [hSlab, hx]
  have hIter (i : I) (m : ℕ) : ((T ^ m) (v i) : H) = sliceToLp (A^[m] (φ i)) := by
    induction m with
    | zero => simpa only [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq] using hv i
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (spatialPhysicalWilsonTransfer β ((T ^ m) (v i)) : H) = _
      rw [coe_spatialPhysicalWilsonTransfer, ih, Function.iterate_succ_apply']
  have hPair (i : I) : ⟪v i, (T ^ n) (v i)⟫_ℂ =
      ∫ x, star (φ i x) * (A^[n] (φ i)) x ∂μ := by
    rw [G.coe_inner, hv i, hIter i n, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) (φ i),
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) (A^[n] (φ i))] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
    exact mul_comm _ _
  have hLoop := FiniteKernelTrace.closedPath_hasSum_diagonal μ K A hA a φ v ha hm
    hKseries T hT n hPair e
  rw [← FiniteKernelTrace.integral_zmod_closedPath μ (⇑K) n] at hLoop
  simpa only [hSlab] using hLoop

set_option maxHeartbeats 650000 in
/-- All Hilbert-basis diagonal sums of the positive physical transfer power
equal the genuine periodic Wilson slab integral. The finite Wilson action
is reindexed into these slabs in WilsonPeriodicPartition. -/
theorem spatialPhysicalWilsonTransfer_hasSum_periodicKernel {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) {ι : Type*} (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, (spatialPhysicalWilsonTransfer β ^ (n + 1)) (e j)⟫_ℂ)
      (∫ V : ZMod (n + 1) → SliceSpace S N, ∏ t : ZMod (n + 1),
        (∫ W : SliceGaugeGroup (S := S) (N := N), (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ)
          ∂(vertexHaar S N)) ∂(Measure.pi fun _ : ZMod (n + 1) => sunProductHaar N (SliceLink S))) := by
  obtain ⟨I, a, φ, v, K, ha, hv, hK, ht, heq, hs⟩ :=
    spatialPhysicalWilsonTransfer_squareExpansion (S := S) (N := N) hβ
  exact diagonalSeries_of_physicalWilsonFeatures (S := S) (N := N) hβ n e a φ v K ha hv hK ht heq hs

/-- The actual physical transfer on a continuously represented state. -/
theorem coe_spatialPhysicalWilsonTransfer_toLp (β : ℝ) (q : C(SliceSpace S N, ℂ))
    (f : gaugeFixed (S := S) (N := N)) (hf : f.1 = sliceToLp q) :
    (spatialPhysicalWilsonTransfer β f).1 =
      sliceToLp (gaussContinuous (wilsonTransferContinuous β (sliceWeight β) (sliceToLp q))) := by
  rw [coe_spatialPhysicalWilsonTransfer, hf]

end PhysicalProjection

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
