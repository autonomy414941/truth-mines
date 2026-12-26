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

/-- Use the same features for the continuous raw kernel and its operator on Haar L². -/
private theorem rawWilsonSlabExpansion {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (I : Type) (a : I → ℝ) (b : I → C(Cfg, ℂ)), (∀ i, 0 ≤ a i) ∧
      Summable (fun i => a i * ‖b i‖ ^ 2) ∧
      HasSum (fun i => (a i : ℂ) • rankOne ℂ (sliceToLp (b i)) (sliceToLp (b i)))
        (wilsonTransferL2 β (sliceWeight β)) ∧
      HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (b i) (b i))
        (rawWilsonSlabKernel (S := S) (N := N) β) := by
  obtain ⟨I, a, b, ha, hb, ht, hp⟩ := wilsonKernelSquareExpansion (E := SliceLink S) (N := N)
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
  exact ⟨I, a, b, ha, hb, ht, hEq ▸ hSum.hasSum⟩

/-- The canonical raw kernel has an absolutely norm-summable expansion
using the same words as the Wilson transfer. -/
theorem rawWilsonSlabKernel_hasSum_square {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (I : Type) (a : I → ℝ) (b : I → C(Cfg, ℂ)), (∀ i, 0 ≤ a i) ∧
      Summable (fun i => a i * ‖b i‖ ^ 2) ∧
      HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (b i) (b i))
        (rawWilsonSlabKernel (S := S) (N := N) β) := by
  obtain ⟨I, a, b, ha, hb, _, hK⟩ := rawWilsonSlabExpansion (S := S) (N := N) hβ
  exact ⟨I, a, b, ha, hb, hK⟩

theorem compress_pairedRankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : Submodule ℂ H) [G.HasOrthogonalProjection] (u v : H) :
    G.orthogonalProjectionOnto.comp ((rankOne ℂ u v).comp G.subtypeL) =
      rankOne ℂ (G.orthogonalProjectionOnto u) (G.orthogonalProjectionOnto v) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, Submodule.subtypeL_apply, map_smul,
    G.inner_orthogonalProjectionOnto_eq_of_mem_right]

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
    rw [map_smul, hC, compress_pairedRankOne]
  simpa only [Function.comp_apply, hc, hC] using C.hasSum h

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

private theorem gaussKernel_raw_apply (β : ℝ) (U V : Cfg) :
    gaussKernel (rawWilsonSlabKernel β) (U,V) =
      ∫ W : Gg, (slabWilsonWeight β U V W : ℂ) ∂νg := by
  rw [gaussKernel_eq_temporal_integral _ (rawWilsonSlabKernel_gaugeBoth β)]
  simp only [rawWilsonSlabKernel_withLinks]

private theorem gaussKernel_hasSum_square {I : Type} (a : I → ℝ) (b : I → C(Cfg, ℂ))
    (K : C(Cfg × Cfg, ℂ))
    (h : HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.pairedOuterKernel (b i) (b i)) K) :
    HasSum (fun i => (a i : ℂ) • FiniteKernelTrace.outerKernel (gaussContinuous (b i)))
      (gaussKernel K) := by
  simpa only [Function.comp_apply, map_smul, gaussKernel_pairKernel,
    FiniteKernelTrace.outerKernel] using gaussKernel.hasSum h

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
        (slabWilsonWeight β U V W : ℂ) ∂(vertexHaar S N)) :=
  (rawWilsonSlabExpansion (S := S) (N := N) hβ).elim fun I hI =>
  hI.elim fun a ha => ha.elim fun b h =>
  ⟨I, a, fun i => gaussContinuous (b i), fun i => gaussHilbertFeature (b i),
    gaussKernel (rawWilsonSlabKernel β), h.1, summable_gaussHilbertFeature a b h.1 h.2.1,
    gaussKernel_hasSum_square a b _ h.2.2.2, physicalRankExpansion (β := β) a b h.2.2.1,
    fun i => gaussHilbertFeature_apply (b i), gaussKernel_raw_apply β⟩

private theorem diagonalSeries_of_physicalWilsonFeatures {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) {ι : Type*} {I : Type*} (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N)))
    (a : I → ℝ) (φ : I → C(SliceSpace S N, ℂ)) (v : I → gaugeFixed (S := S) (N := N))
    (K : C((SliceSpace S N × SliceSpace S N), ℂ))
    (ha : ∀ w, 0 ≤ a w) (hm : Summable (fun w => a w * ‖v w‖ ^ 2))
    (hKseries : HasSum (fun w => (a w : ℂ) • FiniteKernelTrace.outerKernel (φ w)) K)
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
