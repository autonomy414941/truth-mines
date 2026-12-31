module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorFixedMesh
public import Mathlib.Analysis.Calculus.Deriv.Basic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorPolygonEstimate
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Square majority estimate for actual smooth interface arcs

The curve on each parameter interval has genuine first derivatives and
continuous speed. Clipping an arc to a closed square means restricting
to the actual preimage, with no assumption that this is an interval.
Mathlib's one-dimensional Jacobian upper bound applies to each
coordinate projection even when it is not injective.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal BigOperators Topology
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

/-- A parametrized C¹ arc on the closed unit interval. Its scalar
coordinates extend continuously to the real line; only derivatives
within the unit interval are required. -/
structure SeparatorArc where
  x : ℝ → ℝ
  y : ℝ → ℝ
  dx : ℝ → ℝ
  dy : ℝ → ℝ
  continuous_x : Continuous x
  continuous_y : Continuous y
  continuousOn_dx : ContinuousOn dx (Icc 0 1)
  continuousOn_dy : ContinuousOn dy (Icc 0 1)
  hasDeriv_x : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (dx t) (Icc 0 1) t
  hasDeriv_y : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (dy t) (Icc 0 1) t

namespace SeparatorArc

/-- The actual point of the planar curve. -/
def point (γ : SeparatorArc) (t : ℝ) : ℝ × ℝ := (γ.x t, γ.y t)

/-- The actual Euclidean speed, not the maximum norm of the product. -/
def speed (γ : SeparatorArc) (t : ℝ) : ℝ :=
  Real.sqrt ((γ.dx t)^2 + (γ.dy t)^2)

theorem continuous_point (γ : SeparatorArc) : Continuous γ.point :=
  γ.continuous_x.prodMk γ.continuous_y

theorem continuousOn_speed (γ : SeparatorArc) :
    ContinuousOn γ.speed (Icc 0 1) :=
  Real.continuous_sqrt.comp_continuousOn
    ((γ.continuousOn_dx.pow 2).add (γ.continuousOn_dy.pow 2))

theorem speed_nonneg (γ : SeparatorArc) (t : ℝ) : 0 ≤ γ.speed t := Real.sqrt_nonneg _

theorem abs_dx_le_speed (γ : SeparatorArc) (t : ℝ) : |γ.dx t| ≤ γ.speed t :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (γ.dy t)])

theorem abs_dy_le_speed (γ : SeparatorArc) (t : ℝ) : |γ.dy t| ≤ γ.speed t :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (γ.dx t)])

/-- The genuine compact parameter set on which the arc meets a given
closed region. It may have multiple connected components. -/
def clip (γ : SeparatorArc) (C : Set (ℝ × ℝ)) : Set ℝ :=
  Icc 0 1 ∩ γ.point ⁻¹' C

theorem clip_compact (γ : SeparatorArc) {C : Set (ℝ × ℝ)} (hC : IsClosed C) :
    IsCompact (γ.clip C) :=
  isCompact_Icc.inter_right (hC.preimage γ.continuous_point)

theorem clip_subset (γ : SeparatorArc) (C : Set (ℝ × ℝ)) : γ.clip C ⊆ Icc 0 1 :=
  inter_subset_left

/-- Euclidean length traversed while in the actual closed region. -/
def clippedArcLength (γ : SeparatorArc) (C : Set (ℝ × ℝ)) : ℝ :=
  ∫ t in γ.clip C, γ.speed t

/-- The genuine original weighted arc integral. -/
def weightedArcLength (γ : SeparatorArc) (w : ℝ × ℝ → ℝ) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, w (γ.point t) * γ.speed t

end SeparatorArc

private theorem image_measure_le_integral_abs {f v : ℝ → ℝ} {S : Set ℝ}
    (hS : IsCompact S) (hv : ContinuousOn v S)
    (hd : ∀ t ∈ S, HasDerivWithinAt f (v t) S t) :
    (volume : Measure ℝ).real (f '' S) ≤ ∫ t in S, |v t| := by
  have h := addHaar_image_le_lintegral_abs_det_fderiv (volume : Measure ℝ)
    hS.measurableSet (fun t ht ↦ (hd t ht).hasFDerivWithinAt)
  simp only [ContinuousLinearMap.det_toSpanSingleton] at h
  have hi : IntegrableOn (fun t ↦ |v t|) S :=
    (continuous_abs.comp_continuousOn hv).integrableOn_compact hS
  have heq := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun t ↦ abs_nonneg (v t))
  rw [← heq] at h
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hnn : 0 ≤ ∫ t in S, |v t| := integral_nonneg fun _ ↦ abs_nonneg _
  simpa only [measureReal_def, ENNReal.toReal_ofReal hnn] using hle

/-- The horizontal-coordinate image of an arc clipped to a closed
region has length at most the genuine clipped Euclidean arc length. -/
theorem SeparatorArc.x_image_measure_le (γ : SeparatorArc) {C : Set (ℝ × ℝ)} (hC : IsClosed C) :
    (volume : Measure ℝ).real (γ.x '' γ.clip C) ≤ γ.clippedArcLength C := by
  have hk := γ.clip_compact hC
  have hs := γ.clip_subset C
  have h := image_measure_le_integral_abs hk (γ.continuousOn_dx.mono hs)
    (fun t ht ↦ (γ.hasDeriv_x t (hs ht)).mono hs)
  apply h.trans
  apply integral_mono ((continuous_abs.comp_continuousOn (γ.continuousOn_dx.mono hs)).integrableOn_compact hk)
    ((γ.continuousOn_speed.mono hs).integrableOn_compact hk)
  exact γ.abs_dx_le_speed

/-- The corresponding vertical-coordinate image estimate. -/
theorem SeparatorArc.y_image_measure_le (γ : SeparatorArc) {C : Set (ℝ × ℝ)} (hC : IsClosed C) :
    (volume : Measure ℝ).real (γ.y '' γ.clip C) ≤ γ.clippedArcLength C := by
  have hk := γ.clip_compact hC
  have hs := γ.clip_subset C
  have h := image_measure_le_integral_abs hk (γ.continuousOn_dy.mono hs)
    (fun t ht ↦ (γ.hasDeriv_y t (hs ht)).mono hs)
  apply h.trans
  apply integral_mono ((continuous_abs.comp_continuousOn (γ.continuousOn_dy.mono hs)).integrableOn_compact hk)
    ((γ.continuousOn_speed.mono hs).integrableOn_compact hk)
  exact γ.abs_dy_le_speed

variable {ι : Type*}

private def arcProjectionMajorant (s : Finset ι) (C : ι → Set ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, (C i).indicator (fun _ ↦ (1:ℝ)) x

private theorem arcProjectionMajorant_nonneg (s : Finset ι) (C : ι → Set ℝ) (x : ℝ) :
    0 ≤ arcProjectionMajorant s C x :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private theorem one_le_arcProjectionMajorant (s : Finset ι) (C : ι → Set ℝ)
    {i : ι} (hi : i ∈ s) {x : ℝ} (hx : x ∈ C i) :
    1 ≤ arcProjectionMajorant s C x := by
  have h := Finset.single_le_sum
    (fun j (_ : j ∈ s) ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    hi (f := fun j ↦ (C j).indicator (fun _ ↦ (1:ℝ)) x)
  simpa [arcProjectionMajorant, hx] using h

private theorem arcProjectionMajorant_integrableOn (s : Finset ι) (C : ι → Set ℝ)
    (hC : ∀ i ∈ s, IsCompact (C i)) (a b : ℝ) :
    IntegrableOn (arcProjectionMajorant s C) (Icc a b) := by
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  unfold arcProjectionMajorant IntegrableOn
  apply integrable_finsetSum
  intro i hi
  exact (integrable_const (1:ℝ)).indicator (hC i hi).measurableSet

private theorem arcProjectionMajorant_integral_le (s : Finset ι) (C : ι → Set ℝ)
    (hC : ∀ i ∈ s, IsCompact (C i)) (a b : ℝ) :
    (∫ x in Icc a b, arcProjectionMajorant s C x) ≤ ∑ i ∈ s, (volume : Measure ℝ).real (C i) := by
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  unfold arcProjectionMajorant
  rw [integral_finsetSum s (fun i hi ↦ (integrable_const (1:ℝ)).indicator (hC i hi).measurableSet)]
  apply Finset.sum_le_sum
  intro i hi
  rw [integral_indicator (hC i hi).measurableSet, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply (hC i hi).measurableSet]
  exact ENNReal.toReal_mono (hC i hi).measure_lt_top.ne (measure_mono inter_subset_left)

/-- True square majority-area estimate for genuine C¹ frontier arcs.
The projection of each actual clipped arc is measured using the
one-dimensional Jacobian upper bound. No finite number of intersections
of an arc with a square boundary is assumed. -/
theorem squareMajorityError_le_arcCover (a b h : ℝ) (hh : 0 < h)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (s : Finset ι) (arcs : ι → SeparatorArc)
    (hcover : frontier E ∩ (Icc a (a+h) ×ˢ Icc b (b+h)) ⊆
      ⋃ i ∈ s, (arcs i).point '' Icc (0:ℝ) 1) :
    squareMajorityError a b h (E.indicator (fun _ ↦ (1:ℝ))) ≤
      2*h * ∑ i ∈ s, (arcs i).clippedArcLength (Icc a (a+h) ×ˢ Icc b (b+h)) := by
  classical
  let C : Set (ℝ × ℝ) := Icc a (a+h) ×ˢ Icc b (b+h)
  have hC : IsClosed C := isClosed_Icc.prod isClosed_Icc
  let X (i : ι) := (arcs i).x '' (arcs i).clip C
  let Y (i : ι) := (arcs i).y '' (arcs i).clip C
  have hX (i : ι) (_ : i ∈ s) : IsCompact (X i) :=
    ((arcs i).clip_compact hC).image (arcs i).continuous_x
  have hY (i : ι) (_ : i ∈ s) : IsCompact (Y i) :=
    ((arcs i).clip_compact hC).image (arcs i).continuous_y
  let f : ℝ × ℝ → ℝ := E.indicator (fun _ ↦ 1)
  let A := arcProjectionMajorant s Y
  let B := arcProjectionMajorant s X
  have hcolor (z : ℝ × ℝ) : f z = 0 ∨ f z = 1 := indicator_colour E z
  have habs (z z' : ℝ × ℝ) : |f z-f z'| ≤ 1 := by
    rcases hcolor z with hz | hz <;> rcases hcolor z' with hz' | hz' <;> simp [hz,hz']
  have hA : ∀ y ∈ Icc b (b+h), ∀ x ∈ Icc a (a+h), ∀ x' ∈ Icc a (a+h),
      |f (x,y)-f (x',y)| ≤ A y := by
    intro y hy x hx x' hx'
    by_cases heq : f (x,y) = f (x',y)
    · simpa [heq] using arcProjectionMajorant_nonneg s Y y
    · obtain ⟨z,hz,hfront⟩ := frontier_on_colour_change heq
      have hzprod := Prod.segment_subset (𝕜 := ℝ) (x,y) (x',y) hz
      have hz2 : z.2 = y := by simpa using hzprod.2
      have hz1 : z.1 ∈ Icc a (a+h) := (convex_Icc a (a+h)).segment_subset hx hx' hzprod.1
      have hzC : z ∈ C := ⟨hz1,by simpa [hz2] using hy⟩
      obtain ⟨i,hi,t,ht,hte⟩ := Set.mem_iUnion₂.mp (hcover ⟨hfront,hzC⟩)
      have hpj : y ∈ Y i := ⟨t,⟨ht,by change (arcs i).point t ∈ C; rw [hte]; exact hzC⟩,
        by simpa [SeparatorArc.point] using (congrArg Prod.snd hte).trans hz2⟩
      exact (habs _ _).trans (one_le_arcProjectionMajorant s Y hi hpj)
  have hB : ∀ x ∈ Icc a (a+h), ∀ y ∈ Icc b (b+h), ∀ y' ∈ Icc b (b+h),
      |f (x,y)-f (x,y')| ≤ B x := by
    intro x hx y hy y' hy'
    by_cases heq : f (x,y) = f (x,y')
    · simpa [heq] using arcProjectionMajorant_nonneg s X x
    · obtain ⟨z,hz,hfront⟩ := frontier_on_colour_change heq
      have hzprod := Prod.segment_subset (𝕜 := ℝ) (x,y) (x,y') hz
      have hz1 : z.1 = x := by simpa using hzprod.1
      have hz2 : z.2 ∈ Icc b (b+h) := (convex_Icc b (b+h)).segment_subset hy hy' hzprod.2
      have hzC : z ∈ C := ⟨by simpa [hz1] using hx,hz2⟩
      obtain ⟨i,hi,t,ht,hte⟩ := Set.mem_iUnion₂.mp (hcover ⟨hfront,hzC⟩)
      have hpj : x ∈ X i := ⟨t,⟨ht,by change (arcs i).point t ∈ C; rw [hte]; exact hzC⟩,
        by simpa [SeparatorArc.point] using (congrArg Prod.fst hte).trans hz1⟩
      exact (habs _ _).trans (one_le_arcProjectionMajorant s X hi hpj)
  have hr := squareMajorityError_le_slices a b h hh f (measurable_const.indicator hE)
      hcolor A B (arcProjectionMajorant_integrableOn s Y hY b (b+h))
      (arcProjectionMajorant_integrableOn s X hX a (a+h)) hA hB
  refine hr.trans ?_
  have ha := arcProjectionMajorant_integral_le s Y hY b (b+h)
  have hb := arcProjectionMajorant_integral_le s X hX a (a+h)
  have ha' : (∫ y in Icc b (b+h), A y) ≤ ∑ i ∈ s, (arcs i).clippedArcLength C :=
    ha.trans (Finset.sum_le_sum fun i _ ↦ (arcs i).y_image_measure_le hC)
  have hb' : (∫ x in Icc a (a+h), B x) ≤ ∑ i ∈ s, (arcs i).clippedArcLength C :=
    hb.trans (Finset.sum_le_sum fun i _ ↦ (arcs i).x_image_measure_le hC)
  calc
    _ ≤ h*((∑ i ∈ s, (arcs i).clippedArcLength C) + ∑ i ∈ s, (arcs i).clippedArcLength C) :=
      mul_le_mul_of_nonneg_left (add_le_add ha' hb') hh.le
    _ = _ := by ring

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator
