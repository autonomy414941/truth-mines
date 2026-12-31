module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# True square majority-colour estimate via slicing

The estimate is for Euclidean area on the square and real 0/1
measurable functions. The variation-on-slices corollary uses actual
Mathlib one-dimensional bounded variation. The later geometric
comparison of these directional variations with polygonal interface
length is deliberately not assumed or asserted here.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

/-- Unweighted Euclidean area on one closed grid square. -/
def squareMeasure (a b h : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Icc a (a+h) ×ˢ Icc b (b+h))

/-- Area of the colour changed by the best of the two constant
colourings of a grid square. For an indicator function this is the area
of the minority colour, measured in the actual Lebesgue measure. -/
def squareMajorityError (a b h : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  min (∫ p, |f p - 0| ∂squareMeasure a b h)
      (∫ p, |f p - 1| ∂squareMeasure a b h)

private theorem intervalMeasure_real_univ (a h : ℝ) (hh : 0 < h) :
    ((volume : Measure ℝ).restrict (Icc a (a+h))).real univ = h := by
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
  simp [ENNReal.toReal_ofReal hh.le]

/-- For a genuine indicator, the error is the unweighted area of its
minority colour. Both terms use the same actual square measure. -/
theorem squareMajorityError_indicator (a b h : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    squareMajorityError a b h (s.indicator (fun _ ↦ (1:ℝ))) =
      min ((squareMeasure a b h).real s) ((squareMeasure a b h).real sᶜ) := by
  classical
  have h0 : (fun p ↦ |s.indicator (fun _ ↦ (1:ℝ)) p - 0|) =
      s.indicator (fun _ ↦ (1:ℝ)) := by
    funext p
    by_cases hp : p ∈ s <;> simp [hp]
  have h1 : (fun p ↦ |s.indicator (fun _ ↦ (1:ℝ)) p - 1|) =
      sᶜ.indicator (fun _ ↦ (1:ℝ)) := by
    funext p
    by_cases hp : p ∈ s <;> simp [hp]
  rw [squareMajorityError, h0, h1, integral_indicator hs, integral_indicator hs.compl]
  simp

/-- Horizontal and vertical measurable slice oscillation majorants
bound the majority-colour area error by mesh size times the sum of
their integrals. Only actual comparisons of values on a slice enter
the estimate; no polygon or regularity theory is assumed here. -/
theorem squareMajorityError_le_slices (a b h : ℝ) (hh : 0 < h)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hcolor : ∀ p, f p = 0 ∨ f p = 1)
    (A B : ℝ → ℝ)
    (hAint : IntegrableOn A (Icc b (b+h))) (hBint : IntegrableOn B (Icc a (a+h)))
    (hA : ∀ y ∈ Icc b (b+h), ∀ x ∈ Icc a (a+h), ∀ x' ∈ Icc a (a+h),
      |f (x,y) - f (x',y)| ≤ A y)
    (hB : ∀ x ∈ Icc a (a+h), ∀ y ∈ Icc b (b+h), ∀ y' ∈ Icc b (b+h),
      |f (x,y) - f (x,y')| ≤ B x) :
    squareMajorityError a b h f ≤
      h * ((∫ y in Icc b (b+h), A y) + ∫ x in Icc a (a+h), B x) := by
  let I := Icc a (a+h)
  let J := Icc b (b+h)
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure ℝ).restrict J
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hμ : μ.real univ = h := intervalMeasure_real_univ a h hh
  have hν : ν.real univ = h := intervalMeasure_real_univ b h hh
  have hprod : μ.prod ν = squareMeasure a b h := by
    simp only [μ, ν, Measure.prod_restrict, squareMeasure, I, J]
    rfl
  have hmass : (μ.prod ν).real univ = h*h := by
    change ((μ.prod ν) univ).toReal = h*h
    rw [← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    exact congrArg₂ (· * ·) hμ hν
  have hAE : ∀ᵐ p ∂μ.prod ν, p ∈ I ×ˢ J := by
    rw [hprod, squareMeasure]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  let E : ℝ → ℝ := fun c ↦ ∫ p, |f p-c| ∂μ.prod ν
  let m : ℝ := min (E 0) (E 1)
  change squareMajorityError a b h f ≤ _
  have heq : squareMajorityError a b h f = m := by
    simp [squareMajorityError, m, E, hprod]
  rw [heq]
  change m ≤ h * ((∫ y, A y ∂ν) + ∫ x, B x ∂μ)
  have hIntErr (c : ℝ) (hc : c = 0 ∨ c = 1) : Integrable (fun p ↦ |f p-c|) (μ.prod ν) := by
    apply Integrable.of_mem_Icc 0 1 (by fun_prop)
    filter_upwards with p
    rcases hcolor p with hp | hp <;> rcases hc with hc | hc <;> simp [hp,hc]
  let y0 := b + h / 2
  have hy0 : y0 ∈ J := by
    dsimp [y0,J]
    constructor <;> linarith
  have hpoint (x' : ℝ) (hx' : x' ∈ I) :
      m ≤ h * (∫ y, A y ∂ν) + h*h * B x' := by
    let c := f (x',y0)
    have hc : c = 0 ∨ c = 1 := hcolor _
    have hm : m ≤ E c := by
      rcases hc with h0 | h1
      · rw [h0]; exact min_le_left _ _
      · rw [h1]; exact min_le_right _ _
    refine hm.trans ?_
    have hIntA : Integrable (fun p : ℝ × ℝ ↦ A p.2) (μ.prod ν) :=
      hAint.comp_snd μ
    have hIntC : Integrable (fun _ : ℝ × ℝ ↦ B x') (μ.prod ν) := integrable_const _
    have hle : E c ≤ ∫ p, A p.2 + B x' ∂μ.prod ν := by
      apply integral_mono_ae (hIntErr c hc) (hIntA.add hIntC)
      filter_upwards [hAE] with p hp
      calc
        |f p - c| ≤ |f p - f (x',p.2)| + |f (x',p.2) - c| := abs_sub_le _ _ _
        _ ≤ A p.2 + B x' := add_le_add
          (hA p.2 hp.2 p.1 hp.1 x' hx')
          (hB x' hx' p.2 hp.2 y0 hy0)
    rw [integral_add hIntA hIntC, integral_fun_snd, integral_const, hμ, hmass,
      smul_eq_mul, smul_eq_mul] at hle
    exact hle
  have hle : (∫ _ : ℝ, m ∂μ) ≤
      ∫ x', h * (∫ y, A y ∂ν) + h*h * B x' ∂μ := by
    apply integral_mono_ae (integrable_const m)
      ((integrable_const _).add (hBint.const_mul _))
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := I) measurableSet_Icc] with x' hx'
    exact hpoint x' hx'
  rw [integral_const, integral_add (integrable_const _) (hBint.const_mul _),
    integral_const, integral_const_mul, hμ, smul_eq_mul, smul_eq_mul] at hle
  apply le_of_mul_le_mul_left _ hh
  simpa only [mul_add, mul_assoc] using hle

/-- The actual one-dimensional bounded-variation form of the grid
majority estimate. The horizontal and vertical variations are the
native `eVariationOn`; their integrability and finiteness are explicit
geometric input at this stage. -/
theorem squareMajorityError_le_variation (a b h : ℝ) (hh : 0 < h)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hcolor : ∀ p, f p = 0 ∨ f p = 1)
    (hBVx : ∀ y ∈ Icc b (b+h), BoundedVariationOn (fun x ↦ f (x,y)) (Icc a (a+h)))
    (hBVy : ∀ x ∈ Icc a (a+h), BoundedVariationOn (fun y ↦ f (x,y)) (Icc b (b+h)))
    (hAint : IntegrableOn (fun y ↦ (eVariationOn (fun x ↦ f (x,y)) (Icc a (a+h))).toReal)
      (Icc b (b+h)))
    (hBint : IntegrableOn (fun x ↦ (eVariationOn (fun y ↦ f (x,y)) (Icc b (b+h))).toReal)
      (Icc a (a+h))) :
    squareMajorityError a b h f ≤ h *
      ((∫ y in Icc b (b+h), (eVariationOn (fun x ↦ f (x,y)) (Icc a (a+h))).toReal) +
      ∫ x in Icc a (a+h), (eVariationOn (fun y ↦ f (x,y)) (Icc b (b+h))).toReal) := by
  apply squareMajorityError_le_slices a b h hh f hf hcolor _ _ hAint hBint
  · intro y hy x hx x' hx'
    exact Real.dist_eq _ _ ▸ (hBVx y hy).dist_le hx hx'
  · intro x hx y hy y' hy'
    exact Real.dist_eq _ _ ▸ (hBVy x hx).dist_le hy hy'

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator
