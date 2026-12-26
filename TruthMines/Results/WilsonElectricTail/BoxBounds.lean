module

public import TruthMines.Results.WilsonElectricTail.Slab

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

private theorem gram_pos {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (F : Y → X → ℝ)
    (hc : Continuous (Function.uncurry F)) (hf : ∀ y x, 0 < F y x) (l r : X) :
    0 < ∫ y, F y l * F y r ∂μ := by
  have ht (x : X) : Continuous (fun y => F y x) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hp y := mul_pos (hf y l) (hf y r)
  have hs : Function.support (fun y => F y l * F y r) = Set.univ :=
    Set.eq_univ_of_forall fun y => (hp y).ne'
  apply (integral_pos_iff_support_of_nonneg
    (f := fun y => F y l * F y r) (fun y => (hp y).le) (cInt ((ht l).mul (ht r)))).mpr
  rw [hs, measure_univ]
  exact zero_lt_one

namespace Box

variable (B : Box) {b : ℝ}

theorem opposite_rp (hb : 0 ≤ b) : RP (B.opposite b) := by
  unfold opposite
  by_cases h : B.odd = true
  · simp only [h, ↓reduceIte]
    exact RP.gram B.dl (B.cap b) (B.cCap b)
  · simp only [h]
    exact RP.prod Finset.univ (fun p (x y : B.Half) => W b (B.far p x * (B.far p y)⁻¹))
      fun p _ => RP.wilson hb (B.cFar p)

theorem opposite_pos (b : ℝ) (l r : B.Half) : 0 < B.opposite b l r := by
  unfold opposite
  split
  · exact gram_pos B.dl (B.cap b) (B.cCap b) (B.cap_pos b) l r
  · exact Finset.prod_pos fun _ _ => W_pos _ _

theorem exterior_rp (hb : 0 ≤ b) : RP (B.exterior b) := by
  have h := RP.prod B.remainder (fun p (x y : B.Half) => W b (B.near p x * (B.near p y)⁻¹))
    fun p _ => RP.wilson hb (B.cNear p)
  exact ((RP.sq (B.cInside b)).mul (B.opposite_rp hb)).mul h

theorem exterior_pos (b : ℝ) (l r : B.Half) : 0 < B.exterior b l r :=
  mul_pos (mul_pos (mul_pos (B.inside_pos _ _) (B.inside_pos _ _)) (B.opposite_pos _ _ _))
    (Finset.prod_pos fun _ _ => W_pos _ _)

theorem bounds (hb : 0 < b) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    0 < B.Z b ∧ lowerSize b n ≤ B.prob b n ∧
      B.prob b n ≤ Real.exp (72*b) * upperSize b R n :=
  compare B.dh hb hR (B.exterior_rp hb.le) (B.exterior_pos b) B.regular n

end Box

end TruthMines.Results.WilsonElectricTail
