module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity

/-!
# A mixed four-kernel inequality for two endpoint laws

The crossed affinity of two different laws is bounded by the arithmetic
mean of their individual purities. We use both choices of which pair of
bands to integrate first.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity

open _root_.MeasureTheory MidbandAffinity ConditionalPrediction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {P Q R S : X × Y → ℝ}

private def block (P Q R S : X × Y → ℝ) (z : (X × Y) × (X × Y)) :=
  Real.sqrt ((P z.1 * Q z.2) * (R (swapBand z).1 * S (swapBand z).2))

private def first (ν : Measure Y) (P Q : X × Y → ℝ) (x : X × X) :=
  ∫ y, Real.sqrt (P (x.1,y) * Q (x.2,y)) ∂ν

private def second (μ : Measure X) (P Q : X × Y → ℝ) (y : Y × Y) :=
  ∫ x, Real.sqrt (P (x,y.1) * Q (x,y.2)) ∂μ

private theorem factor_first [SFinite ν] (hP : Law (μ.prod ν) P) (hR : Law (μ.prod ν) R)
    (Q S : X × Y → ℝ) (x : X × X) :
    (∫ y, (block P Q R S ∘ flatten) (x,y) ∂ν.prod ν) =
      first ν P R x * first ν S Q x := by
  unfold first
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with y
  change Real.sqrt ((P (x.1,y.1)*Q (x.2,y.2))*(R (x.2,y.1)*S (x.1,y.2))) = _
  rw [show (P (x.1,y.1)*Q (x.2,y.2))*(R (x.2,y.1)*S (x.1,y.2)) =
    (P (x.1,y.1)*R (x.2,y.1))*(S (x.1,y.2)*Q (x.2,y.2)) by ring,
    Real.sqrt_mul (mul_nonneg (hP.pos _) (hR.pos _))]

private theorem factor_second [SFinite μ] (hP : Law (μ.prod ν) P) (hS : Law (μ.prod ν) S)
    (Q R : X × Y → ℝ) (y : Y × Y) :
    (∫ x, (block P Q R S ∘ flatten) (x,y) ∂μ.prod μ) =
      second μ P S y * second μ R Q y := by
  unfold second
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  change Real.sqrt ((P (x.1,y.1)*Q (x.2,y.2))*(R (x.2,y.1)*S (x.1,y.2))) = _
  rw [show (P (x.1,y.1)*Q (x.2,y.2))*(R (x.2,y.1)*S (x.1,y.2)) =
    (P (x.1,y.1)*S (x.1,y.2))*(R (x.2,y.1)*Q (x.2,y.2)) by ring,
    Real.sqrt_mul (mul_nonneg (hP.pos _) (hS.pos _))]

variable [SFinite μ] [SFinite ν]

private theorem block_int (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q)
    (hR : Law (μ.prod ν) R) (hS : Law (μ.prod ν) S) :
    Integrable (block P Q R S ∘ flatten) ((μ.prod μ).prod (ν.prod ν)) :=
  preserve_flatten.integrable_comp_of_integrable
    (root_int (law_product hP hQ) ((law_product hR hS).relabel preserve_swapBand))

private theorem blocks (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q) :
    2 * (∫ z, (block P P Q Q ∘ flatten) z ∂(μ.prod μ).prod (ν.prod ν)) ≤
      (∫ z, (block P Q Q P ∘ flatten) z ∂(μ.prod μ).prod (ν.prod ν)) +
      (∫ z, (block Q P P Q ∘ flatten) z ∂(μ.prod μ).prod (ν.prod ν)) := by
  have h := block_int hP hP hQ hQ
  have h' := block_int hP hQ hQ hP
  have h'' := block_int hQ hP hP hQ
  rw [integral_prod _ h, integral_prod _ h', integral_prod _ h'', ← integral_const_mul,
    ← integral_add h'.integral_prod_left h''.integral_prod_left]
  apply integral_mono (h.integral_prod_left.const_mul 2)
    (h'.integral_prod_left.add h''.integral_prod_left)
  intro x
  simp only [Pi.add_apply, factor_first hP hQ, factor_first hQ hP]
  nlinarith [sq_nonneg (first ν P Q x - first ν Q P x)]

private theorem rows (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q) :
    2 * (∫ z, (block P Q Q P ∘ flatten) z ∂(μ.prod μ).prod (ν.prod ν)) ≤
      (∫ z, (block P P P P ∘ flatten) z ∂(μ.prod μ).prod (ν.prod ν)) +
      (∫ z, (block Q Q Q Q ∘ flatten) z ∂(μ.prod μ).prod (ν.prod ν)) := by
  have h := block_int hP hQ hQ hP
  have h' := block_int hP hP hP hP
  have h'' := block_int hQ hQ hQ hQ
  rw [integral_prod_symm _ h, integral_prod_symm _ h', integral_prod_symm _ h'',
    ← integral_const_mul, ← integral_add h'.integral_prod_right h''.integral_prod_right]
  apply integral_mono (h.integral_prod_right.const_mul 2)
    (h'.integral_prod_right.add h''.integral_prod_right)
  intro y
  simp only [Pi.add_apply, factor_second hP hP, factor_second hQ hQ]
  nlinarith [sq_nonneg (second μ P P y - second μ Q Q y)]

def cross (μ : Measure X) (ν : Measure Y) (P Q : X × Y → ℝ) :=
  affinity ((μ.prod ν).prod (μ.prod ν)) (twin P) (twin Q ∘ swapBand)

private theorem cross_eq (P Q : X × Y → ℝ) :
    cross μ ν P Q = ∫ z, (block P P Q Q ∘ flatten) z ∂(μ.prod μ).prod (ν.prod ν) :=
  (preserve_flatten.integral_comp' (block P P Q Q)).symm

theorem mixed (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q) :
    2 * cross μ ν P Q ≤ cross μ ν P P + cross μ ν Q Q := by
  rw [cross_eq, cross_eq, cross_eq]
  linarith only [blocks hP hQ, rows hP hQ, rows hQ hP]

end TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity
