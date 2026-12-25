module

public import TruthMines.Results.NewtonResistance.RimGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four phases suffice. Averaging at each point cancels the linear
variation and makes each squared mode exactly half the squared amplitude. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

def mean (c : ℂ) (f : ℂ → ℝ) :=
  (f c + f (-c) + f (Complex.I * c) + f (-(Complex.I * c))) / 4

theorem mean_shift_le {c : ℂ} {f g : ℂ → ℝ} {a : ℝ}
    (h : ∀ z, ‖z‖ = ‖c‖ → f z - a ≤ g z) :
    mean c f - a ≤ mean c g := by
  unfold mean
  linarith [h c rfl, h (-c) (by simp), h (Complex.I * c) (by simp),
    h (-(Complex.I * c)) (by simp)]

theorem mean_nonneg (c : ℂ) {f : ℂ → ℝ} (h : ∀ z, 0 ≤ f z) : 0 ≤ mean c f := by
  unfold mean
  linarith [h c, h (-c), h (Complex.I * c), h (-(Complex.I * c))]

theorem realize_mean (c : ℂ) (f : ℂ → ℝ) :
    ∃ z, ‖z‖ = ‖c‖ ∧ mean c f ≤ f z := by
  by_contra! h
  have hc := h c rfl
  have hn := h (-c) (by simp)
  have hi := h (Complex.I * c) (by simp)
  have hm := h (-(Complex.I * c)) (by simp)
  unfold mean at *
  linarith

theorem mean_integral (c : ℂ) (f : ℂ → ℂ → ℝ) (h : ∀ z, IntegrableOn (f z) disk) :
    IntegrableOn (fun x => mean c (fun z => f z x)) disk ∧
    (∫ x in disk, mean c (fun z => f z x)) = mean c (fun z => ∫ x in disk, f z x) := by
  have h2 := Integrable.add (h c) (h (-c))
  have h3 := h2.add (h (Complex.I * c))
  have h4 := h3.add (h (-(Complex.I * c)))
  refine ⟨h4.div_const 4, ?_⟩
  unfold mean
  erw [integral_div, integral_add h3 (h _), integral_add h2 (h _), integral_add (h _) (h _)]

def expansion (L : ℝ) (n : ℕ) (x c : ℂ) :=
  quadratic (shift L n c x) (transverse L n c x)

/-- Rotating the phase picks the other component of the unit direction. -/
theorem mean_expansion (L : ℝ) (n : ℕ) (c : ℂ) {x : ℂ} (hx : 0 < ‖x‖) :
    mean c (expansion L n x) = 1 / 2 + depth L x / 2 - depth L x ^ 2 / 4 +
      ‖c‖ ^ 2 / 8 * (((n : ℝ) * window L (depth L x) / ‖x‖) ^ 2 -
        (L - 2 * depth L x) ^ 2) := by
  have hh : ‖c‖ ^ 2 = (mode n c x).re ^ 2 + (mode n c x).im ^ 2 := by
    rw [← coordinates, mode_norm n c hx]
  have hi : mode n (Complex.I * c) x = Complex.I * mode n c x := mul_assoc _ _ _
  have hn (z : ℂ) : mode n (-z) x = -mode n z x := neg_mul _ _
  rw [hh]
  simp only [mean, expansion, quadratic, shift, transverse, hn, hi, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

end TruthMines.Results.NewtonResistance
