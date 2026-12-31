module

public import TruthMines.Results.SobolevTransport.Radial
public import TruthMines.Results.WeightedFourier.BaseError

/-!
# The squared norm of a single weighted Fourier error
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness
open TruthMines.WeightedFourier

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Examples

variable {d N i : ℕ} [NeZero d] {h c : ℝ} {r : ℕ → ℝ} {U : ℕ → Pair d}

/-- Combine the Fourier normalization with the contraction used to fit each
mesh inside its dyadic annulus. -/
def dilation : ℝ := (6:ℝ)⁻¹ * (2*π)

lemma dilation_pos : 0 < dilation := by unfold dilation; positivity

def factorAt (h : ℝ) (ξ : Space d) := ‖ξ‖^(-(h+loss d))

omit [NeZero d] in
lemma factor_sq (h : ℝ) (ξ : Space d) (v : ℂ) :
    ‖factorAt h ξ • v‖^2 = ‖v‖^2 / ‖ξ‖^(2*h+(d:ℝ)) := by
  rw [factorAt,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,
    Real.rpow_neg (norm_nonneg _),inv_pow,square_power h d (norm_nonneg _),div_eq_inv_mul]

def signal (h a : ℝ) (i : ℕ) (V : Pair d) (ξ : Space d) : ℂ :=
  factorAt h ξ • (a • (charFun (move i V.l).μ (dilation • ξ) -
    charFun (move i V.r).μ (dilation • ξ)))

lemma signal_meas (h a : ℝ) (i : ℕ) (V : Pair d) : Measurable (signal h a i V) := by
  have hm (P : Law d) : Measurable (fun ξ : Space d => charFun P.μ (dilation • ξ)) :=
    stronglyMeasurable_charFun.measurable.comp (by fun_prop)
  exact (show Measurable (factorAt h (d := d)) by unfold factorAt; fun_prop).smul
    (((hm (move i V.l)).sub (hm (move i V.r))).const_smul a)

omit [NeZero d] in
lemma scaled_majorant (h : ℝ) (hc : 0 < c) (ξ : Space d) :
    c^(2*h+(d:ℝ)) * majorant h (c • ξ) =
      windowSize (h+loss d) (c * ‖ξ‖)^2 / ‖ξ‖^(2*h+(d:ℝ)) := by
  rw [majorant,norm_smul,Real.norm_of_nonneg hc.le,
    Real.mul_rpow hc.le (norm_nonneg _),← div_div,← mul_div_assoc,
    mul_div_cancel₀ _ (by positivity)]

lemma signal_le (H : Pattern U (h+loss d) r N) (hi : i < N) (a : ℝ) (ξ : Space d) :
    ‖signal h a i (U i) ξ‖^2 ≤
      (a * (4*r i^loss d))^2 *
        ((radius i*r i*dilation)^(2*h+(d:ℝ)) * majorant h ((radius i*r i*dilation) • ξ)) := by
  have hc := mul_pos (H.physical_pos i) dilation_pos
  rw [signal,factor_sq,norm_smul,moved_error,mul_pow,Real.norm_eq_abs,sq_abs,
    scaled_majorant h hc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := H.fourier i hi (radius i • dilation • ξ)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (radius_pos' _).le,
    Real.norm_of_nonneg dilation_pos.le,show r i * (radius i * (dilation * ‖ξ‖)) =
      radius i*r i*dilation*‖ξ‖ by ring] at he
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (sq_nonneg _)).trans_eq ?_
  unfold windowSize
  ring

def energyFactor (d : ℕ) (h : ℝ) :=
  16 * dilation^(2*h) * (∫ ξ : Space d, majorant h ξ)

lemma energyFactor_nn (d : ℕ) (h : ℝ) : 0 ≤ energyFactor d h :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg dilation_pos.le _))
    (integral_nonneg (majorant_nn h))

def amplitude (m h a r : ℝ) (i : ℕ) := a * (r^m * (radius i*r)^h)

lemma signal_energy (H : Pattern U (h+loss d) r N) (hh : 0 < h) (hi : i < N) (a : ℝ) :
    Integrable (fun ξ => ‖signal h a i (U i) ξ‖^2) ∧
      (∫ ξ, ‖signal h a i (U i) ξ‖^2) ≤
        energyFactor d h * amplitude (loss d) h a (r i) i ^ 2 := by
  let c := radius i*r i*dilation
  have hc : 0 < c := mul_pos (H.physical_pos i) dilation_pos
  have hj := (((majorant_int d hh).comp_smul hc.ne').const_mul (c^(2*h+(d:ℝ)))).const_mul
    ((a * (4*r i^loss d))^2)
  have he := signal_le H hi a
  have hv : Integrable (fun ξ => ‖signal h a i (U i) ξ‖^2) := by
    refine hj.mono' ((signal_meas h a i (U i)).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he _
  refine ⟨hv,(integral_mono hv hj he).trans_eq ?_⟩
  rw [integral_const_mul,homogeneity _ _ hc,energyFactor,amplitude]
  unfold c
  rw [Real.mul_rpow (H.physical_pos i).le dilation_pos.le,
    show (radius i*r i)^(2*h) = ((radius i*r i)^h)^2 by
      rw [mul_comm 2 h]; simpa using Real.rpow_mul_natCast (H.physical_pos i).le h 2]
  ring

end Examples

end TruthMines.SobolevTransport
