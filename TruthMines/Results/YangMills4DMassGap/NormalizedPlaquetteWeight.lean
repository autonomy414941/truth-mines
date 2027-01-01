module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPlaquetteAction
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The character-normalized finite Wilson weights in the plaquette
weakening and double-surface expansion. The normalization is local at
each plaquette, not normalization of the full Gibbs probability measure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

namespace TruthMines.Results.YangMills4DMassGap

variable {L : Fin 4 → ℕ}

theorem trivialWilsonCoeff_pos {b : ℝ} (hb : 0 ≤ b) :
    0 < wilsonCharacterCoeff 0 b := by
  rcases eq_or_lt_of_le hb with h | h
  · subst b
    have h0 : wilsonCharacterCoeff 0 0 = 1 := by
      simp [wilsonCharacterCoeff, wilsonPlaquetteKernel, Measure.real]
    rw [h0]
    norm_num
  · exact wilsonCharacterCoeff_pos 0 h

/-- The Haar character-normalized fundamental SU(2) plaquette factor. -/
def normalizedPlaquetteFactor (b : ℝ) (U : GaugeConfig 2 L) (p : Plaquette4D L) : ℝ :=
  wilsonPlaquetteKernel b (plaquetteHolonomy U p) / wilsonCharacterCoeff 0 b

theorem normalizedPlaquetteFactor_raw (b : ℝ) (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    normalizedPlaquetteFactor b U p =
      Real.exp (b * halfTrace (plaquetteHolonomy U p)) /
        (Real.exp b * wilsonCharacterCoeff 0 b) := by
  unfold normalizedPlaquetteFactor wilsonPlaquetteKernel
  rw [show -b * (1 - halfTrace (plaquetteHolonomy U p)) =
    b * halfTrace (plaquetteHolonomy U p) - b by ring, Real.exp_sub, div_div]

theorem continuous_normalizedPlaquetteFactor (b : ℝ) (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig 2 L => normalizedPlaquetteFactor b U p) := by
  unfold normalizedPlaquetteFactor wilsonPlaquetteKernel halfTrace
  exact (Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub ((Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _)))).div_const _

theorem normalizedPlaquetteFactor_pos {b : ℝ} (hb : 0 ≤ b)
    (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    0 < normalizedPlaquetteFactor b U p :=
  div_pos (Real.exp_pos _) (trivialWilsonCoeff_pos hb)

variable [∀ i, NeZero (L i)]

/-- At variable plaquette couplings, the exact normalized Haar integrand. -/
def normalizedPlaquetteProduct (s : Plaquette4D L → ℝ) (U : GaugeConfig 2 L) : ℝ :=
  ∏ p : Plaquette4D L, normalizedPlaquetteFactor (s p) U p

def normalizedPlaquettePartition (s : Plaquette4D L → ℝ) : ℝ :=
  ∫ U, normalizedPlaquetteProduct s U ∂configHaar 2 L

theorem continuous_normalizedPlaquetteProduct (s : Plaquette4D L → ℝ) :
    Continuous (normalizedPlaquetteProduct s) :=
  continuous_finsetProd _ fun p _ => continuous_normalizedPlaquetteFactor (s p) p

theorem normalizedPlaquetteProduct_uniform (b : ℝ) (U : GaugeConfig 2 L) :
    normalizedPlaquetteProduct (fun _ => b) U =
      boltzmannWeight b U / wilsonCharacterCoeff 0 b ^ Fintype.card (Plaquette4D L) := by
  simp only [normalizedPlaquetteProduct, normalizedPlaquetteFactor, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, ← boltzmannWeight_eq_prod_wilsonPlaquetteKernel]

theorem normalizedPlaquettePartition_uniform (b : ℝ) :
    normalizedPlaquettePartition (L := L) (fun _ => b) =
      partitionFunction 2 L b / wilsonCharacterCoeff 0 b ^ Fintype.card (Plaquette4D L) := by
  simp only [normalizedPlaquettePartition, normalizedPlaquetteProduct_uniform, integral_div,
    partitionFunction]

theorem normalizedPlaquettePartition_uniform_pos {b : ℝ} (hb : 0 ≤ b) :
    0 < normalizedPlaquettePartition (L := L) (fun _ => b) := by
  rw [normalizedPlaquettePartition_uniform]
  exact div_pos (partitionFunction_pos 2 L b) (pow_pos (trivialWilsonCoeff_pos hb) _)

/-- The character-normalized numerator computes the same normalized
complex Gibbs expectation as the existing Wilson law. -/
theorem wilsonExpectationC_eq_normalizedPlaquette (b : ℝ) (hb : 0 ≤ b)
    (F : GaugeConfig 2 L → ℂ) :
    wilsonExpectationC 2 L b F =
      (∫ U, (normalizedPlaquetteProduct (fun _ => b) U : ℂ) * F U ∂configHaar 2 L) /
        (normalizedPlaquettePartition (L := L) (fun _ => b) : ℂ) := by
  let c : ℝ := wilsonCharacterCoeff 0 b ^ Fintype.card (Plaquette4D L)
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_pos (trivialWilsonCoeff_pos hb) _).ne'
  have hpoint (U : GaugeConfig 2 L) :
      (normalizedPlaquetteProduct (fun _ => b) U : ℂ) * F U =
        ((boltzmannWeight b U : ℂ) * F U) / (c : ℂ) := by
    rw [normalizedPlaquetteProduct_uniform, Complex.ofReal_div]
    unfold c
    ring
  simp_rw [hpoint]
  rw [integral_div, normalizedPlaquettePartition_uniform, Complex.ofReal_div, wilsonExpectationC]
  change _ = _ / (c : ℂ) / ((partitionFunction 2 L b : ℂ) / (c : ℂ))
  field_simp [hc, Complex.ofReal_ne_zero.mpr (partitionFunction_pos 2 L b).ne']

end TruthMines.Results.YangMills4DMassGap
