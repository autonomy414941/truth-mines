-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanQuotientIntegral4
public import TruthMines.Results.GL4BeyondEndoscopy.CartanShellMass4
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Lebesgue coefficient volumes in the three real Cartan signatures

The discriminant factor comes from the actual linear evaluation matrix.
The scalar and complex shell masses are the explicit ordinary entry
Lebesgue masses, and the reference Haar normalization doubles the complex
factors exactly as required. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

def realShellDensity4 (x : ℝ) : ℝ≥0∞ :=
  if |x| ∈ Icc (1:ℝ) (Real.exp 1) then ENNReal.ofReal |x|⁻¹ else 0

def complexShellDensity4 (z : ℂ) : ℝ≥0∞ :=
  if ‖z‖^2 ∈ Icc (1:ℝ) (Real.exp 1) then ENNReal.ofReal (‖z‖^2)⁻¹ else 0

theorem measurable_realShellDensity4 : Measurable realShellDensity4 :=
  Measurable.ite (continuous_abs.measurable measurableSet_Icc)
    (continuous_abs.measurable.inv.ennreal_ofReal) measurable_const

theorem measurable_complexShellDensity4 : Measurable complexShellDensity4 :=
  Measurable.ite ((continuous_norm.pow 2).measurable measurableSet_Icc)
    ((continuous_norm.pow 2).measurable.inv.ennreal_ofReal) measurable_const

theorem realShellDensity_lintegral4 : (∫⁻ x, realShellDensity4 x) = 2 := by
  let B : Set ℝ := {x | |x| ∈ Icc 1 (Real.exp 1)}
  have hClosed : IsClosed B := isClosed_Icc.preimage continuous_abs
  have hC : IsCompact B := isCompact_Icc.of_isClosed_subset hClosed (by
    intro x hx; exact abs_le.mp hx.2)
  have hI : IntegrableOn (fun x : ℝ => |x|⁻¹) B := by
    apply ContinuousOn.integrableOn_compact hC
    exact continuous_abs.continuousOn.inv₀ fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1)
  have he : realShellDensity4 = B.indicator (fun x => ENNReal.ofReal |x|⁻¹) := by
    funext x
    by_cases hx : |x| ∈ Icc (1:ℝ) (Real.exp 1)
    · rw [realShellDensity4,ite_eq_left hx,Set.indicator_of_mem (show x ∈ B from hx)]
    · rw [realShellDensity4,ite_eq_right hx,Set.indicator_of_notMem (show x ∉ B from hx)]
  rw [he]
  rw [lintegral_indicator hClosed.measurableSet,← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun x => inv_nonneg.mpr (abs_nonneg x))]
  change ENNReal.ofReal (∫ x in B, |x|⁻¹) = _
  rw [show (∫ x in B, |x|⁻¹) = 2 from realUnitShell_integral4]
  norm_num

theorem complexShellDensity_lintegral4 : (∫⁻ z, complexShellDensity4 z) = ENNReal.ofReal Real.pi := by
  let B : Set ℂ := {z | ‖z‖^2 ∈ Icc 1 (Real.exp 1)}
  have hClosed : IsClosed B := isClosed_Icc.preimage (continuous_norm.pow 2)
  have hC : IsCompact B := (isCompact_closedBall (0:ℂ) (Real.exp 1)).of_isClosed_subset hClosed (by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    have h1 : 1 ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num))
    have hZ : ‖z‖^2 ≤ Real.exp 1 := hz.2
    nlinarith [norm_nonneg z])
  have hI : IntegrableOn (fun z : ℂ => (‖z‖^2)⁻¹) B := by
    apply ContinuousOn.integrableOn_compact hC
    exact (continuous_norm.pow 2).continuousOn.inv₀
      fun z hz => ne_of_gt (zero_lt_one.trans_le hz.1)
  have he : complexShellDensity4 = B.indicator (fun z => ENNReal.ofReal (‖z‖^2)⁻¹) := by
    funext z
    by_cases hz : ‖z‖^2 ∈ Icc (1:ℝ) (Real.exp 1)
    · rw [complexShellDensity4,ite_eq_left hz,Set.indicator_of_mem (show z ∈ B from hz)]
    · rw [complexShellDensity4,ite_eq_right hz,Set.indicator_of_notMem (show z ∉ B from hz)]
  rw [he]
  rw [lintegral_indicator hClosed.measurableSet,← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun z => inv_nonneg.mpr (sq_nonneg ‖z‖))]
  change ENNReal.ofReal (∫ z in B, (‖z‖^2)⁻¹) = _
  rw [show (∫ z in B, (‖z‖^2)⁻¹) = Real.pi from complexUnitShell_integral4]

/-- Splitting the four entrywise coordinates into two successive real
pairs does not introduce any Jacobian factor. -/
def realPairChart4 : V4 ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ))).trans
    (MeasurableEquiv.finTwoArrow.prodCongr MeasurableEquiv.finTwoArrow)

theorem realPairChart4_apply (y : V4) :
    realPairChart4 y = ((y 0,y 1),(y 2,y 3)) := rfl

theorem measurePreserving_realPairChart4 : MeasurePreserving realPairChart4 volume volume :=
  ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm))

def realPairShellDensity4 (p : ℝ × ℝ) : ℝ≥0∞ := realShellDensity4 p.1 * realShellDensity4 p.2
def complexPairShellDensity4 (p : ℝ × ℝ) : ℝ≥0∞ := complexShellDensity4 ⟨p.1,p.2⟩

private theorem measurable_realPairShellDensity4 : Measurable realPairShellDensity4 :=
  (measurable_realShellDensity4.comp measurable_fst).mul (measurable_realShellDensity4.comp measurable_snd)
private theorem measurable_complexPairShellDensity4 : Measurable complexPairShellDensity4 :=
  measurable_complexShellDensity4.comp Complex.measurableEquivRealProd.symm.measurable
private theorem realPairShellDensity_lintegral4 : (∫⁻ p, realPairShellDensity4 p) = 4 := by
  rw [show (∫⁻ p, realPairShellDensity4 p) = (∫⁻ p : ℝ × ℝ, realShellDensity4 p.1 * realShellDensity4 p.2 ∂
      (volume : Measure ℝ).prod volume) from rfl,
    lintegral_prod_mul measurable_realShellDensity4.aemeasurable measurable_realShellDensity4.aemeasurable,
    realShellDensity_lintegral4]
  norm_num
private theorem complexPairShellDensity_lintegral4 : (∫⁻ p, complexPairShellDensity4 p) = ENNReal.ofReal Real.pi := by
  change (∫⁻ p : ℝ × ℝ, complexShellDensity4 (Complex.measurableEquivRealProd.symm p)) = _
  rw [Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp measurable_complexShellDensity4,
    complexShellDensity_lintegral4]

/-- The three possible undoubled real-entry shell volumes. -/
def splitEntryShellWeight4 (y : V4) : ℝ≥0∞ := realPairShellDensity4 (realPairChart4 y).1 * realPairShellDensity4 (realPairChart4 y).2
def mixedEntryShellWeight4 (y : V4) : ℝ≥0∞ := realPairShellDensity4 (realPairChart4 y).1 * complexPairShellDensity4 (realPairChart4 y).2
def ellipticEntryShellWeight4 (y : V4) : ℝ≥0∞ := complexPairShellDensity4 (realPairChart4 y).1 * complexPairShellDensity4 (realPairChart4 y).2

theorem measurable_splitEntryShellWeight4 : Measurable splitEntryShellWeight4 :=
  ((measurable_realPairShellDensity4.comp measurable_fst).mul (measurable_realPairShellDensity4.comp measurable_snd)).comp realPairChart4.measurable
theorem measurable_mixedEntryShellWeight4 : Measurable mixedEntryShellWeight4 :=
  ((measurable_realPairShellDensity4.comp measurable_fst).mul (measurable_complexPairShellDensity4.comp measurable_snd)).comp realPairChart4.measurable
theorem measurable_ellipticEntryShellWeight4 : Measurable ellipticEntryShellWeight4 :=
  ((measurable_complexPairShellDensity4.comp measurable_fst).mul (measurable_complexPairShellDensity4.comp measurable_snd)).comp realPairChart4.measurable

private theorem pairProduct_lintegral4 (f g : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y, f (realPairChart4 y).1 * g (realPairChart4 y).2) =
      (∫⁻ p, f p) * (∫⁻ p, g p) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫⁻ p : (ℝ × ℝ) × (ℝ × ℝ), f p.1 * g p.2 :=
      measurePreserving_realPairChart4.lintegral_comp hm
    _ = _ := lintegral_prod_mul hf.aemeasurable hg.aemeasurable

theorem splitEntryShellWeight_lintegral4 : (∫⁻ y, splitEntryShellWeight4 y) = 16 := by
  change (∫⁻ y, realPairShellDensity4 (realPairChart4 y).1 * realPairShellDensity4 (realPairChart4 y).2) = _
  rw [pairProduct_lintegral4 realPairShellDensity4 realPairShellDensity4 measurable_realPairShellDensity4 measurable_realPairShellDensity4,realPairShellDensity_lintegral4]
  norm_num

theorem mixedEntryShellWeight_lintegral4 : (∫⁻ y, mixedEntryShellWeight4 y) = ENNReal.ofReal (4*Real.pi) := by
  change (∫⁻ y, realPairShellDensity4 (realPairChart4 y).1 * complexPairShellDensity4 (realPairChart4 y).2) = _
  rw [pairProduct_lintegral4 realPairShellDensity4 complexPairShellDensity4 measurable_realPairShellDensity4 measurable_complexPairShellDensity4,realPairShellDensity_lintegral4,complexPairShellDensity_lintegral4,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]
  norm_num

theorem ellipticEntryShellWeight_lintegral4 : (∫⁻ y, ellipticEntryShellWeight4 y) = ENNReal.ofReal (Real.pi^2) := by
  change (∫⁻ y, complexPairShellDensity4 (realPairChart4 y).1 * complexPairShellDensity4 (realPairChart4 y).2) = _
  rw [pairProduct_lintegral4 complexPairShellDensity4 complexPairShellDensity4 measurable_complexPairShellDensity4 measurable_complexPairShellDensity4,complexPairShellDensity_lintegral4,
    pow_two,ENNReal.ofReal_mul Real.pi_pos.le]

/-- Change of variables by the native Cartan linear evaluation matrix. -/
theorem evaluation_lintegral4 (S : RealGL4) (F : V4 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ a, F (S.val *ᵥ a)) = ENNReal.ofReal |S.val.det|⁻¹ * (∫⁻ y, F y) := by
  have hm : Measurable (Matrix.toLin' S.val) := (Matrix.toLin' S.val).continuous_on_pi.measurable
  change (∫⁻ a, F (Matrix.toLin' S.val a)) = _
  rw [← lintegral_map hF hm,Real.map_matrix_volume_pi_eq_smul_volume_pi S.det_ne_zero,
    lintegral_smul_measure,abs_inv,smul_eq_mul]

end TruthMines.Results.GL4BeyondEndoscopy
