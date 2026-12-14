module

public import TruthMines.MixedSlicing.OneScale
public import TruthMines.MixedSlicing.Truncation

/-!
# Mixed projected first distances and the scale-dependent split
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)}
variable [NeZero d] {u v : Orth d → ℝ} {M N H : ℝ}
variable {β : ℝ} {i j : ℕ}

def discrepancy (μ ν : Measure (Space d)) (g : Orth d) := line μ ν (axis g)

/-- Angular $L^r$ norm of the one-dimensional first distances. -/
def mixed (μ ν : Measure (Space d)) (r : ℝ) :=
  (∫ g, discrepancy μ ν g ^ r ∂orthHaar d) ^ r⁻¹

def upperPart (μ ν : Measure (Space d)) (D β : ℝ) (i : ℕ) (g : Orth d) :=
  large D (discrepancy μ ν g) (scale (i+1)^β)

def lowerPart (μ ν : Measure (Space d)) (D β : ℝ) (i : ℕ) (g : Orth d) :=
  small D (discrepancy μ ν g) (scale (i+1)^β)

variable (hμ : First μ) (hν : First ν)
include hμ hν

lemma disc_nn (g : Orth d) : 0 ≤ discrepancy μ ν g :=
  line_nn hμ hν (axis_norm _)

lemma disc_meas : AEMeasurable (discrepancy μ ν) (orthHaar d) := by
  have he : discrepancy μ ν = fun g => √(discrepancy μ ν g ^ 2) :=
    funext fun g => (Real.sqrt_sq (disc_nn hμ hν g)).symm
  rw [he]
  exact continuous_sqrt.measurable.comp_aemeasurable (line_int hμ hν (norm_e0 d)).aemeasurable

lemma disc_power (hr : 0 < r) :
    Integrable (fun g => discrepancy μ ν g ^ r) (orthHaar d) := by
  refine Integrable.of_bound ((disc_meas hμ hν).pow_const r).aestronglyMeasurable
    (peak μ ν ^ r) (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (disc_nn hμ hν g) _)]
  exact Real.rpow_le_rpow (disc_nn hμ hν g) (line_peak hμ hν (axis_norm g)) hr.le

lemma mixed_nn (r : ℝ) : 0 ≤ mixed μ ν r :=
  Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (disc_nn hμ hν _) _)) _

lemma normalized (hr : 0 < r) (hD : 0 < D) (hm : mixed μ ν r ≤ D) :
    Integrable (fun g => (discrepancy μ ν g / D)^r) (orthHaar d) ∧
    (∫ g, (discrepancy μ ν g / D)^r ∂orthHaar d) ≤ 1 := by
  simp_rw [Real.div_rpow (disc_nn hμ hν _) hD.le]
  refine ⟨(disc_power hμ hν hr).div_const _,?_⟩
  rw [integral_div,(div_le_one (by positivity))]
  have he := Real.rpow_le_rpow (mixed_nn hμ hν r) hm hr.le
  rwa [mixed,Real.rpow_inv_rpow (integral_nonneg
    (fun g => Real.rpow_nonneg (disc_nn hμ hν g) r)) hr.ne'] at he

lemma pieces (D β : ℝ) (i : ℕ) :
    Partition μ ν (upperPart μ ν D β i) (lowerPart μ ν D β i) := by
  have hu : Measurable (fun z => large D z (scale (i+1)^β)) := by
    unfold large
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  have hv : Measurable (fun z => small D z (scale (i+1)^β)) := by
    unfold small
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_id
  constructor
  · refine Integrable.of_bound (hu.comp_aemeasurable (disc_meas hμ hν)).aestronglyMeasurable
      (peak μ ν) (ae_of_all _ fun g => ?_)
    unfold upperPart large
    split_ifs
    · rw [Real.norm_of_nonneg (disc_nn hμ hν _)]
      exact line_peak hμ hν (axis_norm g)
    rw [norm_zero]
    exact peak_nn hμ hν
  · refine (line_int hμ hν (norm_e0 d)).mono'
      ((hv.comp_aemeasurable (disc_meas hμ hν)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold lowerPart small
    split_ifs
    · exact (zero_pow (by decide : 2 ≠ 0)).le.trans (sq_nonneg _)
    exact le_rfl
  · intro g
    unfold upperPart large
    split_ifs <;> first | exact disc_nn hμ hν _ | exact le_rfl
  · intro g
    unfold lowerPart small
    split_ifs <;> first | exact disc_nn hμ hν _ | exact le_rfl
  intro g
  unfold upperPart lowerPart large small discrepancy
  split_ifs <;> simp

end TruthMines.MixedSlicing
