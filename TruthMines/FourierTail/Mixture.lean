module

public import TruthMines.FourierTail.Admissible

/-!
# A countable probability mixture with the remaining mass at zero
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Zero X] [Zero Y]
  {a b : ℝ} {M : Budget a b} {d : ℕ} {t g : ℕ → ℝ}

def pieces (g : ℕ → ℝ) (P : ℕ → Measure X) : Measure X :=
  Measure.sum fun i => ENNReal.ofReal (increment g i) • P i

def mix (g : ℕ → ℝ) (P : ℕ → Measure X) : Measure X :=
  pieces g P + ENNReal.ofReal (1 - ∑' i, increment g i) • Measure.dirac 0

variable (A : Admissible M d t g) (P : ℕ → Measure X)

omit [Zero X] in
lemma Admissible.pieces_mass [∀ i, IsProbabilityMeasure (P i)] (A : Admissible M d t g) :
    pieces g P univ = ENNReal.ofReal (∑' i, increment g i) := by
  simp only [pieces,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,measure_univ,
    smul_eq_mul,mul_one]
  exact (ENNReal.ofReal_tsum_of_nonneg A.positive
    (summable_of_sum_range_le A.positive A.prefix_le)).symm

lemma Admissible.mix_prob [∀ i, IsProbabilityMeasure (P i)] (A : Admissible M d t g) :
    IsProbabilityMeasure (mix g P) := by
  have hn := Real.tsum_le_of_sum_range_le A.positive A.prefix_le
  constructor
  rw [mix,Measure.add_apply,A.pieces_mass P,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_add (tsum_nonneg A.positive) (sub_nonneg.mpr hn),add_sub_cancel,
    ENNReal.ofReal_one]

lemma mix_map (g : ℕ → ℝ) {f : X → Y} (hf : Measurable f) (h0 : f 0 = 0) :
    (mix g P).map f = mix g (fun i => (P i).map f) := by
  simp only [mix,pieces,Measure.map_add _ _ hf,Measure.map_sum hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable,Measure.map_dirac' hf,h0]

lemma mix_ae [MeasurableSingletonClass X] {p : X → Prop}
    (h0 : p 0) (h : ∀ i, ∀ᵐ x ∂P i, p x) : ∀ᵐ x ∂mix g P, p x := by
  apply ae_add_measure_iff.mpr
  refine ⟨Measure.ae_sum_iff.mpr (fun i => Measure.ae_smul_measure (h i) _),
    Measure.ae_smul_measure ?_ _⟩
  simpa using h0

end TruthMines.FourierTail
