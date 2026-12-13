module

public import TruthMines.FourierTail.Lower
public import TruthMines.FourierTail.Upper

/-!
# A two-sided classification up to fixed dilation of the distance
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

open SlicingSharpness
open CriticalFourierDisk hiding tail

variable {a b C K : ℝ} {M : Budget a b} {d : ℕ} {t : ℕ → ℝ}
  {γ : Measure (Space d × Space d)}

lemma Budget.expand (M : Budget a b) (hp : 1 < a + loss d) (hC : 1 ≤ C)
    {r : ℝ} (hr : 0 < r) : C * M.weight d r ≤ M.weight d (C*r) := by
  have hc := zero_lt_one.trans_le hC
  have he := M.weight_lower d hr (le_mul_of_one_le_left hr.le hC)
  rw [Real.mul_rpow hc.le hr.le,← mul_assoc,mul_le_mul_iff_left₀ (by positivity)] at he
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hC hp.le)
    (M.weight_pos d hr).le).trans he

lemma normalize [IsProbabilityMeasure γ] (hp : 1 < a + loss d) (hC : 1 ≤ C)
    (hk : 0 ≤ K) (h : K ≤ C) (H : WeightedSquare γ (M.weight d) K) (T : Grid t) :
    Admissible M d t (fun i => tail γ (C * t i)) := by
  have hc := zero_lt_one.trans_le hC
  refine ⟨fun _ => measureReal_nonneg,?_,fun _ => measureReal_le_one,?_⟩
  · intro i j hij
    refine measureReal_mono ?_
    exact fun _ hx => (mul_le_mul_of_nonneg_left (T.decreasing.antitone hij) hc.le).trans hx
  intro N
  have he := H (fun i => C * t i) (fun i => mul_pos hc (T.pos i)) (fun i => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (T.drop i) hc.le) N
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  rw [mul_one,Finset.mul_sum]
  refine le_trans (sum_le_sum (fun i _ => ?_)) (he.trans (pow_le_pow_left₀ hk h _))
  rw [← mul_pow,← mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc.le (M.weight_pos d (T.pos i)).le)
    measureReal_nonneg) (mul_le_mul_of_nonneg_right (M.expand hp hC (T.pos i))
      measureReal_nonneg) _

/-- Uniformly in the budget and the grid, every input admits one plan with
admissible tails at the expanded distances. Conversely every admissible tail
sequence occurs exactly at the contracted distances for an input satisfying
the pointwise Fourier bound. Its realizing plan minimizes all tails at once. -/
theorem classification (d : ℕ) [NeZero d] (ha : 0 < a) (hb : a ≤ b) (hp : 1 < a + loss d) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ M : Budget a b,
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧
          ∀ t, Grid t → Admissible M d t (fun i => tail γ (C * t i))) ∧
      (∀ t g, Grid t → Admissible M d t g → Attainable M d c t g) := by
  obtain ⟨K,hK,hu⟩ := upper d ha hb hp
  obtain ⟨c,hc,hs,hl⟩ := lower d ha b
  refine ⟨c,max 1 K,hc,hs,le_max_left ..,fun M => ⟨?_,hl M⟩⟩
  intro μ ν _ _ hμ hν he
  obtain ⟨γ,hγ,hl,hr,h⟩ := hu M μ ν 1 hμ hν he
  rw [mul_one] at h
  exact ⟨γ,hγ,hl,hr,fun _ => normalize hp (le_max_left ..) hK.le (le_max_right ..) h⟩

end TruthMines.FourierTail
