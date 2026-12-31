module

public import TruthMines.Results.RadialProjections.Saturation

/-!
# Sharp recovery from angular Fourier data
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile}
    {f χ : Space d → ℝ} {M r L : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma strong_choice (hp : 0 < p) (hq : (p:ℝ) ≤ q) (hD : 0 < D) :
    1 ≤ 2 * portion p q D ∨ D/(2*1) ≤ portion p q D * surplus p q := by
  have hb : 0 ≤ surplus p q :=
    div_nonneg (sub_nonneg.mpr hq) ((Nat.cast_pos.mpr hp).trans_le hq).le
  have hh := add_pos_of_nonneg_of_pos hb hD
  unfold portion
  rcases le_total (surplus p q) D with h|h
  · left
    rw [← mul_div_assoc,le_div_iff₀ hh]
    linarith
  right
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by norm_num) hh]
  nlinarith

lemma weak_choice (hp : 0 < p) (hq : (p:ℝ) < q) (hD : 0 < D) :
    1 ≤ 2 * min D 1 ∨ D/(2*(2*(q/(q-p)))) ≤ min D 1 * surplus p ((q+p)/2) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' := hp'.trans hq
  have ha := sub_pos.mpr hq
  rcases le_total 1 D with h|h
  · left
    rw [min_eq_right h]
    norm_num
  right
  rw [min_eq_left h,surplus,show (q+p)/2-p = (q-p)/2 by ring]
  field_simp
  linarith

/-- The constant is uniform in the moment and the error. This direction only needs
a root-mean-square bound on the characteristic functions at each frequency radius. -/
theorem upper (d : ℕ) [NeZero d] (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D q : ℝ} {μ ν : Measure (Space d)}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], 0 < D → Angular μ ν p D →
      ((p:ℝ) ≤ q → Moment μ q → Moment ν q → Recovers μ ν p (C * momentRate d p q D)) ∧
      ((p:ℝ) < q → Tails μ q 1 → Tails ν q 1 → Recovers μ ν p (C * weakRate d p q D)) := by
  obtain ⟨C,hC,h⟩ := at_most d hp
  refine ⟨2*C,by positivity,?_⟩
  intro D q μ ν _ _ hD ha
  constructor
  · intro hq hμ hν
    have hz := (portion_bounds hp hq hD).1
    refine (h hD hq le_rfl hz (strong_choice hp hq hD) hμ hν ha).mono ?_
    unfold momentRate
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro hq hμ hν
  have hr : (p:ℝ) ≤ (q+p)/2 := by linarith
  have hm : 1 ≤ 2*(q/(q-p)) := by
    rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hq)]
    linarith
  refine (h hD hr hm (lt_min hD zero_lt_one) (weak_choice hp hq hD)
    (tails_intermediate hp hq hμ) (tails_intermediate hp hq hν) ha).mono (le_of_eq ?_)
  unfold weakRate
  ring

end TruthMines.RadialProjections
