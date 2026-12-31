module

public import TruthMines.Results.AngularMoments.Signals
public import TruthMines.Results.FourierCritical.Dilution

/-!
# The sharp lower law for mixed sliced data
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

open TruthMines.FourierCritical.Examples
open TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.SlicingSharpness hiding axis tilt
open Fan (Model signal spacingFactor cost)

variable {d n i j N : ℕ} {a s t u x y r β m q K L B D R C : ℝ}
variable [NeZero d] {U : ℕ → Pair d} {E : ℝ}

/-- Keep the same relative meshes throughout the moment range, with
one further fixed reduction in the total mass for the angular estimate. -/
def retained (d : ℕ) [NeZero d] (r q D B : ℝ) :=
  portion q D B / (1 + allowance d r q)

lemma retained_bounds (A : Setting d r q) (h : Regime D B) :
    0 < retained d r q D B ∧ retained d r q D B ≤ portion q D B := by
  have ha := allowance_pos A
  exact ⟨div_pos (portion_pos h _) (by positivity),div_le_self (portion_pos h _).le
    (le_add_of_nonneg_right ha.le)⟩

lemma retained_total (A : Setting d r q) (h : Regime D B) (hD : 4*q ≤ depth D) :
    B / (4*q*divisor q*(1+allowance d r q)) ≤
      retained d r q D B * (Examples.length q D:ℝ) := by
  have ha := allowance_pos A
  rw [← div_div,retained,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (portion_total h A.tail hD) (by positivity)

lemma retained_budget (A : Setting d r q) (h : Regime D B) :
    retained d r q D B * allowance d r q * shareError D B *
      (Examples.length q D : ℝ)^r⁻¹ ≤ target r D := by
  have he := allowance_pos A
  have hp := A.rp
  have hu : retained d r q D B * allowance d r q ≤ portion q D B := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (retained_bounds A h).1.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  have hc := (hu.trans (le_mul_of_one_le_left (portion_pos h _).le
    (by norm_num : (1:ℝ) ≤ 24)))
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hc (shareError_pos h).le).trans (portion_error h q))
    (Real.rpow_le_rpow (by positivity) (length_cap A.tail h.hp.le) (by positivity))
    (by positivity) h.pos.le

/-- The budget and both classes of moment constraints are sharp up to
constants depending only on the dimension and the two orders. The same
laws force the cost bound for every probability coupling. -/
theorem lower (A : Setting d r q) :
    let s := critical d r q
    ∃ c : ℝ, 0 < c ∧
    ∀ {D B : ℝ}, Regime D B → 4*q ≤ depth D →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R, Inside μ R ∧ Inside ν R) ∧ Tails μ q 1 ∧ Tails ν q 1 ∧
      (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ B) ∧
      (Integrable (fun x => ‖x‖^q) ν ∧ ∫ x, ‖x‖^q ∂ν ≤ B) ∧
      mixed μ ν r ≤ target r D ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        c * FourierCritical.rate (spatial d r) q D B ≤ ∫ z, dist z.1 z.2 ^ s ∂γ := by
  intro s
  have hw : 0 < spacingFactor d := Fan.shrink_pos _
  have hq := zero_lt_one.trans A.tail
  have hc := share_pos_of_pos (zero_lt_one.trans A.tail)
  have hv := divisor_pos q
  have ha := allowance_pos A
  refine ⟨spacingFactor d ^ s * share q / (4*q*divisor q*(1+allowance d r q)),by positivity,?_⟩
  intro D B h hD
  let N := Examples.length q D
  let t := retained d r q D B
  obtain ⟨U,H⟩ := choose_annuli A (show Grid 1 (spatial d r) q (shareError D B) N from
    ⟨le_rfl,A.scaling.loss,A.tail.le,shareError_pos h,feasible le_rfl A.tail h⟩)
  have he := retained_bounds A h
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2.trans (portion_cap h q).2⟩
  have hx : t * (6:ℝ)^q ≤ 1 :=
    (mul_le_mul_of_nonneg_right he.2 (by positivity)).trans (portion_tail h q)
  have hy : t * (N * (6:ℝ)^q) ≤ B :=
    (mul_le_mul_of_nonneg_right he.2 (by positivity)).trans (portion_moment h A.tail)
  have hl := blend_moment H.left hq ht
  have hr := blend_moment H.right hq ht
  refine ⟨_,_,blend_prob _ N hq ht,blend_prob _ N hq ht,
    ⟨_,blend_inside H.left,blend_inside H.right⟩,
    Weak.mono (blend_tails H.left hq ht.1) hx,Weak.mono (blend_tails H.right hq ht.1) hx,
    ⟨hl.1,hl.2.trans hy⟩,⟨hr.1,hr.2.trans hy⟩,(H.mixed_bound A ht).trans (retained_budget A h),?_⟩
  intro γ hγ h₁ h₂
  obtain ⟨hi,hlow⟩ := H.lower A ht h₁ h₂
  have hE := shareError_pos h
  refine ⟨hi,le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (retained_total A h hD)
    (by positivity : 0 ≤ spacingFactor d ^ s * (share q *
      shareError D B ^ Scaling.weight (spatial d r) q))).trans hlow)⟩
  rw [← portion_rate h]
  ring

end TruthMines.AngularMoments
