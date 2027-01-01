module

public import TruthMines.Results.Zolotarev.Moment

/-!
# Removing the outer cutoff
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier

variable {d p k : ℕ} {W : Profile} {μ ν : Measure (Space d)}
    {f g χ : Space d → ℝ} {F L K : ℝ}

lemma Budget.pay (hμ : Budget W p μ) (hc : Continuous g) (hK : 0 ≤ K)
    (he : ∀ x, |g x| ≤ K * W.cost p x) :
    Integrable g μ ∧ |∫ x, g x ∂μ| ≤ 2*K := by
  have hi := hμ.1.const_mul K
  have hh : Integrable g μ := hi.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using he x)
  refine ⟨hh,(abs_integral_le_integral_abs).trans ((integral_mono hh.abs hi he).trans ?_)⟩
  rw [integral_const_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hμ.2 hK

lemma Anchored.paid (h : Anchored f p L) (hμ : Budget W p μ) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ 2*(L / p.factorial) := by
  have hn := h.nonneg
  apply hμ.pay h.regular.continuous (by positivity)
  intro x
  refine (h.value x).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using W.unweighted p x) (by positivity)

lemma gap_sub (hf : Integrable f μ) (hg : Integrable g μ) (hf' : Integrable f ν)
    (hg' : Integrable g ν) : gap μ ν (f - g) = gap μ ν f - gap μ ν g := by
  simp only [gap,Pi.sub_apply,integral_sub hf hg,integral_sub hf' hg']
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma Anchored.tail (h : Anchored f p L) (C : Stop W F k) (c : Cutoff χ p (2*radius k))
    (hμ : Budget W p μ) (hν : Budget W p ν) :
    |gap μ ν f - gap μ ν (clip χ f)| ≤ 8*L*F / p.factorial := by
  have hn := h.nonneg
  have hf := C.pos
  have hc := (h.center c (radius_pos' _))
  rw [← gap_sub (h.paid hμ).1 (hc.int μ) (h.paid hν).1 (hc.int ν)]
  have he (x : Space d) :
      |(f - clip χ f) x| ≤ (2*L*F / p.factorial) * W.cost p x := by
    have hu := W.cost_nn p x
    by_cases hx : radius k ≤ ‖x‖
    · have ha : ‖x‖^p ≤ F * W.cost p x := by
        have hle : ‖x‖^p * W.atLevel k ≤ W.cost p x := by simpa using W.level_le (p := p) hx
        calc
          _ ≤ ‖x‖^p * (F*W.atLevel k) := le_mul_of_one_le_right (by positivity) C.last
          _ = F * (‖x‖^p * W.atLevel k) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hle hf.le
      rw [Pi.sub_apply]
      refine (abs_sub ..).trans ((add_le_add (h.value x) ((c.clip_le f x).trans (h.value x))).trans ?_)
      calc
        _ = 2*L / p.factorial * ‖x‖^p := by ring
        _ ≤ 2*L / p.factorial * (F*W.cost p x) := by gcongr
        _ = _ := by ring
    rw [Pi.sub_apply,clip,c.inner x (by linarith [radius_pos' k]),one_mul,sub_self,abs_zero]
    positivity
  have hr := h.regular.continuous.sub hc.regular.continuous
  rw [gap]
  exact (abs_sub ..).trans ((add_le_add (hμ.pay hr (by positivity) he).2
    (hν.pay hr (by positivity) he).2).trans_eq (by ring))

end TruthMines.Zolotarev
