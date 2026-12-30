module

public import TruthMines.Results.MomentSlicing.WeakEndpoint
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling

/-!
# One coupling for all thresholds and all noncritical powers
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

section

variable {q : ℝ}

lemma exponent_break (m : ℕ) (hq : 1 < q) (p : ℝ) :
    p/(m+1:ℝ) ≤ (q-p)/(q-1) ↔ p ≤ critical m q := by
  rw [div_le_div_iff₀ (by positivity) (by linarith),critical,radiusPower,div_mul_eq_mul_div,
    le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])]
  constructor <;> intro h <;> linarith

end

variable {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)}
  {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q M : ℝ}

/-- The dependence on the sliced distance is `S ^ min (p/(m+1)) ((q-p)/(q-1))`.
Here S is the Haar average of projected first Wasserstein distances. -/
theorem endpoint (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m)
    (hq : 1 < q) (hμ : Tails μ q M) (hν : Tails ν q M) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (critical m q) (budget m q M (average μ ν V)) ∧
      ∀ p : ℝ, 0 < p → p < q → p ≠ critical m q →
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        ∫ z, dist z.1 z.2 ^ p ∂η ≤ pricePower m q p M (average μ ν V) := by
  obtain ⟨η,hη,hl,hr,he⟩ := weak_endpoint hm hd hv hq hμ hν
  refine ⟨η,hη,hl,hr,he,fun p hp hpq hc => ?_⟩
  have hM := Weak.nonneg hμ
  have hS := average_nn V (hμ.first hq) (hν.first hq)
  have he' : Weak η (fun z => dist z.1 z.2) (Scaling.point 1 m q)
      (Scaling.weakCost m q (absolute ^ critical m q * lossFactor q) M (average μ ν V)) := he
  have := zero_le_one.trans absolute_ge
  have := zero_le_one.trans (loss_ge hq)
  simpa only [Scaling.momentCost,one_mul] using!
    (slicing_order hm hq).strong (by fun_prop) (fun _ => dist_nonneg)
      (by positivity) hM hS he' (distance_tail hμ hν hl hr) hp hpq hc

/-- Under a genuine q-moment bound we recover the compact-support exponent 1/(m+1)
for first distances. -/
theorem first_moment (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m) (hq : 1 < q)
    (hμ : Integrable (fun x : Space d => ‖x‖^q) μ) (hν : Integrable (fun x : Space d => ‖x‖^q) ν)
    (h₁ : ∫ x, ‖x‖^q ∂μ ≤ M) (h₂ : ∫ x, ‖x‖^q ∂ν ≤ M) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2) η ∧
      ∫ z, dist z.1 z.2 ∂η ≤ powerConstant m q 1 * M^((m:ℝ)/(q*(m+1))) *
        (average μ ν V)^(1/(m+1:ℝ)) := by
  have hq' := zero_lt_one.trans hq
  obtain ⟨η,hη,hl,hr,_,he⟩ := endpoint hm hd hv hq (Tails.of_moment hq' hμ h₁)
    (Tails.of_moment hq' hν h₂)
  have hc := critical_gt hm hq
  have hu : (1-1/(m+1:ℝ))/q = (m:ℝ)/(q*(m+1)) := by field_simp; ring
  refine ⟨η,hη,hl,hr,?_⟩
  simpa only [Real.rpow_one,pricePower,exponent,min_eq_left ((exponent_break m hq 1).mpr hc.le),hu]
    using he 1 one_pos hq hc.ne

end TruthMines.MomentSlicing
