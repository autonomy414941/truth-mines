module

public import TruthMines.Results.MomentSlicing.PlanTails

/-!
# Moment contribution from resampled points
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} [NeZero d] {s q L : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]

def marked (d : ℕ) [NeZero d] := {z : Disk d × Disk d | z.1 = mark d ∨ z.2 = mark d}

open scoped Classical

def resampled (L : ℝ) (z : Batch d) :=
  if z.1 ∈ marked d then dist (resume L z).1 (resume L z).2 else 0

@[fun_prop] lemma measurable_resampled (L : ℝ) : Measurable (resampled (d := d) L) := by
  unfold resampled
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  have he : MeasurableSet (marked d) :=
    (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)
  exact measurable_fst he

lemma resampled_nn (L : ℝ) (z : Batch d) : 0 ≤ resampled L z := by
  unfold resampled
  split
  · exact dist_nonneg
  exact le_rfl

lemma resampled_mass (hL : 0 < L) (hμ : Tails μ q 1) (hν : Tails ν q 1)
    (hl : γ.fst = trunc μ L) (hr : γ.snd = trunc ν L) :
    Weak (γ.prod ((revive μ L).prod (revive ν L))) (resampled L) 0 (2/L^q) := by
  intro t ht
  have he : {z : Batch d | t ≤ resampled L z} ⊆ marked d ×ˢ univ := by
    intro z hz
    refine ⟨?_,mem_univ _⟩
    change t ≤ resampled L z at hz
    by_contra hn
    simp [resampled,hn,ht.not_ge] at hz
  rw [Real.rpow_zero,one_mul]
  refine (measureReal_mono he).trans ?_
  rw [Measure.real_def,Measure.prod_prod,measure_univ,mul_one]
  change γ.real (marked d) ≤ _
  refine (marginal_union (measurableSet_singleton (mark d)) (fun _ hz => hz)).trans ?_
  rw [hl,hr,mark_mass,mark_mass,le_div_iff₀' (by positivity),mul_add]
  exact (add_le_add (hμ L hL) (hν L hL)).trans_eq (by norm_num)

lemma resampled_tail (hμ : Tails μ q 1) (hν : Tails ν q 1)
    (hl : γ.fst = trunc μ L) (hr : γ.snd = trunc ν L) :
    Weak (γ.prod ((revive μ L).prod (revive ν L))) (resampled L) q (2 * 2^q) := by
  intro t ht
  have hd := distance_tail hμ hν (lift_left μ ν L γ hl) (lift_right μ ν L γ hr) t ht
  rw [liftPlan,Measure.real_def,Measure.map_apply (measurable_resume _)
    (measurableSet_le measurable_const (by fun_prop)),mul_one] at hd
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) hd
  intro z hz
  change t ≤ resampled L z at hz
  change t ≤ dist (resume L z).1 (resume L z).2
  unfold resampled at hz
  split at hz
  · exact hz
  exact False.elim (ht.not_ge hz)

def tailFactor (s q : ℝ) := 2 + s/(q-s) * (2 * 2^q)

lemma tailFactor_pos (hs : 0 < s) (hq : s < q) : 0 < tailFactor s q := by
  have := sub_pos.mpr hq
  unfold tailFactor
  positivity

lemma resampled_cost (hL : 0 < L) (hs : 0 < s) (hq : s < q)
    (hμ : Tails μ q 1) (hν : Tails ν q 1)
    (hl : γ.fst = trunc μ L) (hr : γ.snd = trunc ν L) :
    let ρ := γ.prod ((revive μ L).prod (revive ν L))
    Integrable (fun z => resampled L z ^ s) ρ ∧
    ∫ z, resampled L z ^ s ∂ρ ≤ tailFactor s q * L^(s-q) := by
  have he := interpolate (measurable_resampled L) (resampled_nn L) hs hs hq
    (resampled_mass hL hμ hν hl hr) (resampled_tail hμ hν hl hr) hL
  refine ⟨he.1,he.2.trans_eq ?_⟩
  rw [sub_zero,div_self hs.ne',tailFactor,Real.rpow_sub hL]
  ring

end TruthMines.MomentSlicing
