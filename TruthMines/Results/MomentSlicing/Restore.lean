module

public import TruthMines.Results.MomentSlicing.Compact

/-!
# Restore the original marginals outside the truncation ball
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

open ProbabilityTheory

variable {d : ℕ}

def outer (d : ℕ) (L : ℝ) := {x : Space d | L ≤ ‖x‖}

lemma outer_measurable (d : ℕ) (L : ℝ) : MeasurableSet (outer d L) :=
  measurableSet_le measurable_const (by fun_prop)

variable (μ ν : Measure (Space d)) (L : ℝ)

def revive := if μ (outer d L) = 0 then Measure.dirac (0:Space d) else cond μ (outer d L)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

instance revive_prob : IsProbabilityMeasure (revive μ L) := by
  unfold revive
  split
  · infer_instance
  next h => exact cond_isProbabilityMeasure h

lemma revive_eq (s : Set (Space d)) :
    μ (outer d L) * revive μ L s = μ (s ∩ outer d L) := by
  rw [revive]
  split
  next h =>
    rw [h,zero_mul]
    exact (measure_mono_null inter_subset_right h).symm
  rw [mul_comm,cond_mul_eq_inter (outer_measurable ..),inter_comm]

variable [NeZero d]

def restore (L : ℝ) (z : Disk d × Space d) :=
  if z.1 = mark d then z.2 else L • z.1.val

@[fun_prop] lemma measurable_restore : Measurable (restore (d := d) L) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd (by fun_prop)

lemma restore_law :
    ((trunc μ L).prod (revive μ L)).map (restore L) = μ := by
  let G := restore L ∘ Prod.map (clip L) (id : Space d → Space d)
  have he (s : Set (Space d)) : G ⁻¹' s =
      (outer d L ×ˢ s) ∪ ((s \ outer d L) ×ˢ univ) := by
    ext z
    simp only [G,Function.comp_apply,mem_preimage,mem_union,mem_prod,
      Set.mem_sdiff,mem_univ,and_true,restore,outer,mem_ofPred_eq]
    by_cases h : L ≤ ‖z.1‖
    · simp [h,clip_mark]
    · simp [h,clip_mark,unclip (lt_of_not_ge h)]
  have hm : Measurable G := (measurable_restore L).comp
    ((clip_measurable L).prodMap measurable_id)
  have hv := Measure.map_prod_map μ (revive μ L) (clip_measurable L) measurable_id
  rw [Measure.map_id] at hv
  rw [trunc,hv,Measure.map_map (measurable_restore L) (by fun_prop)]
  change (μ.prod (revive μ L)).map G = μ
  ext s hs
  have hd : Disjoint (outer d L ×ˢ s) ((s \ outer d L) ×ˢ univ) :=
    disjoint_left.mpr fun _ h h' => h'.1.2 h.1
  rw [Measure.map_apply hm hs,he,measure_union hd
    ((hs.diff (outer_measurable ..)).prod MeasurableSet.univ),
    Measure.prod_prod,Measure.prod_prod,revive_eq,measure_univ,mul_one,
    measure_inter_add_sdiff s (outer_measurable ..)]

abbrev Batch (d : ℕ) := (Disk d × Disk d) × (Space d × Space d)

def resume (L : ℝ) (z : Batch d) :=
  (restore L (z.1.1,z.2.1),restore L (z.1.2,z.2.2))

@[fun_prop] lemma measurable_resume : Measurable (resume (d := d) L) := by
  unfold resume
  fun_prop

variable (γ : Measure (Disk d × Disk d))

def liftPlan := (γ.prod ((revive μ L).prod (revive ν L))).map (resume L)

instance lift_prob [IsProbabilityMeasure γ] : IsProbabilityMeasure (liftPlan μ ν L γ) := by
  unfold liftPlan
  infer_instance

lemma lift_left (h : γ.fst = trunc μ L) : (liftPlan μ ν L γ).fst = μ := by
  have he := Measure.map_prod_map γ ((revive μ L).prod (revive ν L)) measurable_fst measurable_fst
  change γ.map Prod.fst = _ at h
  rw [h,Measure.map_fst_prod,measure_univ,one_smul] at he
  rw [Measure.fst,liftPlan,Measure.map_map measurable_fst (measurable_resume _)]
  have ha := restore_law μ L
  rw [he,Measure.map_map (measurable_restore _) (by fun_prop)] at ha
  exact ha

lemma lift_right (h : γ.snd = trunc ν L) : (liftPlan μ ν L γ).snd = ν := by
  have he := Measure.map_prod_map γ ((revive μ L).prod (revive ν L)) measurable_snd measurable_snd
  change γ.map Prod.snd = _ at h
  rw [h,Measure.map_snd_prod,measure_univ,one_smul] at he
  rw [Measure.snd,liftPlan,Measure.map_map measurable_snd (measurable_resume _)]
  have ha := restore_law ν L
  rw [he,Measure.map_map (measurable_restore _) (by fun_prop)] at ha
  exact ha

end TruthMines.MomentSlicing
