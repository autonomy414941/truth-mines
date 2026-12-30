module

public import TruthMines.Results.MomentSlicing.Restore

/-!
# Tail bounds for the restored plan
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} {L t q s M : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

section
variable {X : Type*} [MeasurableSpace X] {γ : Measure (X × X)} [IsProbabilityMeasure γ]

lemma marginal_union {E : Set (X × X)} {s : Set X} (hs : MeasurableSet s)
    (h : ∀ z ∈ E, z.1 ∈ s ∨ z.2 ∈ s) :
    γ.real E ≤ γ.fst.real s + γ.snd.real s := by
  refine (measureReal_mono (show E ⊆ Prod.fst ⁻¹' s ∪ Prod.snd ⁻¹' s from fun z hz => h z hz)).trans
    ((measureReal_union_le ..).trans_eq ?_)
  rw [Measure.real_def,Measure.real_def,Measure.real_def,Measure.real_def,
    Measure.fst_apply hs,Measure.snd_apply hs]

end

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma distance_tail {η : Measure (Space d × Space d)} [IsProbabilityMeasure η]
    (hμ : Tails μ q M) (hν : Tails ν q M) (hl : η.fst = μ) (hr : η.snd = ν) :
    Weak η (fun z => dist z.1 z.2) q (2 * 2^q * M) := by
  intro t ht
  have he : η.real {z | t ≤ dist z.1 z.2} ≤
      μ.real (outer d (t/2)) + ν.real (outer d (t/2)) := by
    rw [← hl,← hr]
    refine marginal_union (outer_measurable ..) fun z hz => ?_
    change t ≤ dist z.1 z.2 at hz
    change t/2 ≤ ‖z.1‖ ∨ t/2 ≤ ‖z.2‖
    by_contra! h
    linarith [dist_le_norm_add_norm z.1 z.2]
  have e : t^q = 2^q * (t/2)^q := by
    rw [← Real.mul_rpow (by norm_num) (by positivity),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht.le _)).trans ?_
  rw [e,mul_assoc]
  have h := add_le_add (hμ (t/2) (by positivity)) (hν (t/2) (by positivity))
  rw [← mul_add] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^q)).trans_eq (by ring)

variable [NeZero d] {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]

lemma mark_mass (μ : Measure (Space d)) (L : ℝ) :
    (trunc μ L).real {mark d} = μ.real (outer d L) := by
  have he : clip L ⁻¹' {mark d} = outer d L := Set.ext (clip_mark L)
  rw [Measure.real_def,trunc,Measure.map_apply (clip_measurable _) (measurableSet_singleton _),he]
  rfl

lemma lifted_tail (hL : 0 < L) (hl : γ.fst = trunc μ L) (hr : γ.snd = trunc ν L) (t : ℝ) :
    (liftPlan μ ν L γ).real {z | t ≤ dist z.1 z.2} ≤
      γ.real {z | t/L ≤ dist z.1 z.2} + (μ.real (outer d L) + ν.real (outer d L)) := by
  let s := {z : Disk d × Disk d | t/L ≤ dist z.1 z.2}
  let b := {z : Disk d × Disk d | z.1 = mark d ∨ z.2 = mark d}
  let E := {z : Space d × Space d | t ≤ dist z.1 z.2}
  have hi : resume L ⁻¹' E ⊆ (s ∪ b) ×ˢ (univ : Set (Space d × Space d)) := by
    rintro ⟨⟨x,y⟩,a,c⟩ h
    refine ⟨?_,mem_univ _⟩
    by_cases hxy : x = mark d ∨ y = mark d
    · exact Or.inr hxy
    push Not at hxy
    left
    change t ≤ dist (restore L (x,a)) (restore L (y,c)) at h
    simp only [restore,ite_eq_right hxy.1,ite_eq_right hxy.2,dist_smul₀,Real.norm_of_nonneg hL.le] at h
    exact (div_le_iff₀' hL).mpr h
  have hb : γ.real b ≤ μ.real (outer d L) + ν.real (outer d L) := by
    rw [← mark_mass μ L,← mark_mass ν L,← hl,← hr]
    exact marginal_union (measurableSet_singleton _) (fun _ hz => hz)
  have he : (liftPlan μ ν L γ).real E ≤ γ.real (s ∪ b) := by
    rw [liftPlan,Measure.real_def,Measure.map_apply (measurable_resume _)
      (show MeasurableSet E from measurableSet_le measurable_const (by fun_prop))]
    change Measure.real _ _ ≤ _
    refine (measureReal_mono hi).trans_eq ?_
    rw [Measure.real_def,Measure.prod_prod,measure_univ,mul_one]
    rfl
  exact he.trans ((measureReal_union_le ..).trans (add_le_add le_rfl hb))

end TruthMines.MomentSlicing
