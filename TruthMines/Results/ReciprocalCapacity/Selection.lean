module

public import TruthMines.Results.ReciprocalCapacity.Entropy

/-!
# Disjoint cells of least covering depth

The source mass plus the integral of covering depth defines a finite
measure for a good cover. It can be used to control the pieces selected
inside any measurable remainder of the source.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ σ : Measure X} {u : Set (X × ℕ)}

/-- The source counted once, plus once for each scale still missed. -/
def charge (μ : Measure X) (u : Set (X × ℕ)) : Measure X :=
  μ + Measure.sum fun j => μ.restrict (missed u j)

lemma charge_finite [IsFiniteMeasure μ] (h : (∑' j, μ (missed u j)) < ∞) :
    IsFiniteMeasure (charge μ u) := by
  constructor
  rw [charge, Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_apply_univ]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, h⟩

lemma le_charge (μ : Measure X) (u : Set (X × ℕ)) : μ ≤ charge μ u :=
  fun _ => le_self_add

lemma charge_ac (μ : Measure X) (u : Set (X × ℕ)) : charge μ u ≪ μ := by
  intro s hs
  rw [charge, Measure.add_apply, hs, zero_add, Measure.sum_apply_of_countable,
    ENNReal.tsum_eq_zero]
  exact fun _ => nonpos_iff_eq_zero.mp ((Measure.restrict_le_self s).trans_eq hs)

lemma charge_bound {s : Set X} (hs : MeasurableSet s) (n : ℕ)
    (hn : ∀ j < n, s ⊆ missed u j) :
    (n : ℝ≥0∞) * μ s ≤ charge μ u s := by
  rw [charge, Measure.add_apply, Measure.sum_apply _ hs]
  apply le_trans _ le_add_self
  calc
    _ = ∑ _j ∈ Finset.range n, μ s := by simp
    _ = ∑ j ∈ Finset.range n, μ.restrict (missed u j) s := by
      exact Finset.sum_congr rfl fun j hj => by
        rw [Measure.restrict_apply hs, inter_eq_left.mpr (hn j (Finset.mem_range.mp hj))]
    _ ≤ _ := ENNReal.sum_le_tsum _

variable [BorelSpace X]

lemma null_carrier (hc : Capacity μ σ) :
    ∃ S : Set X, MeasurableSet S ∧ σ S = 0 ∧ μ Sᶜ = 0 := by
  have ht := ENNReal.tendsto_ofReal tendsto_radius
  rw [ENNReal.ofReal_zero] at ht
  choose F hF hs hf using fun n => hc _ (ENNReal.ofReal_pos.mpr (radius_pos n))
  refine ⟨(⋃ n, F n)ᶜ, (MeasurableSet.iUnion fun n => ?_).compl, ?_, ?_⟩
  · exact (hF n).measurableSet
  · apply nonpos_iff_eq_zero.mp
    exact ge_of_tendsto' ht fun n =>
      (measure_mono (compl_subset_compl.mpr (subset_iUnion F n))).trans (hs n).le
  · rw [compl_compl]
    apply measure_iUnion_null
    intro n
    by_contra hn
    have hu := ENNReal.tsum_le_tsum (fun j : ℕ =>
      measure_mono (μ := μ) (self_subset_thickening (radius_pos j) (F n)))
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hn] at hu
    exact (hf n).not_ge hu

lemma measurable_missed (u : Set (X × ℕ)) (j : ℕ) : MeasurableSet (missed u j) := by
  have he : missed u j = ⋂ p ∈ u, ⋂ _ : p.2 ≤ j, {x | 3 * radius p.2 ≤ dist x p.1} := by
    ext x; simp [missed]
  rw [he]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
    ).measurableSet

omit [BorelSpace X] [MetricSpace X] in
private lemma first_sets {ι : Type*} [Countable ι] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) :
    ∃ B : ι → Set X, Pairwise (Function.onFun Disjoint B) ∧ (∀ i, MeasurableSet (B i)) ∧
      (∀ i, B i ⊆ A i) ∧ (⋃ i, B i) = ⋃ i, A i := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let B i := A i \ ⋃ j, ⋃ _ : f j < f i, A j
  have hs (i) : B i ⊆ A i := sdiff_subset
  refine ⟨B, ?_, fun i => (hA i).diff (MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => hA j), hs, subset_antisymm (iUnion_mono hs) ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne (hf.ne hij) with h|h
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i,h,hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j,h,hxj.1⟩)
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨i,hi,hm⟩ := (measure f).wf.has_min {k | x ∈ A k} ⟨j,hj⟩
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    intro hlt
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hlt
    exact hm k hxk hk

/-- Assign each covered point to one ball at its first covering depth. -/
theorem first_cells (hu : u.Countable) (ht : (∑' j, μ (missed u j)) < ∞) :
    ∃ A : u → Set X, Pairwise (Function.onFun Disjoint A) ∧
      (∀ p, MeasurableSet (A p)) ∧ μ (⋃ p, A p)ᶜ = 0 ∧
      (∀ p, A p ⊆ ball p.val.1 (3 * radius p.val.2)) ∧
      ∀ p j, j < p.val.2 → A p ⊆ missed u j := by
  let : Countable u := hu.to_subtype
  let T (p : u) := ball p.val.1 (3 * radius p.val.2)
  let D (p : u) := T p ∩ ⋂ j, ⋂ _ : j < p.val.2, missed u j
  have hm (p : u) : MeasurableSet (D p) :=
    measurableSet_ball.inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurable_missed u j)
  obtain ⟨A, hd, ha, hs, he⟩ := first_sets D hm
  refine ⟨A, hd, ha, ?_, fun p _ hx => (hs p hx).1, fun p j hj _ hx =>
    mem_iInter₂.mp (hs p hx).2 j hj⟩
  rw [he]
  have hsub (j : ℕ) : (⋃ p, D p)ᶜ ⊆ missed u j := by
    intro x hx p hp _
    by_contra! h
    obtain ⟨q,hq,hmin⟩ := (measure (fun q : u => q.val.2)).wf.has_min
      {q : u | x ∈ T q} ⟨⟨p,hp⟩, h⟩
    refine hx (mem_iUnion.mpr ⟨q,hq,mem_iInter₂.mpr fun k hk a ha' hl => ?_⟩)
    exact le_of_not_gt fun h' => hmin ⟨a,ha'⟩ h' (hl.trans_lt hk)
  by_contra hn
  have hl := ENNReal.tsum_le_tsum (fun j => measure_mono (μ := μ) (hsub j))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hn] at hl
  exact ht.not_ge hl

end TruthMines.ReciprocalCapacity
