module

public import TruthMines.Results.FiveBody.Guard

/-!
# First contact with any of finitely many barriers
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma first_contact {α : Type*} [Finite α] (f : α → ℝ → ℝ) {T : ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 T)) (h₀ : ∀ i, 0 < f i 0)
    (hh : ∃ t ∈ Icc 0 T, ∃ i, f i t ≤ 0) :
    ∃ b ∈ Ioc 0 T, (∀ t ∈ Icc 0 b, ∀ i, 0 ≤ f i t) ∧ ∃ i, f i b = 0 := by
  let K := ⋃ i, {t | t ∈ Icc 0 T ∧ f i t ≤ 0}
  have hm : ∀ t, t ∈ K ↔ t ∈ Icc 0 T ∧ ∃ i, f i t ≤ 0 := by
    intro t
    simp [K,exists_and_left]
  have hk : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_iUnion_of_finite fun i => isClosed_Icc.isClosed_le (hc i) continuousOn_const)
      fun t ht => ((hm t).mp ht).1
  obtain ⟨t,ht,he⟩ := hh
  obtain ⟨b,hb⟩ := hk.exists_isLeast ⟨t,(hm t).mpr ⟨ht,he⟩⟩
  obtain ⟨hbt,i,hi⟩ := (hm b).mp hb.1
  have hp := hbt.1.lt_of_ne (by rintro rfl; exact (h₀ i).not_ge hi)
  have hn : ∀ t ∈ Icc 0 b, ∀ j, 0 ≤ f j t := by
    intro s hs j
    have hz : Ico 0 b ⊆ {r | r ∈ Icc 0 T ∧ 0 ≤ f j r} := by
      intro r hr
      have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.le.trans hbt.2⟩
      exact ⟨hr',le_of_not_gt fun h =>
        hr.2.not_ge (hb.2 ((hm r).mpr ⟨hr',j,h.le⟩))⟩
    have hcl := closure_minimal hz (isClosed_Icc.isClosed_le continuousOn_const (hc j))
    rw [closure_Ico hp.ne] at hcl
    exact (hcl hs).2
  exact ⟨b,⟨hp,hbt.2⟩,hn,i,hi.antisymm (hn b (right_mem_Icc.mpr hp.le) i)⟩

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {I : Set ℝ}

namespace Regular

lemma position_cont (h : Regular m q u I) (i : ι) : ContinuousOn (fun t => q t i) I :=
  fun t ht => (hasDerivAt_pi.mp (h.position t ht) i).continuousAt.continuousWithinAt

lemma velocity_cont (h : Regular m q u I) (i : ι) : ContinuousOn (fun t => u t i) I :=
  fun t ht => (hasDerivAt_pi.mp (h.velocity t ht) i).continuousAt.continuousWithinAt

lemma binding_cont (h : Regular m q u I) {i j : ι} (hij : i ≠ j) :
    ContinuousOn (fun t => binding hm (q t) (u t) i j) I := by
  have hn (t) (ht : t ∈ I) : ‖q t j-q t i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((h.free t ht).ne hij.symm))
  exact (continuousOn_const.mul (((h.velocity_cont j).sub (h.velocity_cont i)).norm.pow 2)).add
    (continuousOn_const.mul (continuousOn_const.div
      ((h.position_cont j).sub (h.position_cont i)).norm hn).neg)

lemma diameter_cont (h : Regular m q u I) (i j k : ι) :
    ContinuousOn (fun t => diameter (q t) i j k) I :=
  (((h.position_cont j).sub (h.position_cont i)).norm.sup
    ((h.position_cont k).sub (h.position_cont i)).norm).sup
      ((h.position_cont k).sub (h.position_cont j)).norm

end Regular
end TruthMines.FiveBody
