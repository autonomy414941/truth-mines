module

public import TruthMines.Core.Analysis.WeightedVariance
import Mathlib.Tactic.Positivity

/-!
# One-sided comparison by an auxiliary family

Finite combinatorial part. An erasure estimate permits any subset from the
primary and auxiliary edges together. No bound for the sum of the primary
costs is used. The sign matters when velocities grow.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.LogHecke

variable {ι κ : Type*}

/-- Complete a proposed lower set without exceeding the budget. -/
theorem pack (s d : Finset ι) (w : ι → ℝ) (t ρ : ℝ)
    (hd : d ⊆ s) (ht : ∑ i ∈ d, w i ≤ t)
    (hm : t ≤ ∑ i ∈ s, w i)
    (hρ : 0 ≤ ρ) (hw : ∀ i ∈ s, w i ≤ ρ) :
    ∃ b ⊆ s, d ⊆ b ∧ (∑ i ∈ b, w i) ≤ t ∧ t ≤ (∑ i ∈ b, w i) + ρ := by
  classical
  let good := s.powerset.filter fun b => d ⊆ b ∧ ∑ i ∈ b, w i ≤ t
  have ok (b) : b ∈ good ↔ b ⊆ s ∧ d ⊆ b ∧ ∑ i ∈ b, w i ≤ t := by
    simp [good]
  obtain ⟨b,hb,hmax⟩ := good.exists_max_image Finset.card
    ⟨d,(ok d).mpr ⟨hd,Finset.Subset.refl _,ht⟩⟩
  obtain ⟨hbs,hdb,hbt⟩ := (ok b).mp hb
  refine ⟨b,hbs,hdb,hbt,?_⟩
  by_contra! h
  have hsb : s ⊆ b := by
    intro i hi
    by_contra hn
    have hi' := hw i hi
    have hg : insert i b ∈ good := by
      refine (ok _).mpr ⟨Finset.insert_subset hi hbs,
        hdb.trans (Finset.subset_insert _ _),?_⟩
      rw [Finset.sum_insert hn]
      linarith
    have hc := hmax _ hg
    rw [Finset.card_insert_of_notMem hn] at hc
    exact Nat.not_succ_le_self _ hc
  have heq := Finset.Subset.antisymm hbs hsb
  rw [heq] at h
  linarith

/-- First take those entries with nonpositive excess. If the budget allows
all of these, any further excess is bounded by the excess of the whole set. -/
theorem pack_excess (s : Finset ι) (w r : ι → ℝ) (t ρ : ℝ)
    (ht : 0 ≤ t) (hm : t ≤ ∑ i ∈ s, w i)
    (hρ : 0 ≤ ρ) (hw : ∀ i ∈ s, w i ≤ ρ) :
    ∃ b ⊆ s, (∑ i ∈ b, w i) ≤ t ∧ t ≤ (∑ i ∈ b, w i) + ρ ∧
      (∑ i ∈ b, r i) ≤ max 0 (∑ i ∈ s, r i) := by
  classical
  let d := s.filter fun i => r i ≤ 0
  have hd : d ⊆ s := Finset.filter_subset _ _
  by_cases h : (∑ i ∈ d, w i) ≤ t
  · obtain ⟨b,hs,hd',hu,hl⟩ := pack s d w t ρ hd h hm hρ hw
    refine ⟨b,hs,hu,hl,le_trans ?_ (le_max_right _ _)⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg hs
    intro i his hin
    exact le_of_not_ge (fun hri => hin (hd' (Finset.mem_filter.mpr ⟨his,hri⟩)))
  · obtain ⟨b,hs,_,hu,hl⟩ := pack d ∅ w t ρ (Finset.empty_subset _) (by simpa)
      (le_of_not_ge h) hρ (fun i hi => hw i (hd hi))
    refine ⟨b,hs.trans hd,hu,hl,le_trans ?_ (le_max_left _ _)⟩
    exact Finset.sum_nonpos fun i hi => (Finset.mem_filter.mp (hs hi)).2


/-- Primary outflow is allowed to be incomplete. The auxiliary family
controls only the *shortfall* of the primary costs, not their excess. -/
theorem shortfall (s : Finset ι) (z : Finset κ) (f a : ι → ℝ) (v b : κ → ℝ)
    {m H ρ δ : ℝ} (hm : 0 ≤ m) (hmH : m ≤ H) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hsmall : ∑ i ∈ s, f i ≤ 1)
    (hv : ∀ i ∈ z, 0 ≤ v i) (hatom : ∀ i ∈ z, v i ≤ ρ)
    (herase : ∀ A ⊆ s, ∀ B ⊆ z,
      m ≤ (∑ i ∈ A, a i) + (∑ j ∈ B, b j) +
        H * max 0 (1 - (∑ i ∈ A, f i) - ∑ j ∈ B, v j) + δ) :
    (∑ i ∈ s, max 0 (f i * m - a i)) ≤
      (∑ i ∈ z, b i) - m + H * (2 * |1 - ∑ j ∈ z, v j| + ρ) + 2 * δ := by
  classical
  let A := s.filter fun i => 0 ≤ f i * m - a i
  have ha : A ⊆ s := Finset.filter_subset _ _
  have heq : (∑ i ∈ s, max 0 (f i * m - a i)) =
      (∑ i ∈ A, f i) * m - ∑ i ∈ A, a i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    unfold A
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · exact max_eq_right ‹_›
    · exact max_eq_left (le_of_not_ge ‹_›)
  rw [heq]
  let T := 1 - ∑ i ∈ A, f i
  let W := ∑ i ∈ z, v i
  have hH := hm.trans hmH
  have hfA := Finset.sum_nonneg (s := A) (f := f) (fun i hi => hf i (ha hi))
  have hT : 0 ≤ T := sub_nonneg.mpr ((Finset.sum_le_sum_of_subset_of_nonneg
    ha (fun i hi _ => hf i hi)).trans hsmall)
  have hW : 0 ≤ W := Finset.sum_nonneg hv
  obtain ⟨B,hB,hupper,hlower,hcost⟩ :=
    pack_excess z v (fun i => b i - v i * m) (min T W) ρ
      (le_min hT hW) (min_le_right _ _) hρ hatom
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at hcost
  have hshort : 0 ≤ T - ∑ i ∈ B, v i := sub_nonneg.mpr (hupper.trans (min_le_left _ _))
  have hmiss : T - (∑ i ∈ B, v i) ≤ |1 - W| + ρ := by
    have ht : T ≤ 1 := sub_le_self _ hfA
    rcases le_total T W with h|h
    · rw [min_eq_left h] at hlower
      linarith [abs_nonneg (1-W)]
    · rw [min_eq_right h] at hlower
      linarith [le_abs_self (1-W)]
  have hbase := herase ∅ (Finset.empty_subset _) z (Finset.Subset.refl _)
  simp only [Finset.sum_empty, zero_add, sub_zero] at hbase
  have hprice : max 0 ((∑ i ∈ z, b i) - W * m) ≤
      (∑ i ∈ z, b i) - m + H * |1 - W| + δ := by
    refine max_le ?_ ?_
    · have hs : max 0 (1-W) ≤ |1-W| := max_le (abs_nonneg _) (le_abs_self _)
      dsimp [W] at hs ⊢
      linarith [mul_le_mul_of_nonneg_left hs hH]
    · have hp := (mul_le_mul_of_nonneg_left (le_abs_self (1-W)) hm).trans
        (mul_le_mul_of_nonneg_right hmH (abs_nonneg _))
      linarith
  have her := herase A ha B hB
  rw [max_eq_right hshort] at her
  have hfit := hcost.trans hprice
  have final1 := mul_le_mul_of_nonneg_left hmiss hH
  have final2 := mul_nonneg hm hshort
  dsimp [T,W] at final1 final2 hfit
  linarith


/-- With nonnegative velocities a second moment suffices to
estimate the comparison in this direction. -/
theorem signed_defect (s : Finset ι) (f a u : ι → ℝ) {m E : ℝ}
    (hm : 0 ≤ m) (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hu : ∀ i ∈ s, 0 ≤ u i)
    (h : (∑ i ∈ s, max 0 (f i * m - a i)) ≤ E) :
    (max 0 (∑ i ∈ s, (f i * m - a i) * u i)) ^ 2 ≤
      E * (m * ∑ i ∈ s, f i * u i ^ 2) := by
  let d := fun i => max 0 (f i * m - a i)
  have hd (i) : 0 ≤ d i := le_max_left _ _
  have hcmp : max 0 (∑ i ∈ s, (f i * m - a i) * u i) ≤ ∑ i ∈ s, d i * u i := by
    apply max_le
    · exact Finset.sum_nonneg fun i hi => mul_nonneg (hd i) (hu i hi)
    · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (le_max_right _ _) (hu i hi)
  refine (pow_le_pow_left₀ (le_max_left _ _) hcmp _).trans ?_
  refine (TruthMines.Core.weighted_sum_sq_le s d u (fun i _ => hd i)).trans ?_
  refine mul_le_mul h ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _))
    ((Finset.sum_nonneg fun i _ => hd i).trans h)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hle : d i ≤ f i * m := max_le (mul_nonneg (hf i hi) hm) (sub_le_self _ (ha i hi))
  rw [← mul_assoc, mul_comm m]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

end TruthMines.Results.LogHecke
