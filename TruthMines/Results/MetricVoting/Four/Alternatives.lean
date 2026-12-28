module

public import TruthMines.Results.MetricVoting.Model
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# A finite alternative with a sparse strict certificate

An infeasible family of homogeneous inequalities on the candidate simplex
admits a positive separating combination using at most the number of columns.
The support bound uses linear independence, without a normalization constraint
on the separating weights.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

open Finset

variable {I J : Type} [Fintype I] [Fintype J]

private theorem separate (A : I → J → ℝ)
    (h : ¬ ∃ p : Lottery J, ∀ i, ∑ j, p.prob j * A i j ≤ 0) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j, 0 < ∑ i, w i * A i j := by
  classical
  let col (j : J) (i : I) := A i j
  have hd : Disjoint (Set.Iic (0 : I → ℝ)) (convexHull ℝ (Set.range col)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hle hx
    obtain ⟨K,inst,q,z,hq,hq₁,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose g hg using hz
    let p (j : J) := ∑ k, if g k = j then q k else 0
    have hp : ∀ j, 0 ≤ p j := fun _ => sum_nonneg fun k _ => by split <;> simp [hq]
    have hp₁ : ∑ j, p j = 1 := by unfold p; rw [sum_comm]; simpa using hq₁
    refine h ⟨⟨p,hp,hp₁⟩, fun i => ?_⟩
    have he := hle i
    change ∑ j, p j * A i j ≤ 0
    simp only [p, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hg, col, Pi.zero_apply] at he
    simpa using he
  obtain ⟨f,u,v,hleft,huv,hright⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic _) isClosed_Iic (convex_convexHull ℝ _)
    ((Set.finite_range col).isCompact_convexHull ℝ) hd
  have hu : 0 < u := by simpa using hleft 0 Set.self_mem_Iic
  let w (i : I) := f (Pi.single i (1 : ℝ))
  have hw (i : I) : 0 ≤ w i := by
    by_contra! hh
    let a := u / w i
    have han : a < 0 := div_neg_of_pos_of_neg hu hh
    have hnon : a • (Pi.single i (1 : ℝ) : I → ℝ) ≤ 0 :=
      smul_nonpos_of_nonpos_of_nonneg han.le (Pi.single_nonneg.mpr zero_le_one)
    have hlt := hleft _ hnon
    rw [map_smul, smul_eq_mul] at hlt
    change u / w i * w i < u at hlt
    rw [div_mul_cancel₀ _ hh.ne] at hlt
    exact (lt_irrefl _) hlt
  refine ⟨w, hw, fun j => ?_⟩
  have hL : col j =
      ∑ i, A i j • (Pi.single i (1 : ℝ) : I → ℝ) := by
    ext i
    simp [col, Finset.sum_apply, Pi.single_apply]
  have hv := hright _ (subset_convexHull ℝ _ (Set.mem_range_self j))
  rw [hL, map_sum] at hv
  simpa only [map_smul, smul_eq_mul, w, mul_comm (A _ _)] using hu.trans (huv.trans hv)

omit [Fintype I] [Fintype J] in
private theorem shrink (A : I → J → ℝ) (s : Finset I) (w : I → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hs : ¬ LinearIndepOn ℝ A (s : Set I)) :
    ∃ (t : Finset I) (z : I → ℝ), t ⊂ s ∧ (∀ i ∈ t, 0 < z i) ∧
      ∀ j, ∑ i ∈ t, z i * A i j = ∑ i ∈ s, w i * A i j := by
  classical
  have ex : ∃ f : I → ℝ, ∑ i ∈ s, f i • A i = 0 ∧ ∃ i ∈ s, 0 < f i := by
    obtain ⟨f,hf,i,hi,hne⟩ := not_linearIndepOn_finset_iff.mp hs
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact ⟨fun j => -f j, by simp only [neg_smul, sum_neg_distrib, hf, neg_zero],
        i, hi, neg_pos.mpr hn⟩
    · exact ⟨f, hf, i, hi, hp⟩
  obtain ⟨f,hf,i,hi,hfi⟩ := ex
  obtain ⟨a,ha,hmin⟩ := (s.filter fun k => 0 < f k).exists_min_image
    (fun k => w k / f k) ⟨i, mem_filter.mpr ⟨hi,hfi⟩⟩
  obtain ⟨ha,hfa⟩ := mem_filter.mp ha
  let r := w a / f a
  let z k := w k - r * f k
  have hr : 0 < r := div_pos (hw _ ha) hfa
  have hz (k) (hk : k ∈ s) : 0 ≤ z k := by
    apply sub_nonneg.mpr
    by_cases h : 0 < f k
    · exact (le_div_iff₀ h).mp (hmin k (mem_filter.mpr ⟨hk,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp h)).trans (hw _ hk).le
  let t := s.filter fun k => 0 < z k
  have hza : z a = 0 := by simp [z, r, div_mul_cancel₀ _ hfa.ne']
  have ht : t ⊂ s := by
    refine ⟨filter_subset _ _, fun h => ?_⟩
    exact (mem_filter.mp (h ha)).2.ne hza.symm
  refine ⟨t,z,ht,fun k hk => (mem_filter.mp hk).2,fun j => ?_⟩
  calc
    _ = ∑ k ∈ s, z k * A k j := by
      refine sum_subset ht.1 ?_
      intro k hk hkt
      have h : ¬ 0 < z k := fun he => hkt (mem_filter.mpr ⟨hk,he⟩)
      simp [le_antisymm (not_lt.mp h) (hz k hk)]
    _ = _ := by
      have h0 := congrFun hf j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      simp only [z, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, h0, mul_zero, sub_zero]

/-- At most one active constraint per column is needed on average. -/
theorem sparse_alternative (A : I → J → ℝ) (u : Finset I)
    (h : ¬ ∃ p : Lottery J, ∀ i ∈ u, ∑ j, p.prob j * A i j ≤ 0) :
    ∃ (s : Finset I) (w : I → ℝ), s ⊆ u ∧ s.card ≤ Fintype.card J ∧
      (∀ i ∈ s, 0 < w i) ∧ ∀ j, 0 < ∑ i ∈ s, w i * A i j := by
  classical
  let B (i : I) (j : J) := if i ∈ u then A i j else 0
  have hb : ¬ ∃ p : Lottery J, ∀ i, ∑ j, p.prob j * B i j ≤ 0 := by
    rintro ⟨p,hB⟩
    exact h ⟨p,fun i hi => by simpa [B,hi] using hB i⟩
  obtain ⟨v,hv,hB⟩ := separate B hb
  let good (s : Finset I) := s ⊆ u ∧ ∃ w : I → ℝ,
      (∀ i ∈ s, 0 < w i) ∧ ∀ j, 0 < ∑ i ∈ s, w i * A i j
  have first : good (u.filter fun i => 0 < v i) := by
    refine ⟨filter_subset _ _, v, fun i hi => (mem_filter.mp hi).2, fun j => ?_⟩
    have he : ∑ i, v i * B i j = ∑ i ∈ u, v i * A i j := by
      simp [B, mul_ite]
    rw [← sum_subset (filter_subset (fun i => 0 < v i) u) (f := fun i => v i * A i j)] at he
    · exact he ▸ hB j
    · intro i hi hnot
      have hh : ¬ 0 < v i := fun hv' => hnot (mem_filter.mpr ⟨hi,hv'⟩)
      simp [le_antisymm (not_lt.mp hh) (hv i)]
  obtain ⟨s,hs,hmin⟩ := (univ.filter good).exists_min_image card
    ⟨_,mem_filter.mpr ⟨mem_univ _, first⟩⟩
  obtain ⟨hu,w,hw,hcol⟩ := (mem_filter.mp hs).2
  refine ⟨s,w,hu,?_,hw,hcol⟩
  by_cases hind : LinearIndepOn ℝ A (s : Set I)
  · simpa only [Module.finrank_pi, Fintype.card_coe] using
      (show LinearIndependent ℝ (fun i : ↥s => A i) from hind).fintype_card_le_finrank
  obtain ⟨t,z,ht,hz,he⟩ := shrink A s w hw hind
  have ht' : good t := ⟨ht.1.trans hu,z,hz,fun j => (he j).symm ▸ hcol j⟩
  exact False.elim ((card_lt_card ht).not_ge (hmin t (mem_filter.mpr ⟨mem_univ _,ht'⟩)))

end TruthMines.MetricVoting.Four
