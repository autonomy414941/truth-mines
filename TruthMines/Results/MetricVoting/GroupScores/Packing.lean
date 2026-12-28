module

public import TruthMines.Results.MetricVoting.GroupScores.Intervals
import Mathlib.Tactic.Linarith

/-!
# Packing interleaved groups

Each residual group has a lower bound on its positions. We pack it at the
larger of that bound and the combined length of the earlier groups. The
comparison intervals may overlap. The proof splits where the discrepancy
between the lower bound and the earlier length is largest.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores
open Finset
open scoped Classical

variable {ι C : Type} [Fintype C] {P : C → ℕ} {S : Finset C}

/-- There is room for the entire selection to the right of a common lower bound. -/
theorem room (p : Lottery C) {q : ℝ} (hq : q ≤ 1)
    (h : ∀ i ∈ S, q ≤ rank p.prob P i) : q + mass p.prob S ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa [mass] using hq
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image P hs
  have hd : Disjoint (prior P univ i) S :=
    disjoint_left.mpr fun j hj hj' => (hmax j hj').not_gt (mem_prior.mp hj).2
  exact (add_le_add_left (h i hi) _).trans (mass_add_le_one p hd)

/-- Pack all selected intervals starting at q. -/
theorem pack (p : Lottery C) (hP : Function.Injective P)
    {F : ℝ → ℝ} (hF : IncreasingInc F) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i ∈ S, q ≤ rank p.prob P i) :
    inc F q (mass p.prob S) ≤ value F p.prob P S := by
  rw [← inc_sum F q p.prob P S hP.injOn]
  refine sum_le_sum fun i hi => hF _ _ _ (add_nonneg hq (mass_nonneg p.nonneg _))
    ?_ (p.nonneg i) (rank_add_le p P i)
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image P ⟨i, hi⟩
  have hd : Disjoint (prior P univ j) (prior P S i) :=
    disjoint_left.mpr fun k hk hk' =>
      (hmax k (mem_prior.mp hk').1).not_gt (mem_prior.mp hk).2
  have hsub : prior P univ j ∪ prior P S i ⊆ prior P univ i := by
    intro k hk
    refine mem_prior.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hk with hk | hk
    · exact lt_of_le_of_lt (hmax i hi) (mem_prior.mp hk).2
    · exact (mem_prior.mp hk).2
  have hs := mass_mono p.nonneg hsub
  rw [mass_union hd] at hs
  exact (add_le_add_left (h j hj) _).trans hs

/-- Order by decreasing key. At the point of largest delay, every later
comparison interval starts no farther right than in a consecutive packing
of the suffix. -/
theorem pack_groups (p : Lottery C) (hP : Function.Injective P)
    {F : ℝ → ℝ} (hF : IncreasingInc F) (R : ι → Finset C)
    (l q : ι → ℝ) (key : ι → ℕ) (D : Finset ι)
    (hdis : (D : Set ι).PairwiseDisjoint R)
    (hlen : ∀ i ∈ D, l i = mass p.prob (R i))
    (hkey : Set.InjOn key D)
    (horder : ∀ i ∈ D, ∀ j ∈ D, key j ≤ key i → q i ≤ q j)
    (hq : ∀ i ∈ D, 0 ≤ q i ∧ q i ≤ 1)
    (hstart : ∀ i ∈ D, ∀ c ∈ R i, q i ≤ rank p.prob P c) :
    ∑ i ∈ D, inc F (max (q i) (offset l key D i)) (l i) ≤
      ∑ i ∈ D, value F p.prob P (R i) := by
  induction D using Finset.strongInduction with
  | H D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hD
    · simp
    obtain ⟨a, ha, hmax⟩ := D.exists_max_image (fun i => q i - offset l key D i) hD
    obtain ⟨b, hb, hfirst⟩ := D.exists_max_image key hD
    have hgap : offset l key D a ≤ q a := by
      have hb0 : prior key D b = ∅ := by
        ext i
        simp only [mem_prior, notMem_empty, iff_false, not_and]
        exact fun hi => (hfirst i hi).not_gt
      have he : offset l key D b = 0 := by simp [offset, hb0, mass]
      have h := hmax b hb
      rw [he] at h
      linarith [(hq b hb).1]
    let B := prior key D a
    let T := D \ B
    have hB : B ⊆ D := filter_subset _ _
    have hT : T ⊆ D := sdiff_subset
    have hB' : B ⊂ D := Finset.ssubset_iff_subset_ne.mpr
      ⟨hB, fun he => (lt_irrefl (key a)) (mem_prior.mp (show a ∈ B by rwa [he])).2⟩
    have hpart : T ∪ B = D := sdiff_union_of_subset hB
    have hd : Disjoint T B := sdiff_disjoint
    have hTkey (j : ι) (hj : j ∈ T) : key j ≤ key a :=
      le_of_not_gt (fun h => (mem_sdiff.mp hj).2 (mem_prior.mpr ⟨hT hj, h⟩))
    have hpre (i : ι) (hi : i ∈ B) : prior key D i = prior key B i := by
      ext j
      simp only [mem_prior]
      exact ⟨fun h => ⟨mem_prior.mpr ⟨h.1, lt_trans (mem_prior.mp hi).2 h.2⟩, h.2⟩,
        fun h => ⟨hB h.1, h.2⟩⟩
    have hoff (i : ι) (hi : i ∈ T) :
        offset l key D i = offset l key T i + offset l key D a := by
      have he : prior key D i = prior key T i ∪ B := by
        ext j
        rw [mem_union, mem_prior, mem_prior]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_cases hj : j ∈ B
          · exact Or.inr hj
          · exact Or.inl ⟨mem_sdiff.mpr ⟨h.1,hj⟩, h.2⟩
        · rcases h with h | h
          · exact ⟨hT h.1, h.2⟩
          · exact ⟨hB h, lt_of_le_of_lt (hTkey i hi) (mem_prior.mp h).2⟩
      rw [offset, he, mass_union (hd.mono_left (show prior key T i ⊆ T from filter_subset _ _))]
      rfl
    have hdisT : (T : Set ι).PairwiseDisjoint R := Set.Pairwise.mono hT hdis
    have hstartT (c : C) (hc : c ∈ T.biUnion R) : q a ≤ rank p.prob P c := by
      obtain ⟨i, hi, hc'⟩ := mem_biUnion.mp hc
      exact (horder a ha i (hT hi) (hTkey i hi)).trans (hstart i (hT hi) c hc')
    have htot : mass p.prob (T.biUnion R) = mass l T := by
      unfold mass
      rw [sum_biUnion hdisT]
      exact sum_congr rfl fun i hi => (hlen i (hT hi)).symm
    have hroom := room p (hq a ha).2 hstartT
    rw [htot] at hroom
    have htotal := pack p hP hF (hq a ha).1 hstartT
    rw [htot, ← inc_sum F (q a) l key T (hkey.mono hT), value, sum_biUnion hdisT] at htotal
    have hsuf : ∑ i ∈ T, inc F (max (q i) (offset l key D i)) (l i) ≤
        ∑ i ∈ T, value F p.prob P (R i) := by
      refine le_trans (sum_le_sum ?_) htotal
      intro i hi
      have hn (j : ι) (hj : j ∈ T) : 0 ≤ l j := by
        rw [hlen j (hT hj)]
        exact mass_nonneg p.nonneg _
      refine hF _ _ _ (le_max_of_le_left (hq i (hT hi)).1) ?_ (hn i hi) ?_
      · have hm := hmax i (hT hi)
        rw [hoff i hi] at hm
        rw [hoff i hi]
        exact max_le (by linarith) (by linarith)
      · have hsub : insert i (prior key T i) ⊆ T := insert_subset hi (filter_subset _ _)
        have hle := sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hn j hj)
          (f := l)
        rw [sum_insert (by simp)] at hle
        change l i + offset l key T i ≤ mass l T at hle
        linarith
    have hbefore := ih B hB' (Set.Pairwise.mono hB hdis) (fun i hi => hlen i (hB hi))
      (hkey.mono hB) (fun i hi j hj => horder i (hB hi) j (hB hj))
      (fun i hi => hq i (hB hi)) (fun i hi => hstart i (hB hi))
    have hbefore' : ∑ i ∈ B, inc F (max (q i) (offset l key D i)) (l i) ≤
        ∑ i ∈ B, value F p.prob P (R i) := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hbefore
      intro i hi
      rw [offset, hpre i hi, offset]
    have hu := add_le_add hsuf hbefore'
    rw [← sum_union hd, ← sum_union hd, hpart] at hu
    exact hu

end TruthMines.MetricVoting.GroupScores
