module

public import TruthMines.Results.FiveBody.Change

/-!
# Disjoint accounting for repeated visits

K is the compact set of times satisfying the two closed visit tests.
At each important time, K contains a left neighborhood of that time.
This one-sided condition allows the trajectory to end at an important
time. Only components meeting the important set are charged.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {K E : Set ℝ}

def visits (K E : Set ℝ) : Set (Set ℝ) := connectedComponentIn K '' E

lemma visits_disjoint (K E : Set ℝ) : (visits K E).PairwiseDisjoint id := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ hn
  exact disjoint_left.mpr fun z hz hz' =>
    hn ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)

lemma visit_interval (hK : IsCompact K) (hE : ∀ t ∈ E, K ∈ 𝓝[≤] t)
    {J : Set ℝ} (hJ : J ∈ visits K E) :
    ∃ a b, J = Icc a b ∧ a < b ∧ Icc a b ⊆ K ∧ K ∉ 𝓝[≤] a ∧
      ∃ t ∈ E, t ∈ Ioc a b := by
  obtain ⟨t,ht,rfl⟩ := hJ
  let J := connectedComponentIn K t
  have hn := hE t ht
  have htJ : t ∈ J := mem_connectedComponentIn (mem_of_mem_nhdsWithin self_mem_Iic hn)
  have hc : IsPreconnected J := isPreconnected_connectedComponentIn
  have hsub : J ⊆ K := connectedComponentIn_subset K t
  have hj : IsCompact J := hK.of_isClosed_subset (isClosed_of_closure_subset
    (hc.closure.subset_connectedComponentIn (subset_closure htJ)
      ((closure_mono hsub).trans hK.isClosed.closure_subset))) hsub
  obtain ⟨a,ha⟩ := hj.exists_isLeast ⟨t,htJ⟩
  obtain ⟨b,hb⟩ := hj.exists_isGreatest ⟨t,htJ⟩
  have he : J = Icc a b := Subset.antisymm (fun _ hu => ⟨ha.2 hu,hb.2 hu⟩)
    (hc.Icc_subset ha.1 hb.1)
  have hex : K ∉ 𝓝[≤] a := by
    intro h
    obtain ⟨c,hc',hca⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp h
    have hu := isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr hc'.le)
      hca (left_mem_Icc.mpr hc'.le)
    rw [← connectedComponentIn_eq ha.1] at hu
    exact hc'.not_ge (ha.2 hu)
  have hat : a < t := (ha.2 htJ).lt_of_ne (by rintro rfl; exact hex hn)
  exact ⟨a,b,he,hat.trans_le (hb.2 htJ),he ▸ hsub,hex,t,ht,hat,hb.2 htJ⟩

lemma visits_countable (hK : IsCompact K) (hE : ∀ t ∈ E, K ∈ 𝓝[≤] t) :
    (visits K E).Countable := by
  have hd : (visits K E).PairwiseDisjoint interior :=
    (visits_disjoint K E).mono (fun _ => interior_subset)
  refine hd.countable_of_isOpen (fun _ _ => isOpen_interior) ?_
  intro J hJ
  obtain ⟨a,b,rfl,hab,_⟩ := visit_interval hK hE hJ
  rw [interior_Icc]
  exact nonempty_Ioo.mpr hab

/-- Summing a uniform estimate per visit needs no bound on their number.
The left-hand density can already include the indicator of important
times. Neither density needs continuity or a measurable choice of visits. -/
theorem sum_visit_cost (hK : IsCompact K) (hE : ∀ t ∈ E, K ∈ 𝓝[≤] t)
    (f g : ℝ → ENNReal) (C : ENNReal)
    (hcost : ∀ a b, a < b → Icc a b ⊆ K → K ∉ 𝓝[≤] a →
      (∃ t ∈ E, t ∈ Ioc a b) →
      (∫⁻ t in Icc a b, f t) ≤ C * ∫⁻ t in Icc a b, g t) :
    (∫⁻ t in E, f t) ≤ C * ∫⁻ t in K, g t := by
  let V := visits K E
  let U := ⋃ J ∈ V, id J
  have hsub : E ⊆ U := by
    intro t ht
    exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ ht,
      mem_connectedComponentIn (mem_of_mem_nhdsWithin self_mem_Iic (hE t ht))⟩
  have hsub' : U ⊆ K := by
    intro t ht
    obtain ⟨J,hJ,h⟩ := mem_iUnion₂.mp ht
    obtain ⟨a,b,rfl,_,hs,_⟩ := visit_interval hK hE hJ
    exact hs h
  have hm : ∀ J ∈ V, MeasurableSet (id J) := by
    intro J hJ
    obtain ⟨a,b,rfl,_⟩ := visit_interval hK hE hJ
    exact measurableSet_Icc
  have sum (u : ℝ → ENNReal) := lintegral_biUnion (visits_countable hK hE) hm
    (visits_disjoint K E) u (μ := volume)
  refine (lintegral_mono_set hsub).trans (le_trans ?_
    (mul_le_mul_right (lintegral_mono_set hsub') C))
  rw [sum f,sum g,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum ?_
  rintro ⟨J,hJ⟩
  obtain ⟨a,b,rfl,hab,hs,hh,ht⟩ := visit_interval hK hE hJ
  exact hcost a b hab hs hh ht

end TruthMines.FiveBody
