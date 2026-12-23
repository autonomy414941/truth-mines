module

public import TruthMines.Core.Probability.StatMech.Exploration
public import TruthMines.Core.Probability.StatMech.Percolation.Basic

/-!
# The number of edges which join two large clusters

Let `F` be a finite set of edges and `B` a finite set of vertices. An edge `e ∈ F` is counted if,
without it, its endpoints lie in two distinct clusters of open edges of `F` which both meet `B`
(`mergeEvent`). The Aizenman–Kesten–Newman inequality `exists_sum_mergeEvent_le` states that for
`0 < p < 1` and every `δ > 0` the mean number of these edges is at most `2 δ |F| + C |B|`, where
`C` depends on `p` and `δ` only.

Opening a counted edge lowers the number `f` of clusters which meet `B`. So by Russo's formula the
mean number of counted edges is at most `-(d/dp) E f`. The function `f` is the sum over `a ∈ B` of
the indicators that `a` is the smallest point of `B` in its cluster, and these are determined by the
explored cluster of `a`. The bound of `Exploration.lean` for the derivative applies to them.

References: M. Aizenman, H. Kesten and C. M. Newman, *Comm. Math. Phys.* 111 (1987) 505–531;
A. Gandolfi, G. Grimmett and L. Russo, *Comm. Math. Phys.* 114 (1988) 549–552; R. Cerf, *Ann.
Probab.* 43 (2015) 2458–2480. They bound the same mean by counting the open and closed edges which
meet each cluster; Russo's formula replaces this count here.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

variable {V : Type*} {G : SimpleGraph V}

/-! ## The number of clusters which meet a finite set -/

section Merge

variable (G) (F : Finset (Sym2 V)) (B : Finset V)

/-- The edge `e` joins two clusters which both meet `B`, for the open edges in `F \ {e}`. -/
def mergeEvent (e : Sym2 V) : Set (Set (Sym2 V)) :=
  {ω | ∃ x y, e = s(x, y) ∧ (∃ a ∈ B, a ∈ cluster G ((ω \ {e}) ∩ F) x) ∧
    (∃ b ∈ B, b ∈ cluster G ((ω \ {e}) ∩ F) y) ∧ y ∉ cluster G ((ω \ {e}) ∩ F) x}

open Classical in
/-- The edges of `F` which meet the cluster of `a`. -/
private noncomputable def explored (a : V) (ω : Set (Sym2 V)) : Finset (Sym2 V) :=
  F.filter fun e ↦ ∃ x ∈ e, x ∈ cluster G (ω ∩ F) a

private theorem explored_subset (a : V) (ω : Set (Sym2 V)) : explored G F a ω ⊆ F := by
  classical exact Finset.filter_subset _ _

private theorem cluster_explored {a : V} {ω ω' : Set (Sym2 V)}
    (h : ∀ e ∈ explored G F a ω, e ∈ ω ↔ e ∈ ω') :
    cluster G (ω' ∩ F) a = cluster G (ω ∩ F) a := by
  classical
  refine cluster_congr fun x hx b _ ↦ and_congr_left fun hF ↦ h _ ?_
  exact Finset.mem_filter.2 ⟨hF, x, by simp, hx⟩

private theorem isExploration_explored (a : V) : IsExploration (explored G F a) := fun ω ω' h ↦ by
  rw [explored, explored, cluster_explored G F h]

variable [LinearOrder V]

/-- The vertex `a` is the smallest point of `B` in its cluster. -/
private def Leads (a : V) (ω : Set (Sym2 V)) : Prop :=
  ∀ b ∈ B, b ∈ cluster G (ω ∩ F) a → a ≤ b

open Classical in
private noncomputable def leadsIndicator (a : V) (ω : Set (Sym2 V)) : ℝ :=
  if Leads G F B a ω then 1 else 0

private theorem isRevealed_leadsIndicator (a : V) :
    IsRevealed (explored G F a) (leadsIndicator G F B a) := fun ω ω' h ↦ by
  rw [leadsIndicator, leadsIndicator, Leads, Leads, cluster_explored G F h]

open Classical in
/-- The clusters of the leaders are disjoint, so an edge meets at most two of them. -/
private theorem sum_leadsIndicator_mul_card_le (ω : Set (Sym2 V)) :
    ∑ a ∈ B, leadsIndicator G F B a ω * (explored G F a ω).card ≤ 2 * F.card := by
  let L := B.filter fun a ↦ Leads G F B a ω
  have h₁ : ∑ a ∈ B, leadsIndicator G F B a ω * (explored G F a ω).card =
      ((∑ a ∈ L, (explored G F a ω).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [leadsIndicator]
  have h₂ (x : V) : (L.filter fun a ↦ x ∈ cluster G (ω ∩ F) a).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha a' ha' ↦ ?_
    simp only [L, Finset.mem_filter] at ha ha'
    have haa' : a' ∈ cluster G (ω ∩ F) a := mem_cluster_trans ha.2 (mem_cluster_comm.1 ha'.2)
    exact (ha.1.2 a' ha'.1.1 haa').antisymm (ha'.1.2 a ha.1.1 (mem_cluster_comm.1 haa'))
  have h₃ : ∑ a ∈ L, (explored G F a ω).card ≤ 2 * F.card := by
    simp only [explored, Finset.card_filter]
    rw [Finset.sum_comm, mul_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ ?_
    rw [← Finset.card_filter]
    induction e with | _ x y
    refine le_trans (Finset.card_le_card fun a ha ↦ ?_) ((Finset.card_union_le
      (L.filter fun a ↦ x ∈ cluster G (ω ∩ F) a) (L.filter fun a ↦ y ∈ cluster G (ω ∩ F) a)).trans
      (add_le_add (h₂ x) (h₂ y)))
    simpa [← and_or_left] using ha
  rw [h₁]
  exact_mod_cast h₃

open Classical in
/-- Opening an edge which joins two clusters meeting `B` lowers the number of these clusters. -/
private theorem merge_indicator_le {e : Sym2 V} (he : e ∈ G.edgeSet) (heF : e ∈ F)
    (ω : Set (Sym2 V)) : (mergeEvent G F B e).indicator (1 : Set (Sym2 V) → ℝ) ω ≤
      ∑ a ∈ B, leadsIndicator G F B a (ω \ {e}) - ∑ a ∈ B, leadsIndicator G F B a (insert e ω) := by
  let L (ω : Set (Sym2 V)) := B.filter fun a ↦ Leads G F B a ω
  have hL (ω : Set (Sym2 V)) : ∑ a ∈ B, leadsIndicator G F B a ω = (L ω).card := by
    simp [L, leadsIndicator, Finset.sum_boole]
  have hmono : (ω \ {e}) ∩ F ⊆ insert e ω ∩ F :=
    Set.inter_subset_inter_left _ (Set.sdiff_subset.trans (Set.subset_insert _ _))
  have hsub : L (insert e ω) ⊆ L (ω \ {e}) := fun a ha ↦ by
    simp only [L, Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, fun b hb hab ↦ ha.2 b hb (cluster_mono hmono a hab)⟩
  rw [hL, hL]
  by_cases hω : ω ∈ mergeEvent G F B e
  · rw [Set.indicator_of_mem hω, Pi.one_apply, le_sub_iff_add_le]
    obtain ⟨x, y, rfl, ha, hb, hxy⟩ := hω
    -- The leader of the cluster of a vertex `v`.
    have hlead (v : V) (hv : ∃ a ∈ B, a ∈ cluster G ((ω \ {s(x, y)}) ∩ F) v) :
        ∃ a ∈ L (ω \ {s(x, y)}), a ∈ cluster G ((ω \ {s(x, y)}) ∩ F) v := by
      obtain ⟨a, ha, haB⟩ := hv
      have hne : (B.filter fun a ↦ a ∈ cluster G ((ω \ {s(x, y)}) ∩ F) v).Nonempty :=
        ⟨a, Finset.mem_filter.2 ⟨ha, haB⟩⟩
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
      refine ⟨_, Finset.mem_filter.2 ⟨h₁, fun b hb hab ↦ Finset.min'_le _ _ ?_⟩, h₂⟩
      exact Finset.mem_filter.2 ⟨hb, mem_cluster_trans h₂ hab⟩
    obtain ⟨a, ha, hxa⟩ := hlead x ha
    obtain ⟨b, hb, hyb⟩ := hlead y hb
    have hab : a ≠ b := by
      rintro rfl
      exact hxy (mem_cluster_trans hxa (mem_cluster_comm.1 hyb))
    have hopen : y ∈ cluster G (insert s(x, y) ω ∩ F) x :=
      mem_cluster_of_adj (self_mem_cluster _ x) he ⟨Set.mem_insert _ _, heF⟩
    have hjoin : b ∈ cluster G (insert s(x, y) ω ∩ F) a :=
      mem_cluster_trans (mem_cluster_comm.1 (cluster_mono hmono x hxa))
        (mem_cluster_trans hopen (cluster_mono hmono y hyb))
    -- Only one of the two leaders remains.
    have hlt : L (insert s(x, y) ω) ⊂ L (ω \ {s(x, y)}) := by
      refine hsub.ssubset_of_ne fun heq ↦ hab ?_
      have ha' := Finset.mem_filter.1 (heq ▸ ha)
      have hb' := Finset.mem_filter.1 (heq ▸ hb)
      exact (ha'.2 b hb'.1 hjoin).antisymm (hb'.2 a ha'.1 (mem_cluster_comm.1 hjoin))
    exact_mod_cast (add_comm _ _).trans_le (Finset.card_lt_card hlt)
  · rw [Set.indicator_of_notMem hω, sub_nonneg]
    exact_mod_cast Finset.card_le_card hsub

end Merge

theorem dependsOn_mergeEvent [DecidableEq (Sym2 V)] (F : Finset (Sym2 V)) (B : Finset V)
    (e : Sym2 V) :
    DependsOn (coordEvent (mergeEvent G F B e)) (F.erase e : Finset (Sym2 V)) := by
  refine dependsOn_coordEvent_iff.2 fun ω ω' h ↦ ?_
  have : (ω \ {e}) ∩ F = (ω' \ {e}) ∩ F := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]
    refine and_congr_left fun hi ↦ and_congr_left fun hie ↦ h i ?_
    simp [hi, hie]
  simp only [mergeEvent, Set.mem_ofPred_eq, this]

/-- **The Aizenman–Kesten–Newman inequality.** In a finite set `F` of edges, the mean number of
edges which join two distinct clusters meeting `B` is at most `2 δ |F| + C |B|`. Here `δ > 0` is
arbitrary, and `C` does not depend on `F` and `B`. -/
theorem exists_sum_mergeEvent_le {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset (Sym2 V)) (B : Finset V), ↑F ⊆ G.edgeSet →
      ∑ e ∈ F, setBer(G.edgeSet, p).real (mergeEvent G F B e) ≤ 2 * δ * F.card + C * B.card := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT V
  obtain ⟨C, hC, h⟩ := exists_neg_deriv_localMean_le (ι := Sym2 V) hp0 hp1 hδ
  have hI : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := p.2
  refine ⟨C, hC, fun F B hF ↦ ?_⟩
  let g := leadsIndicator G F B
  let f : Set (Sym2 V) → ℝ := fun ω ↦ ∑ a ∈ B, g a ω
  -- By Russo's formula, the left side is at most `-(d/dp) E f`.
  have h₁ : ∑ e ∈ F, setBer(G.edgeSet, p).real (mergeEvent G F B e) ≤ -deriv (localMean F f) p := by
    rw [(hasDerivAt_localMean F f p).deriv, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [measureReal_eq_localPoly (dependsOn_mergeEvent F B e)
      (fun i hi ↦ hF (Finset.mem_of_mem_erase hi)) p, localPoly_eq_localMean]
    refine (localMean_mono _ (merge_indicator_le G F B (hF he) he) hI).trans (le_of_eq ?_)
    simp only [localMean, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [f, g]; ring
  -- The function `f` is a sum of functions of explored clusters.
  have h₂ : localMean F f = fun t ↦ ∑ a ∈ B, localMean F (g a) t := by
    funext t
    simp only [localMean, f, Finset.mul_sum]
    exact Finset.sum_comm
  have h₃ : deriv (localMean F f) p = ∑ a ∈ B, deriv (localMean F (g a)) p := by
    rw [h₂, deriv_fun_sum fun a _ ↦ (hasDerivAt_localMean F (g a) p).differentiableAt]
  have h₄ (a : V) : -deriv (localMean F (g a)) p ≤
      δ * localMean F (fun ω ↦ g a ω * (explored G F a ω).card) p + C :=
    h F (explored G F a) (g a) (isExploration_explored G F a) (explored_subset G F a)
      (isRevealed_leadsIndicator G F B a) fun ω ↦ by
        simp only [g, leadsIndicator]
        split_ifs <;> simp
  have h₅ : ∑ a ∈ B, localMean F (fun ω ↦ g a ω * (explored G F a ω).card) p ≤ 2 * F.card := by
    have h₆ := localMean_mono F (sum_leadsIndicator_mul_card_le G F B) hI
    rw [localMean_const] at h₆
    refine le_trans (le_of_eq ?_) h₆
    simp only [localMean, Finset.mul_sum]
    exact Finset.sum_comm
  calc _ ≤ _ := h₁
    _ = ∑ a ∈ B, -deriv (localMean F (g a)) p := by rw [h₃, Finset.sum_neg_distrib]
    _ ≤ ∑ a ∈ B, (δ * localMean F (fun ω ↦ g a ω * (explored G F a ω).card) p + C) :=
        Finset.sum_le_sum fun a _ ↦ h₄ a
    _ = δ * ∑ a ∈ B, localMean F (fun ω ↦ g a ω * (explored G F a ω).card) p + C * B.card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm C]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h₅ hδ.le]

end TruthMines.Core.Probability.StatMech
