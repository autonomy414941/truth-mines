module

public import TruthMines.Results.BroadcastPotential.Rerouting

/-!
# Social cost

At level k the links have total span half the width of the interval
(counting the upper endpoint just beyond the last vertex). The ordinary
social optimum can instead use just the consecutive unit steps.
-/

@[expose] public section

namespace TruthMines.Results.BroadcastPotential

open Finset SimpleGraph TruthMines.Core.GameTheory.ShapleyNetworkGame

variable {m a : ℕ}

def nodes (m : ℕ) := (univ : Finset (V m)).erase 0

lemma node_mem {x : V m} : x ∈ nodes m ↔ x ≠ 0 := by simp [nodes]

lemma level_length {k : ℕ} (hk : k < m) :
    (2 : ℝ) ^ m / 2 ≤ ((nodes m).filter (fun x => level x = k)).card * (2 : ℝ) ^ k := by
  let r := m - (k + 1)
  have heq : 2 ^ m = 2 ^ k * (2 * 2 ^ r) := by
    rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le hk]
  let f : Fin (2 ^ r) → V m := fun i =>
    ⟨2 ^ k * (2 * i.val + 1), by
      rw [heq]
      exact (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mpr (by omega)⟩
  have hf (i : Fin (2 ^ r)) : AtLevel k (f i) := atLevel_odd (a := i.val) rfl
  have hi : Function.Injective f := by
    intro i j h
    have hc : 2 ^ k * (2 * i.val + 1) = 2 ^ k * (2 * j.val + 1) := congrArg Fin.val h
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) hc
    exact Fin.ext (by omega)
  have hc : 2 ^ r ≤ ((nodes m).filter fun x => level x = k).card := by
    have := card_le_card_of_injOn (s := univ) (t := (nodes m).filter fun x => level x = k)
      f (fun i _ => mem_filter.mpr ⟨node_mem.mpr (hf i).1, (hf i).2⟩) hi.injOn
    simpa using this
  have heq' : (2 : ℝ) ^ m = 2 ^ k * (2 * 2 ^ r) := by exact_mod_cast heq
  rw [heq']
  have hc' : (2 : ℝ) ^ r ≤ ((nodes m).filter (fun x => level x = k)).card := by
    exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hc' (show (0 : ℝ) ≤ 2 ^ k by positivity)]

lemma link_sum (m : ℕ) :
    (m : ℝ) * ((m + 1) * (2 ^ m / 2 : ℝ)) ≤ ∑ x ∈ nodes m, price (link x) := by
  have hf : ∀ x ∈ nodes m, level x ∈ range m :=
    fun _ hx => mem_range.mpr (level_lt (node_mem.mp hx))
  rw [← sum_fiberwise_of_maps_to hf]
  have h (k : ℕ) (hk : k ∈ range m) :
      ((m : ℝ) + 1) * (2 ^ m / 2) ≤ ∑ x ∈ nodes m with level x = k, price (link x) := by
    have hs := level_length (mem_range.mp hk)
    have hu := unit_lower (mem_range.mp hk)
    calc
      _ ≤ unit m k * (((nodes m).filter fun x => level x = k).card * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg hu hs (by positivity) (by positivity)
      _ = ∑ x ∈ nodes m with level x = k, unit m k * (2 : ℝ) ^ k := by
        rw [sum_const, nsmul_eq_mul]; ring
      _ = _ := sum_congr rfl fun _ hx =>
        (price_link ⟨node_mem.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩).symm
  simpa only [sum_const, nsmul_eq_mul, card_range] using sum_le_sum h

lemma social_lower {σ : (game m a).Profile} (hs : Minimum (game m a) σ) :
    (m : ℝ) * ((m + 1) * (2 ^ m / 2 : ℝ)) ≤ (game m a).socialCost σ := by
  classical
  obtain ⟨P, rfl, hzero⟩ := grouped hs
  have hin : (nodes m).image link ⊆
      (game m a).graph.edgeFinset.filter (fun e => 0 < (game m a).edgeLoad (profile a P) e) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    have hx' := node_mem.mp hx
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr ?_, ?_⟩
    · exact (top_adj _ _).mpr (fun he => (parent_lt hx').ne (congrArg Fin.val he.symm))
    rw [load_eq]
    exact (mass_pos a hx').trans_le (load_ge a (all_links hs hzero hx'))
  apply (link_sum m).trans
  rw [← sum_image link_inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => price_nonneg _)

def stepBack (x : V m) : V m := ⟨x.val - 1, (Nat.sub_le _ _).trans_lt x.isLt⟩

def stepEdge (x : V m) : Edge m := s(x, stepBack x)

lemma line_walk (x : V m) : ∃ w : (⊤ : SimpleGraph (V m)).Walk x 0,
    ∀ e ∈ w.edges, e ∈ univ.image stepEdge := by
  suffices hh : ∀ i : ℕ, ∀ y : V m, y.val ≤ i →
      ∃ w : (⊤ : SimpleGraph (V m)).Walk y 0, ∀ e ∈ w.edges, e ∈ univ.image stepEdge from
    hh x.val x le_rfl
  intro i
  induction i with
  | zero =>
    intro y hy
    have h : y = 0 := Fin.ext (Nat.eq_zero_of_le_zero hy)
    subst y
    exact ⟨Walk.nil, by simp⟩
  | succ i ih =>
    intro y hy
    by_cases hz : y = 0
    · subst y
      exact ⟨Walk.nil, by simp⟩
    have hp : 0 < y.val := Nat.pos_of_ne_zero (fun he => hz (Fin.ext he))
    have ht : (stepBack y).val < y.val := Nat.sub_lt hp (by decide)
    obtain ⟨p, hp⟩ := ih (stepBack y) (by omega)
    refine ⟨Walk.cons ((top_adj _ _).mpr (fun he => ht.ne (congrArg Fin.val he.symm))) p, ?_⟩
    intro e he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact mem_image_of_mem stepEdge (mem_univ y)
    exact hp e he

lemma opt_upper (m a : ℕ) :
    (game m a).optSocialCost ≤ (2 * (m : ℝ) + 3) * 2 ^ m := by
  classical
  choose w hw using (line_walk (m := m))
  let P : Routes m := fun x => (w x).toPath
  apply ((game m a).optSocialCost_le (profile a P)).trans
  have hin : (game m a).graph.edgeFinset.filter
      (fun e => 0 < (game m a).edgeLoad (profile a P) e) ⊆ univ.image stepEdge := by
    intro e he
    obtain ⟨i, hi⟩ := card_pos.mp (mem_filter.mp he).2
    exact hw i.1 _ ((w i.1).edges_toPath_subset_edges (List.mem_toFinset.mp (mem_filter.mp hi).2))
  have hp (e : Edge m) (he : e ∈ univ.image stepEdge) : price e ≤ 2 * (m : ℝ) + 3 := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    have hlen : span (stepEdge x) ≤ 1 := by
      change Nat.dist x.val (x.val - 1) ≤ 1
      unfold Nat.dist
      omega
    apply (price_bounds _).2.trans
    have hlen' : (span (stepEdge x) : ℝ) ≤ 1 := by exact_mod_cast hlen
    unfold unit
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlen' (show 0 ≤ 2 * (m : ℝ) + 3 by positivity)]
  have hc : ((univ.image (stepEdge (m := m))).card : ℝ) ≤ 2 ^ m := by
    have h := card_image_le (s := univ) (f := stepEdge (m := m))
    simp [V] at h
    exact_mod_cast h
  apply (sum_le_sum_of_subset_of_nonneg (f := price) hin (fun _ _ _ => price_nonneg _)).trans
  apply (sum_le_card_nsmul _ _ _ hp).trans
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

lemma opt_pos (hm : 0 < m) (a : ℕ) : 0 < (game m a).optSocialCost := by
  classical
  obtain ⟨σ, hσ⟩ := (game m a).exists_optSocialCost_eq
  rw [← hσ]
  let x : V m := ⟨1, Nat.one_lt_pow hm.ne' (by decide)⟩
  have hx : x ≠ 0 := fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := sources a x hx
  have he : (σ i).1.edges ≠ [] := by
    intro h
    exact hx (hi.symm.trans (SimpleGraph.Walk.edges_eq_nil.mp h).eq)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ he
  have he' : e ∈ (game m a).pathEdgeFinset (σ i) := List.mem_toFinset.mpr he
  have hg := (game m a).pathEdgeFinset_subset_edgeFinset _ he'
  have hu : e ∈ (game m a).graph.edgeFinset.filter (fun z => 0 < (game m a).edgeLoad σ z) :=
    mem_filter.mpr ⟨hg, (game m a).edgeLoad_pos_of_mem he'⟩
  exact (price_pos_edge a e (mem_edgeFinset.mp hg)).trans_le
    (single_le_sum (f := (game m a).cost) (fun _ _ => price_nonneg _) hu)

theorem ratio {σ : (game m a).Profile} (hs : Minimum (game m a) σ) :
    (m : ℝ) * (game m a).optSocialCost ≤ 6 * (game m a).socialCost σ := by
  have hu := mul_le_mul_of_nonneg_left (opt_upper m a) (Nat.cast_nonneg (α := ℝ) m)
  linarith [social_lower hs, show 0 ≤ (m : ℝ) ^ 2 * 2 ^ m by positivity]

end TruthMines.Results.BroadcastPotential
