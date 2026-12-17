import TruthMines.BroadcastPotential.Broadcast

/-!
# Comparing costs and potentials after adding the leaves

Both functionals use the same sum over edges, with a different increasing
function of load. The compulsory leaf toll is the same in both comparisons.
-/

namespace TruthMines.BroadcastPotential

open ShapleyNetworkDesignPoS ShapleyNetworkGame SimpleGraph Finset
open scoped Classical

noncomputable section

variable {m a : ℕ}

def toll (m a : ℕ) := (game m a).optSocialCost / ((leaves m a).card + 1 : ℝ)

lemma base_nonneg (m a : ℕ) : 0 ≤ (game m a).optSocialCost := by
  obtain ⟨σ, h⟩ := (game m a).exists_optSocialCost_eq
  exact h ▸ (game m a).socialCost_nonneg σ

lemma toll_nonneg (m a : ℕ) : 0 ≤ toll m a :=
  div_nonneg (base_nonneg _ _) (by positivity)

def broadcast (m a : ℕ) : ShapleyNetworkGame (W m a) (Players m a) where
  graph := network m a
  cost e := if e ∈ (leaves m a).image stem then toll m a else price (Sym2.map home e)
  cost_nonneg _ := by split; exact toll_nonneg _ _; exact price_nonneg _
  src := some
  dst _ := none
  reachable i := by
    obtain ⟨σ⟩ := (game m a).profile_nonempty
    obtain ⟨p, _⟩ := lift_path (i := i) (σ i)
    exact ⟨p.1⟩

lemma cost_embed (a : ℕ) (e : Edge m) : (broadcast m a).cost (embed a e) = price e := by
  have hn : embed a e ∉ (leaves m a).image stem := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact stem_ne hi e he
  simp only [broadcast, ite_eq_right hn, home_embed]

lemma cost_stem {i : Players m a} (hi : i ∈ leaves m a) :
    (broadcast m a).cost (stem i) = toll m a :=
  ite_eq_left (mem_image_of_mem stem hi)

lemma cost_strict (hm : 0 < m) (a : ℕ) (e : Sym2 (W m a))
    (he : e ∈ (broadcast m a).graph.edgeSet) : 0 < (broadcast m a).cost e := by
  have hu : e ∈ (network m a).edgeFinset := mem_edgeFinset.mpr he
  rw [edge_union] at hu
  rcases mem_union.mp hu with hb | hl
  · obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
    rw [cost_embed]
    exact price_pos_edge a f (mem_edgeFinset.mp hf)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
  rw [cost_stem hi]
  exact div_pos (opt_pos hm a) (by positivity)

private def charge {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
    (G : ShapleyNetworkGame U I) (σ : G.Profile) (f : ℕ → ℝ) :=
  ∑ e ∈ G.graph.edgeFinset, G.cost e * f (G.edgeLoad σ e)

private def used (n : ℕ) : ℝ := if 0 < n then 1 else 0

private lemma used_mono : Monotone used := by
  intro i j h
  unfold used
  split_ifs <;> norm_num
  omega

private lemma charge_used {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
    (G : ShapleyNetworkGame U I) (σ : G.Profile) : charge G σ used = G.socialCost σ := by
  simp only [socialCost, charge, used, sum_filter, mul_ite, mul_one, mul_zero]

private lemma split_charge (σ : (broadcast m a).Profile) (f : ℕ → ℝ) :
    charge (broadcast m a) σ f =
    (∑ e ∈ baseEdges m a, price e * f ((broadcast m a).edgeLoad σ (embed a e))) +
    ∑ i ∈ leaves m a, toll m a * f ((broadcast m a).edgeLoad σ (stem i)) := by
  unfold charge
  have he : (broadcast m a).graph.edgeFinset = (network m a).edgeFinset := rfl
  rw [he, edge_union, sum_union (edges_disjoint _ _), sum_image (embed_inj _ _).injOn,
    sum_image (show Set.InjOn stem (↑(leaves m a) : Set (Players m a)) from
      fun _ hi _ _ h => stem_unique hi h)]
  congr 1
  · simp only [cost_embed]
  exact sum_congr rfl fun _ hi => by rw [cost_stem hi]

def fee (m a : ℕ) := (leaves m a).card * toll m a

lemma fee_bounds (m a : ℕ) : 0 ≤ fee m a ∧ fee m a ≤ (game m a).optSocialCost := by
  have h := toll_nonneg m a
  refine ⟨mul_nonneg (by positivity) h, ?_⟩
  apply (mul_le_mul_of_nonneg_right (show ((leaves m a).card : ℝ) ≤
    (leaves m a).card + 1 by linarith) h).trans
  exact (mul_div_cancel₀ _ (show ((leaves m a).card : ℝ) + 1 ≠ 0 by positivity)).le

private lemma lower_charge (σ : (broadcast m a).Profile) (τ : (game m a).Profile)
    (hc : ∀ e, (game m a).edgeLoad τ e ≤ (broadcast m a).edgeLoad σ (embed a e))
    (f : ℕ → ℝ) (hf : Monotone f) (h1 : f 1 = 1) :
    charge (game m a) τ f + fee m a ≤ charge (broadcast m a) σ f := by
  rw [split_charge]
  apply add_le_add
  · exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hf (hc e)) (price_nonneg _))
  have hs : fee m a = ∑ _i ∈ leaves m a, toll m a := by simp [fee]
  rw [hs]
  refine sum_le_sum fun i hi => ?_
  have hn : 0 < (broadcast m a).edgeLoad σ (stem i) :=
    (broadcast m a).edgeLoad_pos_of_mem (i := i) (List.mem_toFinset.mpr (forced_stem hi (σ i)))
  exact le_mul_of_one_le_right (toll_nonneg m a) (h1.symm.le.trans (hf hn))

private lemma upper_charge (σ : (broadcast m a).Profile) (τ : (game m a).Profile)
    (hc : ∀ e, (broadcast m a).edgeLoad σ (embed a e) ≤ (game m a).edgeLoad τ e)
    (hl : ∀ i ∈ leaves m a, (broadcast m a).edgeLoad σ (stem i) ≤ 1)
    (f : ℕ → ℝ) (hf : Monotone f) (h1 : f 1 = 1) :
    charge (broadcast m a) σ f ≤ charge (game m a) τ f + fee m a := by
  rw [split_charge]
  apply add_le_add
  · exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hf (hc e)) (price_nonneg _))
  have hs : fee m a = ∑ _i ∈ leaves m a, toll m a := by simp [fee]
  rw [hs]
  exact sum_le_sum fun i hi => mul_le_of_le_one_right (toll_nonneg m a)
    ((hf (hl i hi)).trans h1.le)

lemma compress (σ : (broadcast m a).Profile) :
    ∃ τ : (game m a).Profile,
      (game m a).rosenthalPotential τ + fee m a ≤ (broadcast m a).rosenthalPotential σ ∧
      (game m a).socialCost τ + fee m a ≤ (broadcast m a).socialCost σ := by
  choose p hp using (fun i => compress_walk (m := m) (a := a)
    (x := some i) (y := none) (σ i).1)
  let τ : (game m a).Profile := fun i => (p i).toPath
  have hc (e : Edge m) : (game m a).edgeLoad τ e ≤ (broadcast m a).edgeLoad σ (embed a e) := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mpr (hp i e
      ((p i).edges_toPath_subset_edges (List.mem_toFinset.mp (mem_filter.mp hi).2)))⟩
  refine ⟨τ, lower_charge σ τ hc _ H_mono (by simp [harmonicSum]), ?_⟩
  simpa only [charge_used] using lower_charge σ τ hc _ used_mono (by simp [used])

lemma expand (τ : (game m a).Profile) :
    ∃ σ : (broadcast m a).Profile,
      (broadcast m a).rosenthalPotential σ ≤ (game m a).rosenthalPotential τ + fee m a ∧
      (broadcast m a).socialCost σ ≤ (game m a).socialCost τ + fee m a := by
  choose p hp using (fun i => lift_path (i := i) (τ i))
  let σ : (broadcast m a).Profile := p
  have hc (e : Edge m) : (broadcast m a).edgeLoad σ (embed a e) ≤ (game m a).edgeLoad τ e := by
    apply card_le_card
    intro i hi
    rcases hp i _ (List.mem_toFinset.mp (mem_filter.mp hi).2) with ⟨hi, he⟩ | ⟨f, hf, he⟩
    · exact False.elim (stem_ne hi e he.symm)
    have heq := embed_inj m a he
    subst f
    exact mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mpr hf⟩
  have hl (i) (hi : i ∈ leaves m a) : (broadcast m a).edgeLoad σ (stem i) ≤ 1 := by
    have hu (j : Players m a) (h : stem i ∈ (p j).1.edges) : i = j := by
      rcases hp j _ h with ⟨_, he⟩ | ⟨f, _, he⟩
      · exact stem_unique hi he
      exact False.elim (stem_ne hi f he.symm)
    exact card_le_one.mpr fun j hj l hl =>
      (hu j (List.mem_toFinset.mp (mem_filter.mp hj).2)).symm.trans
        (hu l (List.mem_toFinset.mp (mem_filter.mp hl).2))
  refine ⟨σ, upper_charge σ τ hc hl _ H_mono (by simp [harmonicSum]), ?_⟩
  simpa only [charge_used] using upper_charge σ τ hc hl _ used_mono (by simp [used])

lemma opt_bounds (hm : 0 < m) (a : ℕ) :
    0 < (broadcast m a).optSocialCost ∧
      (broadcast m a).optSocialCost ≤ 2 * (game m a).optSocialCost := by
  obtain ⟨σ, hσ⟩ := (broadcast m a).exists_optSocialCost_eq
  obtain ⟨τ, _, ht⟩ := compress σ
  obtain ⟨τ', ht'⟩ := (game m a).exists_optSocialCost_eq
  obtain ⟨σ', _, hs'⟩ := expand τ'
  have hf := fee_bounds m a
  constructor
  · linarith [(game m a).optSocialCost_le τ, opt_pos hm a]
  linarith [(broadcast m a).optSocialCost_le σ']

theorem broadcast_ratio (hm : 0 < m) {σ : (broadcast m a).Profile}
    (hs : Minimum (broadcast m a) σ) :
    (m : ℝ) * (broadcast m a).optSocialCost ≤ 12 * (broadcast m a).socialCost σ := by
  obtain ⟨τ, ht, hc⟩ := compress σ
  have hmin : Minimum (game m a) τ := by
    intro τ'
    obtain ⟨σ', ht', _⟩ := expand τ'
    exact le_of_add_le_add_right ((ht.trans (hs σ')).trans ht')
  have hh := ratio hmin
  have hu := mul_le_mul_of_nonneg_left (opt_bounds hm a).2 (Nat.cast_nonneg (α := ℝ) m)
  linarith [(fee_bounds m a).1]

end
end TruthMines.BroadcastPotential
