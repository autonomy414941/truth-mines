import TruthMines.UndirectedShapleyPoSAsymptotics.TerminalTour

/-!
# Strict-Positivity Perturbation Reduction and Equilibrium Degree-2 Super-Edge Forest Extraction

This module completes the static graph-structural reductions for general undirected multicast
Shapley network design games (`∀ i : Player, G.dst i = r`):

1. **Zero-Cost Perturbation Reduction (`posCostPerturbGame`,
   `priceOfStability_le_of_posCost_games`)**:
   Perturbing every edge cost by `+ ε` (`ε > 0`) yields a multicast game on the exact same graph
   and `Profile` space with strictly positive edge costs (`∀ e, 0 < cost_ε e`). Because `G.Profile`
   is finite, choosing `ε > 0` below the minimum strict improving gap over the finitely many
   non-Nash profiles ensures that *every* pure Nash equilibrium of `G.posCostPerturbGame ε` is
   already an exact pure Nash equilibrium of `G`, reducing any universal constant upper bound
   `priceOfStability ≤ C` on arbitrary nonnegative-cost multicast games to strictly positive-cost
   multicast games.

2. **Unique Outgoing Arborescence and Degree-`2` Super-Edge Forest Extraction
   (`multicast_posCost_unique_next`, `exists_multicast_posCost_pureNash_superEdge_forest`)**:
   In *every* pure Nash equilibrium `σ` of a strictly positive-cost multicast game
   (`∀ e ∈ G.graph.edgeSet, 0 < G.cost e`, `∀ i, G.dst i = r`):
   - Every active vertex `u ≠ r` has a *unique* outgoing active neighbor `next u` toward strictly
     smaller `activeVertexPotential`, and *every* active edge has the form `s(z, next z)` for some
     active `z ≠ r` (a strict arborescence rooted at `r`, requiring zero `MakeTree` tie-breaking);
   - Contracting maximal degree-`2` non-terminal chains produces a finite super-edge set `B`, parent
     map `parent : V → V`, super-edge walks `W : ∀ u, G.graph.Walk u (parent u)`, and active-tree
     prefix distance `d_tree : V → ℝ` satisfying *all* tree-decomposition and prefix-distance
     hypotheses (`hd_nn`, `hd_src`, `hd_step`, `hcover`, `hbranch`) of
     `priceOfStability_le_of_tree_distance_multiscale_decomposition`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-! ## 1. Strict-Positivity Perturbation Reduction on Finite Strategy Spaces -/

/-- Add a uniform positive perturbation `ε ≥ 0` to every edge cost of `G`. Note that
`(G.posCostPerturbGame ε hε).Profile` is definitionally `G.Profile`. -/
def posCostPerturbGame (G : ShapleyNetworkGame V Player) (ε : ℝ) (hε : 0 ≤ ε) :
    ShapleyNetworkGame V Player where
  graph := G.graph
  cost := fun e ↦ G.cost e + ε
  cost_nonneg := fun e ↦ add_nonneg (G.cost_nonneg e) hε
  src := G.src
  dst := G.dst
  reachable := G.reachable

lemma posCostPerturbGame_cost_pos (G : ShapleyNetworkGame V Player) {ε : ℝ} (hε : 0 < ε)
    (e : Sym2 V) :
    0 < (G.posCostPerturbGame ε hε.le).cost e :=
  add_pos_of_nonneg_of_pos (G.cost_nonneg e) hε

lemma playerCost_posCostPerturbGame_bounds (G : ShapleyNetworkGame V Player) {ε : ℝ} (hε : 0 ≤ ε)
    (σ : (G.posCostPerturbGame ε hε).Profile) (i : Player) :
    G.playerCost σ i ≤ (G.posCostPerturbGame ε hε).playerCost σ i ∧
      (G.posCostPerturbGame ε hε).playerCost σ i ≤
        G.playerCost σ i + ε * (G.graph.edgeFinset.card : ℝ) := by
  have hrew :
      (G.posCostPerturbGame ε hε).playerCost σ i =
        G.playerCost σ i +
          ∑ e ∈ G.pathEdgeFinset (σ i), ε / (G.edgeLoad σ e : ℝ) := by
    change (∑ e ∈ G.pathEdgeFinset (σ i), (G.cost e + ε) / (G.edgeLoad σ e : ℝ)) =
      (∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)) +
        ∑ e ∈ G.pathEdgeFinset (σ i), ε / (G.edgeLoad σ e : ℝ)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [hrew]
  constructor
  · have hnn : 0 ≤ ∑ e ∈ G.pathEdgeFinset (σ i), ε / (G.edgeLoad σ e : ℝ) :=
      sum_nonneg fun e _ ↦ div_nonneg hε (Nat.cast_nonneg _)
    linarith
  · have hterm_le :
        (∑ e ∈ G.pathEdgeFinset (σ i), ε / (G.edgeLoad σ e : ℝ)) ≤
          ∑ _e ∈ G.pathEdgeFinset (σ i), ε := by
      apply sum_le_sum
      intro e he
      have hpos : 1 ≤ G.edgeLoad σ e := G.edgeLoad_pos_of_mem he
      have hcast : (1 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := by exact_mod_cast hpos
      exact div_le_self hε hcast
    have hcard_le : (G.pathEdgeFinset (σ i)).card ≤ G.graph.edgeFinset.card :=
      card_le_card (G.pathEdgeFinset_subset_edgeFinset (σ i))
    have hconst :
        (∑ _e ∈ G.pathEdgeFinset (σ i), ε) ≤ ε * (G.graph.edgeFinset.card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) hε
    linarith

lemma socialCost_posCostPerturbGame_bounds (G : ShapleyNetworkGame V Player) {ε : ℝ} (hε : 0 ≤ ε)
    (σ : (G.posCostPerturbGame ε hε).Profile) :
    G.socialCost σ ≤ (G.posCostPerturbGame ε hε).socialCost σ ∧
      (G.posCostPerturbGame ε hε).socialCost σ ≤
        G.socialCost σ + ε * (G.graph.edgeFinset.card : ℝ) := by
  let E_act := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e)
  have hrew :
      (G.posCostPerturbGame ε hε).socialCost σ =
        G.socialCost σ + (E_act.card : ℝ) * ε := by
    change (∑ e ∈ E_act, (G.cost e + ε)) = (∑ e ∈ E_act, G.cost e) + (E_act.card : ℝ) * ε
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [hrew]
  have hcard : (E_act.card : ℝ) ≤ (G.graph.edgeFinset.card : ℝ) := by
    exact_mod_cast (card_filter_le G.graph.edgeFinset _)
  constructor
  · have hnn : 0 ≤ (E_act.card : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
    linarith
  · have hle : (E_act.card : ℝ) * ε ≤ (G.graph.edgeFinset.card : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hcard hε
    linarith

/-- **Reduction of `priceOfStability ≤ C` from Nonnegative Costs to Strictly Positive Costs**:
If a universal constant `C ≥ 0` bounds `G'.priceOfStability ≤ C` for every strictly positive-cost
perturbation `G.posCostPerturbGame ε`, then `G.priceOfStability ≤ C` holds for `G` even when `G`
contains zero-cost edges. -/
theorem priceOfStability_le_of_posCost_games
    (G : ShapleyNetworkGame V Player) {C : ℝ} (hC : 0 ≤ C)
    (hpos_bound :
      ∀ (ε : ℝ) (hε : 0 < ε), (G.posCostPerturbGame ε hε.le).priceOfStability ≤ C) :
    G.priceOfStability ≤ C := by
  by_cases hopt0 : G.optSocialCost = 0
  · unfold priceOfStability
    rw [hopt0, div_zero]
    exact hC
  · obtain ⟨σ_opt, hσ_opt⟩ := G.exists_optSocialCost_eq
    have hopt_nn : 0 ≤ G.optSocialCost := hσ_opt ▸ G.socialCost_nonneg σ_opt
    have hopt_pos : 0 < G.optSocialCost := lt_of_le_of_ne hopt_nn (Ne.symm hopt0)
    suffices hη : ∀ η : ℝ, 0 < η → G.priceOfStability ≤ C + η by
      by_contra hgt
      let η₀ := (G.priceOfStability - C) / 2
      have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
      have hle := hη η₀ hη₀_pos
      dsimp only [η₀] at hle
      linarith
    intro η hη_pos
    let fP : Fintype G.Profile := Fintype.ofFinite G.Profile
    have hbad_witness :
        ∀ σ : G.Profile, ¬ G.IsPureNash σ →
          ∃ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
            0 < G.playerCost σ i - G.playerCost (Function.update σ i p') i := by
      intro σ hnot
      unfold IsPureNash at hnot
      push Not at hnot
      obtain ⟨i, p', hlt⟩ := hnot
      exact ⟨i, p', by linarith⟩
    let gap : G.Profile → ℝ := fun σ ↦
      if h : G.IsPureNash σ then 1
      else
        G.playerCost σ (hbad_witness σ h).choose -
          G.playerCost (Function.update σ (hbad_witness σ h).choose
            (hbad_witness σ h).choose_spec.choose) (hbad_witness σ h).choose
    have hgap_pos : ∀ σ : G.Profile, 0 < gap σ := by
      intro σ
      dsimp only [gap]
      split_ifs with h
      · norm_num
      · exact (hbad_witness σ h).choose_spec.choose_spec
    obtain ⟨σ_min_gap, _, hgap_min⟩ :=
      exists_min_image (@univ G.Profile fP) gap (@univ_nonempty G.Profile fP _)
    let δ_min : ℝ := gap σ_min_gap
    have hδ_pos : 0 < δ_min := hgap_pos σ_min_gap
    let M_edges : ℝ := (G.graph.edgeFinset.card : ℝ) + 1
    have hM_pos : 0 < M_edges := by
      dsimp only [M_edges]
      have hnn : (0 : ℝ) ≤ (G.graph.edgeFinset.card : ℝ) := Nat.cast_nonneg _
      linarith
    let ε₁ : ℝ := δ_min / (2 * M_edges)
    let ε₂ : ℝ := (η * G.optSocialCost) / ((C + 1) * M_edges)
    let ε : ℝ := min ε₁ ε₂
    have hε₁_pos : 0 < ε₁ := div_pos hδ_pos (by positivity)
    have hε₂_pos : 0 < ε₂ := div_pos (mul_pos hη_pos hopt_pos) (mul_pos (by linarith) hM_pos)
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    let G' := G.posCostPerturbGame ε hε_pos.le
    have hnash_lift : ∀ σ : G'.Profile, G'.IsPureNash σ → G.IsPureNash σ := by
      intro σ hn'
      let σ_g : G.Profile := σ
      by_contra hnot_nash
      let i₀ := (hbad_witness σ_g hnot_nash).choose
      let p₀' := (hbad_witness σ_g hnot_nash).choose_spec.choose
      have hgap_eq :
          gap σ_g = G.playerCost σ_g i₀ - G.playerCost (Function.update σ_g i₀ p₀') i₀ := by
        dsimp only [gap]
        rw [dite_eq_right_of_eq_false (eq_false hnot_nash)]
      have hδ_le : δ_min ≤ gap σ_g := hgap_min σ_g (@mem_univ G.Profile fP _)
      have hb1 := (G.playerCost_posCostPerturbGame_bounds hε_pos.le σ i₀).1
      have hb2 := (G.playerCost_posCostPerturbGame_bounds hε_pos.le
        (Function.update σ i₀ p₀') i₀).2
      have hεM_lt : ε * (G.graph.edgeFinset.card : ℝ) < δ_min := by
        have hle1 : ε ≤ ε₁ := min_le_left _ _
        have h1 : ε * (G.graph.edgeFinset.card : ℝ) ≤ ε₁ * M_edges := by
          calc ε * (G.graph.edgeFinset.card : ℝ)
              ≤ ε * M_edges := mul_le_mul_of_nonneg_left
                  (by dsimp only [M_edges]; linarith) hε_pos.le
            _ ≤ ε₁ * M_edges := mul_le_mul_of_nonneg_right hle1 hM_pos.le
        have h2 : ε₁ * M_edges = δ_min / 2 := by
          dsimp only [ε₁]
          field_simp [hM_pos.ne']
        linarith
      have hn'_i₀ :
          (G.posCostPerturbGame ε hε_pos.le).playerCost σ i₀ ≤
            (G.posCostPerturbGame ε hε_pos.le).playerCost (Function.update σ i₀ p₀') i₀ :=
        hn' i₀ p₀'
      change G.playerCost σ_g i₀ ≤ _ at hb1
      change _ ≤ G.playerCost (Function.update σ_g i₀ p₀') i₀ + _ at hb2
      linarith
    let fP' : Fintype G'.Profile := Fintype.ofFinite G'.Profile
    obtain ⟨σ_ne0, hne0⟩ := G'.exists_isPureNash
    let NashFin : Finset G'.Profile := (@univ G'.Profile fP').filter fun τ ↦ G'.IsPureNash τ
    have hNash_ne : NashFin.Nonempty := ⟨σ_ne0, mem_filter.mpr ⟨@mem_univ G'.Profile fP' _, hne0⟩⟩
    obtain ⟨σ_star, hstar_mem, hstar_min⟩ :=
      exists_min_image NashFin G'.socialCost hNash_ne
    have hstar_nash' : G'.IsPureNash σ_star := (mem_filter.mp hstar_mem).2
    have hstar_best : G'.socialCost σ_star = G'.bestNashSocialCost := by
      apply le_antisymm
      · apply G'.le_bestNashSocialCost
        intro τ hτ
        exact hstar_min τ (mem_filter.mpr ⟨@mem_univ G'.Profile fP' _, hτ⟩)
      · exact G'.bestNashSocialCost_le hstar_nash'
    have hG'_opt_pos : 0 < G'.optSocialCost := by
      obtain ⟨τ₀, hτ₀⟩ := G'.exists_optSocialCost_eq
      rw [← hτ₀]
      have hle_sc := (G.socialCost_posCostPerturbGame_bounds hε_pos.le τ₀).1
      have h1 := G.optSocialCost_le τ₀
      dsimp only [G']
      linarith
    have hpos_G' : G'.priceOfStability ≤ C := hpos_bound ε hε_pos
    unfold priceOfStability at hpos_G'
    rw [div_le_iff₀ hG'_opt_pos, ← hstar_best] at hpos_G'
    have hG'_opt_le :
        G'.optSocialCost ≤ G.optSocialCost + ε * (G.graph.edgeFinset.card : ℝ) := by
      have h1 := G'.optSocialCost_le σ_opt
      have h2 := (G.socialCost_posCostPerturbGame_bounds hε_pos.le σ_opt).2
      rw [hσ_opt] at h2
      exact h1.trans h2
    have hCε_le : C * (ε * (G.graph.edgeFinset.card : ℝ)) ≤ η * G.optSocialCost := by
      have hle2 : ε ≤ ε₂ := min_le_right _ _
      have h1 : ε * (G.graph.edgeFinset.card : ℝ) ≤ ε₂ * M_edges := by
        calc ε * (G.graph.edgeFinset.card : ℝ)
            ≤ ε * M_edges := mul_le_mul_of_nonneg_left
                (by dsimp only [M_edges]; linarith) hε_pos.le
          _ ≤ ε₂ * M_edges := mul_le_mul_of_nonneg_right hle2 hM_pos.le
      have h2 : ε₂ * M_edges = (η * G.optSocialCost) / (C + 1) := by
        dsimp only [ε₂]
        field_simp [hM_pos.ne']
      have hC_le : C ≤ C + 1 := by linarith
      calc C * (ε * (G.graph.edgeFinset.card : ℝ))
          ≤ C * ((η * G.optSocialCost) / (C + 1)) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq h2) hC
        _ ≤ (C + 1) * ((η * G.optSocialCost) / (C + 1)) :=
            mul_le_mul_of_nonneg_right hC_le
              (div_nonneg (mul_nonneg hη_pos.le hopt_pos.le) (by linarith))
        _ = η * G.optSocialCost := mul_div_cancel₀ _ (by linarith)
    have hsc_star : G.socialCost σ_star ≤ (C + η) * G.optSocialCost := by
      have hle_G : G.socialCost σ_star ≤ G'.socialCost σ_star :=
        (G.socialCost_posCostPerturbGame_bounds hε_pos.le σ_star).1
      have hmul := mul_le_mul_of_nonneg_left hG'_opt_le hC
      linarith
    exact G.priceOfStability_le_of_isPureNash (hnash_lift σ_star hstar_nash') (by linarith) hsc_star

/-! ## 2. Strictly Positive-Cost Multicast Equilibrium Arborescence -/

/-- Active vertices visited by at least one player under `σ`. -/
def IsActiveVertex (G : ShapleyNetworkGame V Player) (σ : G.Profile) (u : V) : Prop :=
  ∃ i : Player, u ∈ (σ i).1.support

omit [Fintype V] [Fintype Player] [DecidableEq Player] in
private lemma dropUntil_append_of_notMem {H : SimpleGraph V} {v : V} :
    ∀ {a b c : V} (p₁ : H.Walk a b) (p₂ : H.Walk b c)
      (hz : v ∈ (p₁.append p₂).support),
      v ∉ p₁.support →
      ∃ hvp₂ : v ∈ p₂.support, (p₁.append p₂).dropUntil v hz = p₂.dropUntil v hvp₂
  | _, _, _, .nil, _, hz, _ => ⟨hz, rfl⟩
  | _, _, _, .cons hxy r₁, p₂, hz, hnot => by
    have hxv : _ ≠ v := fun h ↦ hnot (h ▸ Walk.start_mem_support _)
    have hnot' : v ∉ r₁.support := fun h ↦ hnot (List.mem_cons_of_mem _ h)
    have hz' : v ∈ (r₁.append p₂).support := by
      rw [Walk.cons_append, Walk.support_cons, List.mem_cons] at hz
      exact hz.resolve_left hxv.symm
    obtain ⟨hvp₂, heq⟩ := dropUntil_append_of_notMem r₁ p₂ hz' hnot'
    refine ⟨hvp₂, ?_⟩
    simp only [Walk.cons_append, Walk.dropUntil, hxv, ↓reduceDIte]
    exact heq

/-- If player `i` visits `u ≠ dst i`, then `(σ i).1.dropUntil u hu` starts with a step `u → v`
followed by `(σ i).1.dropUntil v hv`. -/
lemma dropUntil_eq_cons_of_ne_dst (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (i : Player) {u : V} (hu : u ∈ (σ i).1.support) (hne : u ≠ G.dst i) :
    ∃ (v : V) (hv : v ∈ (σ i).1.support) (hadj : G.graph.Adj u v),
      (σ i).1.dropUntil u hu = Walk.cons hadj ((σ i).1.dropUntil v hv) := by
  let S := (σ i).1.dropUntil u hu
  have hdu : (σ i).1.dropUntil u hu = S := rfl
  cases hS : S with
  | nil => exact False.elim (hne rfl)
  | @cons _ v _ hadj q =>
    have hdu_cons : (σ i).1.dropUntil u hu = Walk.cons hadj q := hdu.trans hS
    have hspec := Walk.take_spec (σ i).1 hu
    have hv_in_du : v ∈ ((σ i).1.dropUntil u hu).support := by
      rw [hdu_cons]
      exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
    have hv_app : v ∈ (((σ i).1.takeUntil u hu).append ((σ i).1.dropUntil u hu)).support := by
      rw [Walk.support_append]
      rw [hdu_cons, Walk.support_cons, List.tail_cons]
      exact List.mem_append_right _ (Walk.start_mem_support q)
    have hv : v ∈ (σ i).1.support := hspec ▸ hv_app
    have hv_not_take : v ∉ ((σ i).1.takeUntil u hu).support := by
      have hnodup := (σ i).2.support_nodup
      rw [← hspec, Walk.support_append, hdu_cons, Walk.support_cons, List.tail_cons] at hnodup
      rcases List.nodup_append.mp hnodup with ⟨_, _, hdisj⟩
      intro hv_take
      exact hdisj v hv_take v (Walk.start_mem_support q) rfl
    obtain ⟨hvp₂, hdeq⟩ := dropUntil_append_of_notMem _ _ hv_app hv_not_take
    have h1 :
        (((σ i).1.takeUntil u hu).append ((σ i).1.dropUntil u hu)).dropUntil v hv_app =
          (σ i).1.dropUntil v hv := by
      congr 1
    have hvp₂' : v ∈ (Walk.cons hadj q).support := hdu_cons ▸ hvp₂
    have h2 :
        ((σ i).1.dropUntil u hu).dropUntil v hvp₂ = (Walk.cons hadj q).dropUntil v hvp₂' := by
      congr 1
    have huv_ne : u ≠ v := G.graph.ne_of_adj hadj
    have hq0 : q.dropUntil v (Walk.start_mem_support q) = q := by
      cases q <;> simp [Walk.dropUntil]
    have h3 : (Walk.cons hadj q).dropUntil v hvp₂' = q := by
      simp only [Walk.dropUntil, huv_ne, ↓reduceDIte]
      exact hq0
    have hq_eq : (σ i).1.dropUntil v hv = q := h1.symm.trans (hdeq.trans (h2.trans h3))
    exact ⟨v, hv, hadj, hdu_cons.trans (by rw [hq_eq])⟩

/-- In a strictly positive-cost multicast game (`∀ e ∈ G.graph.edgeSet, 0 < G.cost e`,
`∀ i, G.dst i = r`) at a pure Nash equilibrium `σ`, every active vertex `u ≠ r` has a *unique*
outgoing step `v` shared by *all* players visiting `u`, with
`activeVertexPotential σ v < activeVertexPotential σ u`. -/
theorem multicast_posCost_unique_next (G : ShapleyNetworkGame V Player)
    (hpos : ∀ e : Sym2 V, e ∈ G.graph.edgeSet → 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    {u : V} (hact : G.IsActiveVertex σ u) (hne : u ≠ r) :
    ∃! v : V,
      G.graph.Adj u v ∧
      G.IsActiveVertex σ v ∧
      0 < G.edgeLoad σ s(u, v) ∧
      G.activeVertexPotential σ v < G.activeVertexPotential σ u ∧
      ∀ (i : Player) (hui : u ∈ (σ i).1.support),
        ∃ (hvi : v ∈ (σ i).1.support) (hadj : G.graph.Adj u v),
          (σ i).1.dropUntil u hui = Walk.cons hadj ((σ i).1.dropUntil v hvi) := by
  obtain ⟨i₀, hui₀⟩ := hact
  have hne_i₀ : u ≠ G.dst i₀ := by rwa [hmulticast i₀]
  obtain ⟨v₀, hvi₀, hadj₀, hdrop₀⟩ := G.dropUntil_eq_cons_of_ne_dst σ i₀ hui₀ hne_i₀
  have hmult2 : ∀ a b : Player, G.dst a = G.dst b :=
    fun a b ↦ (hmulticast a).trans (hmulticast b).symm
  have he₀_mem : s(u, v₀) ∈ G.pathEdgeFinset (σ i₀) := by
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ i₀).1 hui₀, Walk.edges_append, hdrop₀]
    simp
  have hl₀_pos : 0 < G.edgeLoad σ s(u, v₀) := G.edgeLoad_pos_of_mem he₀_mem
  have hc₀_pos : 0 < G.cost s(u, v₀) := hpos s(u, v₀) hadj₀
  have hπ_lt : G.activeVertexPotential σ v₀ < G.activeVertexPotential σ u := by
    have hπu := G.activeVertexPotential_eq_of_mem hnash hmult2 i₀ hui₀
    have hπv := G.activeVertexPotential_eq_of_mem hnash hmult2 i₀ hvi₀
    have hpath_du : ((σ i₀).1.dropUntil u hui₀).IsPath := (σ i₀).2.dropUntil hui₀
    rw [hdrop₀] at hπu hpath_du
    rw [G.walkSharedPay_cons_of_isPath σ hadj₀ _ hpath_du, ← hπv] at hπu
    have hcast : (0 : ℝ) < (G.edgeLoad σ s(u, v₀) : ℝ) := by exact_mod_cast hl₀_pos
    have hshare_pos : 0 < G.cost s(u, v₀) / (G.edgeLoad σ s(u, v₀) : ℝ) := div_pos hc₀_pos hcast
    linarith
  have hall_players :
      ∀ (i : Player) (hui : u ∈ (σ i).1.support),
        ∃ (hvi : v₀ ∈ (σ i).1.support) (hadj : G.graph.Adj u v₀),
          (σ i).1.dropUntil u hui = Walk.cons hadj ((σ i).1.dropUntil v₀ hvi) := by
    intro i hui
    have hne_i : u ≠ G.dst i := by rwa [hmulticast i]
    obtain ⟨v₁, hvi₁, hadj₁, hdrop₁⟩ := G.dropUntil_eq_cons_of_ne_dst σ i hui hne_i
    have he₁_in_Si : s(u, v₁) ∈ ((σ i).1.dropUntil u hui).edges := by rw [hdrop₁]; simp
    have hc₁_pos : 0 < G.cost s(u, v₁) := hpos s(u, v₁) hadj₁
    have he₁_in_i₀ : s(u, v₁) ∈ (σ i₀).1.edges :=
      (G.mem_pathEdgeFinset (σ i₀) _).mp
        ((G.multicast_nash_shared_vertex_suffix_eq hnash (hmult2 i₀ i) hui₀ hui).2
          s(u, v₁) he₁_in_Si hc₁_pos)
    have hl₁_pos : 0 < G.edgeLoad σ s(u, v₁) := by
      apply G.edgeLoad_pos_of_mem
      rw [G.mem_pathEdgeFinset]
      exact he₁_in_i₀
    have hπ₁_lt : G.activeVertexPotential σ v₁ < G.activeVertexPotential σ u := by
      have hπu := G.activeVertexPotential_eq_of_mem hnash hmult2 i hui
      have hπv₁ := G.activeVertexPotential_eq_of_mem hnash hmult2 i hvi₁
      have hpath_du : ((σ i).1.dropUntil u hui).IsPath := (σ i).2.dropUntil hui
      rw [hdrop₁] at hπu hpath_du
      rw [G.walkSharedPay_cons_of_isPath σ hadj₁ _ hpath_du, ← hπv₁] at hπu
      have hcast : (0 : ℝ) < (G.edgeLoad σ s(u, v₁) : ℝ) := by exact_mod_cast hl₁_pos
      have hshare : 0 < G.cost s(u, v₁) / (G.edgeLoad σ s(u, v₁) : ℝ) := div_pos hc₁_pos hcast
      linarith
    obtain ⟨hui₀', hv₁i₀, hadj₁', hdic⟩ := isPath_dropUntil_edge_dichotomy (σ i₀).2 he₁_in_i₀
    rcases hdic with hfwd | hbwd
    · have hp_eq : hui₀' = hui₀ := Subsingleton.elim _ _
      subst hp_eq
      have heq_cons := hdrop₀.symm.trans hfwd
      have hhead := congrArg (fun w ↦ w.edges.head?) heq_cons
      simp only [Walk.edges_cons, List.head?_cons, Option.some.injEq, Sym2.eq_iff] at hhead
      rcases hhead with ⟨_, hv_eq⟩ | ⟨_, hvu⟩
      · subst hv_eq
        exact ⟨hvi₁, hadj₁, hdrop₁⟩
      · exact False.elim ((G.graph.ne_of_adj hadj₀) hvu.symm)
    · have hπu := G.activeVertexPotential_eq_of_mem hnash hmult2 i₀ hui₀'
      have hπv₁ := G.activeVertexPotential_eq_of_mem hnash hmult2 i₀ hv₁i₀
      have hpath_dv : ((σ i₀).1.dropUntil v₁ hv₁i₀).IsPath := (σ i₀).2.dropUntil hv₁i₀
      rw [hbwd] at hπv₁ hpath_dv
      rw [G.walkSharedPay_cons_of_isPath σ hadj₁'.symm _ hpath_dv, Sym2.eq_swap, ← hπu] at hπv₁
      have hcast : (0 : ℝ) < (G.edgeLoad σ s(u, v₁) : ℝ) := by exact_mod_cast hl₁_pos
      have hshare : 0 < G.cost s(u, v₁) / (G.edgeLoad σ s(u, v₁) : ℝ) := div_pos hc₁_pos hcast
      linarith
  refine ⟨v₀, ⟨hadj₀, ⟨i₀, hvi₀⟩, hl₀_pos, hπ_lt, hall_players⟩, ?_⟩
  rintro v' ⟨hadj_v', _, _, _, hall'⟩
  obtain ⟨_, _, hdrop'⟩ := hall' i₀ hui₀
  have heq_cons := hdrop'.symm.trans hdrop₀
  have hhead := congrArg (fun w ↦ w.edges.head?) heq_cons
  simp only [Walk.edges_cons, List.head?_cons, Option.some.injEq, Sym2.eq_iff] at hhead
  rcases hhead with ⟨_, hv_eq⟩ | ⟨huv₀, _⟩
  · exact hv_eq
  · exact False.elim ((G.graph.ne_of_adj hadj₀) huv₀)

/-! ## 3. Degree-`2` Super-Edge Forest and Active-Tree Prefix Distance Extraction -/

/-- Bundled upward chain tracer from `x` along `next` stopping at `B ∪ {r}` within `fuel` steps,
returning `(target, walk : x → target, lastEdgeStart)`. -/
noncomputable def traceSuperEdge (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V)
    (next : V → V) : ℕ → ∀ x : V, (Σ y : V, G.graph.Walk x y) × V
  | 0, x => (⟨x, .nil⟩, x)
  | fuel + 1, x =>
      if hadj : G.graph.Adj x (next x) then
        if next x ∈ B ∨ next x = r then
          (⟨next x, .cons hadj .nil⟩, x)
        else
          let res := G.traceSuperEdge B r next fuel (next x)
          (⟨res.1.1, .cons hadj res.1.2⟩, res.2)
      else
        (⟨x, .nil⟩, x)

/-- Whenever `π (next x) < π x` holds for every `x` with `G.graph.Adj x (next x)`,
`traceSuperEdge` stabilizes for all `fuel > (univ.filter (π · < π x)).card`. -/
lemma traceSuperEdge_fuel_eq (G : ShapleyNetworkGame V Player)
    (B : Finset V) (r : V) (next : V → V) (π : V → ℝ)
    (hπ_dec : ∀ x : V, G.graph.Adj x (next x) → π (next x) < π x) :
    ∀ (n : ℕ) (x : V),
      (univ.filter fun y : V ↦ π y < π x).card ≤ n →
      ∀ {f₁ f₂ : ℕ}, n < f₁ → n < f₂ →
        G.traceSuperEdge B r next f₁ x = G.traceSuperEdge B r next f₂ x := by
  intro n
  induction n with
  | zero =>
    intro x hcard f₁ f₂ hf₁ hf₂
    obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    by_cases hadj : G.graph.Adj x (next x)
    · have hlt := hπ_dec x hadj
      have hmem : next x ∈ univ.filter (fun y : V ↦ π y < π x) :=
        mem_filter.mpr ⟨mem_univ _, hlt⟩
      have hpos : 0 < (univ.filter fun y : V ↦ π y < π x).card := card_pos.mpr ⟨next x, hmem⟩
      omega
    · simp [traceSuperEdge, hadj]
  | succ m ih =>
    intro x hcard f₁ f₂ hf₁ hf₂
    obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    by_cases hadj : G.graph.Adj x (next x)
    · by_cases hstop : next x ∈ B ∨ next x = r
      · simp [traceSuperEdge, hadj, hstop]
      · have hlt := hπ_dec x hadj
        have hssub :
            (univ.filter fun y : V ↦ π y < π (next x)) ⊂
              (univ.filter fun y : V ↦ π y < π x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro y hy
            exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hy).2 hlt⟩
          · intro heq
            have hmem : next x ∈ univ.filter (fun y : V ↦ π y < π x) :=
              mem_filter.mpr ⟨mem_univ _, hlt⟩
            rw [← heq, mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have hcard_next : (univ.filter fun y : V ↦ π y < π (next x)).card ≤ m := by
          have hclt := card_lt_card hssub
          omega
        have heq_rec := ih (next x) hcard_next (by omega : m < k₁) (by omega : m < k₂)
        simp only [traceSuperEdge, hadj, hstop, ↓reduceDIte, ↓reduceIte]
        rw [heq_rec]
    · simp [traceSuperEdge, hadj]

/-- One-step unfolding of `traceSuperEdge` at fixed fuel `Fintype.card V`. -/
lemma traceSuperEdge_card_unfold (G : ShapleyNetworkGame V Player)
    (B : Finset V) (r : V) (next : V → V) (π : V → ℝ)
    (hπ_dec : ∀ x : V, G.graph.Adj x (next x) → π (next x) < π x) (x : V) :
    G.traceSuperEdge B r next (Fintype.card V) x =
      if hadj : G.graph.Adj x (next x) then
        if next x ∈ B ∨ next x = r then
          (⟨next x, .cons hadj .nil⟩, x)
        else
          let res := G.traceSuperEdge B r next (Fintype.card V) (next x)
          (⟨res.1.1, .cons hadj res.1.2⟩, res.2)
      else
        (⟨x, .nil⟩, x) := by
  have hx_not : x ∉ univ.filter (fun y : V ↦ π y < π x) := by simp
  have hlt_V : (univ.filter fun y : V ↦ π y < π x).card < Fintype.card V := by
    have hssub : (univ.filter fun y : V ↦ π y < π x) ⊂ (univ : Finset V) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h ↦ hx_not (h.symm ▸ mem_univ x)⟩
    simpa [card_univ] using card_lt_card hssub
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card V ≠ 0)
  conv_lhs => rw [hk]
  by_cases hadj : G.graph.Adj x (next x)
  · by_cases hstop : next x ∈ B ∨ next x = r
    · simp [traceSuperEdge, hadj, hstop]
    · have hlt_nx := hπ_dec x hadj
      have hssub_nx :
          (univ.filter fun y : V ↦ π y < π (next x)) ⊂
            (univ.filter fun y : V ↦ π y < π x) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy ↦ mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hy).2 hlt_nx⟩, ?_⟩
        intro heq
        have hm : next x ∈ univ.filter (fun y : V ↦ π y < π x) :=
          mem_filter.mpr ⟨mem_univ _, hlt_nx⟩
        rw [← heq, mem_filter] at hm
        exact lt_irrefl _ hm.2
      have hcard_nx : (univ.filter fun y : V ↦ π y < π (next x)).card < k := by
        have hc := card_lt_card hssub_nx
        omega
      have hfeq :=
        G.traceSuperEdge_fuel_eq B r next π hπ_dec
          ((univ.filter fun y : V ↦ π y < π (next x)).card) (next x) le_rfl
          hcard_nx (by omega : (univ.filter fun y : V ↦ π y < π (next x)).card < Fintype.card V)
      simp only [traceSuperEdge, hadj, hstop, ↓reduceDIte, ↓reduceIte]
      rw [hfeq]
  · simp [traceSuperEdge, hadj]

/-- **Equilibrium Degree-`2` Super-Edge Forest and Active-Tree Prefix-Distance Extraction**:
In *every* pure Nash equilibrium `σ` of a strictly positive-cost multicast game
(`∀ e ∈ G.graph.edgeSet, 0 < G.cost e`, `∀ i : Player, G.dst i = r`), the active subgraph of `σ`
contracts into a degree-`2` super-edge forest `(B, parent, W)` with active-tree prefix distance
`d_tree : V → ℝ` satisfying *all* tree-contraction hypotheses:
- `hd_nn : ∀ u, 0 ≤ d_tree u`
- `hd_src : ∀ i : Player, d_tree (G.src i) = 0`
- `hd_step : ∀ u ∈ B, d_tree (parent u) ≤ d_tree u + G.walkCost (W u)`
- `hcover : ∀ e ∈ G.graph.edgeFinset, 0 < G.edgeLoad σ e → ∃ u ∈ B, e ∈ (W u).edges.toFinset`
- `hbranch : ∀ v ∈ B, (∀ i : Player, G.src i ≠ v) → 2 ≤ (B.filter fun u ↦ parent u = v).card`. -/
theorem exists_multicast_posCost_pureNash_superEdge_forest
    (G : ShapleyNetworkGame V Player)
    (hpos : ∀ e : Sym2 V, e ∈ G.graph.edgeSet → 0 < G.cost e)
    (r : V) (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ) :
    ∃ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
      (W : ∀ u : V, G.graph.Walk u (parent u)),
      (∀ u : V, 0 ≤ d_tree u) ∧
      (∀ i : Player, d_tree (G.src i) = 0) ∧
      (∀ u ∈ B, d_tree (parent u) ≤ d_tree u + G.walkCost (W u)) ∧
      (∀ e ∈ G.graph.edgeFinset, 0 < G.edgeLoad σ e → ∃ u ∈ B, e ∈ (W u).edges.toFinset) ∧
      (∀ v ∈ B, (∀ i : Player, G.src i ≠ v) → 2 ≤ (B.filter fun u ↦ parent u = v).card) := by
  let π := G.activeVertexPotential σ
  let next : V → V := fun u ↦
    if h : G.IsActiveVertex σ u ∧ u ≠ r then
      (G.multicast_posCost_unique_next hpos hmulticast hnash h.1 h.2).choose
    else u
  have hnext_spec :
      ∀ {u : V} (h : G.IsActiveVertex σ u ∧ u ≠ r),
        G.graph.Adj u (next u) ∧
        G.IsActiveVertex σ (next u) ∧
        0 < G.edgeLoad σ s(u, next u) ∧
        π (next u) < π u ∧
        ∀ (i : Player) (hui : u ∈ (σ i).1.support),
          ∃ (hvi : next u ∈ (σ i).1.support) (hadj : G.graph.Adj u (next u)),
            (σ i).1.dropUntil u hui = Walk.cons hadj ((σ i).1.dropUntil (next u) hvi) := by
    intro u h
    have hch := (G.multicast_posCost_unique_next hpos hmulticast hnash h.1 h.2).choose_spec.1
    have heq :
        (G.multicast_posCost_unique_next hpos hmulticast hnash h.1 h.2).choose = next u := by
      dsimp only [next]
      rw [dite_eq_left_of_eq_true (eq_true h)]
    change _ ∧ _ ∧ _ ∧ G.activeVertexPotential σ (next u) < G.activeVertexPotential σ u ∧ _
    rwa [heq] at hch
  have hadj_iff : ∀ u : V, G.graph.Adj u (next u) ↔ (G.IsActiveVertex σ u ∧ u ≠ r) := by
    intro u
    constructor
    · intro hadj
      by_contra hnot
      have heq : next u = u := by dsimp only [next]; simp [hnot]
      rw [heq] at hadj
      exact G.graph.ne_of_adj hadj rfl
    · intro h
      exact (hnext_spec h).1
  have hπ_dec : ∀ u : V, G.graph.Adj u (next u) → π (next u) < π u :=
    fun u hadj ↦ (hnext_spec ((hadj_iff u).mp hadj)).2.2.2.1
  -- Incoming active children of `v`
  let inChildren : V → Finset V := fun v ↦
    univ.filter fun z : V ↦ G.IsActiveVertex σ z ∧ z ≠ r ∧ next z = v
  -- Super-edge base set `B`
  let B : Finset V :=
    univ.filter fun u : V ↦
      G.IsActiveVertex σ u ∧ u ≠ r ∧
        ((∃ i : Player, G.src i = u) ∨ 2 ≤ (inChildren u).card)
  -- Active-tree prefix distance `d_tree`
  let visitors : V → Finset Player := fun u ↦
    univ.filter fun i : Player ↦ u ∈ (σ i).1.support
  let d_tree : V → ℝ := fun u ↦
    if h : (visitors u).Nonempty then
      (visitors u).inf' h fun i ↦
        if hui : u ∈ (σ i).1.support then G.walkCost ((σ i).1.takeUntil u hui) else 0
    else 0
  have hd_nn : ∀ u : V, 0 ≤ d_tree u := by
    intro u
    dsimp only [d_tree]
    split_ifs with h
    · rw [le_inf'_iff]
      intro i _
      split_ifs with hui
      · exact G.walkCost_nonneg _
      · exact le_rfl
    · exact le_rfl
  have hd_src : ∀ i : Player, d_tree (G.src i) = 0 := by
    intro i
    apply le_antisymm _ (hd_nn _)
    have hsup : G.src i ∈ (σ i).1.support := Walk.start_mem_support (σ i).1
    have hmem : i ∈ visitors (G.src i) := mem_filter.mpr ⟨mem_univ i, hsup⟩
    have hne : (visitors (G.src i)).Nonempty := ⟨i, hmem⟩
    dsimp only [d_tree]
    simp only [hne, ↓reduceDIte]
    have hle := inf'_le (s := visitors (G.src i))
      (f := fun p ↦
        if hp : G.src i ∈ (σ p).1.support then G.walkCost ((σ p).1.takeUntil (G.src i) hp) else 0)
      hmem
    simp only [hsup, ↓reduceDIte] at hle
    have htake_nil : (σ i).1.takeUntil (G.src i) hsup = Walk.nil := by
      have hnil_gen :
          ∀ {a b : V} (p : G.graph.Walk a b) (ha : a ∈ p.support), p.takeUntil a ha = Walk.nil := by
        intro a b p ha
        cases p <;> simp [Walk.takeUntil]
      exact hnil_gen (σ i).1 hsup
    rw [htake_nil, G.walkCost_nil] at hle
    exact hle
  -- One-step inequality `d_tree (next u) ≤ d_tree u + G.cost s(u, next u)` whenever `Adj u (next u)`!
  have hd_one_step :
      ∀ u : V, G.graph.Adj u (next u) → d_tree (next u) ≤ d_tree u + G.cost s(u, next u) := by
    intro u hadj_u
    have hact_u := (hadj_iff u).mp hadj_u
    rcases hact_u.1 with ⟨i₀, hui₀⟩
    have hne_vis : (visitors u).Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hui₀⟩⟩
    obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ :=
      exists_mem_eq_inf' hne_vis fun p ↦
        if hp : u ∈ (σ p).1.support then G.walkCost ((σ p).1.takeUntil u hp) else 0
    have hui : u ∈ (σ i_min).1.support := (mem_filter.mp hi_min_mem).2
    have hdu_val : d_tree u = G.walkCost ((σ i_min).1.takeUntil u hui) := by
      dsimp only [d_tree]
      simp only [hne_vis, ↓reduceDIte, hi_min_eq, hui]
    obtain ⟨hvi, hadj', hdrop_i⟩ := (hnext_spec hact_u).2.2.2.2 i_min hui
    have hmem_v : i_min ∈ visitors (next u) := mem_filter.mpr ⟨mem_univ i_min, hvi⟩
    have hne_vis_v : (visitors (next u)).Nonempty := ⟨i_min, hmem_v⟩
    have hdv_le : d_tree (next u) ≤ G.walkCost ((σ i_min).1.takeUntil (next u) hvi) := by
      dsimp only [d_tree]
      simp only [hne_vis_v, ↓reduceDIte]
      have hle := inf'_le (s := visitors (next u))
        (f := fun p ↦
          if hp : next u ∈ (σ p).1.support then
            G.walkCost ((σ p).1.takeUntil (next u) hp)
          else 0) hmem_v
      simp only [hvi, ↓reduceDIte] at hle
      exact hle
    -- Relate `walkCost (takeUntil (next u))` and `walkCost (takeUntil u)` via `take_spec`!
    have htot1 :
        G.walkCost (σ i_min).1 =
          G.walkCost ((σ i_min).1.takeUntil u hui) +
            G.walkCost ((σ i_min).1.dropUntil u hui) := by
      conv_lhs => rw [← Walk.take_spec (σ i_min).1 hui]
      exact G.walkCost_append _ _
    have htot2 :
        G.walkCost (σ i_min).1 =
          G.walkCost ((σ i_min).1.takeUntil (next u) hvi) +
            G.walkCost ((σ i_min).1.dropUntil (next u) hvi) := by
      conv_lhs => rw [← Walk.take_spec (σ i_min).1 hvi]
      exact G.walkCost_append _ _
    have hdrop_cost :
        G.walkCost ((σ i_min).1.dropUntil u hui) =
          G.cost s(u, next u) + G.walkCost ((σ i_min).1.dropUntil (next u) hvi) := by
      rw [hdrop_i]
      have hcons_eq :
          Walk.cons hadj' ((σ i_min).1.dropUntil (next u) hvi) =
            (Walk.cons hadj' Walk.nil).append ((σ i_min).1.dropUntil (next u) hvi) := rfl
      rw [hcons_eq, G.walkCost_append]
      have hsingle : G.walkCost (Walk.cons hadj' Walk.nil) = G.cost s(u, next u) := by
        unfold walkCost
        simp
      rw [hsingle]
    linarith
  -- Define `parent`, `W`, `lastEdge` from `traceSuperEdge` at fuel `Fintype.card V`
  let parent : V → V := fun u ↦ (G.traceSuperEdge B r next (Fintype.card V) u).1.1
  let W : ∀ u : V, G.graph.Walk u (parent u) :=
    fun u ↦ (G.traceSuperEdge B r next (Fintype.card V) u).1.2
  let lastEdge : V → V := fun u ↦ (G.traceSuperEdge B r next (Fintype.card V) u).2
  -- Prove `d_tree (parent x) ≤ d_tree x + G.walkCost (W x)` for ALL `x : V` by induction on fuel!
  have hd_step_all : ∀ x : V, d_tree (parent x) ≤ d_tree x + G.walkCost (W x) := by
    have hfuel :
        ∀ (f : ℕ) (x : V),
          d_tree (G.traceSuperEdge B r next f x).1.1 ≤
            d_tree x + G.walkCost (G.traceSuperEdge B r next f x).1.2 := by
      intro f
      induction f with
      | zero =>
        intro x
        simp [traceSuperEdge, G.walkCost_nil]
      | succ k ih =>
        intro x
        dsimp only [traceSuperEdge]
        by_cases hadj : G.graph.Adj x (next x)
        · rw [dite_eq_left_of_eq_true (eq_true hadj)]
          have h1 := hd_one_step x hadj
          by_cases hstop : next x ∈ B ∨ next x = r
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hstop)]
            dsimp only
            have hsingle : G.walkCost (Walk.cons hadj Walk.nil) = G.cost s(x, next x) := by
              unfold walkCost; simp
            rw [hsingle]
            exact h1
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hstop)]
            dsimp only
            have hrec := ih (next x)
            have hcons :
                G.walkCost (Walk.cons hadj (G.traceSuperEdge B r next k (next x)).1.2) =
                  G.cost s(x, next x) +
                    G.walkCost (G.traceSuperEdge B r next k (next x)).1.2 := by
              have hc :
                  Walk.cons hadj (G.traceSuperEdge B r next k (next x)).1.2 =
                    (Walk.cons hadj Walk.nil).append
                      (G.traceSuperEdge B r next k (next x)).1.2 := rfl
              rw [hc, G.walkCost_append]
              have hs : G.walkCost (Walk.cons hadj Walk.nil) = G.cost s(x, next x) := by
                unfold walkCost; simp
              rw [hs]
            rw [hcons]
            linarith
        · rw [dite_eq_right_of_eq_false (eq_false hadj)]
          dsimp only
          rw [G.walkCost_nil, add_zero]
    exact fun x ↦ hfuel (Fintype.card V) x
  -- Key lemma: every active non-root vertex `z ∉ B` has an incoming active child `w ∈ inChildren z`!
  have hex_inChild_of_not_B :
      ∀ {z : V}, G.IsActiveVertex σ z → z ≠ r → z ∉ B → ∃ w ∈ inChildren z, π z < π w := by
    intro z hact_z hzr hz_not_B
    have hnot_src : ∀ i : Player, G.src i ≠ z := by
      intro i hsrc
      apply hz_not_B
      exact mem_filter.mpr ⟨mem_univ z, hact_z, hzr, Or.inl ⟨i, hsrc⟩⟩
    obtain ⟨i, hzi⟩ := hact_z
    let P := (σ i).1.takeUntil z hzi
    cases hPrev : P.reverse with
    | nil =>
      have hlen0 : P.reverse.length = 0 := by rw [hPrev]; rfl
      rw [Walk.length_reverse] at hlen0
      cases hP : P with
      | nil => exact False.elim (hnot_src i rfl)
      | cons _ _ => rw [hP] at hlen0; simp at hlen0
    | @cons _ w _ hadj_zw r_w =>
      have he_rev : s(z, w) ∈ P.reverse.edges := by rw [hPrev]; simp
      have he_P : s(w, z) ∈ P.edges := by
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at he_rev
        exact he_rev
      have he_path : s(w, z) ∈ (σ i).1.edges := by
        rw [← Walk.take_spec (σ i).1 hzi, Walk.edges_append]
        exact List.mem_append_left _ he_P
      have hw_P : w ∈ P.support := Walk.fst_mem_support_of_mem_edges P he_P
      obtain ⟨hwi, hzi', hadj_wz, hdic⟩ := isPath_dropUntil_edge_dichotomy (σ i).2 he_path
      rcases hdic with hfwd | hbwd
      · -- `w` precedes `z` on `(σ i).1`!
        have hw_ne_r : w ≠ r := by
          intro hwr
          have hdst_i : w = G.dst i := hwr.trans (hmulticast i).symm
          have hpath_dw : ((σ i).1.dropUntil w hwi).IsPath := (σ i).2.dropUntil hwi
          rw [hfwd] at hpath_dw
          rw [Walk.cons_isPath_iff] at hpath_dw
          have hend : G.dst i ∈ ((σ i).1.dropUntil z hzi').support :=
            Walk.end_mem_support _
          have hend' : w ∈ ((σ i).1.dropUntil z hzi').support := hdst_i.symm ▸ hend
          exact hpath_dw.2 hend'
        have hw_act : G.IsActiveVertex σ w := ⟨i, hwi⟩
        -- Show `next w = z`!
        obtain ⟨hnw_i, hadj_nw, hdrop_nw⟩ := (hnext_spec ⟨hw_act, hw_ne_r⟩).2.2.2.2 i hwi
        have heq_cons := hdrop_nw.symm.trans hfwd
        have hhead := congrArg (fun p ↦ p.edges.head?) heq_cons
        simp only [Walk.edges_cons, List.head?_cons, Option.some.injEq, Sym2.eq_iff] at hhead
        have hnw_eq : next w = z := by
          rcases hhead with ⟨_, h1⟩ | ⟨_, h2⟩
          · exact h1
          · exact False.elim ((G.graph.ne_of_adj hadj_nw) h2.symm)
        have hw_in : w ∈ inChildren z :=
          mem_filter.mpr ⟨mem_univ w, hw_act, hw_ne_r, hnw_eq⟩
        have hπ_lt : π z < π w := by
          rw [← hnw_eq]
          exact (hnext_spec ⟨hw_act, hw_ne_r⟩).2.2.2.1
        exact ⟨w, hw_in, hπ_lt⟩
      · -- Impossible: `hbwd` puts `w ∈ ((σ i).1.dropUntil z hzi).support.tail`, contradicting `w ∈ P.support`!
        have hp_eq : hzi = hzi' := Subsingleton.elim _ _
        have hbwd' : (σ i).1.dropUntil z hzi = Walk.cons hadj_wz.symm ((σ i).1.dropUntil w hwi) :=
          hp_eq ▸ hbwd
        have hnodup := (σ i).2.support_nodup
        rw [← Walk.take_spec (σ i).1 hzi, Walk.support_append, hbwd', Walk.support_cons,
          List.tail_cons] at hnodup
        rcases List.nodup_append.mp hnodup with ⟨_, _, hdisj⟩
        exact False.elim (hdisj w hw_P w (Walk.start_mem_support _) rfl)
  -- Downward induction by `above_card z := (univ.filter fun y ↦ π z < π y).card`:
  -- For any active `z ≠ r`, there exists `u ∈ B` such that:
  -- 1) `parent u = parent z`, 2) `lastEdge u = lastEdge z`, 3) `(W z).edges ⊆ (W u).edges`!
  have htrace_down :
      ∀ {z : V}, G.IsActiveVertex σ z → z ≠ r →
        ∃ u ∈ B,
          parent u = parent z ∧
          lastEdge u = lastEdge z ∧
          ∀ e ∈ (W z).edges, e ∈ (W u).edges := by
    suffices haux :
        ∀ (m : ℕ) {z : V},
          (univ.filter fun y : V ↦ π z < π y).card ≤ m →
          G.IsActiveVertex σ z → z ≠ r →
          ∃ u ∈ B,
            parent u = parent z ∧
            lastEdge u = lastEdge z ∧
            ∀ e ∈ (W z).edges, e ∈ (W u).edges by
      intro z hz hzr
      exact haux _ le_rfl hz hzr
    intro m
    induction m with
    | zero =>
      intro z hcard hz hzr
      by_cases hzB : z ∈ B
      · exact ⟨z, hzB, rfl, rfl, fun _ h ↦ h⟩
      · obtain ⟨w, _, hπ_lt⟩ := hex_inChild_of_not_B hz hzr hzB
        have hmem : w ∈ univ.filter (fun y : V ↦ π z < π y) :=
          mem_filter.mpr ⟨mem_univ w, hπ_lt⟩
        have hpos_c : 0 < (univ.filter fun y : V ↦ π z < π y).card := card_pos.mpr ⟨w, hmem⟩
        omega
    | succ k ih =>
      intro z hcard hz hzr
      by_cases hzB : z ∈ B
      · exact ⟨z, hzB, rfl, rfl, fun _ h ↦ h⟩
      · obtain ⟨w, hw_in, hπ_lt⟩ := hex_inChild_of_not_B hz hzr hzB
        rcases mem_filter.mp hw_in with ⟨_, hw_act, hwr, hnw_z⟩
        have hssub :
            (univ.filter fun y : V ↦ π w < π y) ⊂
              (univ.filter fun y : V ↦ π z < π y) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ mem_filter.mpr ⟨mem_univ _, lt_trans hπ_lt (mem_filter.mp hy).2⟩, ?_⟩
          intro heq
          have hm : w ∈ univ.filter (fun y : V ↦ π z < π y) :=
            mem_filter.mpr ⟨mem_univ w, hπ_lt⟩
          rw [← heq, mem_filter] at hm
          exact lt_irrefl _ hm.2
        have hcard_w : (univ.filter fun y : V ↦ π w < π y).card ≤ k := by
          have hc := card_lt_card hssub
          omega
        -- Unfold `traceSuperEdge` at `w` using `next w = z`, `z ∉ B`, `z ≠ r`!
        have hadj_w : G.graph.Adj w (next w) := (hadj_iff w).mpr ⟨hw_act, hwr⟩
        have hnot_stop : ¬ (next w ∈ B ∨ next w = r) := by
          rw [hnw_z]
          rintro (h1 | h2)
          · exact hzB h1
          · exact hzr h2
        have hunf := G.traceSuperEdge_card_unfold B r next π hπ_dec w
        rw [dite_eq_left_of_eq_true (eq_true hadj_w), ite_eq_right_of_eq_false _ _ (eq_false hnot_stop)] at hunf
        have hpar_eq : parent w = parent z := by
          dsimp only [parent]
          rw [hunf]
          dsimp only
          rw [hnw_z]
        have hlast_eq : lastEdge w = lastEdge z := by
          dsimp only [lastEdge]
          rw [hunf]
          dsimp only
          rw [hnw_z]
        have hedges_sub : ∀ e ∈ (W z).edges, e ∈ (W w).edges := by
          intro e he
          have he' : e ∈ (G.traceSuperEdge B r next (Fintype.card V) (next w)).1.2.edges := by
            dsimp only [W] at he
            rwa [hnw_z]
          have hmem_pair :
              e ∈ (G.traceSuperEdge B r next (Fintype.card V) w).1.2.edges := by
            rw [hunf]
            dsimp only
            rw [Walk.edges_cons]
            exact List.mem_cons_of_mem _ he'
          exact hmem_pair
        obtain ⟨u, huB, hpu, hlu, heu⟩ := ih hcard_w hw_act hwr
        exact ⟨u, huB, hpu.trans hpar_eq, hlu.trans hlast_eq,
          fun e he ↦ heu e (hedges_sub e he)⟩
  -- Assemble all 5 conclusions!
  refine ⟨d_tree, B, parent, W, hd_nn, hd_src, fun u _ ↦ hd_step_all u, ?_, ?_⟩
  · -- `hcover`: every active edge `e` has the form `s(z, next z)` for some active `z ≠ r`!
    intro e _ hload_pos
    obtain ⟨i, hi_flt⟩ := Finset.card_pos.mp hload_pos
    have he_path : e ∈ (σ i).1.edges :=
      (G.mem_pathEdgeFinset (σ i) e).mp (mem_filter.mp hi_flt).2
    -- Express `e = s(x, y)`
    obtain ⟨x, y, rfl⟩ : ∃ x y : V, s(x, y) = e := by
      induction e using Sym2.ind with
      | _ a b => exact ⟨a, b, rfl⟩
    obtain ⟨hxi, hyi, hadj_xy, hdic⟩ := isPath_dropUntil_edge_dichotomy (σ i).2 he_path
    -- Helper: if `(σ i).1.dropUntil a ha = Walk.cons hadj_ab ((σ i).1.dropUntil b hb)`, then
    -- `a` is active, `a ≠ r`, and `next a = b`, so `s(a, b) ∈ (W a).edges`!
    have hstep_cover :
        ∀ {a b : V} (ha : a ∈ (σ i).1.support) (hb : b ∈ (σ i).1.support)
          (hadj_ab : G.graph.Adj a b),
          (σ i).1.dropUntil a ha = Walk.cons hadj_ab ((σ i).1.dropUntil b hb) →
          ∃ u ∈ B, s(a, b) ∈ (W u).edges.toFinset := by
      intro a b ha hb hadj_ab hdrop_ab
      have ha_act : G.IsActiveVertex σ a := ⟨i, ha⟩
      have ha_ne_r : a ≠ r := by
        intro har
        have hdst_i : a = G.dst i := har.trans (hmulticast i).symm
        have hp_da : ((σ i).1.dropUntil a ha).IsPath := (σ i).2.dropUntil ha
        rw [hdrop_ab, Walk.cons_isPath_iff] at hp_da
        have hend : G.dst i ∈ ((σ i).1.dropUntil b hb).support := Walk.end_mem_support _
        have hend' : a ∈ ((σ i).1.dropUntil b hb).support := hdst_i.symm ▸ hend
        exact hp_da.2 hend'
      obtain ⟨_, hadj_na, hdrop_na⟩ := (hnext_spec ⟨ha_act, ha_ne_r⟩).2.2.2.2 i ha
      have heq_cons := hdrop_na.symm.trans hdrop_ab
      have hhead := congrArg (fun p ↦ p.edges.head?) heq_cons
      simp only [Walk.edges_cons, List.head?_cons, Option.some.injEq, Sym2.eq_iff] at hhead
      have hna_eq : next a = b := by
        rcases hhead with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact h1
        · exact False.elim ((G.graph.ne_of_adj hadj_na) h2.symm)
      have hadj_a : G.graph.Adj a (next a) := (hadj_iff a).mpr ⟨ha_act, ha_ne_r⟩
      have hunf_a := G.traceSuperEdge_card_unfold B r next π hπ_dec a
      rw [dite_eq_left_of_eq_true (eq_true hadj_a)] at hunf_a
      have he_in_Wa : s(a, b) ∈ (W a).edges := by
        have hmem_pair :
            s(a, next a) ∈ (G.traceSuperEdge B r next (Fintype.card V) a).1.2.edges := by
          rw [hunf_a]
          by_cases hs : next a ∈ B ∨ next a = r
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
            simp
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
            simp
        rw [← hna_eq]
        exact hmem_pair
      obtain ⟨u, huB, _, _, heu⟩ := htrace_down ha_act ha_ne_r
      exact ⟨u, huB, List.mem_toFinset.mpr (heu _ he_in_Wa)⟩
    rcases hdic with hfwd | hbwd
    · exact hstep_cover hxi hyi hadj_xy hfwd
    · rw [Sym2.eq_swap]
      exact hstep_cover hyi hxi hadj_xy.symm hbwd
  · -- `hbranch`: for `v ∈ B` with `∀ i, G.src i ≠ v`, `2 ≤ (inChildren v).card ≤ (B.filter (parent · = v)).card`!
    intro v hvB hnot_src
    rcases mem_filter.mp hvB with ⟨_, _, _, hsrc_or_br⟩
    have hcard_in : 2 ≤ (inChildren v).card := by
      rcases hsrc_or_br with ⟨i, hi⟩ | hbr
      · exact False.elim (hnot_src i hi)
      · exact hbr
    -- Map each `z ∈ inChildren v` to an ancestor `f z ∈ B.filter (parent · = v)` with `lastEdge (f z) = z`!
    have hchild_map :
        ∀ z ∈ inChildren v, ∃ u ∈ B.filter (fun u ↦ parent u = v), lastEdge u = z := by
      intro z hz_in
      rcases mem_filter.mp hz_in with ⟨_, hz_act, hzr, hnz_v⟩
      have hadj_z : G.graph.Adj z (next z) := (hadj_iff z).mpr ⟨hz_act, hzr⟩
      have hstop_z : next z ∈ B ∨ next z = r := Or.inl (hnz_v.symm ▸ hvB)
      have hunf_z := G.traceSuperEdge_card_unfold B r next π hπ_dec z
      rw [dite_eq_left_of_eq_true (eq_true hadj_z), ite_eq_left_of_eq_true _ _ (eq_true hstop_z)] at hunf_z
      have hpar_z : parent z = v := by
        dsimp only [parent]
        rw [hunf_z]
        exact hnz_v
      have hlast_z : lastEdge z = z := by
        dsimp only [lastEdge]
        rw [hunf_z]
      obtain ⟨u, huB, hpu, hlu, _⟩ := htrace_down hz_act hzr
      exact ⟨u, mem_filter.mpr ⟨huB, hpu.trans hpar_z⟩, hlu.trans hlast_z⟩
    let f : V → V := fun z ↦
      if hz : z ∈ inChildren v then (hchild_map z hz).choose else z
    have hf_maps : Set.MapsTo f (↑(inChildren v)) (↑(B.filter fun u ↦ parent u = v)) := by
      intro z hz
      have hz' : z ∈ inChildren v := hz
      dsimp only [f]
      simp only [hz', ↓reduceDIte]
      exact (hchild_map z hz').choose_spec.1
    have hf_inj : Set.InjOn f (↑(inChildren v)) := by
      intro z₁ hz₁ z₂ hz₂ hfeq
      have hz₁' : z₁ ∈ inChildren v := hz₁
      have hz₂' : z₂ ∈ inChildren v := hz₂
      have hl₁ : lastEdge (f z₁) = z₁ := by
        dsimp only [f]
        simp only [hz₁', ↓reduceDIte]
        exact (hchild_map z₁ hz₁').choose_spec.2
      have hl₂ : lastEdge (f z₂) = z₂ := by
        dsimp only [f]
        simp only [hz₂', ↓reduceDIte]
        exact (hchild_map z₂ hz₂').choose_spec.2
      rw [← hl₁, ← hl₂, hfeq]
    have hcard_le :
        (inChildren v).card ≤ (B.filter fun u ↦ parent u = v).card :=
      Finset.card_le_card_of_injOn f hf_maps hf_inj
    exact le_trans hcard_in hcard_le

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
