import TruthMines.UndirectedShapleyPoSAsymptotics.CutAndCascadeBounds

/-!
# Constant-Size Group Bridge Absorption Across the Intermediate Steiner Window

Overcomes the single-player bridge barrier across the entire non-contracting Steiner regime
`(1 / 2) δ(v) ≤ c(E_v)` (in particular, across the full intermediate aspect-ratio window
`(1 / 2) δ(v) < c(E_v) ≤ 64 δ(v)`):

1. **Simultaneous Group Bridge Absorption (`groupBridgeAbsorbProfile`,
   `rosenthalPotential_groupBridgeAbsorb_sub_le`)**:
   When `k` distinct players `q 0, …, q (k - 1)` (`q j ≠ i`, `dst (q j) = dst i`) simultaneously
   reroute via connector walks `Q j : src (q j) → z₀`, a shared Steiner bridge
   `W_bridge : z₀ → v`, a load-`1` ear `E_v : v → w` on `σ i`, and `i`'s suffix `P_w : w → dst i`,
   they share both `W_bridge` and `E_v`:
   `Φ(σ_abs) - Φ(σ) ≤ ∑_{j < k} (Pay_σ(P_w) + walkEdgeCost(Q_j) - C_{q_j}(σ))`
   `  + H_k · walkEdgeCost(W_bridge) + (H_{k + 1} - 1) · walkEdgeCost(E_v)`.
2. **25-Player Intermediate-Band Amortization (`twentyfive_player_bridge_amortization`,
   `groupBridgeAbsorb_potential_lt_of_le_two_mul_ear`)**:
   At the universal constant cluster size `k = 25`,
   `2 H_{25} + (H_{26} - 1) < (25 / 2)` (specifically `≈ 10.486 < 12.5`).
   Consequently, throughout the *entire* complement `walkEdgeCost W_bridge ≤ 2 · walkEdgeCost E_v`
   of `SteinerContraction.lean` (where single-player absorption fails because paying `δ(v) ≤ 2 c(E_v)`
   alone exceeds the `(1 / 2) c(E_v)` two-player sharing discount), a 25-player cluster sharing
   `W_bridge` strictly decreases Rosenthal's potential whenever each `q j` pays at least
   `Pay_σ(P_w) + walkEdgeCost(Q_j) + (1 / 2) walkEdgeCost(E_v)` (retaining a full `(1 / 2) c(E_v)`
   per-player margin below `c(E_v) + Pay_σ(P_w)`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph
open scoped Classical

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. Harmonic Linear Bound and Exact `k = 25` Amortization Constant -/

lemma harmonicSum_le_cast : ∀ n : ℕ, harmonicSum n ≤ (n : ℝ)
  | 0 => by simp [harmonicSum]
  | n + 1 => by
      have ih := harmonicSum_le_cast n
      have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        have hpos : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
      change harmonicSum n + 1 / ((n + 1 : ℕ) : ℝ) ≤ _
      push_cast at h1 ⊢
      linarith

lemma harmonicSum_pos_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ harmonicSum n := by
  have hm := harmonicSum_mono (Nat.succ_le_of_lt hn)
  have hH1 : harmonicSum 1 = 1 := by simp [harmonicSum]
  linarith

/-- Exact rational verification that `k = 25` players sharing a bridge of cost `≤ 2 c(E_v)` and a
load-`1` ear of cost `c(E_v)` incur less than `(21 / 50) c(E_v) < (1 / 2) c(E_v)` amortized
potential per player (`2 H_{25} + (H_{26} - 1) ≈ 10.486 < 10.5 < 12.5`). -/
theorem twentyfive_player_bridge_amortization :
    2 * harmonicSum 25 + (harmonicSum 26 - 1) < (25 : ℝ) * (21 / 50 : ℝ) := by
  norm_num [harmonicSum]

/-! ## 2. Simultaneous Group Bridge Absorption Profile -/

/-- Loop-erased absorption path for player `p` (`G.dst p = G.dst i`) routing via `Qp : src p → z₀`,
shared bridge `W_bridge : z₀ → v`, ear `E_v : v → w`, and suffix `P_w : w → dst i`. -/
def groupBridgeAbsorbPath {i : Player} {v w z₀ : V}
    (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst i))
    (W_bridge : G.graph.Walk z₀ v)
    {p : Player} (hpdst : G.dst p = G.dst i)
    (Qp : G.graph.Walk (G.src p) z₀) : G.graph.Path (G.src p) (G.dst p) :=
  (Qp.append (W_bridge.append (G.castDstWalk hpdst.symm (E_v.append P_w)))).toPath

lemma mem_pathEdgeFinset_groupBridgeAbsorbPath
    {i : Player} {v w z₀ : V}
    (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst i))
    (W_bridge : G.graph.Walk z₀ v)
    {p : Player} (hpdst : G.dst p = G.dst i)
    (Qp : G.graph.Walk (G.src p) z₀) {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset (G.groupBridgeAbsorbPath E_v P_w W_bridge hpdst Qp)) :
    e ∈ Qp.edges.toFinset ∨
      e ∈ W_bridge.edges.toFinset ∨
      e ∈ E_v.edges.toFinset ∨
      e ∈ P_w.edges.toFinset := by
  have hsub := Walk.edges_toPath_subset_edges
    (Qp.append (W_bridge.append (G.castDstWalk hpdst.symm (E_v.append P_w))))
    ((G.mem_pathEdgeFinset _ e).mp he)
  rw [Walk.edges_append, Walk.edges_append, G.castDstWalk_edges, Walk.edges_append,
    List.mem_append, List.mem_append, List.mem_append] at hsub
  rcases hsub with hq | (hwb | (hev | hpw))
  · exact Or.inl (List.mem_toFinset.mpr hq)
  · exact Or.inr (Or.inl (List.mem_toFinset.mpr hwb))
  · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr hev)))
  · exact Or.inr (Or.inr (Or.inr (List.mem_toFinset.mpr hpw)))

/-- Simultaneous `k`-player group bridge absorption profile. -/
noncomputable def groupBridgeAbsorbProfile
    (σ : G.Profile) {i : Player} {v w z₀ : V}
    (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst i))
    (W_bridge : G.graph.Walk z₀ v)
    (k : ℕ) (q : ℕ → Player)
    (hdst : ∀ j < k, G.dst (q j) = G.dst i)
    (Q : ∀ j : ℕ, G.graph.Walk (G.src (q j)) z₀) : G.Profile :=
  fun p ↦
    if hex : ∃ j < k, q j = p then
      let j := Nat.find hex
      have hj_lt : j < k := (Nat.find_spec hex).1
      have hj_eq : q j = p := (Nat.find_spec hex).2
      hj_eq ▸ G.groupBridgeAbsorbPath E_v P_w W_bridge (hdst j hj_lt) (Q j)
    else
      σ p

lemma groupBridgeAbsorbProfile_of_forall_ne
    (σ : G.Profile) {i : Player} {v w z₀ : V}
    (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst i))
    (W_bridge : G.graph.Walk z₀ v)
    (k : ℕ) (q : ℕ → Player)
    (hdst : ∀ j < k, G.dst (q j) = G.dst i)
    (Q : ∀ j : ℕ, G.graph.Walk (G.src (q j)) z₀)
    {p : Player} (hne : ∀ j < k, q j ≠ p) :
    G.groupBridgeAbsorbProfile σ E_v P_w W_bridge k q hdst Q p = σ p := by
  unfold groupBridgeAbsorbProfile
  have hnot : ¬ ∃ j < k, q j = p := by
    rintro ⟨j, hj, rfl⟩
    exact hne j hj rfl
  simp [hnot]

lemma groupBridgeAbsorbProfile_apply_lt
    (σ : G.Profile) {i : Player} {v w z₀ : V}
    (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst i))
    (W_bridge : G.graph.Walk z₀ v)
    (k : ℕ) (q : ℕ → Player)
    (hdst : ∀ j < k, G.dst (q j) = G.dst i)
    (Q : ∀ j : ℕ, G.graph.Walk (G.src (q j)) z₀)
    (hinj : ∀ ⦃x y : ℕ⦄, x < k → y < k → q x = q y → x = y)
    {j₀ : ℕ} (hj₀ : j₀ < k) :
    G.groupBridgeAbsorbProfile σ E_v P_w W_bridge k q hdst Q (q j₀) =
      G.groupBridgeAbsorbPath E_v P_w W_bridge (hdst j₀ hj₀) (Q j₀) := by
  unfold groupBridgeAbsorbProfile
  have hex : ∃ j < k, q j = q j₀ := ⟨j₀, hj₀, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hjj₀ : Nat.find hex = j₀ := hinj (Nat.find_spec hex).1 hj₀ (Nat.find_spec hex).2
  have cast_helper :
      ∀ (j' : ℕ) (h1 : j' < k) (h2 : q j' = q j₀), j' = j₀ →
        (h2 ▸ G.groupBridgeAbsorbPath E_v P_w W_bridge (hdst j' h1) (Q j')) =
          G.groupBridgeAbsorbPath E_v P_w W_bridge (hdst j₀ hj₀) (Q j₀) := by
    rintro j' h1 h2 rfl
    cases h2
    rfl
  exact cast_helper (Nat.find hex) (Nat.find_spec hex).1 (Nat.find_spec hex).2 hjj₀

private lemma walk_toFinset_subset_edgeFinset_ba
    {u v : V} (w : G.graph.Walk u v) :
    w.edges.toFinset ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)

/-! ## 3. Group Bridge Absorption Potential Increment & Intermediate-Band Amortization -/

/-- **Group Bridge Absorption Potential Increment Theorem**:
Simultaneously rerouting `k` distinct players `q 0, …, q (k - 1)` (`q j ≠ i`) across a shared
Steiner bridge `W_bridge : z₀ → v` onto a load-`1` ear `E_v` and post-ear suffix `P_w` of `σ i`
changes Rosenthal's potential by at most
`∑_{j < k} (Pay_σ(P_w) + walkEdgeCost(Q_j) - C_{q_j}(σ))`
`  + H_k · walkEdgeCost(W_bridge) + (H_{k + 1} - 1) · walkEdgeCost(E_v)`. -/
theorem rosenthalPotential_groupBridgeAbsorb_sub_le
    (σ : G.Profile) {i : Player} {v w z₀ : V}
    (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst i))
    (W_bridge : G.graph.Walk z₀ v)
    (k : ℕ) (q : ℕ → Player)
    (hdst : ∀ j < k, G.dst (q j) = G.dst i)
    (Q : ∀ j : ℕ, G.graph.Walk (G.src (q j)) z₀)
    (hinj : ∀ ⦃x y : ℕ⦄, x < k → y < k → q x = q y → x = y)
    (hne_i : ∀ j < k, q j ≠ i)
    (hEv_i : E_v.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPw_i : P_w.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hload1 : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ e = 1) :
    G.rosenthalPotential (G.groupBridgeAbsorbProfile σ E_v P_w W_bridge k q hdst Q) -
        G.rosenthalPotential σ ≤
      (∑ j ∈ range k,
          ((∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) +
            G.walkEdgeCost (Q j) - G.playerCost σ (q j))) +
        harmonicSum k * G.walkEdgeCost W_bridge +
        (harmonicSum (k + 1) - 1) * G.walkEdgeCost E_v := by
  let σ' := G.groupBridgeAbsorbProfile σ E_v P_w W_bridge k q hdst Q
  let S : Finset Player := (range k).image q
  have hinj_on : Set.InjOn q ↑(range k) :=
    fun _ hx _ hy ↦ hinj (mem_range.mp hx) (mem_range.mp hy)
  have hi_not_S : i ∉ S := by
    intro hiS
    rcases mem_image.mp hiS with ⟨j, hj, hqi⟩
    exact hne_i j (mem_range.mp hj) hqi
  let b : Sym2 V → ℕ := fun e ↦
    ((univ \ S).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)).card
  let r : Sym2 V → ℕ := fun e ↦
    ((range k).filter fun j : ℕ ↦ e ∈ G.pathEdgeFinset (σ (q j))).card
  let s : Sym2 V → ℕ := fun e ↦
    (S.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)).card
  have huniv_split : (univ : Finset Player) = (univ \ S) ∪ S :=
    (sdiff_union_of_subset (subset_univ S)).symm
  have hload_σ : ∀ e : Sym2 V, G.edgeLoad σ e = b e + r e := by
    intro e
    unfold ShapleyNetworkGame.edgeLoad
    conv_lhs => rw [huniv_split]
    rw [filter_union, card_union_of_disjoint
      (disjoint_sdiff_self_left.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    dsimp only [S, r]
    rw [filter_image]
    exact card_image_of_injOn (hinj_on.mono (coe_subset.mpr (filter_subset _ _)))
  have hload_σ' : ∀ e : Sym2 V, G.edgeLoad σ' e = b e + s e := by
    intro e
    unfold ShapleyNetworkGame.edgeLoad
    conv_lhs => rw [huniv_split]
    rw [filter_union, card_union_of_disjoint
      (disjoint_sdiff_self_left.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    dsimp only [b]
    congr 1
    apply filter_congr
    intro p hp
    have hnotS : p ∉ S := (mem_sdiff.mp hp).2
    have hne : ∀ j < k, q j ≠ p := fun j hj hqp ↦
      hnotS (mem_image.mpr ⟨j, mem_range.mpr hj, hqp⟩)
    dsimp only [σ']
    rw [G.groupBridgeAbsorbProfile_of_forall_ne σ E_v P_w W_bridge k q hdst Q hne]
  have hs_le_k : ∀ e : Sym2 V, s e ≤ k := by
    intro e
    calc s e
        ≤ S.card := card_filter_le _ _
      _ ≤ (range k).card := card_image_le
      _ = k := card_range k
  have hH_succ_ge_one : 0 ≤ harmonicSum (k + 1) - 1 := by
    have h1 := harmonicSum_pos_of_pos (Nat.succ_pos k)
    linarith
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e) ≤
          ((if e ∈ P_w.edges.toFinset then (k : ℝ) else 0) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ) +
            (harmonicSum (k + 1) - 1) *
              (if e ∈ E_v.edges.toFinset then (1 : ℝ) else 0) +
            harmonicSum k *
              (if e ∈ W_bridge.edges.toFinset then (1 : ℝ) else 0) +
            ∑ j ∈ range k, (if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0) := by
    intro e _
    have hEv_term_nn :
        0 ≤ (harmonicSum (k + 1) - 1) * (if e ∈ E_v.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg hH_succ_ge_one
      split_ifs <;> positivity
    have hWb_term_nn :
        0 ≤ harmonicSum k * (if e ∈ W_bridge.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg (harmonicSum_nonneg k)
      split_ifs <;> positivity
    have hQ_term_nn :
        0 ≤ ∑ j ∈ range k, (if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg
      intro j _
      split_ifs <;> positivity
    by_cases hpw : e ∈ P_w.edges.toFinset
    · have hpos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem (hPw_i hpw)
      have hbr : 0 < b e + r e := by rwa [← hload_σ e]
      have h1 := harmonicSum_core_edge_bound hbr (hs_le_k e)
      rw [hload_σ' e, hload_σ e]
      simp only [hpw, ↓reduceIte]
      linarith
    · by_cases hev : e ∈ E_v.edges.toFinset
      · -- Load-`1` ear edge used by `i ∉ S`, so `b e = 1` and `r e = 0`!
        have hl1 : G.edgeLoad σ e = 1 := hload1 e hev
        have hi_mem : i ∈ (univ \ S).filter (fun p ↦ e ∈ G.pathEdgeFinset (σ p)) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hEv_i hev⟩
        have hb_pos : 0 < b e := Finset.card_pos.mpr ⟨i, hi_mem⟩
        have hbr1 : b e + r e = 1 := by rw [← hload_σ e, hl1]
        have hb1 : b e = 1 := by omega
        have hr0 : r e = 0 := by omega
        have hH_le : harmonicSum (1 + s e) ≤ harmonicSum (k + 1) :=
          harmonicSum_mono (by have := hs_le_k e; omega)
        have hH1 : harmonicSum 1 = 1 := by simp [harmonicSum]
        rw [hload_σ' e, hl1, hb1, hH1]
        simp only [hpw, hev, hr0, ↓reduceIte, Nat.cast_zero, Nat.cast_one,
          sub_zero, zero_div, zero_add, mul_one]
        linarith
      · by_cases hwb : e ∈ W_bridge.edges.toFinset
        · have h1 := harmonicSum_noncore_edge_bound (b e) (r e) (s e)
          have h2 : harmonicSum (s e) ≤ harmonicSum k := harmonicSum_mono (hs_le_k e)
          rw [hload_σ' e, hload_σ e]
          simp only [hpw, hwb, ↓reduceIte, zero_sub, neg_div, mul_one]
          linarith
        · -- `e ∉ P_w ∪ E_v ∪ W_bridge`, so every `p ∈ S` using `e` in `σ'` has `e ∈ Q j`!
          have h1 := harmonicSum_noncore_edge_bound (b e) (r e) (s e)
          have h2 : harmonicSum (s e) ≤ (s e : ℝ) := harmonicSum_le_cast (s e)
          have hs_le_Q :
              s e ≤ ((range k).filter fun j ↦ e ∈ (Q j).edges.toFinset).card := by
            dsimp only [s]
            have hsub_img :
                S.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆
                  ((range k).filter fun j ↦ e ∈ (Q j).edges.toFinset).image q := by
              intro p hp
              rcases mem_filter.mp hp with ⟨hpS, hp_e⟩
              rcases mem_image.mp hpS with ⟨j, hj_r, rfl⟩
              have hj : j < k := mem_range.mp hj_r
              dsimp only [σ'] at hp_e
              rw [G.groupBridgeAbsorbProfile_apply_lt σ E_v P_w W_bridge k q hdst Q hinj hj] at hp_e
              rcases G.mem_pathEdgeFinset_groupBridgeAbsorbPath
                  E_v P_w W_bridge (hdst j hj) (Q j) hp_e with
                heQ | (heWb | (heEv | hePw))
              · exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj_r, heQ⟩, rfl⟩
              · exact absurd heWb hwb
              · exact absurd heEv hev
              · exact absurd hePw hpw
            exact (card_le_card hsub_img).trans card_image_le
          have hs_cast_le :
              (s e : ℝ) ≤ ∑ j ∈ range k, (if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0) := by
            have hcard_eq :
                (((range k).filter fun j ↦ e ∈ (Q j).edges.toFinset).card : ℝ) =
                  ∑ j ∈ range k, (if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0) := by
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            rw [← hcard_eq]
            exact Nat.cast_le.mpr hs_le_Q
          rw [hload_σ' e, hload_σ e]
          simp only [hpw, ↓reduceIte, zero_sub, neg_div]
          linarith
  -- Multiply by `G.cost e` and sum over `e ∈ G.graph.edgeFinset`.
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [hpot_diff]
  have hsum_le :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e))) ≤
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ P_w.edges.toFinset then (k : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              (harmonicSum (k + 1) - 1) *
                (if e ∈ E_v.edges.toFinset then (1 : ℝ) else 0) +
              harmonicSum k *
                (if e ∈ W_bridge.edges.toFinset then (1 : ℝ) else 0) +
              ∑ j ∈ range k, (if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0)) := by
    apply sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (hedge_bound e he) (G.cost_nonneg e)
  have hplayer_eq :
      ∀ p : Player,
        G.playerCost σ p =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ p) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro p
    unfold ShapleyNetworkGame.playerCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ p))]
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_ba W)]
  have hpw_eq :
      (∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ P_w.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_ba P_w)]
  have hpart_pw :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((if e ∈ P_w.edges.toFinset then (k : ℝ) else 0) /
            (G.edgeLoad σ e : ℝ))) =
        ∑ _j ∈ range k, (∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [sum_const, card_range, nsmul_eq_mul, hpw_eq, mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hpart_r :
      (∑ e ∈ G.graph.edgeFinset, G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) =
        ∑ j ∈ range k, G.playerCost σ (q j) := by
    have hr_cast :
        ∀ e : Sym2 V,
          (r e : ℝ) =
            ∑ j ∈ range k, if e ∈ G.pathEdgeFinset (σ (q j)) then (1 : ℝ) else 0 := by
      intro e
      dsimp only [r]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hplayer_eq]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [hr_cast e, div_eq_mul_inv, sum_mul, mul_sum]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hpart_Ev :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (k + 1) - 1) * (if e ∈ E_v.edges.toFinset then (1 : ℝ) else 0))) =
        (harmonicSum (k + 1) - 1) * G.walkEdgeCost E_v := by
    rw [hwalk_eq E_v, mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hpart_Wb :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (harmonicSum k * (if e ∈ W_bridge.edges.toFinset then (1 : ℝ) else 0))) =
        harmonicSum k * G.walkEdgeCost W_bridge := by
    rw [hwalk_eq W_bridge, mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hpart_Q :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (∑ j ∈ range k, if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0)) =
        ∑ j ∈ range k, G.walkEdgeCost (Q j) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [hwalk_eq (Q j)]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hsplit_rhs :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ P_w.edges.toFinset then (k : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              (harmonicSum (k + 1) - 1) *
                (if e ∈ E_v.edges.toFinset then (1 : ℝ) else 0) +
              harmonicSum k *
                (if e ∈ W_bridge.edges.toFinset then (1 : ℝ) else 0) +
              ∑ j ∈ range k, (if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0))) =
        (∑ j ∈ range k,
            ((∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) +
              G.walkEdgeCost (Q j) - G.playerCost σ (q j))) +
          harmonicSum k * G.walkEdgeCost W_bridge +
          (harmonicSum (k + 1) - 1) * G.walkEdgeCost E_v := by
    have hexpand :
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (((if e ∈ P_w.edges.toFinset then (k : ℝ) else 0) - (r e : ℝ)) /
                  (G.edgeLoad σ e : ℝ) +
                (harmonicSum (k + 1) - 1) *
                  (if e ∈ E_v.edges.toFinset then (1 : ℝ) else 0) +
                harmonicSum k *
                  (if e ∈ W_bridge.edges.toFinset then (1 : ℝ) else 0) +
                ∑ j ∈ range k, (if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0))) =
          (∑ e ∈ G.graph.edgeFinset,
              G.cost e * ((if e ∈ P_w.edges.toFinset then (k : ℝ) else 0) /
                (G.edgeLoad σ e : ℝ))) -
            (∑ e ∈ G.graph.edgeFinset,
              G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) +
            (∑ e ∈ G.graph.edgeFinset,
              G.cost e *
                ((harmonicSum (k + 1) - 1) * (if e ∈ E_v.edges.toFinset then (1 : ℝ) else 0))) +
            (∑ e ∈ G.graph.edgeFinset,
              G.cost e *
                (harmonicSum k * (if e ∈ W_bridge.edges.toFinset then (1 : ℝ) else 0))) +
            (∑ e ∈ G.graph.edgeFinset,
              G.cost e * (∑ j ∈ range k, if e ∈ (Q j).edges.toFinset then (1 : ℝ) else 0)) := by
      rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      ring
    rw [hexpand, hpart_pw, hpart_r, hpart_Ev, hpart_Wb, hpart_Q]
    have hsum_j :
        (∑ j ∈ range k,
            ((∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) +
              G.walkEdgeCost (Q j) - G.playerCost σ (q j))) =
          (∑ _j ∈ range k, (∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
            (∑ j ∈ range k, G.walkEdgeCost (Q j)) -
            (∑ j ∈ range k, G.playerCost σ (q j)) := by
      rw [sum_sub_distrib, sum_add_distrib]
    linarith
  exact hsum_le.trans_eq hsplit_rhs

/-- **25-Player Intermediate-Band Strict Potential Drop Theorem**:
Across the *entire* non-contracting Steiner regime `walkEdgeCost W_bridge ≤ 2 * walkEdgeCost E_v`
(the exact complement `(1 / 2) δ(v) ≤ c(E_v)` of `SteinerContraction.lean`), if `25` distinct
neighbors `q 0, …, q 24` (`q j ≠ i`) each pay at least
`Pay_σ(P_w) + walkEdgeCost(Q_j) + (1 / 2) walkEdgeCost(E_v)` (leaving a full `(1 / 2) c(E_v)` margin
below `i`'s suffix cost `c(E_v) + Pay_σ(P_w)`), simultaneously absorbing all `25` players across
`W_bridge` strictly decreases `rosenthalPotential` by more than `2 * walkEdgeCost E_v`. -/
theorem groupBridgeAbsorb_potential_lt_of_le_two_mul_ear
    (σ : G.Profile) {i : Player} {v w z₀ : V}
    (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst i))
    (W_bridge : G.graph.Walk z₀ v)
    (q : ℕ → Player)
    (hdst : ∀ j < 25, G.dst (q j) = G.dst i)
    (Q : ∀ j : ℕ, G.graph.Walk (G.src (q j)) z₀)
    (hinj : ∀ ⦃x y : ℕ⦄, x < 25 → y < 25 → q x = q y → x = y)
    (hne_i : ∀ j < 25, q j ≠ i)
    (hEv_i : E_v.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPw_i : P_w.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hload1 : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ e = 1)
    (hEar_pos : 0 < G.walkEdgeCost E_v)
    (hBand : G.walkEdgeCost W_bridge ≤ 2 * G.walkEdgeCost E_v)
    (hpay : ∀ j < 25,
      (∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) +
        G.walkEdgeCost (Q j) + (1 / 2 : ℝ) * G.walkEdgeCost E_v ≤
          G.playerCost σ (q j)) :
    G.rosenthalPotential (G.groupBridgeAbsorbProfile σ E_v P_w W_bridge 25 q hdst Q) <
      G.rosenthalPotential σ := by
  have hmain := G.rosenthalPotential_groupBridgeAbsorb_sub_le
    σ E_v P_w W_bridge 25 q hdst Q hinj hne_i hEv_i hPw_i hload1
  have hsum_j :
      (∑ j ∈ range 25,
          ((∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) +
            G.walkEdgeCost (Q j) - G.playerCost σ (q j))) ≤
        -(25 : ℝ) * ((1 / 2 : ℝ) * G.walkEdgeCost E_v) := by
    have h1 :
        (∑ j ∈ range 25,
            ((∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) +
              G.walkEdgeCost (Q j) - G.playerCost σ (q j))) ≤
          ∑ _j ∈ range 25, (-(1 / 2 : ℝ) * G.walkEdgeCost E_v) := by
      apply sum_le_sum
      intro j hj
      have hj' := hpay j (mem_range.mp hj)
      linarith
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    linarith
  have hH25_nn : 0 ≤ harmonicSum 25 := harmonicSum_nonneg 25
  have hWb_le :
      harmonicSum 25 * G.walkEdgeCost W_bridge ≤
        (2 * harmonicSum 25) * G.walkEdgeCost E_v := by
    calc harmonicSum 25 * G.walkEdgeCost W_bridge
        ≤ harmonicSum 25 * (2 * G.walkEdgeCost E_v) :=
          mul_le_mul_of_nonneg_left hBand hH25_nn
      _ = (2 * harmonicSum 25) * G.walkEdgeCost E_v := by ring
  have hamort := mul_lt_mul_of_pos_right twentyfive_player_bridge_amortization hEar_pos
  linarith

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
