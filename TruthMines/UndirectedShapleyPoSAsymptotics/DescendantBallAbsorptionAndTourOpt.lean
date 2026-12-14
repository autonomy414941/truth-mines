/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.ScheduledEarDescentDynamics

/-!
# Small-Game Unconditional `O(1)` PoS, Constructive Tour-Cost Lower Bound, and Descendant-Closed Full-Ball Absorption

Establishes three structural building blocks for scheduled equilibrium selection in general
undirected multicast Shapley network design games:

1. **Unconditional `O(1)` Price of Stability for Small Player Counts (`n ≤ 25`) & Automatic
   Doubled-Tour `25`-Step Margin (`multicast_priceOfStability_le_1300_of_card_le_25`,
   `tourPos_add_25_lt_two_mul_of_ge_26`)**:
   Whenever `Fintype.card Player ≤ 25`, every active edge in every pure Nash equilibrium has load at
   most `25`, yielding `G.priceOfStability ≤ 1300` unconditionally for all nonnegative-cost
   undirected multicast games. Whenever `26 ≤ Fintype.card Player`, every player's primary tour
   index `pos p < n` automatically satisfies `pos p + 25 < 2 * n`.

2. **Constructive Optimal-Cost Lower Bound of the Terminal-Shortcut Tour
   (`optSocialCost_le_terminal_shortcut_tour`)**:
   Routing each player `a k` (`k < n`) along the suffix `Q k ++ ⋯ ++ Q (n - 2) ++ Q_right` of the
   terminal-shortcut tour constructs an explicit valid profile supported inside the tour connectors,
   proving `G.optSocialCost ≤ walkCost Q_right + ∑_{h < n - 1} walkCost (Q h)`.

3. **Descendant-Closed Arbitrary-Multiplicity (`M = ∑_{t < K} |D_t| ≥ K ≥ 25`) Full-Ball Absorption
   (`descendantTourChainAbsorbProfile`, `descendantTourChainAbsorb_edgeLoad_eq_zero`,
   `rosenthalPotential_descendantTourChainAbsorb_sub_le`,
   `scheduled_descendantBall_abandon_or_absorb`)**:
   Generalizes Freeman–Haney–Panigrahi (*WINE* 2016 / `arXiv:1610.06515`, Algorithm 2 Lines 34–36 &
   Lemmas 8 and 12) to arbitrary non-quasi-bipartite graphs: when every terminal `q t` (`t < K`) in
   a harmonic ball `[j₁ + 1, j₁ + K]` switches onto `(W_pre, W_mid, P_suf)` **together with an
   arbitrary nonempty upstream visitor group `D t`** whose paths factor through `(σ (q t)).1`,
   every edge previously used exclusively by the abandoned suffixes `(σ (q t)).1` drops immediately
   to load `0`, and **either** activator `i` solo-abandons `W_mid` **or** simultaneous
   descendant-closed absorption strictly decreases `rosenthalPotential` by more than
   `(1 / 2) * M * walkEdgeCost W_mid` across all `M = ∑_{t < K} |D_t|` rerouted players.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section SmallPlayerBoundAndTourLowerBound

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- **Unconditional `O(1)` Price of Stability for Multicast Games with `≤ 25` Players**:
For every nonnegative-cost undirected multicast game `G` (`∀ i, G.dst i = r`) with
`Fintype.card Player ≤ 25`, *every* pure Nash equilibrium has social cost at most
`1300 * G.optSocialCost`, and hence `G.priceOfStability ≤ 1300`. -/
theorem multicast_priceOfStability_le_1300_of_card_le_25
    (r : V) (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard_le : Fintype.card Player ≤ 25) :
    G.priceOfStability ≤ 1300 := by
  refine G.priceOfStability_le_of_posCost_games (by norm_num) fun ε hε ↦ ?_
  let G₁ := G.posCostPerturbGame ε (le_of_lt hε)
  have hne : (univ : Finset G₁.Profile).Nonempty := by
    have hreach : ∀ i : Player, Nonempty (G₁.graph.Path (G₁.src i) (G₁.dst i)) := fun i ↦ by
      obtain ⟨w⟩ := G₁.reachable i; exact ⟨w.toPath⟩
    exact ⟨fun i ↦ (hreach i).some, mem_univ _⟩
  obtain ⟨σ, _, hmin⟩ := exists_min_image univ G₁.rosenthalPotential hne
  have hnash : G₁.IsPureNash σ := by
    intro i p'
    have hpot := hmin (Function.update σ i p') (mem_univ _)
    have hex := G₁.rosenthalPotential_update_sub σ i p'
    linarith
  have h25 := G₁.multicast_bounded_load_cost_le r hmulticast hnash 25
  push_cast at h25
  norm_num at h25
  have hact_eq :
      G₁.graph.edgeFinset.filter (fun e ↦ 0 < G₁.edgeLoad σ e) =
        G₁.graph.edgeFinset.filter (fun e ↦ 0 < G₁.edgeLoad σ e ∧ G₁.edgeLoad σ e ≤ 25) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, hpos⟩
      have hle : G₁.edgeLoad σ e ≤ Fintype.card Player := card_le_univ _
      exact ⟨he, hpos, hle.trans hcard_le⟩
    · rintro ⟨he, hpos, _⟩
      exact ⟨he, hpos⟩
  have hsc_le : G₁.socialCost σ ≤ 1300 * G₁.optSocialCost := by
    unfold socialCost
    rw [hact_eq]
    exact h25
  exact G₁.priceOfStability_le_of_isPureNash hnash (by norm_num) hsc_le

/-- Whenever `26 ≤ n` and `j < n`, the doubled tour of length `2 * n` automatically affords a
forward `25`-step window `j + 25 < 2 * n`. -/
lemma tourPos_add_25_lt_two_mul_of_ge_26 {n j : ℕ} (hn : 26 ≤ n) (hj : j < n) :
    j + 25 < 2 * n := by
  omega

/-- Suffix walk along a terminal chain `a k → a (k + 1) → ⋯ → a (n - 1) → r`. -/
private def tourSuffixToRoot
    {a : ℕ → Player} {r : V}
    (Q : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (n : ℕ) (Q_right : G.graph.Walk (G.src (a (n - 1))) r) :
    ∀ (steps : ℕ), G.graph.Walk (G.src (a ((n - 1) - steps))) r
  | 0 =>
      have h0 : (n - 1) - 0 = n - 1 := Nat.sub_zero _
      h0.symm ▸ Q_right
  | steps + 1 =>
      if hle : steps + 1 ≤ n - 1 then
        have hstep : (n - 1) - (steps + 1) + 1 = (n - 1) - steps := by omega
        (G.castDstWalk (congrArg (fun x ↦ G.src (a x)) hstep)
          (Q ((n - 1) - (steps + 1)))).append (tourSuffixToRoot Q n Q_right steps)
      else
        have hzero : (n - 1) - (steps + 1) = (n - 1) - steps := by omega
        hzero ▸ tourSuffixToRoot Q n Q_right steps

private lemma mem_edges_tourSuffixToRoot
    {a : ℕ → Player} {r : V}
    (Q : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (n : ℕ) (Q_right : G.graph.Walk (G.src (a (n - 1))) r) :
    ∀ (steps : ℕ) {e : Sym2 V},
      e ∈ (G.tourSuffixToRoot Q n Q_right steps).edges →
      e ∈ Q_right.edges ∨ ∃ h < n - 1, e ∈ (Q h).edges
  | 0, e, he => by
      dsimp only [tourSuffixToRoot] at he
      exact Or.inl he
  | steps + 1, e, he => by
      dsimp only [tourSuffixToRoot] at he
      split_ifs at he with hle
      · rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at he
        rcases he with hQ | hrest
        · exact Or.inr ⟨(n - 1) - (steps + 1), by omega, hQ⟩
        · exact mem_edges_tourSuffixToRoot Q n Q_right steps hrest
      · have hzero : (n - 1) - (steps + 1) = (n - 1) - steps := by omega
        have cast_edges :
            ∀ {x y : ℕ} (hxy : x = y) (W : G.graph.Walk (G.src (a y)) r),
              (hxy ▸ W : G.graph.Walk (G.src (a x)) r).edges = W.edges := by
          rintro x y rfl W; rfl
        rw [cast_edges hzero] at he
        exact mem_edges_tourSuffixToRoot Q n Q_right steps he

private lemma sum_union_cost_le (A B : Finset (Sym2 V)) :
    (∑ e ∈ A ∪ B, G.cost e) ≤ (∑ e ∈ A, G.cost e) + ∑ e ∈ B, G.cost e := by
  rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
  have hs : (∑ e ∈ B \ A, G.cost e) ≤ ∑ e ∈ B, G.cost e :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.cost_nonneg e)
  linarith

private lemma sum_biUnion_cost_le (S : Finset ℕ) (f : ℕ → Finset (Sym2 V)) :
    (∑ e ∈ S.biUnion f, G.cost e) ≤ ∑ h ∈ S, ∑ e ∈ f h, G.cost e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert h₀ S hnot ih =>
    rw [biUnion_insert, sum_insert hnot]
    have hu := sum_union_cost_le G (f h₀) (S.biUnion f)
    linarith

/-- **Constructive Optimal-Cost Lower Bound of the Terminal-Shortcut Tour**:
For any multicast game `G` (`∀ i, G.dst i = r`), any surjective player indexing `a` on `range n`,
and any connector walks `Q 0, …, Q (n - 2)` and `Q_right`,
`G.optSocialCost ≤ G.walkCost Q_right + ∑ h ∈ range (n - 1), G.walkCost (Q h)`. -/
theorem optSocialCost_le_terminal_shortcut_tour
    (r : V) (hmulticast : ∀ i : Player, G.dst i = r)
    (a : ℕ → Player)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Q_right : G.graph.Walk (G.src (a (Fintype.card Player - 1))) r) :
    G.optSocialCost ≤
      G.walkCost Q_right + ∑ h ∈ range (Fintype.card Player - 1), G.walkCost (Q h) := by
  let n := Fintype.card Player
  let τ_tour : G.Profile := fun p ↦
    let k := (hsurj p).choose
    have hk_lt : k < n := (hsurj p).choose_spec.1
    have hk_eq : a k = p := (hsurj p).choose_spec.2
    let steps := (n - 1) - k
    have hidx : a ((n - 1) - steps) = p := by
      have heq : (n - 1) - steps = k := by dsimp only [steps]; omega
      rw [heq, hk_eq]
    let W_k : G.graph.Walk (G.src (a ((n - 1) - steps))) (G.dst p) :=
      G.castDstWalk (hmulticast p).symm (G.tourSuffixToRoot Q n Q_right steps)
    (hidx ▸ W_k).toPath
  let E_tour : Finset (Sym2 V) :=
    Q_right.edges.toFinset ∪ (range (n - 1)).biUnion (fun h ↦ (Q h).edges.toFinset)
  have hact_sub :
      G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad τ_tour e) ⊆ E_tour := by
    intro e he
    have hpos_l : 0 < G.edgeLoad τ_tour e := (mem_filter.mp he).2
    obtain ⟨p, hp⟩ := card_pos.mp hpos_l
    have hep : e ∈ (τ_tour p).1.edges := (G.mem_pathEdgeFinset (τ_tour p) e).mp (mem_filter.mp hp).2
    dsimp only [τ_tour] at hep
    set k := (hsurj p).choose
    have hk_lt : k < n := (hsurj p).choose_spec.1
    have hk_eq : a k = p := (hsurj p).choose_spec.2
    set steps := (n - 1) - k
    have hidx : a ((n - 1) - steps) = p := by
      have heq : (n - 1) - steps = k := by dsimp only [steps]; omega
      rw [heq, hk_eq]
    have hsub := Walk.edges_toPath_subset_edges _ hep
    have hcast_src :
        ∀ {p₁ p₂ : Player} (hp_eq : p₁ = p₂) (W : G.graph.Walk (G.src p₁) (G.dst p)),
          (hp_eq ▸ W : G.graph.Walk (G.src p₂) (G.dst p)).edges = W.edges := by
      rintro p₁ p₂ rfl W; rfl
    rw [hcast_src hidx, G.castDstWalk_edges] at hsub
    rcases mem_edges_tourSuffixToRoot G Q n Q_right steps hsub with hQr | ⟨h, hh, hQh⟩
    · exact mem_union_left _ (List.mem_toFinset.mpr hQr)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h, mem_range.mpr hh, List.mem_toFinset.mpr hQh⟩)
  have hsum_union_le :
      (∑ e ∈ E_tour, G.cost e) ≤
        G.walkEdgeCost Q_right + ∑ h ∈ range (n - 1), G.walkEdgeCost (Q h) := by
    have h1 := sum_union_cost_le G Q_right.edges.toFinset
      ((range (n - 1)).biUnion (fun h ↦ (Q h).edges.toFinset))
    have h2 :
        (∑ e ∈ (range (n - 1)).biUnion (fun h ↦ (Q h).edges.toFinset), G.cost e) ≤
          ∑ h ∈ range (n - 1), G.walkEdgeCost (Q h) :=
      sum_biUnion_cost_le G (range (n - 1)) (fun h ↦ (Q h).edges.toFinset)
    exact h1.trans (add_le_add le_rfl h2)
  calc G.optSocialCost
      ≤ G.socialCost τ_tour := G.optSocialCost_le τ_tour
    _ ≤ ∑ e ∈ E_tour, G.cost e :=
        sum_le_sum_of_subset_of_nonneg hact_sub (fun e _ _ ↦ G.cost_nonneg e)
    _ ≤ G.walkEdgeCost Q_right + ∑ h ∈ range (n - 1), G.walkEdgeCost (Q h) := hsum_union_le
    _ ≤ G.walkCost Q_right + ∑ h ∈ range (n - 1), G.walkCost (Q h) :=
        add_le_add (G.walkEdgeCost_le_walkCost Q_right)
          (sum_le_sum fun h _ ↦ G.walkEdgeCost_le_walkCost (Q h))

end SmallPlayerBoundAndTourLowerBound


/-! ## 2. Descendant-Closed Full-Ball Absorption -/

section DescendantClosedBallAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma harmonicSum_add_le_aux (b : ℕ) :
    ∀ s : ℕ, harmonicSum (b + s) ≤ harmonicSum b + harmonicSum s
  | 0 => by
      have h0 : harmonicSum 0 = 0 := rfl
      simp [h0]
  | s + 1 => by
      have ih := harmonicSum_add_le_aux b s
      have hlhs :
          harmonicSum (b + (s + 1)) = harmonicSum (b + s) + 1 / ((b + s + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hrhs :
          harmonicSum (s + 1) = harmonicSum s + 1 / ((s + 1 : ℕ) : ℝ) := rfl
      have hinv : 1 / ((b + s + 1 : ℕ) : ℝ) ≤ 1 / ((s + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : s + 1 ≤ b + s + 1))
      linarith

private lemma harmonicSum_sub_ge_div_of_le {b : ℕ} :
    ∀ {r L : ℕ}, b + r ≤ L → (r : ℝ) / (L : ℝ) ≤ harmonicSum L - harmonicSum b
  | 0, L, hbr => by
      simp only [Nat.add_zero] at hbr
      have hm : harmonicSum b ≤ harmonicSum L := harmonicSum_mono hbr
      simp only [Nat.cast_zero, zero_div]
      linarith
  | r + 1, L, hbr => by
      have ih := harmonicSum_sub_ge_div_of_le (r := r) (L := b + r) le_rfl
      have hL_pos : (0 : ℝ) < (L : ℝ) := by
        have : 0 < L := by omega
        positivity
      have hbr_le_L : ((b + r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : b + r ≤ L)
      have h1 : (r : ℝ) / (L : ℝ) ≤ harmonicSum (b + r) - harmonicSum b := by
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hbr_pos : (0 : ℝ) < ((b + r : ℕ) : ℝ) := by
            have : 0 < b + r := by omega
            positivity
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hbr_pos hbr_le_L).trans ih
      have hstep :
          harmonicSum (b + (r + 1)) - harmonicSum (b + r) = 1 / ((b + r + 1 : ℕ) : ℝ) := by
        have heq : harmonicSum (b + (r + 1)) = harmonicSum (b + r) + 1 / ((b + r + 1 : ℕ) : ℝ) := by
          rw [← Nat.add_assoc]; rfl
        linarith
      have hinv : 1 / (L : ℝ) ≤ 1 / ((b + r + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbr)
      have hmono : harmonicSum (b + (r + 1)) ≤ harmonicSum L := harmonicSum_mono hbr
      have hadd_div : ((r + 1 : ℕ) : ℝ) / (L : ℝ) = (r : ℝ) / (L : ℝ) + 1 / (L : ℝ) := by
        push_cast; rw [add_div]
      linarith

private lemma harmonicSum_add_sub_le_div_of_pos {a : ℕ} (ha : 0 < a) :
    ∀ d : ℕ, harmonicSum (a + d) - harmonicSum a ≤ (d : ℝ) / (a : ℝ)
  | 0 => by simp
  | d + 1 => by
      have ih := harmonicSum_add_sub_le_div_of_pos ha d
      have hsucc :
          harmonicSum (a + (d + 1)) = harmonicSum (a + d) + 1 / ((a + d + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hinv : 1 / ((a + d + 1 : ℕ) : ℝ) ≤ 1 / (a : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : a ≤ a + d + 1))
      have hdiv : ((d + 1 : ℕ) : ℝ) / (a : ℝ) = (d : ℝ) / (a : ℝ) + 1 / (a : ℝ) := by
        push_cast; rw [add_div]
      linarith

private lemma harmonicSum_sub_le_div_of_pos {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) :
    harmonicSum c - harmonicSum a ≤ ((c - a : ℕ) : ℝ) / (a : ℝ) := by
  have h := harmonicSum_add_sub_le_div_of_pos ha (c - a)
  rwa [Nat.add_sub_of_le hac] at h

private lemma harmonicSum_core_ineq_of_le {L' b r s M L : ℕ}
    (hL' : L' ≤ b + s) (hsM : s ≤ M) (hrM : r ≤ M) (hbr : b + r ≤ L) (hL : 0 < L) :
    harmonicSum L' - harmonicSum L ≤ ((M : ℝ) - (r : ℝ)) / (L : ℝ) := by
  have hm1 : harmonicSum L' ≤ harmonicSum (b + M) :=
    harmonicSum_mono (hL'.trans (Nat.add_le_add_left hsM b))
  by_cases hle : b + M ≤ L
  · have hm2 : harmonicSum (b + M) ≤ harmonicSum L := harmonicSum_mono hle
    have hnn : 0 ≤ ((M : ℝ) - (r : ℝ)) / (L : ℝ) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hrM)) (Nat.cast_nonneg L)
    linarith
  · have hlt : L ≤ b + M := by omega
    have h1 := harmonicSum_sub_le_div_of_pos hL hlt
    have hnat : b + M - L ≤ M - r := by omega
    have hcast : ((b + M - L : ℕ) : ℝ) ≤ (M : ℝ) - (r : ℝ) := by
      calc ((b + M - L : ℕ) : ℝ)
          ≤ ((M - r : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (M : ℝ) - (r : ℝ) := Nat.cast_sub hrM
    have hdiv : ((b + M - L : ℕ) : ℝ) / (L : ℝ) ≤ ((M : ℝ) - (r : ℝ)) / (L : ℝ) :=
      div_le_div_of_nonneg_right hcast (Nat.cast_nonneg L)
    linarith

private lemma harmonicSum_mid_ineq_of_le {L' b r s M L : ℕ}
    (hL' : L' ≤ b + s) (hb : 1 ≤ b) (hsM : s ≤ M) (hbr : b + r ≤ L) :
    harmonicSum L' - harmonicSum L ≤
      (harmonicSum (M + 1) - 1) - (r : ℝ) / (L : ℝ) := by
  have h1 : harmonicSum L' - harmonicSum b ≤ harmonicSum (M + 1) - 1 :=
    ((sub_le_sub_right (harmonicSum_mono hL') _).trans
      (harmonicSum_add_sub_le_succ_sub_one_of_pos hb s)).trans
      (sub_le_sub_right (harmonicSum_mono (Nat.add_le_add_right hsM 1)) 1)
  have h2 := harmonicSum_sub_ge_div_of_le hbr
  linarith

private lemma harmonicSum_noncore_ineq_of_le {L' b r s L : ℕ}
    (hL' : L' ≤ b + s) (hbr : b + r ≤ L) :
    harmonicSum L' - harmonicSum L ≤ harmonicSum s - (r : ℝ) / (L : ℝ) := by
  have h1 : harmonicSum L' - harmonicSum b ≤ harmonicSum s := by
    have hm := harmonicSum_mono hL'
    have ha := harmonicSum_add_le_aux b s
    linarith
  have h2 := harmonicSum_sub_ge_div_of_le hbr
  linarith

/-- Loop-erased absorption path for an upstream visitor `p ∈ D t` (`G.dst p = G.dst i`), routing
along `W_lead : src p → src (q t)`, `backChainWalk Q_conn (t + 1) : src (q t) → src i`,
`W_pre : src i → w`, `W_mid : w → v_head`, and `P_suf : v_head → dst i`. -/
def descendantTourChainAbsorbPath
    {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (t : ℕ) {p : Player}
    (hpdst : G.dst p = G.dst i)
    (W_lead : G.graph.Walk (G.src p) (G.src (q t))) :
    G.graph.Path (G.src p) (G.dst p) :=
  (W_lead.append
    ((backChainWalk Q_conn (t + 1)).append
      (W_pre.append (W_mid.append (G.castDstWalk hpdst.symm P_suf))))).toPath

lemma mem_pathEdgeFinset_descendantTourChainAbsorbPath
    {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (t : ℕ) {p : Player}
    (hpdst : G.dst p = G.dst i)
    (W_lead : G.graph.Walk (G.src p) (G.src (q t)))
    {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset
      (G.descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t hpdst W_lead)) :
    e ∈ W_lead.edges.toFinset ∨
      e ∈ (backChainWalk Q_conn (t + 1)).edges.toFinset ∨
      e ∈ W_pre.edges.toFinset ∨
      e ∈ W_mid.edges.toFinset ∨
      e ∈ P_suf.edges.toFinset := by
  unfold descendantTourChainAbsorbPath at he
  have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp he)
  let W_bc : G.graph.Walk (G.src (q t)) (G.src i) := backChainWalk Q_conn (t + 1)
  change e ∈
    (W_lead.append (W_bc.append (W_pre.append (W_mid.append (G.castDstWalk hpdst.symm P_suf))))).edges
    at hsub
  rw [Walk.edges_append, Walk.edges_append, Walk.edges_append, Walk.edges_append,
    G.castDstWalk_edges, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
    at hsub
  rcases hsub with hL | (hC | (hPre | (hMid | hSuf)))
  · exact Or.inl (List.mem_toFinset.mpr hL)
  · exact Or.inr (Or.inl (List.mem_toFinset.mpr hC))
  · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr hPre)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr hMid))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_toFinset.mpr hSuf))))

/-- **Descendant-Closed Tour-Chain Absorption Profile**:
Simultaneously reroutes every upstream visitor `p ∈ D t` (`t < K`) along its leading prefix
`P_lead t ht p hp : src p → src (q t)` followed by `backChainWalk Q_conn (t + 1)` and
`(W_pre, W_mid, P_suf)`. -/
noncomputable def descendantTourChainAbsorbProfile
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_lead : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (G.src (q t))) : G.Profile :=
  fun p ↦
    if hex : ∃ t < K, p ∈ D t then
      let t := Nat.find hex
      have ht : t < K := (Nat.find_spec hex).1
      have hp : p ∈ D t := (Nat.find_spec hex).2
      G.descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t
        (hdst t ht p hp) (P_lead t ht p hp)
    else
      σ p

lemma descendantTourChainAbsorbProfile_apply_mem
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_lead : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (G.src (q t)))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    {t₀ : ℕ} (ht₀ : t₀ < K) {p : Player} (hp₀ : p ∈ D t₀) :
    G.descendantTourChainAbsorbProfile σ W_pre W_mid P_suf K q Q_conn D hdst P_lead p =
      G.descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t₀
        (hdst t₀ ht₀ p hp₀) (P_lead t₀ ht₀ p hp₀) := by
  have hex : ∃ t < K, p ∈ D t := ⟨t₀, ht₀, hp₀⟩
  unfold descendantTourChainAbsorbProfile
  simp only [hex, ↓reduceDIte]
  have hcongr :
      ∀ (t₁ : ℕ) (ht₁ : t₁ < K) (hp₁ : p ∈ D t₁),
        t₁ = t₀ →
        G.descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t₁
          (hdst t₁ ht₁ p hp₁) (P_lead t₁ ht₁ p hp₁) =
        G.descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t₀
          (hdst t₀ ht₀ p hp₀) (P_lead t₀ ht₀ p hp₀) := by
    rintro _ ht₁ hp₁ rfl
    rfl
  exact hcongr (Nat.find hex) (Nat.find_spec hex).1 (Nat.find_spec hex).2 (by
    by_contra hne
    exact Finset.disjoint_left.mp (hD_disj (Nat.find_spec hex).1 ht₀ hne)
      (Nat.find_spec hex).2 hp₀)

lemma descendantTourChainAbsorbProfile_apply_not_mem
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_lead : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (G.src (q t)))
    {p : Player} (hnot : ∀ t < K, p ∉ D t) :
    G.descendantTourChainAbsorbProfile σ W_pre W_mid P_suf K q Q_conn D hdst P_lead p = σ p := by
  have hno : ¬ ∃ t < K, p ∈ D t := by
    rintro ⟨t, ht, hp⟩
    exact hnot t ht hp
  unfold descendantTourChainAbsorbProfile
  simp only [hno, ↓reduceDIte]

/-- Whenever `(W_pre, W_mid, P_suf)` are subwalks of `σ i`, every `P_lead t ht p hp` is a subwalk
of `σ p`, and every `Q_conn h` (`h < K`) is supported in `supp(σ) ∪ E_opt`,
`descendantTourChainAbsorbProfile` is `E_opt`-confined. -/
lemma eoptConfined_descendantTourChainAbsorbProfile
    (E_opt : Set (Sym2 V)) (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_lead : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (G.src (q t)))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hlead_sub : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      (P_lead t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hQ_safe : ∀ h < K, ∀ e ∈ (Q_conn h).edges,
      (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt) :
    G.EoptConfined E_opt σ
      (G.descendantTourChainAbsorbProfile σ W_pre W_mid P_suf K q Q_conn D hdst P_lead) := by
  intro p e he
  unfold descendantTourChainAbsorbProfile at he
  by_cases hex : ∃ t < K, p ∈ D t
  · simp only [hex, ↓reduceDIte] at he
    let t := Nat.find hex
    have ht : t < K := (Nat.find_spec hex).1
    have hp : p ∈ D t := (Nat.find_spec hex).2
    rcases G.mem_pathEdgeFinset_descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t
        (hdst t ht p hp) (P_lead t ht p hp) he with
      hL | (hC | (hPre | (hMid | hSuf)))
    · exact Or.inl ⟨p, hlead_sub t ht p hp hL⟩
    · obtain ⟨h, hlt, hm⟩ := mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp hC)
      exact hQ_safe h (by omega) e hm
    · exact Or.inl ⟨i, hWpre_i hPre⟩
    · exact Or.inl ⟨i, hWmid_i hMid⟩
    · exact Or.inl ⟨i, hPsuf_i hSuf⟩
  · simp only [hex, ↓reduceDIte] at he
    exact Or.inl ⟨p, he⟩

/-- **Complete `load → 0` Branch-Deletion Theorem for Descendant-Closed Absorption**:
Every edge `e` whose users in `σ` all belong to `⋃_{t < K} D t` and that avoids the retained
leading prefixes `P_lead`, backward connectors `Q_conn`, and target walk `(W_pre, W_mid, P_suf)`
drops immediately to load `0` in `descendantTourChainAbsorbProfile` (eliminating residual
partial-load branches when a full descendant subtree is absorbed). -/
theorem descendantTourChainAbsorb_edgeLoad_eq_zero
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_lead : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (G.src (q t)))
    {e : Sym2 V}
    (hexcl : ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) → ∃ t < K, p ∈ D t)
    (hnot_lead : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      e ∉ (P_lead t ht p hp).edges.toFinset)
    (hnot_Q : ∀ h < K, e ∉ (Q_conn h).edges.toFinset)
    (hnot_pre : e ∉ W_pre.edges.toFinset)
    (hnot_mid : e ∉ W_mid.edges.toFinset)
    (hnot_suf : e ∉ P_suf.edges.toFinset) :
    G.edgeLoad
      (G.descendantTourChainAbsorbProfile σ W_pre W_mid P_suf K q Q_conn D hdst P_lead) e = 0 := by
  unfold ShapleyNetworkGame.edgeLoad
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hep
  unfold descendantTourChainAbsorbProfile at hep
  by_cases hex : ∃ t < K, p ∈ D t
  · simp only [hex, ↓reduceDIte] at hep
    let t := Nat.find hex
    have ht : t < K := (Nat.find_spec hex).1
    have hp : p ∈ D t := (Nat.find_spec hex).2
    rcases G.mem_pathEdgeFinset_descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t
        (hdst t ht p hp) (P_lead t ht p hp) hep with
      hL | (hC | (hPre | (hMid | hSuf)))
    · exact hnot_lead t ht p hp hL
    · obtain ⟨h, hlt, hm⟩ := mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp hC)
      exact hnot_Q h (by omega) (List.mem_toFinset.mpr hm)
    · exact hnot_pre hPre
    · exact hnot_mid hMid
    · exact hnot_suf hSuf
  · simp only [hex, ↓reduceDIte] at hep
    exact hex (hexcl p hep)

private lemma walk_toFinset_subset_edgeFinset_dba
    {u v : V} (w : G.graph.Walk u v) :
    w.edges.toFinset ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)

/-- **Descendant-Closed Tour-Chain Absorption Potential Increment Theorem**:
Simultaneously rerouting pairwise-disjoint upstream visitor groups `D 0, …, D (K - 1)`
(`M = ∑_{t < K} |D t|`, `i ∉ D t`) along their retained prefixes `P_lead t ht p hp ⊆ σ p`
(edge-disjoint from the shared old suffix `σ (q t) ⊆ σ p`) and backward connectors `Q_conn h`
onto `(W_pre, W_mid, P_suf)` of `σ i` changes Rosenthal's potential by at most
`∑_{t < K} |D t| · (Pay_σ(P_suf) - C_{q_t}(σ))`
`  + ∑_{h < K} H_{∑_{t ∈ [h, K)} |D t|} · walkEdgeCost(Q_conn h)`
`  + H_M · walkEdgeCost(W_pre) + (H_{M + 1} - 1) · walkEdgeCost(W_mid)`. -/
theorem rosenthalPotential_descendantTourChainAbsorb_sub_le
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_lead : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (G.src (q t)))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    (hi_not_D : ∀ t < K, i ∉ D t)
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hlead_sub : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      (P_lead t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hsuf_sub : ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
      G.pathEdgeFinset (σ (q t)) ⊆ G.pathEdgeFinset (σ p))
    (hlead_disj : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      Disjoint (P_lead t ht p hp).edges.toFinset (G.pathEdgeFinset (σ (q t)))) :
    let M := ∑ t ∈ range K, (D t).card
    G.rosenthalPotential
        (G.descendantTourChainAbsorbProfile σ W_pre W_mid P_suf K q Q_conn D hdst P_lead) -
        G.rosenthalPotential σ ≤
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
              G.playerCost σ (q t))) +
        (∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) +
        harmonicSum M * G.walkEdgeCost W_pre +
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
  let M : ℕ := ∑ t ∈ range K, (D t).card
  let σ' := G.descendantTourChainAbsorbProfile σ W_pre W_mid P_suf K q Q_conn D hdst P_lead
  let S_all : Finset Player := (range K).biUnion D
  have hpw_disj : (↑(range K) : Set ℕ).PairwiseDisjoint D := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact hD_disj (mem_range.mp (mem_coe.mp ht₁)) (mem_range.mp (mem_coe.mp ht₂)) hne
  have hS_all_card : S_all.card = M := card_biUnion hpw_disj
  have hi_not_S : i ∉ S_all := by
    intro hiS
    rcases mem_biUnion.mp hiS with ⟨t, ht, hiD⟩
    exact hi_not_D t (mem_range.mp ht) hiD
  let isLeadEdge : Sym2 V → Player → Prop := fun e p ↦
    ∃ (t : ℕ) (ht : t < K) (hp : p ∈ D t), e ∈ (P_lead t ht p hp).edges.toFinset
  let B_out : Sym2 V → Finset Player := fun e ↦
    (univ \ S_all).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)
  let B_lead : Sym2 V → Finset Player := fun e ↦ S_all.filter (isLeadEdge e)
  let B_stay : Sym2 V → Finset Player := fun e ↦ B_out e ∪ B_lead e
  let R_tail : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ G.pathEdgeFinset (σ (q t)) then D t else ∅
  let B_chain_edges : ℕ → Finset (Sym2 V) := fun t ↦
    (backChainWalk Q_conn (t + 1)).edges.toFinset ∪ W_pre.edges.toFinset ∪
      W_mid.edges.toFinset ∪ P_suf.edges.toFinset
  let S_chain : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ B_chain_edges t then D t else ∅
  let b : Sym2 V → ℕ := fun e ↦ (B_stay e).card
  let r : Sym2 V → ℕ := fun e ↦ (R_tail e).card
  let s : Sym2 V → ℕ := fun e ↦ (S_chain e).card
  have hR_sub_S : ∀ e : Sym2 V, R_tail e ⊆ S_all := by
    intro e p hp
    rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases heq : e ∈ G.pathEdgeFinset (σ (q t))
    · simp only [heq, ↓reduceIte] at hpt
      exact mem_biUnion.mpr ⟨t, ht, hpt⟩
    · simp [heq] at hpt
  have hr_le_M : ∀ e : Sym2 V, r e ≤ M := fun e ↦
    (card_le_card (hR_sub_S e)).trans_eq hS_all_card
  have hs_le_M : ∀ e : Sym2 V, s e ≤ M := by
    intro e
    have hsub : S_chain e ⊆ S_all := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
      by_cases hec : e ∈ B_chain_edges t
      · simp only [hec, ↓reduceIte] at hpt
        exact mem_biUnion.mpr ⟨t, ht, hpt⟩
      · simp [hec] at hpt
    exact (card_le_card hsub).trans_eq hS_all_card
  have hr_eq_sum :
      ∀ e : Sym2 V,
        r e = ∑ t ∈ range K, if e ∈ G.pathEdgeFinset (σ (q t)) then (D t).card else 0 := by
    intro e
    dsimp only [r, R_tail]
    have hpw_r :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ G.pathEdgeFinset (σ (q t)) then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_r]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  have hbr_le_load : ∀ e : Sym2 V, b e + r e ≤ G.edgeLoad σ e := by
    intro e
    have hdisj_br : Disjoint (B_stay e) (R_tail e) := by
      rw [disjoint_union_left]
      refine ⟨?_, ?_⟩
      · exact disjoint_sdiff_self_left.mono (filter_subset _ _) (hR_sub_S e)
      · rw [Finset.disjoint_left]
        intro p hp_bl hp_rt
        rcases (mem_filter.mp hp_bl).2 with ⟨t₁, ht₁, hp₁, he_lead⟩
        rcases mem_biUnion.mp hp_rt with ⟨t₂, ht₂_r, hp_ite⟩
        have ht₂ : t₂ < K := mem_range.mp ht₂_r
        by_cases he_qt : e ∈ G.pathEdgeFinset (σ (q t₂))
        · simp only [he_qt, ↓reduceIte] at hp_ite
          have hteq : t₁ = t₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hD_disj ht₁ ht₂ hne) hp₁ hp_ite
          subst hteq
          exact Finset.disjoint_left.mp (hlead_disj t₁ ht₁ p hp₁) he_lead he_qt
        · simp [he_qt] at hp_ite
    have hsub_load :
        B_stay e ∪ R_tail e ⊆ univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_bs | hp_rt
      · rcases mem_union.mp hp_bs with hp_out | hp_bl
        · exact (mem_filter.mp hp_out).2
        · rcases (mem_filter.mp hp_bl).2 with ⟨t, ht, hp_D, he_lead⟩
          exact hlead_sub t ht p hp_D he_lead
      · rcases mem_biUnion.mp hp_rt with ⟨t, ht_r, hp_ite⟩
        have ht : t < K := mem_range.mp ht_r
        by_cases he_qt : e ∈ G.pathEdgeFinset (σ (q t))
        · simp only [he_qt, ↓reduceIte] at hp_ite
          exact hsuf_sub t ht p hp_ite he_qt
        · simp [he_qt] at hp_ite
    dsimp only [b, r]
    rw [← card_union_of_disjoint hdisj_br]
    exact card_le_card hsub_load
  have hload_σ'_le : ∀ e : Sym2 V, G.edgeLoad σ' e ≤ b e + s e := by
    intro e
    have hsub' :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆
          B_stay e ∪ S_chain e := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (σ' p) := (mem_filter.mp hp).2
      dsimp only [σ'] at hep
      by_cases hpS : p ∈ S_all
      · rcases mem_biUnion.mp hpS with ⟨t, ht_r, hp_D⟩
        have ht : t < K := mem_range.mp ht_r
        rw [G.descendantTourChainAbsorbProfile_apply_mem σ W_pre W_mid P_suf K q Q_conn D
          hdst P_lead hD_disj ht hp_D] at hep
        rcases G.mem_pathEdgeFinset_descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t
            (hdst t ht p hp_D) (P_lead t ht p hp_D) hep with
          hL | (hC | (hPre | (hMid | hSuf)))
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hpS, ⟨t, ht, hp_D, hL⟩⟩))
        · have he_bc : e ∈ B_chain_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_left _ hC))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bc, hp_D]⟩)
        · have he_bc : e ∈ B_chain_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_right _ hPre))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bc, hp_D]⟩)
        · have he_bc : e ∈ B_chain_edges t :=
            mem_union_left _ (mem_union_right _ hMid)
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bc, hp_D]⟩)
        · have he_bc : e ∈ B_chain_edges t := mem_union_right _ hSuf
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bc, hp_D]⟩)
      · have hnotD : ∀ t < K, p ∉ D t := fun t ht hpD ↦
          hpS (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hpD⟩)
        rw [G.descendantTourChainAbsorbProfile_apply_not_mem σ W_pre W_mid P_suf K q Q_conn D
          hdst P_lead hnotD] at hep
        exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hpS⟩, hep⟩))
    exact (card_le_card hsub').trans (card_union_le _ _)
  have hH_succ_ge_one : 0 ≤ harmonicSum (M + 1) - 1 := by
    have h1 := harmonicSum_pos_of_pos (Nat.succ_pos M)
    linarith
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e) ≤
          ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ) +
            (harmonicSum (M + 1) - 1) *
              (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
            harmonicSum M *
              (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
            ∑ h ∈ range K,
              harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
    intro e _
    have hMid_nn :
        0 ≤ (harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg hH_succ_ge_one; split_ifs <;> positivity
    have hPre_nn :
        0 ≤ harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg (harmonicSum_nonneg M); split_ifs <;> positivity
    have hQ_nn :
        0 ≤ ∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) *
            (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    by_cases hps : e ∈ P_suf.edges.toFinset
    · have hpos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem (hPsuf_i hps)
      have h1 := harmonicSum_core_ineq_of_le
        (hload_σ'_le e) (hs_le_M e) (hr_le_M e) (hbr_le_load e) hpos
      simp only [hps, ↓reduceIte]
      linarith
    · by_cases hwm : e ∈ W_mid.edges.toFinset
      · have hi_out : i ∈ B_out e :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hWmid_i hwm⟩
        have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
        have h1 := harmonicSum_mid_ineq_of_le
          (hload_σ'_le e) hb_pos (hs_le_M e) (hbr_le_load e)
        simp only [hps, hwm, ↓reduceIte, zero_sub, neg_div, mul_one]
        linarith
      · by_cases hwp : e ∈ W_pre.edges.toFinset
        · have h1 := harmonicSum_noncore_ineq_of_le (hload_σ'_le e) (hbr_le_load e)
          have h2 : harmonicSum (s e) ≤ harmonicSum M := harmonicSum_mono (hs_le_M e)
          simp only [hps, hwp, ↓reduceIte, zero_sub, neg_div, mul_one]
          linarith
        · have h1 := harmonicSum_noncore_ineq_of_le (hload_σ'_le e) (hbr_le_load e)
          have hHs_le :
              harmonicSum (s e) ≤
                ∑ h ∈ range K,
                  harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
            by_cases hs0 : s e = 0
            · rw [hs0, show harmonicSum 0 = 0 from rfl]; exact hQ_nn
            · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hs0)
              have hex_h : ∃ h < K, e ∈ (Q_conn h).edges.toFinset := by
                rcases mem_biUnion.mp hp₀ with ⟨t, ht_r, hpt⟩
                have ht : t < K := mem_range.mp ht_r
                by_cases hec : e ∈ B_chain_edges t
                · dsimp only [B_chain_edges] at hec
                  rcases mem_union.mp hec with he123 | heSuf
                  · rcases mem_union.mp he123 with he12 | heMid
                    · rcases mem_union.mp he12 with heC | hePre
                      · obtain ⟨h, hlt, hm⟩ :=
                          mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp heC)
                        exact ⟨h, by omega, List.mem_toFinset.mpr hm⟩
                      · exact absurd hePre hwp
                    · exact absurd heMid hwm
                  · exact absurd heSuf hps
                · simp [hec] at hpt
              let h₀ := Nat.find hex_h
              have hh₀_lt : h₀ < K := (Nat.find_spec hex_h).1
              have hh₀_mem : e ∈ (Q_conn h₀).edges.toFinset := (Nat.find_spec hex_h).2
              have hs_sub_ico : S_chain e ⊆ (Ico h₀ K).biUnion D := by
                intro p hp
                rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
                have ht : t < K := mem_range.mp ht_r
                by_cases hec : e ∈ B_chain_edges t
                · simp only [hec, ↓reduceIte] at hpt
                  dsimp only [B_chain_edges] at hec
                  rcases mem_union.mp hec with he123 | heSuf
                  · rcases mem_union.mp he123 with he12 | heMid
                    · rcases mem_union.mp he12 with heC | hePre
                      · obtain ⟨h, hlt, hm⟩ :=
                          mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp heC)
                        have hh_ge : h₀ ≤ h :=
                          Nat.find_min' hex_h ⟨by omega, List.mem_toFinset.mpr hm⟩
                        exact mem_biUnion.mpr ⟨t, mem_Ico.mpr ⟨by omega, ht⟩, hpt⟩
                      · exact absurd hePre hwp
                    · exact absurd heMid hwm
                  · exact absurd heSuf hps
                · simp [hec] at hpt
              have hpw_ico : (↑(Ico h₀ K) : Set ℕ).PairwiseDisjoint D := by
                intro t₁ ht₁ t₂ ht₂ hne
                exact hD_disj (mem_Ico.mp (mem_coe.mp ht₁)).2 (mem_Ico.mp (mem_coe.mp ht₂)).2 hne
              have hs_le_ico : s e ≤ ∑ t ∈ Ico h₀ K, (D t).card :=
                (card_le_card hs_sub_ico).trans_eq (card_biUnion hpw_ico)
              have hterm_le :
                  harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) ≤
                    ∑ h ∈ range K,
                      harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                        (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
                have hval_h₀ :
                    harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) =
                      harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) *
                        (if e ∈ (Q_conn h₀).edges.toFinset then (1 : ℝ) else 0) := by
                  simp [hh₀_mem]
                rw [hval_h₀]
                exact single_le_sum
                  (f := fun h ↦ harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))
                  (fun h _ ↦ by
                    apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity)
                  (mem_range.mpr hh₀_lt)
              exact (harmonicSum_mono hs_le_ico).trans hterm_le
          simp only [hps, ↓reduceIte, zero_sub, neg_div]
          linarith
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  rw [hpot_diff]
  have hsum_le :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e))) ≤
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              (harmonicSum (M + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
              harmonicSum M *
                (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
              ∑ h ∈ range K,
                harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0)) := by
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
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_dba W)]
  have hps_eq :
      (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ P_suf.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_dba P_suf)]
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) := by
    dsimp only [M]; push_cast; rfl
  have hpart_ps :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
            (G.edgeLoad σ e : ℝ))) =
        ∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [← sum_mul, ← hM_cast, hps_eq, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_r :
      (∑ e ∈ G.graph.edgeFinset, G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) =
        ∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t) := by
    have hr_cast :
        ∀ e : Sym2 V,
          (r e : ℝ) =
            ∑ t ∈ range K,
              if e ∈ G.pathEdgeFinset (σ (q t)) then ((D t).card : ℝ) else 0 := by
      intro e
      rw [hr_eq_sum e, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hplayer_eq, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    rw [hr_cast e, div_eq_mul_inv, sum_mul, mul_sum]
    apply sum_congr rfl; intro t _; split_ifs <;> ring
  have hpart_mid :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0))) =
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
    rw [hwalk_eq W_mid, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_pre :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0))) =
        harmonicSum M * G.walkEdgeCost W_pre := by
    rw [hwalk_eq W_pre, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_Q :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K,
              harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro h _
    rw [hwalk_eq (Q_conn h), mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hexpand :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              (harmonicSum (M + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
              harmonicSum M *
                (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
              ∑ h ∈ range K,
                harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) =
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ))) -
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) +
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              ((harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0))) +
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0))) +
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (∑ h ∈ range K,
                harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro e _; ring
  have hcore_diff :
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
        (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) =
      ∑ t ∈ range K,
        ((D t).card : ℝ) *
          ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
            G.playerCost σ (q t)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro t _; ring
  rw [hexpand, hpart_ps, hpart_r, hpart_mid, hpart_pre, hpart_Q, hcore_diff] at hsum_le
  linarith

omit [Fintype Player] [DecidableEq Player] in
/-- **Multiplicity-Weighted Harmonic Connector-Sharing Inequality**:
When each slot `t < K` carries a nonempty visitor group `D t` (`1 ≤ |D t|`) of total size
`M = ∑_{t < K} |D t|`, every subset `F ⊆ range K` of active connectors satisfies
`∑_{h ∈ F} H_{∑_{t ∈ [h, K)} |D t|} ≤ M · (H_{|F|})^2`. -/
theorem sum_harmonicSum_descendant_tail_le_mul_sq
    (K : ℕ) (D : ℕ → Finset Player)
    (hD_pos : ∀ t < K, 1 ≤ (D t).card)
    (F : Finset ℕ) (hF : F ⊆ range K) :
    (∑ h ∈ F, harmonicSum (∑ t ∈ Ico h K, (D t).card)) ≤
      ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * (harmonicSum F.card) ^ 2 := by
  let M : ℕ := ∑ t ∈ range K, (D t).card
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have h0 : harmonicSum 0 = 0 := rfl
    simp [h0]
  · have hFc_pos : 1 ≤ F.card := card_pos.mpr hne
    have hFc_le_K : F.card ≤ K := (card_le_card hF).trans_eq (card_range K)
    have hK_le_M : K ≤ M := by
      calc K = ∑ _t ∈ range K, 1 := by simp
        _ ≤ ∑ t ∈ range K, (D t).card := sum_le_sum fun t ht ↦ hD_pos t (mem_range.mp ht)
    have hFc_le_M : F.card ≤ M := hFc_le_K.trans hK_le_M
    have hM_pos : 1 ≤ M := hFc_pos.trans hFc_le_M
    have h1 :
        (∑ h ∈ F, harmonicSum (∑ t ∈ Ico h K, (D t).card)) ≤
          (F.card : ℝ) * harmonicSum M := by
      calc (∑ h ∈ F, harmonicSum (∑ t ∈ Ico h K, (D t).card))
          ≤ ∑ _h ∈ F, harmonicSum M := by
            refine sum_le_sum fun h _ ↦ harmonicSum_mono ?_
            exact sum_le_sum_of_subset_of_nonneg
              (fun t ht ↦ mem_range.mpr (mem_Ico.mp ht).2)
              (fun _ _ _ ↦ Nat.zero_le _)
        _ = (F.card : ℝ) * harmonicSum M := by rw [sum_const, nsmul_eq_mul]
    have hant := harmonicSum_div_antitone hFc_pos hFc_le_M
    have hFc_r : (0 : ℝ) < (F.card : ℝ) := by positivity
    have hM_r : (0 : ℝ) < (M : ℝ) := by positivity
    have h2 : (F.card : ℝ) * harmonicSum M ≤ (M : ℝ) * harmonicSum F.card := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hant (le_of_lt hM_r)) (le_of_lt hFc_r)
      field_simp [ne_of_gt hM_r, ne_of_gt hFc_r] at hmul
      linarith
    have hH1 : 1 ≤ harmonicSum F.card := harmonicSum_pos_of_pos (by omega)
    have hH_sq : harmonicSum F.card ≤ (harmonicSum F.card) ^ 2 := by nlinarith
    have h3 : (M : ℝ) * harmonicSum F.card ≤ (M : ℝ) * (harmonicSum F.card) ^ 2 :=
      mul_le_mul_of_nonneg_left hH_sq (by positivity)
    change _ ≤ (M : ℝ) * (harmonicSum F.card) ^ 2
    linarith

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
private lemma descendantBall_connector_cost_le
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    {α j₁ K : ℕ} (hjK : j₁ + K ≤ m)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (D : ℕ → Finset Player)
    (hD_pos : ∀ t < K, 1 ≤ (D t).card)
    (w_conn : ℕ → ℝ)
    (hw_nn : ∀ h < K, 0 ≤ w_conn h)
    (hw_le : ∀ h < K, w_conn h ≤ c_step (j₁ + h)) :
    (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) ≤
      ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let M : ℕ := ∑ t ∈ range K, (D t).card
  let F_act := (range K).filter fun h ↦ j₁ + h ∈ Ref
  have hconn_filt :
      (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) ≤
        ∑ h ∈ F_act, harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h) := by
    have hsplit :
        (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) =
          ∑ h ∈ range K,
            if j₁ + h ∈ Ref then harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h
            else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < K := mem_range.mp hh
      by_cases href : j₁ + h ∈ Ref
      · simp [href]
      · simp only [href, ↓reduceIte]
        have hlt_m : j₁ + h < m := by omega
        have hnot_pos : ¬ (0 < c_step (j₁ + h)) := fun hp ↦
          href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
        have hc0 : c_step (j₁ + h) = 0 :=
          le_antisymm (le_of_not_gt hnot_pos) (hc_nn (j₁ + h) hlt_m)
        have hw0 : w_conn h = 0 :=
          le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt)
        rw [hw0, mul_zero]
    rw [hsplit, ← sum_filter]
    refine sum_le_sum fun h hh ↦ ?_
    have hlt : h < K := mem_range.mp (mem_of_mem_filter _ hh)
    exact mul_le_mul_of_nonneg_left (hw_le h hlt) (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (j₁ + h) ∈ range (α - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hlt : h < K := mem_range.mp hrK
    have hico : j₁ + h ∈ Ico j₁ (j₁ + K) := mem_Ico.mpr ⟨by omega, by omega⟩
    have hcls2 : cls (j₁ + h) + 2 ≤ α := hval.2.1 (j₁ + h) (mem_inter.mpr ⟨hico, href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h))] at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (j₁ + x) = β),
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h)) ≤
        (M : ℝ) *
          (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (j₁ + x) = β
    have h1 :
        (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h)) ≤
          (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card)) * (256 : ℝ) ^ (β + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp hFact with ⟨_, href⟩
      rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
      have hone_c : 1 ≤ c_step (j₁ + h) := hc_one (j₁ + h) (mem_range.mp hrm) hpos_c
      have hlt_256 := (dyadicClass256_spec hone_c).2
      change c_step (j₁ + h) < (256 : ℝ) ^ (cls (j₁ + h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFβ_sub : F_β ⊆ range K := (filter_subset _ _).trans (filter_subset _ _)
    have h2 := sum_harmonicSum_descendant_tail_le_mul_sq K D hD_pos F_β hFβ_sub
    change (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card)) ≤
      (M : ℝ) * (harmonicSum F_β.card) ^ 2 at h2
    have hcard_le :
        F_β.card ≤ (((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have himg_sub :
          F_β.image (fun x ↦ j₁ + x) ⊆
            ((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hrK, href⟩
        have hlt := mem_range.mp hrK
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩, hcls_eq⟩
      have hinj_add : Set.InjOn (fun x ↦ j₁ + x) ↑F_β := by
        intro x₁ _ x₂ _ h; dsimp only at h; omega
      rw [← card_image_of_injOn hinj_add]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_β.card) ^ 2 ≤
          (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_β.card) (harmonicSum_mono hcard_le)
    have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := pow_nonneg (by norm_num) _
    have hMr_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hMr_nn)) hpow_β
    exact h1.trans (by linarith)
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud_half (Nat.cast_nonneg M)))

/-- **Base-Frozen Descendant-Closed Full-Ball Dichotomy Theorem**:
At any base-frozen local minimum `σ_fr` (`IsBaseFrozenLocalMin E_base (a (j₁ % n)) σ_fr`) where
activator `i = a (j₁ % n)` is the sole user of a class-`α` mid-segment `W_mid` (`e ∉ E_base`,
`256^α ≤ walkEdgeCost W_mid`, `walkEdgeCost W_pre ≤ 2 · walkEdgeCost W_mid`) and `[j₁, j₁ + K]`
(`25 ≤ K < n`) is a valid class-`α` harmonic range:
**either** activator `i` solo-abandons `W_mid` back into `E_base` (dropping `W_mid` to load `0`
with strict potential decrease), **or** for *every* pairwise-disjoint nonempty visitor family
`(D, P_lead)` (`M = ∑_{t < K} |D t| ≥ K ≥ 25`, `i ∉ D t`) factoring `σ_fr (q t)`, simultaneous
descendant-closed absorption `descendantTourChainAbsorbProfile` keeps all paths in
`E_base ∪ pathEdgeFinset (σ_fr i)`, drops every `(range K).biUnion D`-exclusive abandoned suffix
edge to load `0`, and strictly decreases Rosenthal's potential by more than
`(1 / 2) * M * walkEdgeCost W_mid`. -/
theorem baseFrozen_descendantBall_abandon_or_absorb
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V))
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player →
      a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ K : ℕ} (hα : 2 ≤ α) (hK25 : 25 ≤ K) (hK_lt : K < Fintype.card Player)
    (hjK : j₁ + K ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (σ_fr : G.Profile)
    (hother_base : ∀ p : Player, p ≠ a (j₁ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base)
    (hmin_fr : G.IsBaseFrozenLocalMin E_base (a (j₁ % Fintype.card Player)) σ_fr)
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_fr : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (a (j₁ % Fintype.card Player))))
    (hWmid_fr : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (a (j₁ % Fintype.card Player))))
    (hPsuf_fr : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (a (j₁ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hWmid_not_base : ∀ e ∈ W_mid.edges.toFinset, e ∉ E_base)
    (hload1_fr : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ_fr e = 1)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr) ∨
    (∀ (D : ℕ → Finset Player)
      (P_lead : ∀ t < K, ∀ p ∈ D t,
        G.graph.Walk (G.src p) (G.src (a (((j₁ + t) + 1) % Fintype.card Player)))),
      (∀ t < K, 1 ≤ (D t).card) →
      (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) →
      (∀ t < K, a (j₁ % Fintype.card Player) ∉ D t) →
      (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (P_lead t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p)) →
      (∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
        G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player))) ⊆
          G.pathEdgeFinset (σ_fr p)) →
      (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        Disjoint (P_lead t ht p hp).edges.toFinset
          (G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player))))) →
      ∃ τ_abs : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_fr (a (j₁ % Fintype.card Player)))) ∧
        (∀ e : Sym2 V,
          (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
          (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
            e ∉ (P_lead t ht p hp).edges.toFinset) →
          (∀ h < K, e ∉ (Q_step (j₁ + h)).edges.toFinset) →
          e ∉ W_pre.edges.toFinset →
          e ∉ W_mid.edges.toFinset →
          e ∉ P_suf.edges.toFinset →
          G.edgeLoad τ_abs e = 0) ∧
        G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr <
          -(1 / 2 : ℝ) * ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * G.walkEdgeCost W_mid) := by
  let n := Fintype.card Player
  have hcard : 0 < n := by omega
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let i : Player := a (j₁ % n)
  let q : ℕ → Player := fun t ↦ a (((j₁ + t) + 1) % n)
  have hmod_inj :
      ∀ ⦃x y : ℕ⦄, x ≤ K → y ≤ K →
        a ((j₁ + x) % n) = a ((j₁ + y) % n) → x = y := by
    intro x y hx hy heq
    have hmod_eq : (j₁ + x) % n = (j₁ + y) % n :=
      hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hxn : x < n := lt_of_le_of_lt hx hK_lt
    have hyn : y < n := lt_of_le_of_lt hy hK_lt
    have hdx := (Nat.div_add_mod (j₁ + x) n).symm
    have hdy := (Nat.div_add_mod (j₁ + y) n).symm
    rw [hmod_eq] at hdx
    rcases lt_trichotomy ((j₁ + x) / n) ((j₁ + y) / n) with hlt | heq_q | hgt
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm; omega
    · rw [heq_q] at hdx; omega
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm; omega
  have hq_ne_i : ∀ t < K, q t ≠ i := by
    intro t ht heq
    dsimp only [q, i] at heq
    rw [Nat.add_assoc, show j₁ % n = (j₁ + 0) % n by simp] at heq
    have h1 := hmod_inj (by omega : t + 1 ≤ K) (by omega : 0 ≤ K) heq
    omega
  let q₀ : Player := a ((j₁ + 1) % n)
  have hq0_eq : q 0 = q₀ := by
    change a (((j₁ + 0) + 1) % n) = a ((j₁ + 1) % n)
    rw [Nat.add_zero]
  have hq₀_ne_i : q₀ ≠ i := by
    rw [← hq0_eq]; exact hq_ne_i 0 (by omega)
  have hdst_q₀ : G.dst q₀ = G.dst i := (hmulticast q₀).trans (hmulticast i).symm
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    ((Q_step j₁).append (G.castDstWalk hdst_q₀ (σ_fr q₀).1)).toPath
  let τ_ab : G.Profile := Function.update σ_fr i p_ab
  have hτ_ab_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he; rw [Function.update_self] at he
      have hs := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hs
      rcases hs with hQ | hq₀
      · exact hQ_base j₁ (by omega) e hQ
      · exact hother_base q₀ hq₀_ne_i e ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
    · dsimp only [τ_ab] at he; rw [Function.update_of_ne hpi] at he
      exact hother_base p hpi e he
  by_cases hab_imp : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · left
    refine ⟨τ_ab, hτ_ab_base, ?_, hab_imp⟩
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    exact hWmid_not_base e he (hτ_ab_base p e hep)
  · right
    push Not at hab_imp
    have hpc_i_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hpc_ab_le :
        G.playerCost τ_ab i ≤ G.walkEdgeCost (Q_step j₁) + G.playerCost σ_fr q₀ := by
      have hsub_ab :
          G.pathEdgeFinset (τ_ab i) ⊆
            (Q_step j₁).edges.toFinset ∪ G.pathEdgeFinset (σ_fr q₀) := by
        dsimp only [τ_ab]; rw [Function.update_self]
        intro e he
        have hs := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hs
        rcases hs with hQ | hq₀
        · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
        · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
      have hpoint_ab :
          ∀ e ∈ G.pathEdgeFinset (τ_ab i),
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
              (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0) := by
        intro e he
        have hl_ab_pos : 1 ≤ G.edgeLoad τ_ab e :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, he⟩⟩
        by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q₀)
        · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := by
            unfold ShapleyNetworkGame.edgeLoad
            refine card_le_card fun p hp ↦ ?_
            have hep := (mem_filter.mp hp).2
            rw [mem_filter]
            refine ⟨mem_univ p, ?_⟩
            by_cases hpi : p = i
            · rwa [hpi]
            · dsimp only [τ_ab]; rwa [Function.update_of_ne hpi]
          have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
            Nat.cast_pos.mpr (card_pos.mpr ⟨q₀, mem_filter.mpr ⟨mem_univ q₀, heq₀⟩⟩)
          have hdiv_le :
              G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
            div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos (by exact_mod_cast hl_ge)
          have hQ_nn : 0 ≤ (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) := by
            split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
          simp only [heq₀, ↓reduceIte]
          linarith
        · have heQ : e ∈ (Q_step j₁).edges.toFinset :=
            (mem_union.mp (hsub_ab he)).resolve_right heq₀
          have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
            have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
            calc G.cost e / (G.edgeLoad τ_ab e : ℝ)
                ≤ G.cost e / 1 :=
                  div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
              _ = G.cost e := div_one _
          simp only [heQ, heq₀, ↓reduceIte, add_zero]
          exact hdiv1
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.pathEdgeFinset (τ_ab i),
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl])
        _ = G.walkEdgeCost (Q_step j₁) +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q₀), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr]
              intro e he
              exact G.graph.mem_edgeFinset.mpr
                (Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp he))
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q₀))]
    have hQj₁_le : G.walkEdgeCost (Q_step j₁) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
      have hj₁_lt_m : j₁ < m := by omega
      have h1 := hQ_cost j₁ hj₁_lt_m
      by_cases hpos_j₁ : 0 < c_step j₁
      · have href_j₁ : j₁ ∈ Ico j₁ (j₁ + K) ∩ Ref :=
          mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩,
            mem_filter.mpr ⟨mem_range.mpr hj₁_lt_m, hpos_j₁⟩⟩
        have hcls_j₁ : cls j₁ + 2 ≤ α := hval.2.1 j₁ href_j₁
        have hone_j₁ : 1 ≤ c_step j₁ := hc_one j₁ hj₁_lt_m hpos_j₁
        have hlt_pow : c_step j₁ < (256 : ℝ) ^ (cls j₁ + 1) := (dyadicClass256_spec hone_j₁).2
        have hpow_le : (256 : ℝ) ^ (cls j₁ + 1) ≤ (256 : ℝ) ^ (α - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          have hα1 : α = (α - 1) + 1 := by omega
          conv_rhs => rw [hα1, pow_succ]
          ring
        linarith
      · have hc0 : c_step j₁ ≤ 0 := le_of_not_gt hpos_j₁
        have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
        linarith
    have hhom_qt :
        ∀ t ∈ range K,
          G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
      intro t ht
      have ht_lt : t < K := mem_range.mp ht
      have hval_t : IsValidHarmonicRange Ref cls α (j₁ + 1) ((j₁ + 1) + t) :=
        isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ t) (by omega) hval
      have hne_fr : ∀ x ≤ ((j₁ + 1) + t) - (j₁ + 1), a (((j₁ + 1) + x) % n) ≠ i := by
        intro x hx
        have hxK : x < K := by omega
        have heq_qx : a (((j₁ + 1) + x) % n) = q x := by
          dsimp only [q]; congr 2; omega
        rw [heq_qx]
        exact hq_ne_i x hxK
      have habs_t :=
        G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le hmulticast hcard hmin_fr
          a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₁ + 1) (j_R := (j₁ + 1) + t) (by omega) (by omega) hne_fr hval_t
      have hq_t_eq : a (((j₁ + 1) + t) % n) = q t := by
        dsimp only [q]; congr 2; omega
      change |G.playerCost σ_fr q₀ - G.playerCost σ_fr (a (((j₁ + 1) + t) % n))| ≤
        (256 : ℝ) ^ α / 32 at habs_t
      rw [hq_t_eq] at habs_t
      linarith [(abs_le.mp habs_t).2]
    let Q_conn : ∀ h : ℕ,
        G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h)
      | 0 => (Q_step j₁).reverse
      | h' + 1 => (Q_step (j₁ + (h' + 1))).reverse
    have hQ_conn_edges :
        ∀ h < K, (Q_conn h).edges.toFinset = (Q_step (j₁ + h)).edges.toFinset := by
      intro h _
      have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y),
          P.reverse.edges.toFinset = P.edges.toFinset := by
        intro x y P; ext e; simp [Walk.edges_reverse]
      cases h with
      | zero => exact hrev_fs (Q_step j₁)
      | succ h' => exact hrev_fs (Q_step (j₁ + (h' + 1)))
    have hQ_conn_cost :
        ∀ h < K, G.walkEdgeCost (Q_conn h) = G.walkEdgeCost (Q_step (j₁ + h)) := by
      intro h hh; unfold walkEdgeCost; rw [hQ_conn_edges h hh]
    have hQ_conn_base :
        ∀ h < K, ∀ e ∈ (Q_conn h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hmem : e ∈ (Q_step (j₁ + h)).edges :=
        List.mem_toFinset.mp ((hQ_conn_edges h hh) ▸ List.mem_toFinset.mpr he)
      exact Or.inr (hQ_base (j₁ + h) (by omega) e hmem)
    intro D P_lead hD_pos hD_disj hi_not_D hlead_sub hsuf_sub hlead_disj
    let M : ℕ := ∑ t ∈ range K, (D t).card
    have hK_le_M : K ≤ M := by
      calc K = ∑ _t ∈ range K, 1 := by simp
        _ ≤ ∑ t ∈ range K, (D t).card := sum_le_sum fun t ht ↦ hD_pos t (mem_range.mp ht)
    have hM25 : 25 ≤ M := hK25.trans hK_le_M
    have hdst_D : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i :=
      fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
    let τ_abs :=
      G.descendantTourChainAbsorbProfile σ_fr W_pre W_mid P_suf K q Q_conn D hdst_D P_lead
    have hconf_abs : G.EoptConfined E_base σ_fr τ_abs :=
      G.eoptConfined_descendantTourChainAbsorbProfile E_base σ_fr W_pre W_mid P_suf K q Q_conn
        D hdst_D P_lead hWpre_fr hWmid_fr hPsuf_fr hlead_sub hQ_conn_base
    have hτ_abs_supp :
        ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_fr i) := by
      intro p e he
      rcases hconf_abs p e he with ⟨q', hq'⟩ | hbase_e
      · by_cases hq'i : q' = i
        · subst hq'i; exact Or.inr hq'
        · exact Or.inl (hother_base q' hq'i e hq')
      · exact Or.inl hbase_e
    have hτ_abs_zero :
        ∀ e : Sym2 V,
          (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
          (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
            e ∉ (P_lead t ht p hp).edges.toFinset) →
          (∀ h < K, e ∉ (Q_step (j₁ + h)).edges.toFinset) →
          e ∉ W_pre.edges.toFinset →
          e ∉ W_mid.edges.toFinset →
          e ∉ P_suf.edges.toFinset →
          G.edgeLoad τ_abs e = 0 := by
      intro e hexcl hnot_lead hnot_Qstep hnot_pre hnot_mid hnot_suf
      refine G.descendantTourChainAbsorb_edgeLoad_eq_zero σ_fr W_pre W_mid P_suf K q Q_conn
        D hdst_D P_lead hexcl hnot_lead ?_ hnot_pre hnot_mid hnot_suf
      intro h hh
      rw [hQ_conn_edges h hh]
      exact hnot_Qstep h hh
    have habs :=
      G.rosenthalPotential_descendantTourChainAbsorb_sub_le σ_fr W_pre W_mid P_suf K q Q_conn
        D hdst_D P_lead hD_disj hi_not_D hWmid_fr hPsuf_fr hlead_sub hsuf_sub hlead_disj
    have hconn_total :
        (∑ h ∈ range K,
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) ≤
          (M : ℝ) * ((256 : ℝ) ^ α / 32) :=
      descendantBall_connector_cost_le m c_step hc_nn hc_one hjK hval D hD_pos
        (fun h ↦ G.walkEdgeCost (Q_conn h))
        (fun h _ ↦ G.walkEdgeCost_nonneg _)
        (fun h hh ↦ (hQ_conn_cost h hh).le.trans (hQ_cost (j₁ + h) (by omega)))
    let S_pay : ℝ := ∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)
    have hpc_i_ge : G.walkEdgeCost W_mid + S_pay ≤ G.playerCost σ_fr i := by
      unfold ShapleyNetworkGame.playerCost
      have hunion_sub : W_mid.edges.toFinset ∪ P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) :=
        union_subset hWmid_fr hPsuf_fr
      have hle :=
        sum_le_sum_of_subset_of_nonneg
          (f := fun e ↦ G.cost e / (G.edgeLoad σ_fr e : ℝ))
          hunion_sub
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      rw [sum_union hdisj_mid_suf] at hle
      have hmid_eq :
          (∑ e ∈ W_mid.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) =
            G.walkEdgeCost W_mid := by
        unfold ShapleyNetworkGame.walkEdgeCost
        refine sum_congr rfl fun e he ↦ ?_
        rw [hload1_fr e he, Nat.cast_one, div_one]
      rwa [hmid_eq] at hle
    have hcore_le :
        (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) ≤
          (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
        Nat.cast_sum (range K) (fun t ↦ (D t).card)
      calc (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t)))
          ≤ ∑ t ∈ range K,
              ((D t).card : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            refine sum_le_sum fun t ht ↦ ?_
            exact mul_le_mul_of_nonneg_left (by linarith [hhom_qt t ht, hpc_i_ge])
              (Nat.cast_nonneg _)
        _ = (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            rw [← sum_mul, ← hM_cast]
    have hM_amort := arbitrary_k_ge_25_bridge_amortization hM25
    have hmid_pos : 0 < G.walkEdgeCost W_mid :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
    have hHM_nn : 0 ≤ harmonicSum M := harmonicSum_nonneg M
    have hpre_term :
        harmonicSum M * G.walkEdgeCost W_pre + (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid <
          (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
      have h1 : harmonicSum M * G.walkEdgeCost W_pre ≤
          harmonicSum M * (2 * G.walkEdgeCost W_mid) :=
        mul_le_mul_of_nonneg_left hpre_le hHM_nn
      have h2 :
          (2 * harmonicSum M + (harmonicSum (M + 1) - 1)) * G.walkEdgeCost W_mid <
            ((M : ℝ) * (21 / 50 : ℝ)) * G.walkEdgeCost W_mid :=
        mul_lt_mul_of_pos_right hM_amort hmid_pos
      linarith
    have hdrop_fr :
        G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr <
          -(1 / 2 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid := by
      have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hprod_pos : 0 < (M : ℝ) * G.walkEdgeCost W_mid := mul_pos hMr_pos hmid_pos
      have hpow_mul :
          (M : ℝ) * (256 : ℝ) ^ α ≤ (M : ℝ) * G.walkEdgeCost W_mid :=
        mul_le_mul_of_nonneg_left hmid_cls (le_of_lt hMr_pos)
      have hcomb :
          (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) +
            (M : ℝ) * ((256 : ℝ) ^ α / 32) +
            (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) =
          -(29 / 50 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) +
            (17 / 256 : ℝ) * ((M : ℝ) * (256 : ℝ) ^ α) := by ring
      have hrhs_eq :
          -(1 / 2 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid =
            -(1 / 2 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) := by ring
      change G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr ≤
        (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) +
          (∑ h ∈ range K,
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) +
          harmonicSum M * G.walkEdgeCost W_pre +
          (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid at habs
      linarith
    exact ⟨τ_abs, hτ_abs_supp, hτ_abs_zero, hdrop_fr⟩

/-- **Scheduled Post-Activation Descendant-Closed Abandon-or-Absorb Theorem**:
Starting from *any* post-activation profile `σ_act` (`∀ p ≠ i, pathEdgeFinset (σ_act p) ⊆ E_base`),
leak-free base-frozen homogenization (`exists_isBaseFrozenLocalMin_preserving_soleUser`) reaches a
homogenized profile `σ_fr` (`Φ(σ_fr) ≤ Φ(σ_act)`) preserving `σ_fr i = σ_act i` and load `1` on
`W_mid`, at which **either** `i` solo-abandons `W_mid` back into `E_base` (`Φ(τ_ab) < Φ(σ_act)`),
**or** every descendant-closed visitor family `(D, P_lead)` of `σ_fr` achieves strict potential drop
`Φ(τ_abs) - Φ(σ_act) < -(1 / 2) * M * walkEdgeCost W_mid` while deleting every
`(range K).biUnion D`-exclusive abandoned suffix edge immediately to load `0`. -/
theorem scheduled_descendantBall_abandon_or_absorb
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V))
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player →
      a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ K : ℕ} (hα : 2 ≤ α) (hK25 : 25 ≤ K) (hK_lt : K < Fintype.card Player)
    (hjK : j₁ + K ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (σ_act : G.Profile)
    (hact_base : ∀ p : Player, p ≠ a (j₁ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hWmid_not_base : ∀ e ∈ W_mid.edges.toFinset, e ∉ E_base)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ σ_fr : G.Profile,
      G.BaseConfinedExcept E_base (a (j₁ % Fintype.card Player)) σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base (a (j₁ % Fintype.card Player)) σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      ∀ (D : ℕ → Finset Player)
        (P_lead : ∀ t < K, ∀ p ∈ D t,
          G.graph.Walk (G.src p) (G.src (a (((j₁ + t) + 1) % Fintype.card Player)))),
        (∀ t < K, 1 ≤ (D t).card) →
        (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) →
        (∀ t < K, a (j₁ % Fintype.card Player) ∉ D t) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          (P_lead t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
          G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player))) ⊆
            G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          Disjoint (P_lead t ht p hp).edges.toFinset
            (G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player))))) →
        ∃ τ_abs : G.Profile,
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
            e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player)))) ∧
          (∀ e : Sym2 V,
            (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
            (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
              e ∉ (P_lead t ht p hp).edges.toFinset) →
            (∀ h < K, e ∉ (Q_step (j₁ + h)).edges.toFinset) →
            e ∉ W_pre.edges.toFinset →
            e ∉ W_mid.edges.toFinset →
            e ∉ P_suf.edges.toFinset →
            G.edgeLoad τ_abs e = 0) ∧
          G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
            -(1 / 2 : ℝ) * ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * G.walkEdgeCost W_mid) := by
  let i : Player := a (j₁ % Fintype.card Player)
  obtain ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_base
  have hload1_fr : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hWmid_i he) (hWmid_not_base e he)
  have hWpre_fr : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWpre_i
  have hWmid_fr : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWmid_i
  have hPsuf_fr : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hPsuf_i
  rcases G.baseFrozen_descendantBall_abandon_or_absorb hmulticast E_base a hinj Q_step hQ_base
      c_step hc_nn hc_one hQ_cost hα hK25 hK_lt hjK hval σ_fr hbc_fr.2 hmin_fr
      W_pre W_mid P_suf hWpre_fr hWmid_fr hPsuf_fr hdisj_mid_suf hWmid_not_base hload1_fr
      hmid_cls hpre_le with
    ⟨τ_ab, h_ab_base, h_ab_zero, h_ab_lt⟩ | hall_D
  · exact Or.inl ⟨τ_ab, h_ab_base, h_ab_zero, lt_of_lt_of_le h_ab_lt hpot_fr_le⟩
  · refine Or.inr ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, ?_⟩
    intro D P_lead hD_pos hD_disj hi_not_D hlead_sub hsuf_sub hlead_disj
    obtain ⟨τ_abs, hsupp, hzero, hdrop_fr⟩ :=
      hall_D D P_lead hD_pos hD_disj hi_not_D hlead_sub hsuf_sub hlead_disj
    refine ⟨τ_abs, ?_, hzero, by linarith⟩
    intro p e he
    rcases hsupp p e he with hbase | hfr_i
    · exact Or.inl hbase
    · rw [hbc_fr.1] at hfr_i
      exact Or.inr hfr_i

end DescendantClosedBallAbsorption

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
