import TruthMines.ShapleyNetworkDesignPoS.Defs
import TruthMines.UndirectedShapleyPoSAsymptotics.Homogenization

/-!
# General-Graph Critical Ear Suffix Transfer and Follower Cascade

Generalizes critical-move extraction (Freeman, Haney, and Panigrahi, *WINE* 2016 /
`arXiv:1610.06515`, Lemma 10) from quasi-bipartite graphs to *arbitrary* undirected Shapley network
design games with unrestricted Steiner–Steiner edges, and proves upward follower cascade at shared
branch vertices:

1. **Marginal-Price Path Formula (`playerCost_update_eq_sum_marginalPrice`)**: Expresses player `i`'s
   exact post-deviation Shapley payment along any simple path `p'` as `∑_{e ∈ p'} marginalPrice σ i e`,
   with cross-player comparison inequalities `marginalPrice_le_of_mem` and
   `marginalPrice_ge_of_notMem`.
2. **General-Graph Critical Ear Suffix Transfer (`improving_deviation_transfer_at_shared_vertex`)**:
   If player `j`'s path in `σ` passes through an active vertex `u` (`(σ j).1 = P_j1.append P_u`),
   player `i` (`G.dst i = G.dst j`) has a path `p'.1 = P_i1.append P_i2` strictly cheaper for `i`
   than `(P_i1.append P_u).toPath` (for example, when `(i, p')` minimizes the number of external
   edges outside `supp(σ) ∪ E(T★)` among all improving deviations and `u` is the last active vertex
   before the final external ear), then `(P_j1.append P_i2).toPath` is *strictly improving for
   player `j` itself* — extracting a single-ear improving move without quasi-bipartiteness.
3. **Upward Follower Cascade (`follower_cascade_at_shared_suffix`)**: Whenever two distinct players
   `a ≠ b` share a suffix `P_u` from `u` to a common destination and `a` makes a strictly improving
   suffix switch at `u` from `P_u` to `P_new`, `b` immediately acquires a strictly improving move
   onto `P_new` in `Function.update σ a p_a'`, explaining why upward re-routing empties `P_u \ P_new`
   rather than creating persistent upward branches.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. Marginal Edge Prices and Cross-Player Monotonicity -/

/-- Exact marginal payment player `i` incurs on edge `e` when deviating unilaterally from `σ`. -/
noncomputable def marginalPrice (σ : G.Profile) (i : Player) (e : Sym2 V) : ℝ :=
  if e ∈ G.pathEdgeFinset (σ i) then
    G.cost e / (G.edgeLoad σ e : ℝ)
  else
    G.cost e / ((G.edgeLoad σ e : ℝ) + 1)

lemma marginalPrice_nonneg (σ : G.Profile) (i : Player) (e : Sym2 V) :
    0 ≤ G.marginalPrice σ i e := by
  unfold marginalPrice
  split_ifs
  · exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
  · exact div_nonneg (G.cost_nonneg e) (by positivity)

lemma playerCost_eq_sum_marginalPrice (σ : G.Profile) (i : Player) :
    G.playerCost σ i = ∑ e ∈ G.pathEdgeFinset (σ i), G.marginalPrice σ i e := by
  unfold ShapleyNetworkGame.playerCost marginalPrice
  apply sum_congr rfl
  intro e he
  simp [he]

/-- Exact unilateral post-deviation payment identity in terms of `marginalPrice`. -/
theorem playerCost_update_eq_sum_marginalPrice
    (σ : G.Profile) (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)) :
    G.playerCost (Function.update σ i p') i =
      ∑ e ∈ G.pathEdgeFinset p', G.marginalPrice σ i e := by
  let σ' := Function.update σ i p'
  unfold ShapleyNetworkGame.playerCost marginalPrice
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  change (∑ e ∈ G.pathEdgeFinset (σ' i), G.cost e / (G.edgeLoad σ' e : ℝ)) = _
  rw [hσ'i]
  apply sum_congr rfl
  intro e hep'
  have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
  have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
  rw [G.edgeLoadOther_update σ i p' e, hσ'i] at h1
  by_cases hσ : e ∈ G.pathEdgeFinset (σ i)
  · simp only [hep', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
  · simp only [hep', hσ, ↓reduceIte, add_zero] at h1 h2 ⊢
    rw [h1, ← h2]
    push_cast
    rfl

lemma marginalPrice_le_of_mem {σ : G.Profile} (i : Player) {j : Player} {e : Sym2 V}
    (hej : e ∈ G.pathEdgeFinset (σ j)) :
    G.marginalPrice σ i e ≤ G.marginalPrice σ j e := by
  have hpos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
    Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem hej)
  unfold marginalPrice
  simp only [hej, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_left (G.cost_nonneg e) hpos (by linarith)

lemma marginalPrice_ge_of_notMem {σ : G.Profile} (i : Player) {j : Player} {e : Sym2 V}
    (hej : e ∉ G.pathEdgeFinset (σ j)) :
    G.marginalPrice σ j e ≤ G.marginalPrice σ i e := by
  unfold marginalPrice
  simp only [hej, ↓reduceIte]
  split_ifs with hi
  · have hpos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem hi)
    exact div_le_div_of_nonneg_left (G.cost_nonneg e) hpos (by linarith)
  · exact le_rfl

/-! ## 2. Trail Append Edge-Disjointness and Destination Casts -/

/-- Cast the destination endpoint of a walk while preserving its edge list identically. -/
def castDstWalk {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) : G.graph.Walk x z :=
  hyz ▸ w

lemma castDstWalk_edges {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    (G.castDstWalk hyz w).edges = w.edges := by
  subst hyz
  rfl

omit [Fintype V] in
private lemma disjoint_edges_of_nodup_append :
    ∀ (L₁ L₂ : List (Sym2 V)), (L₁ ++ L₂).Nodup → Disjoint L₁.toFinset L₂.toFinset
  | [], _, _ => by simp
  | e :: rest, L₂, hnodup => by
      rcases List.nodup_cons.mp hnodup with ⟨hnot, hrest⟩
      simp only [List.append_eq, List.mem_append] at hnot
      push Not at hnot
      rw [List.toFinset_cons, disjoint_insert_left]
      exact ⟨List.mem_toFinset.not.mpr hnot.2, disjoint_edges_of_nodup_append rest L₂ hrest⟩

omit [Fintype V] in
private lemma finset_sum_inter_add_diff (A B : Finset (Sym2 V)) (f : Sym2 V → ℝ) :
    (∑ e ∈ A ∩ B, f e) + (∑ e ∈ A \ B, f e) = ∑ e ∈ A, f e := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    disjoint_sdiff_self_right.mono_left inter_subset_right
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  rw [← sum_union hdisj, hunion]

omit [Fintype V] in
private lemma finset_sum_union_le (A B : Finset (Sym2 V)) (f : Sym2 V → ℝ)
    (hf : ∀ e, 0 ≤ f e) :
    (∑ e ∈ A ∪ B, f e) ≤ (∑ e ∈ A, f e) + ∑ e ∈ B, f e := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hunion : A ∪ (B \ A) = A ∪ B := union_sdiff_self_eq_union
  rw [← hunion, sum_union hdisj]
  have hle : (∑ e ∈ B \ A, f e) ≤ ∑ e ∈ B, f e :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ hf e)
  linarith

private lemma path_append_edgeFinset_split {a b c : V}
    (p : G.graph.Path a c) (w₁ : G.graph.Walk a b) (w₂ : G.graph.Walk b c)
    (hp : p.1 = w₁.append w₂) :
    G.pathEdgeFinset p = w₁.edges.toFinset ∪ w₂.edges.toFinset ∧
      Disjoint w₁.edges.toFinset w₂.edges.toFinset := by
  have heq_edges : p.1.edges = w₁.edges ++ w₂.edges := by
    rw [hp, Walk.edges_append]
  have hnodup : (w₁.edges ++ w₂.edges).Nodup := by
    rw [← heq_edges]
    exact p.2.isTrail.edges_nodup
  refine ⟨?_, disjoint_edges_of_nodup_append w₁.edges w₂.edges hnodup⟩
  unfold ShapleyNetworkGame.pathEdgeFinset
  rw [heq_edges, List.toFinset_append]

private lemma pathEdgeFinset_toPath_append_subset {a b c : V}
    (w₁ : G.graph.Walk a b) (w₂ : G.graph.Walk b c) :
    G.pathEdgeFinset (w₁.append w₂).toPath ⊆ w₁.edges.toFinset ∪ w₂.edges.toFinset := by
  intro e he
  have hsub := Walk.edges_toPath_subset_edges (w₁.append w₂)
    ((G.mem_pathEdgeFinset _ e).mp he)
  rw [Walk.edges_append, List.mem_append] at hsub
  rcases hsub with h1 | h2
  · exact mem_union_left _ (List.mem_toFinset.mpr h1)
  · exact mem_union_right _ (List.mem_toFinset.mpr h2)

/-! ## 3. General-Graph Critical Ear Suffix Transfer & Upward Follower Cascade -/

/-- **General-Graph Critical Ear Suffix Transfer Theorem**:
Suppose player `j`'s path in `σ` decomposes at vertex `u` as `P_j1.append P_u`, player `i`
(`G.dst i = G.dst j`) has a simple path `p'` decomposing at `u` as `P_i1.append P_i2`, and `p'` is
strictly cheaper for `i` than `(P_i1.append P_u).toPath`. Then `(P_j1.append P_i2).toPath` is a
*strictly improving unilateral deviation for player `j`* in `σ`. -/
theorem improving_deviation_transfer_at_shared_vertex
    (σ : G.Profile) {i j : Player} {u : V} (hdst : G.dst i = G.dst j)
    (P_i1 : G.graph.Walk (G.src i) u) (P_i2 : G.graph.Walk u (G.dst i))
    (p' : G.graph.Path (G.src i) (G.dst i)) (hp' : p'.1 = P_i1.append P_i2)
    (P_j1 : G.graph.Walk (G.src j) u) (P_u : G.graph.Walk u (G.dst j))
    (hσj : (σ j).1 = P_j1.append P_u)
    (hstrict :
      G.playerCost (Function.update σ i p') i <
        G.playerCost (Function.update σ i (P_i1.append (G.castDstWalk hdst.symm P_u)).toPath) i) :
    G.playerCost (Function.update σ j (P_j1.append (G.castDstWalk hdst P_i2)).toPath) j <
      G.playerCost σ j := by
  classical
  let E_i1 := P_i1.edges.toFinset
  let E_i2 := P_i2.edges.toFinset
  let E_j1 := P_j1.edges.toFinset
  let E_u := P_u.edges.toFinset
  obtain ⟨hp'_eq, hp'_disj⟩ := G.path_append_edgeFinset_split p' P_i1 P_i2 hp'
  obtain ⟨hσj_eq, hσj_disj⟩ := G.path_append_edgeFinset_split (σ j) P_j1 P_u hσj
  -- Extract `∑_{E_i2 \ E_u} π_i < ∑_{E_u \ E_i2} π_i` from `hstrict`.
  have hp'_cost :
      G.playerCost (Function.update σ i p') i =
        (∑ e ∈ E_i1, G.marginalPrice σ i e) + ∑ e ∈ E_i2, G.marginalPrice σ i e := by
    rw [G.playerCost_update_eq_sum_marginalPrice, hp'_eq, sum_union hp'_disj]
  have halt_sub :
      G.pathEdgeFinset (P_i1.append (G.castDstWalk hdst.symm P_u)).toPath ⊆ E_i1 ∪ E_u := by
    have h1 := G.pathEdgeFinset_toPath_append_subset P_i1 (G.castDstWalk hdst.symm P_u)
    rwa [G.castDstWalk_edges] at h1
  have halt_cost_le :
      G.playerCost (Function.update σ i (P_i1.append (G.castDstWalk hdst.symm P_u)).toPath) i ≤
        (∑ e ∈ E_i1, G.marginalPrice σ i e) + ∑ e ∈ E_u, G.marginalPrice σ i e := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset (P_i1.append (G.castDstWalk hdst.symm P_u)).toPath,
            G.marginalPrice σ i e)
        ≤ ∑ e ∈ E_i1 ∪ E_u, G.marginalPrice σ i e :=
          sum_le_sum_of_subset_of_nonneg halt_sub (fun e _ _ ↦ G.marginalPrice_nonneg σ i e)
      _ ≤ (∑ e ∈ E_i1, G.marginalPrice σ i e) + ∑ e ∈ E_u, G.marginalPrice σ i e :=
          finset_sum_union_le E_i1 E_u _ (fun e ↦ G.marginalPrice_nonneg σ i e)
  have hsuff_lt : (∑ e ∈ E_i2, G.marginalPrice σ i e) < ∑ e ∈ E_u, G.marginalPrice σ i e := by
    linarith
  have hsplit_i2 :
      (∑ e ∈ E_i2, G.marginalPrice σ i e) =
        (∑ e ∈ E_i2 ∩ E_u, G.marginalPrice σ i e) + ∑ e ∈ E_i2 \ E_u, G.marginalPrice σ i e := by
    rw [finset_sum_inter_add_diff E_i2 E_u]
  have hsplit_u :
      (∑ e ∈ E_u, G.marginalPrice σ i e) =
        (∑ e ∈ E_i2 ∩ E_u, G.marginalPrice σ i e) + ∑ e ∈ E_u \ E_i2, G.marginalPrice σ i e := by
    rw [inter_comm E_i2 E_u, finset_sum_inter_add_diff E_u E_i2]
  have hdiff_i_lt :
      (∑ e ∈ E_i2 \ E_u, G.marginalPrice σ i e) < ∑ e ∈ E_u \ E_i2, G.marginalPrice σ i e := by
    linarith
  -- Transfer the strict suffix inequality from player `i` to player `j`.
  let p_j_new := (P_j1.append (G.castDstWalk hdst P_i2)).toPath
  have hj_sub : G.pathEdgeFinset p_j_new ⊆
      (E_j1 ∪ (E_i2 ∩ E_u)) ∪ ((E_i2 \ E_u) \ E_j1) := by
    intro e he
    have h1 := G.pathEdgeFinset_toPath_append_subset P_j1 (G.castDstWalk hdst P_i2) he
    rw [G.castDstWalk_edges] at h1
    rcases mem_union.mp h1 with hj1 | hi2
    · exact mem_union_left _ (mem_union_left _ hj1)
    · by_cases hj1 : e ∈ E_j1
      · exact mem_union_left _ (mem_union_left _ hj1)
      · by_cases hu : e ∈ E_u
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hi2, hu⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi2, hu⟩, hj1⟩)
  have hj_new_le :
      G.playerCost (Function.update σ j p_j_new) j ≤
        (∑ e ∈ E_j1, G.marginalPrice σ j e) +
          (∑ e ∈ E_i2 ∩ E_u, G.marginalPrice σ j e) +
          ∑ e ∈ (E_i2 \ E_u) \ E_j1, G.marginalPrice σ j e := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset p_j_new, G.marginalPrice σ j e)
        ≤ ∑ e ∈ (E_j1 ∪ (E_i2 ∩ E_u)) ∪ ((E_i2 \ E_u) \ E_j1), G.marginalPrice σ j e :=
          sum_le_sum_of_subset_of_nonneg hj_sub (fun e _ _ ↦ G.marginalPrice_nonneg σ j e)
      _ ≤ (∑ e ∈ E_j1 ∪ (E_i2 ∩ E_u), G.marginalPrice σ j e) +
            ∑ e ∈ (E_i2 \ E_u) \ E_j1, G.marginalPrice σ j e :=
          finset_sum_union_le _ _ _ (fun e ↦ G.marginalPrice_nonneg σ j e)
      _ ≤ (∑ e ∈ E_j1, G.marginalPrice σ j e) +
            (∑ e ∈ E_i2 ∩ E_u, G.marginalPrice σ j e) +
            ∑ e ∈ (E_i2 \ E_u) \ E_j1, G.marginalPrice σ j e := by
          have hu2 := finset_sum_union_le E_j1 (E_i2 ∩ E_u) _
            (fun e ↦ G.marginalPrice_nonneg σ j e)
          linarith
  have hj_old_eq :
      G.playerCost σ j =
        (∑ e ∈ E_j1, G.marginalPrice σ j e) +
          (∑ e ∈ E_i2 ∩ E_u, G.marginalPrice σ j e) +
          ∑ e ∈ E_u \ E_i2, G.marginalPrice σ j e := by
    rw [G.playerCost_eq_sum_marginalPrice, hσj_eq, sum_union hσj_disj,
      ← finset_sum_inter_add_diff E_u E_i2, inter_comm E_u E_i2, add_assoc]
  have hadd_le :
      (∑ e ∈ (E_i2 \ E_u) \ E_j1, G.marginalPrice σ j e) ≤
        ∑ e ∈ E_i2 \ E_u, G.marginalPrice σ i e := by
    calc (∑ e ∈ (E_i2 \ E_u) \ E_j1, G.marginalPrice σ j e)
        ≤ ∑ e ∈ (E_i2 \ E_u) \ E_j1, G.marginalPrice σ i e := by
          apply sum_le_sum
          intro e he
          have hnot_j : e ∉ G.pathEdgeFinset (σ j) := by
            rw [hσj_eq, mem_union]
            push Not
            exact ⟨(mem_sdiff.mp he).2, (mem_sdiff.mp (mem_sdiff.mp he).1).2⟩
          exact G.marginalPrice_ge_of_notMem i hnot_j
      _ ≤ ∑ e ∈ E_i2 \ E_u, G.marginalPrice σ i e :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.marginalPrice_nonneg σ i e)
  have hdrop_ge :
      (∑ e ∈ E_u \ E_i2, G.marginalPrice σ i e) ≤
        ∑ e ∈ E_u \ E_i2, G.marginalPrice σ j e := by
    apply sum_le_sum
    intro e he
    have hmem_j : e ∈ G.pathEdgeFinset (σ j) := by
      rw [hσj_eq]
      exact mem_union_right _ (mem_sdiff.mp he).1
    exact G.marginalPrice_le_of_mem i hmem_j
  linarith

/-- **General-Graph Upward Follower Cascade Theorem**:
If two distinct players `a ≠ b` (`G.dst a = G.dst b`) share the same suffix `P_u` from `u` in `σ`,
and player `a` makes a strictly improving suffix replacement at `u` (`p_a'.1 = P_a1.append P_new`),
then in `σ' := Function.update σ a p_a'`, player `b` immediately has a strictly improving deviation
`(P_b1.append P_new).toPath`. -/
theorem follower_cascade_at_shared_suffix
    (σ : G.Profile) {a b : Player} (hab : a ≠ b) {u : V} (hdst : G.dst a = G.dst b)
    (P_a1 : G.graph.Walk (G.src a) u) (P_u : G.graph.Walk u (G.dst a))
    (hσa : (σ a).1 = P_a1.append P_u)
    (P_b1 : G.graph.Walk (G.src b) u)
    (hσb : (σ b).1 = P_b1.append (G.castDstWalk hdst P_u))
    (P_new : G.graph.Walk u (G.dst a))
    (p_a' : G.graph.Path (G.src a) (G.dst a)) (hp_a' : p_a'.1 = P_a1.append P_new)
    (himp_a : G.playerCost (Function.update σ a p_a') a < G.playerCost σ a) :
    let σ' := Function.update σ a p_a'
    G.playerCost (Function.update σ' b (P_b1.append (G.castDstWalk hdst P_new)).toPath) b <
      G.playerCost σ' b := by
  classical
  set σ' := Function.update σ a p_a'
  have hσ'a : σ' a = p_a' := Function.update_self a p_a' σ
  have hσ'b : σ' b = σ b := Function.update_of_ne hab.symm p_a' σ
  let E_a1 := P_a1.edges.toFinset
  let E_b1 := P_b1.edges.toFinset
  let E_u := P_u.edges.toFinset
  let E_new := P_new.edges.toFinset
  obtain ⟨hσa_eq, hσa_disj⟩ := G.path_append_edgeFinset_split (σ a) P_a1 P_u hσa
  obtain ⟨hpa'_eq, hpa'_disj⟩ := G.path_append_edgeFinset_split p_a' P_a1 P_new hp_a'
  obtain ⟨hσb_split, hσb_disj_raw⟩ :=
    G.path_append_edgeFinset_split (σ b) P_b1 (G.castDstWalk hdst P_u) hσb
  have hcast_u : (G.castDstWalk hdst P_u).edges.toFinset = E_u := by
    dsimp only [E_u]
    rw [G.castDstWalk_edges]
  have hσb_eq : G.pathEdgeFinset (σ b) = E_b1 ∪ E_u := hcast_u ▸ hσb_split
  have hσb_disj : Disjoint E_b1 E_u := hcast_u ▸ hσb_disj_raw
  -- Player `a`'s improvement cancels `E_a1` and `E_new ∩ E_u`:
  have ha_new_eq :
      G.playerCost σ' a =
        (∑ e ∈ E_a1, G.marginalPrice σ a e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ a e) +
          ∑ e ∈ E_new \ E_u, G.marginalPrice σ a e := by
    rw [G.playerCost_update_eq_sum_marginalPrice, hpa'_eq, sum_union hpa'_disj,
      ← finset_sum_inter_add_diff E_new E_u, add_assoc]
  have ha_old_eq :
      G.playerCost σ a =
        (∑ e ∈ E_a1, G.marginalPrice σ a e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ a e) +
          ∑ e ∈ E_u \ E_new, G.marginalPrice σ a e := by
    rw [G.playerCost_eq_sum_marginalPrice, hσa_eq, sum_union hσa_disj,
      ← finset_sum_inter_add_diff E_u E_new, inter_comm E_u E_new, add_assoc]
  have ha_diff_lt :
      (∑ e ∈ E_new \ E_u, G.marginalPrice σ a e) < ∑ e ∈ E_u \ E_new, G.marginalPrice σ a e := by
    linarith
  -- Compare `marginalPrice σ' b e` against `marginalPrice σ a e` on the changed suffix edges.
  let p_b' := (P_b1.append (G.castDstWalk hdst P_new)).toPath
  have hb_sub : G.pathEdgeFinset p_b' ⊆
      (E_b1 ∪ (E_new ∩ E_u)) ∪ ((E_new \ E_u) \ E_b1) := by
    intro e he
    have h1 := G.pathEdgeFinset_toPath_append_subset P_b1 (G.castDstWalk hdst P_new) he
    rw [G.castDstWalk_edges] at h1
    rcases mem_union.mp h1 with hb1 | hnew
    · exact mem_union_left _ (mem_union_left _ hb1)
    · by_cases hb1 : e ∈ E_b1
      · exact mem_union_left _ (mem_union_left _ hb1)
      · by_cases hu : e ∈ E_u
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hnew, hu⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hnew, hu⟩, hb1⟩)
  have hb_new_le :
      G.playerCost (Function.update σ' b p_b') b ≤
        (∑ e ∈ E_b1, G.marginalPrice σ' b e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ' b e) +
          ∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset p_b', G.marginalPrice σ' b e)
        ≤ ∑ e ∈ (E_b1 ∪ (E_new ∩ E_u)) ∪ ((E_new \ E_u) \ E_b1), G.marginalPrice σ' b e :=
          sum_le_sum_of_subset_of_nonneg hb_sub (fun e _ _ ↦ G.marginalPrice_nonneg σ' b e)
      _ ≤ (∑ e ∈ E_b1 ∪ (E_new ∩ E_u), G.marginalPrice σ' b e) +
            ∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e :=
          finset_sum_union_le _ _ _ (fun e ↦ G.marginalPrice_nonneg σ' b e)
      _ ≤ (∑ e ∈ E_b1, G.marginalPrice σ' b e) +
            (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ' b e) +
            ∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e := by
          have hu2 := finset_sum_union_le E_b1 (E_new ∩ E_u) _
            (fun e ↦ G.marginalPrice_nonneg σ' b e)
          linarith
  have hb_old_eq :
      G.playerCost σ' b =
        (∑ e ∈ E_b1, G.marginalPrice σ' b e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ' b e) +
          ∑ e ∈ E_u \ E_new, G.marginalPrice σ' b e := by
    rw [G.playerCost_eq_sum_marginalPrice, hσ'b, hσb_eq, sum_union hσb_disj,
      ← finset_sum_inter_add_diff E_u E_new, inter_comm E_u E_new, add_assoc]
  -- On `e ∈ (E_new \ E_u) \ E_b1`: `e ∉ σ a`, `e ∈ p_a'`, `e ∉ σ' b`, so `load(σ', e) = load(σ, e) + 1`,
  -- hence `π'_b(e) = c(e) / (load(σ, e) + 2) ≤ c(e) / (load(σ, e) + 1) = π_a(e)`.
  have hnew_le :
      (∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e) ≤
        ∑ e ∈ E_new \ E_u, G.marginalPrice σ a e := by
    calc (∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e)
        ≤ ∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ a e := by
          apply sum_le_sum
          intro e he
          have he_new : e ∈ E_new := (mem_sdiff.mp (mem_sdiff.mp he).1).1
          have he_not_u : e ∉ E_u := (mem_sdiff.mp (mem_sdiff.mp he).1).2
          have he_not_b1 : e ∉ E_b1 := (mem_sdiff.mp he).2
          have he_not_a1 : e ∉ E_a1 := Finset.disjoint_right.mp hpa'_disj he_new
          have he_not_σa : e ∉ G.pathEdgeFinset (σ a) := by
            rw [hσa_eq, mem_union]
            push Not
            exact ⟨he_not_a1, he_not_u⟩
          have he_pa' : e ∈ G.pathEdgeFinset p_a' := by
            rw [hpa'_eq]
            exact mem_union_right _ he_new
          have he_not_σ'b : e ∉ G.pathEdgeFinset (σ' b) := by
            rw [hσ'b, hσb_eq, mem_union]
            push Not
            exact ⟨he_not_b1, he_not_u⟩
          have hload_inc : G.edgeLoad σ' e = G.edgeLoad σ e + 1 := by
            have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' a e
            have h2 := G.edgeLoad_eq_edgeLoadOther_add σ a e
            rw [G.edgeLoadOther_update σ a p_a' e, hσ'a] at h1
            simp only [he_pa', he_not_σa, ↓reduceIte, add_zero] at h1 h2
            omega
          unfold marginalPrice
          simp only [he_not_σ'b, he_not_σa, ↓reduceIte, hload_inc]
          push_cast
          have hden : (0 : ℝ) < (G.edgeLoad σ e : ℝ) + 1 := by positivity
          exact div_le_div_of_nonneg_left (G.cost_nonneg e) hden (by linarith)
      _ ≤ ∑ e ∈ E_new \ E_u, G.marginalPrice σ a e :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.marginalPrice_nonneg σ a e)
  -- On `e ∈ E_u \ E_new`: `e ∈ σ a` and `e ∈ σ' b`, while `load(σ', e) ≤ load(σ, e)` (in fact `-1`),
  -- with `0 < load(σ', e)` since `b` still uses `e`!
  have hdrop_ge :
      (∑ e ∈ E_u \ E_new, G.marginalPrice σ a e) ≤
        ∑ e ∈ E_u \ E_new, G.marginalPrice σ' b e := by
    apply sum_le_sum
    intro e he
    have he_u : e ∈ E_u := (mem_sdiff.mp he).1
    have he_σa : e ∈ G.pathEdgeFinset (σ a) := by
      rw [hσa_eq]
      exact mem_union_right _ he_u
    have he_σ'b : e ∈ G.pathEdgeFinset (σ' b) := by
      rw [hσ'b, hσb_eq]
      exact mem_union_right _ he_u
    have hload_pos : (0 : ℝ) < (G.edgeLoad σ' e : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he_σ'b)
    have hload_le : G.edgeLoad σ' e ≤ G.edgeLoad σ e := by
      have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' a e
      have h2 := G.edgeLoad_eq_edgeLoadOther_add σ a e
      rw [G.edgeLoadOther_update σ a p_a' e] at h1
      simp only [he_σa, ↓reduceIte] at h2
      split_ifs at h1 <;> omega
    unfold marginalPrice
    simp only [he_σa, he_σ'b, ↓reduceIte]
    exact div_le_div_of_nonneg_left (G.cost_nonneg e) hload_pos (Nat.cast_le.mpr hload_le)
  linarith

/-! ## 4. General-Graph Load-`1` Ear Absorption / Deletion Dichotomy -/

lemma marginalPrice_le_cost (σ : G.Profile) (i : Player) (e : Sym2 V) :
    G.marginalPrice σ i e ≤ G.cost e := by
  unfold marginalPrice
  split_ifs with he
  · have h1 : (1 : ℝ) ≤ (G.edgeLoad σ e : ℝ) :=
      Nat.one_le_cast.mpr (G.edgeLoad_pos_of_mem he)
    simpa using div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1
  · have h1 : (1 : ℝ) ≤ (G.edgeLoad σ e : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := Nat.cast_nonneg _
      linarith
    simpa using div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1

private lemma not_mem_other_of_edgeLoad_eq_one
    {σ : G.Profile} {i u : Player} (hui : u ≠ i) {e : Sym2 V}
    (hei : e ∈ G.pathEdgeFinset (σ i)) (h1 : G.edgeLoad σ e = 1) :
    e ∉ G.pathEdgeFinset (σ u) := by
  intro heu
  have hsub : ({u, i} : Finset Player) ⊆
      univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · exact mem_filter.mpr ⟨mem_univ _, heu⟩
    · rw [mem_singleton.mp hp']
      exact mem_filter.mpr ⟨mem_univ _, hei⟩
  have hcard : 2 ≤ G.edgeLoad σ e := by
    unfold ShapleyNetworkGame.edgeLoad
    calc 2 = ({u, i} : Finset Player).card := (card_pair hui).symm
      _ ≤ (univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p))).card := card_le_card hsub
  omega

/-- **General-Graph Load-`1` Ear Two-Way Stability Bound**:
Suppose player `i`'s path `(σ i)` traverses a load-`1` ear `E_v` from `v` to `w`
(`(σ i).1 = P_i1.append (E_v.append P_w)`, `∀ e ∈ E_v, edgeLoad σ e = 1`), and `Q` is any walk in
`G` connecting `v` to `G.src u` for another player `u ≠ i` sharing destination `G.dst i = G.dst u`.
If neither `u` strictly improves by absorbing onto `E_v` via `Q.reverse` nor `i` strictly improves
by abandoning `E_v` via `Q` and `σ u`, then the post-ear payment `B` on `P_w` cancels identically
and `G.walkEdgeCost E_v ≤ 4 * G.walkEdgeCost Q`. -/
theorem ear_cost_le_four_mul_connector_of_no_absorb_or_abandon
    (σ : G.Profile) {i u : Player} (hui : u ≠ i) (hdst : G.dst i = G.dst u)
    {v w : V}
    (P_i1 : G.graph.Walk (G.src i) v)
    (E_v : G.graph.Walk v w)
    (P_w : G.graph.Walk w (G.dst i))
    (hσi : (σ i).1 = P_i1.append (E_v.append P_w))
    (hload1 : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ e = 1)
    (Q : G.graph.Walk v (G.src u))
    (hno_absorb :
      G.playerCost σ u ≤
        G.playerCost
          (Function.update σ u
            (Q.reverse.append (G.castDstWalk hdst (E_v.append P_w))).toPath) u)
    (hno_abandon :
      G.playerCost σ i ≤
        G.playerCost
          (Function.update σ i
            (P_i1.append (Q.append (G.castDstWalk hdst.symm (σ u).1))).toPath) i) :
    G.walkEdgeCost E_v ≤ 4 * G.walkEdgeCost Q := by
  classical
  let F_1 := P_i1.edges.toFinset
  let F_ear := E_v.edges.toFinset
  let F_w := P_w.edges.toFinset
  have hnodup_all : (P_i1.edges ++ (E_v.edges ++ P_w.edges)).Nodup := by
    have heq : (σ i).1.edges = P_i1.edges ++ (E_v.edges ++ P_w.edges) := by
      rw [hσi, Walk.edges_append, Walk.edges_append]
    rw [← heq]
    exact (σ i).2.isTrail.edges_nodup
  obtain ⟨hσi_top, hdisj_1⟩ := G.path_append_edgeFinset_split (σ i) P_i1 (E_v.append P_w) hσi
  have hew_finset : (E_v.append P_w).edges.toFinset = F_ear ∪ F_w := by
    rw [Walk.edges_append, List.toFinset_append]
  have hnodup_ew : (E_v.edges ++ P_w.edges).Nodup :=
    (List.nodup_append.mp hnodup_all).2.1
  have hdisj_ew : Disjoint F_ear F_w :=
    disjoint_edges_of_nodup_append E_v.edges P_w.edges hnodup_ew
  have hσi_eq : G.pathEdgeFinset (σ i) = F_1 ∪ (F_ear ∪ F_w) := by
    rwa [hew_finset] at hσi_top
  have hdisj_1_ew : Disjoint F_1 (F_ear ∪ F_w) := by
    rwa [hew_finset] at hdisj_1
  -- Decompose `G.playerCost σ i = (∑_{F_1} π_i) + G.walkEdgeCost E_v + (∑_{F_w} π_i)`.
  have hear_sum_i :
      (∑ e ∈ F_ear, G.marginalPrice σ i e) = G.walkEdgeCost E_v := by
    unfold ShapleyNetworkGame.walkEdgeCost
    apply sum_congr rfl
    intro e he
    have hei : e ∈ G.pathEdgeFinset (σ i) := by
      rw [hσi_eq]
      exact mem_union_right _ (mem_union_left _ he)
    unfold marginalPrice
    simp [hei, hload1 e he]
  have hcost_i :
      G.playerCost σ i =
        (∑ e ∈ F_1, G.marginalPrice σ i e) +
          G.walkEdgeCost E_v +
          ∑ e ∈ F_w, G.marginalPrice σ i e := by
    rw [G.playerCost_eq_sum_marginalPrice, hσi_eq, sum_union hdisj_1_ew,
      sum_union hdisj_ew, hear_sum_i, add_assoc]
  -- 1. Upper-bound `u`'s absorbing deviation onto `Q.reverse ++ (E_v ++ P_w)`.
  let p_u' := (Q.reverse.append (G.castDstWalk hdst (E_v.append P_w))).toPath
  have hpu_sub : G.pathEdgeFinset p_u' ⊆ Q.edges.toFinset ∪ (F_ear ∪ F_w) := by
    intro e he
    have h1 :=
      G.pathEdgeFinset_toPath_append_subset Q.reverse (G.castDstWalk hdst (E_v.append P_w)) he
    rw [G.castDstWalk_edges, Walk.edges_reverse, List.toFinset_reverse, hew_finset] at h1
    exact h1
  have hear_sum_u :
      (∑ e ∈ F_ear, G.marginalPrice σ u e) = (1 / 2 : ℝ) * G.walkEdgeCost E_v := by
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    have hei : e ∈ G.pathEdgeFinset (σ i) := by
      rw [hσi_eq]
      exact mem_union_right _ (mem_union_left _ he)
    have hnot_u : e ∉ G.pathEdgeFinset (σ u) :=
      G.not_mem_other_of_edgeLoad_eq_one hui hei (hload1 e he)
    unfold marginalPrice
    simp only [hnot_u, ↓reduceIte, hload1 e he]
    norm_num
    ring
  have hfw_u_le :
      (∑ e ∈ F_w, G.marginalPrice σ u e) ≤ ∑ e ∈ F_w, G.marginalPrice σ i e := by
    apply sum_le_sum
    intro e he
    have hei : e ∈ G.pathEdgeFinset (σ i) := by
      rw [hσi_eq]
      exact mem_union_right _ (mem_union_right _ he)
    exact G.marginalPrice_le_of_mem u hei
  have hq_u_le : (∑ e ∈ Q.edges.toFinset, G.marginalPrice σ u e) ≤ G.walkEdgeCost Q :=
    sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ u e
  have hpu_cost_le :
      G.playerCost (Function.update σ u p_u') u ≤
        G.walkEdgeCost Q + (1 / 2 : ℝ) * G.walkEdgeCost E_v +
          ∑ e ∈ F_w, G.marginalPrice σ i e := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset p_u', G.marginalPrice σ u e)
        ≤ ∑ e ∈ Q.edges.toFinset ∪ (F_ear ∪ F_w), G.marginalPrice σ u e :=
          sum_le_sum_of_subset_of_nonneg hpu_sub (fun e _ _ ↦ G.marginalPrice_nonneg σ u e)
      _ ≤ (∑ e ∈ Q.edges.toFinset, G.marginalPrice σ u e) +
            ∑ e ∈ F_ear ∪ F_w, G.marginalPrice σ u e :=
          finset_sum_union_le _ _ _ (fun e ↦ G.marginalPrice_nonneg σ u e)
      _ ≤ (∑ e ∈ Q.edges.toFinset, G.marginalPrice σ u e) +
            (∑ e ∈ F_ear, G.marginalPrice σ u e) +
            ∑ e ∈ F_w, G.marginalPrice σ u e := by
          have hu2 := finset_sum_union_le F_ear F_w _ (fun e ↦ G.marginalPrice_nonneg σ u e)
          linarith
      _ ≤ G.walkEdgeCost Q + (1 / 2 : ℝ) * G.walkEdgeCost E_v +
            ∑ e ∈ F_w, G.marginalPrice σ i e := by
          linarith [hq_u_le, hear_sum_u, hfw_u_le]
  -- 2. Upper-bound `i`'s abandoning deviation onto `P_i1 ++ (Q ++ σ u)`.
  let p_i' := (P_i1.append (Q.append (G.castDstWalk hdst.symm (σ u).1))).toPath
  have hpi_sub :
      G.pathEdgeFinset p_i' ⊆ F_1 ∪ (Q.edges.toFinset ∪ G.pathEdgeFinset (σ u)) := by
    intro e he
    have h1 :=
      G.pathEdgeFinset_toPath_append_subset P_i1 (Q.append (G.castDstWalk hdst.symm (σ u).1)) he
    rw [Walk.edges_append, List.toFinset_append, G.castDstWalk_edges] at h1
    exact h1
  have hq_i_le : (∑ e ∈ Q.edges.toFinset, G.marginalPrice σ i e) ≤ G.walkEdgeCost Q :=
    sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ i e
  have hσu_i_le :
      (∑ e ∈ G.pathEdgeFinset (σ u), G.marginalPrice σ i e) ≤ G.playerCost σ u := by
    rw [G.playerCost_eq_sum_marginalPrice σ u]
    exact sum_le_sum fun e he ↦ G.marginalPrice_le_of_mem i he
  have hpi_cost_le :
      G.playerCost (Function.update σ i p_i') i ≤
        (∑ e ∈ F_1, G.marginalPrice σ i e) + G.walkEdgeCost Q + G.playerCost σ u := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset p_i', G.marginalPrice σ i e)
        ≤ ∑ e ∈ F_1 ∪ (Q.edges.toFinset ∪ G.pathEdgeFinset (σ u)), G.marginalPrice σ i e :=
          sum_le_sum_of_subset_of_nonneg hpi_sub (fun e _ _ ↦ G.marginalPrice_nonneg σ i e)
      _ ≤ (∑ e ∈ F_1, G.marginalPrice σ i e) +
            ∑ e ∈ Q.edges.toFinset ∪ G.pathEdgeFinset (σ u), G.marginalPrice σ i e :=
          finset_sum_union_le _ _ _ (fun e ↦ G.marginalPrice_nonneg σ i e)
      _ ≤ (∑ e ∈ F_1, G.marginalPrice σ i e) +
            (∑ e ∈ Q.edges.toFinset, G.marginalPrice σ i e) +
            ∑ e ∈ G.pathEdgeFinset (σ u), G.marginalPrice σ i e := by
          have hu2 := finset_sum_union_le Q.edges.toFinset (G.pathEdgeFinset (σ u)) _
            (fun e ↦ G.marginalPrice_nonneg σ i e)
          linarith
      _ ≤ (∑ e ∈ F_1, G.marginalPrice σ i e) + G.walkEdgeCost Q + G.playerCost σ u := by
          linarith [hq_i_le, hσu_i_le]
  linarith

/-- **General-Graph Load-`1` Ear Absorption / Deletion Dichotomy** (generalizing the load-`1`
close-vertex absorption/deletion trigger of Freeman–Haney–Panigrahi 2016, Lemma 7, to arbitrary
graphs and multi-edge Steiner ears `E_v`):
Whenever `4 * G.walkEdgeCost Q < G.walkEdgeCost E_v` (for example, when `c(E_v) > 8 δ(v)` and
`G.src u` lies within `T★`-distance `< c(E_v) / 8` of `v`'s closest `T★`-projection), either `u`
has a strictly improving unilateral absorption move onto `E_v` (increasing `E_v`'s load from `1`
to `2`) or `i` has a strictly improving unilateral deletion move abandoning `E_v` via `u`. -/
theorem load_one_ear_absorb_or_abandon_dichotomy
    (σ : G.Profile) {i u : Player} (hui : u ≠ i) (hdst : G.dst i = G.dst u)
    {v w : V}
    (P_i1 : G.graph.Walk (G.src i) v)
    (E_v : G.graph.Walk v w)
    (P_w : G.graph.Walk w (G.dst i))
    (hσi : (σ i).1 = P_i1.append (E_v.append P_w))
    (hload1 : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ e = 1)
    (Q : G.graph.Walk v (G.src u))
    (hclose : 4 * G.walkEdgeCost Q < G.walkEdgeCost E_v) :
    G.playerCost
        (Function.update σ u
          (Q.reverse.append (G.castDstWalk hdst (E_v.append P_w))).toPath) u <
      G.playerCost σ u ∨
    G.playerCost
        (Function.update σ i
          (P_i1.append (Q.append (G.castDstWalk hdst.symm (σ u).1))).toPath) i <
      G.playerCost σ i := by
  by_contra hneither
  push Not at hneither
  have hle :=
    G.ear_cost_le_four_mul_connector_of_no_absorb_or_abandon
      σ hui hdst P_i1 E_v P_w hσi hload1 Q hneither.1 hneither.2
  linarith

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
