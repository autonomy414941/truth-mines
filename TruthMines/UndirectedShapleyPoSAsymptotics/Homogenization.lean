import TruthMines.ShapleyNetworkDesignPoS.Defs
import TruthMines.UndirectedShapleyPoSAsymptotics.OptPruning

/-!
# Multi-Source Steiner-Connector Prefix Homogenization

Non-global equilibrium selection and payment homogenization in general multi-source undirected
Shapley network design games (`ShapleyNetworkGame`), extending terminal-tree homogenization
(Bilò, Flammini, and Moscardelli, *FOCS* 2013 / *Games and Economic Behavior* 123:359–376, 2020;
Freeman, Haney, and Panigrahi, *WINE* 2016 / `arXiv:1610.06515`, Lemma 3 and Theorem 2) in three
directions simultaneously:

1. **General Multi-Source Terminal Pairs & Arbitrary Steiner Connector Walks**: Applies to any
   sequence of distinct players `a 0, a 1, …, a k` connected by arbitrary source walks `Qsrc h` and
   destination walks `Qdst h` (allowing arbitrary degree-2 or branching Steiner nonterminals rather
   than terminal-only edges or a common sink).
2. **Simultaneous Prefix Rerouting with Sharp Constant `1`**: For each prefix length `1 ≤ m ≤ k`,
   simultaneously rerouting `a 0, …, a (m - 1)` onto the loop erasure (`Walk.toPath`) of
   `(Qsrc_j ∘ ⋯ ∘ Qsrc_{m-1}) ∘ σ(a_m) ∘ (Qdst_{m-1}⁻¹ ∘ ⋯ ∘ Qdst_j⁻¹)` yields
   (`rosenthalPotential_prefixReroute_sub_le`):
   `Φ(σ^{(m)}) - Φ(σ) ≤ ∑_{j < m} (C_{a_m}(σ) - C_{a_j}(σ)) + ∑_{h < m} H_{h+1} (c(Qsrc_h) + c(Qdst_h))`.
   Weighting by `g_m = 1 / (m (m + 1))` (`1 ≤ m < k`) and `g_k = 1 / k` telescopes cleanly to the
   sharp constant-`1` homogenization inequality (`multiSource_homogenization_bound`):
   `C_{a_0}(σ) - C_{a_k}(σ) ≤ ∑_{h < k} (H_{h+1} / (h + 1)) (c(Qsrc_h) + c(Qdst_h))`
   `  + ∑_{m=1}^k g_m (Φ(σ) - Φ(σ^{(m)}))`.
3. **Support Confinement & Finite Potential Descent (`exists_homogenized_profile_in_edgeSet`)**:
   Every prefix reroute stays inside `supp(σ) ∪ ⋃_{h < k} (E(Qsrc_h) ∪ E(Qdst_h))`, guaranteeing
   existence of a potential-nonincreasing homogenized profile inside any edge envelope containing
   `supp(σ₀)` and the connector family.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-! ## 1. Harmonic Concavity and Subadditivity Inequalities -/

lemma harmonicSum_nonneg (n : ℕ) : 0 ≤ harmonicSum n := by
  induction n with
  | zero => simp [harmonicSum]
  | succ m ih =>
    unfold harmonicSum
    positivity

lemma harmonicSum_mono {a b : ℕ} (hab : a ≤ b) : harmonicSum a ≤ harmonicSum b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    calc harmonicSum a
        ≤ harmonicSum m := ih
      _ ≤ harmonicSum m + 1 / ((m + 1 : ℕ) : ℝ) :=
          le_add_of_nonneg_right (by positivity)
      _ = harmonicSum (m + 1) := rfl

lemma harmonicSum_add_sub_le (b s : ℕ) :
    harmonicSum (b + s) - harmonicSum b ≤ harmonicSum s := by
  induction s with
  | zero => simp [harmonicSum]
  | succ s ih =>
    have hstep : (1 : ℝ) / ((b + s + 1 : ℕ) : ℝ) ≤ 1 / ((s + 1 : ℕ) : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.le_add_left (s + 1) b
    have h1 : harmonicSum (b + (s + 1)) =
        harmonicSum (b + s) + 1 / ((b + s + 1 : ℕ) : ℝ) := by
      rw [← Nat.add_assoc]
      rfl
    have h2 : harmonicSum (s + 1) = harmonicSum s + 1 / ((s + 1 : ℕ) : ℝ) := rfl
    rw [h1, h2]
    linarith

lemma harmonicSum_sub_ge_mul_inv {u v M : ℕ} (huv : u ≤ v) (hvM : v ≤ M) (hM : 0 < M) :
    ((v - u : ℕ) : ℝ) / (M : ℝ) ≤ harmonicSum v - harmonicSum u := by
  induction v with
  | zero =>
    have hu : u = 0 := Nat.eq_zero_of_le_zero huv
    subst hu
    simp
  | succ v ih =>
    by_cases huv' : u ≤ v
    · have ihv := ih huv' (Nat.le_of_succ_le hvM)
      have hterm : (1 : ℝ) / (M : ℝ) ≤ 1 / ((v + 1 : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hvM
      have hsub : ((v + 1 - u : ℕ) : ℝ) = ((v - u : ℕ) : ℝ) + 1 := by
        rw [Nat.succ_sub huv']
        push_cast
        ring
      have hH : harmonicSum (v + 1) - harmonicSum u =
          (harmonicSum v - harmonicSum u) + 1 / ((v + 1 : ℕ) : ℝ) := by
        have hs : harmonicSum (v + 1) = harmonicSum v + 1 / ((v + 1 : ℕ) : ℝ) := rfl
        rw [hs]
        ring
      rw [hsub, add_div, hH]
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      linarith
    · have heq : u = v + 1 := by omega
      subst heq
      simp

lemma harmonicSum_sub_le_mul_inv {u v M : ℕ} (huv : u ≤ v) (hMu : M ≤ u) (hM : 0 < M) :
    harmonicSum v - harmonicSum u ≤ ((v - u : ℕ) : ℝ) / (M : ℝ) := by
  induction v with
  | zero =>
    omega
  | succ v ih =>
    by_cases huv' : u ≤ v
    · have ihv := ih huv'
      have hterm : (1 : ℝ) / ((v + 1 : ℕ) : ℝ) ≤ 1 / (M : ℝ) := by
        apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hM)
        have hMv : M ≤ v + 1 := hMu.trans huv
        exact_mod_cast hMv
      have hsub : ((v + 1 - u : ℕ) : ℝ) = ((v - u : ℕ) : ℝ) + 1 := by
        rw [Nat.succ_sub huv']
        push_cast
        ring
      have hH : harmonicSum (v + 1) - harmonicSum u =
          (harmonicSum v - harmonicSum u) + 1 / ((v + 1 : ℕ) : ℝ) := by
        have hs : harmonicSum (v + 1) = harmonicSum v + 1 / ((v + 1 : ℕ) : ℝ) := rfl
        rw [hs]
        ring
      rw [hsub, add_div, hH]
      linarith
    · have heq : u = v + 1 := by omega
      subst heq
      simp

/-- Edge-potential increment bound on edges used by the target player `a_m` (`1 ≤ b + r`, `s ≤ m`):
`H_{b + s} - H_{b + r} ≤ (m - r) / (b + r)`. -/
lemma harmonicSum_core_edge_bound {b r s m : ℕ} (hbr : 0 < b + r) (hsm : s ≤ m) :
    harmonicSum (b + s) - harmonicSum (b + r) ≤
      ((m : ℝ) - (r : ℝ)) / ((b + r : ℕ) : ℝ) := by
  have hden_pos : (0 : ℝ) < ((b + r : ℕ) : ℝ) := Nat.cast_pos.mpr hbr
  have hsm_real : (s : ℝ) - (r : ℝ) ≤ (m : ℝ) - (r : ℝ) := by
    have : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hsm
    linarith
  by_cases hsr : s ≤ r
  · have hge := harmonicSum_sub_ge_mul_inv (Nat.add_le_add_left hsr b) le_rfl hbr
    have hdiff : ((b + r - (b + s) : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := by
      have hnat : b + r - (b + s) = r - s := Nat.add_sub_add_left b r s
      rw [hnat, Nat.cast_sub hsr]
    rw [hdiff] at hge
    have h1 : harmonicSum (b + s) - harmonicSum (b + r) ≤ ((s : ℝ) - (r : ℝ)) / ((b + r : ℕ) : ℝ) := by
      have hneg : -(((r : ℝ) - (s : ℝ)) / ((b + r : ℕ) : ℝ)) =
          ((s : ℝ) - (r : ℝ)) / ((b + r : ℕ) : ℝ) := by ring
      linarith
    exact h1.trans (div_le_div_of_nonneg_right hsm_real hden_pos.le)
  · have hrs : r ≤ s := by omega
    have hle := harmonicSum_sub_le_mul_inv (Nat.add_le_add_left hrs b) le_rfl hbr
    have hdiff : ((b + s - (b + r) : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := by
      have hnat : b + s - (b + r) = s - r := Nat.add_sub_add_left b s r
      rw [hnat, Nat.cast_sub hrs]
    rw [hdiff] at hle
    exact hle.trans (div_le_div_of_nonneg_right hsm_real hden_pos.le)

/-- Edge-potential increment bound on non-target edges (`e ∉ σ(a_m)`):
`H_{b + s} - H_{b + r} ≤ H_s - r / (b + r)`. -/
lemma harmonicSum_noncore_edge_bound (b r s : ℕ) :
    harmonicSum (b + s) - harmonicSum (b + r) ≤
      harmonicSum s - (r : ℝ) / ((b + r : ℕ) : ℝ) := by
  have h1 : harmonicSum (b + s) - harmonicSum b ≤ harmonicSum s :=
    harmonicSum_add_sub_le b s
  have h2 : (r : ℝ) / ((b + r : ℕ) : ℝ) ≤ harmonicSum (b + r) - harmonicSum b := by
    by_cases hr : r = 0
    · subst hr
      simp
    · have hbr : 0 < b + r := by omega
      have hge := harmonicSum_sub_ge_mul_inv (Nat.le_add_right b r) le_rfl hbr
      have hdiff : ((b + r - b : ℕ) : ℝ) = (r : ℝ) := by simp
      simpa [hdiff] using hge
  linarith

/-! ## 2. Connector Walks and Simultaneous Prefix Rerouting -/

variable (G : ShapleyNetworkGame V Player)

/-- Deduplicated edge-set cost of a walk `w`. -/
noncomputable def walkEdgeCost {u v : V} (w : G.graph.Walk u v) : ℝ :=
  ∑ e ∈ w.edges.toFinset, G.cost e

/-- Standard additive walk cost summing `G.cost` along `w.edges` with multiplicity. -/
def walkCost {u v : V} (w : G.graph.Walk u v) : ℝ :=
  (w.edges.map G.cost).sum

lemma walkEdgeCost_nonneg {u v : V} (w : G.graph.Walk u v) : 0 ≤ G.walkEdgeCost w :=
  sum_nonneg fun e _ ↦ G.cost_nonneg e

lemma walkEdgeCost_nil (u : V) : G.walkEdgeCost (Walk.nil : G.graph.Walk u u) = 0 := by
  simp [walkEdgeCost]

lemma walkCost_nil (u : V) : G.walkCost (Walk.nil : G.graph.Walk u u) = 0 := by
  simp [walkCost]

lemma walkEdgeCost_le_walkCost {u v : V} (w : G.graph.Walk u v) :
    G.walkEdgeCost w ≤ G.walkCost w := by
  induction w with
  | nil => simp [walkEdgeCost, walkCost]
  | @cons x y z hadj rest ih =>
    unfold walkEdgeCost walkCost
    simp only [Walk.edges_cons, List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hmem : s(x, y) ∈ rest.edges.toFinset
    · rw [insert_eq_of_mem hmem]
      have h0 : 0 ≤ G.cost s(x, y) := G.cost_nonneg s(x, y)
      change G.walkEdgeCost rest ≤ G.cost s(x, y) + G.walkCost rest
      linarith
    · rw [sum_insert hmem]
      change G.cost s(x, y) + G.walkEdgeCost rest ≤ G.cost s(x, y) + G.walkCost rest
      linarith

/-- Concatenate consecutive step walks `Q j, Q (j + 1), …, Q (m - 1)` from `u j` to `u m`. -/
def chainWalk {H : SimpleGraph V} {u : ℕ → V}
    (Q : ∀ h : ℕ, H.Walk (u h) (u (h + 1))) (j : ℕ) :
    ∀ (m : ℕ), j ≤ m → H.Walk (u j) (u m)
  | 0, hjm =>
      have h0 : j = 0 := Nat.eq_zero_of_le_zero hjm
      h0 ▸ Walk.nil
  | m + 1, hjm =>
      if hlt : j ≤ m then
        (chainWalk Q j m hlt).append (Q m)
      else
        have heq : j = m + 1 := by omega
        heq ▸ Walk.nil

omit [Fintype V] [DecidableEq V] in
lemma mem_edges_chainWalk {H : SimpleGraph V} {u : ℕ → V}
    (Q : ∀ h : ℕ, H.Walk (u h) (u (h + 1))) (j m : ℕ) (hjm : j ≤ m) {e : Sym2 V}
    (he : e ∈ (chainWalk Q j m hjm).edges) :
    ∃ h : ℕ, j ≤ h ∧ h < m ∧ e ∈ (Q h).edges := by
  induction m with
  | zero =>
    have h0 : j = 0 := Nat.eq_zero_of_le_zero hjm
    subst h0
    simp [chainWalk] at he
  | succ m ih =>
    unfold chainWalk at he
    split_ifs at he with hlt
    · rw [Walk.edges_append, List.mem_append] at he
      rcases he with h1 | h2
      · rcases ih hlt h1 with ⟨h, hjh, hhm, heQ⟩
        exact ⟨h, hjh, Nat.lt_succ_of_lt hhm, heQ⟩
      · exact ⟨m, hlt, Nat.lt_succ_self m, h2⟩
    · have heq : j = m + 1 := by omega
      subst heq
      simp at he

/-- Loop-erased simple path obtained by routing player `a j` (`j ≤ m`) along
`Qsrc_j ∘ ⋯ ∘ Qsrc_{m-1} ∘ σ(a_m) ∘ Qdst_{m-1}⁻¹ ∘ ⋯ ∘ Qdst_j⁻¹`. -/
noncomputable def prefixReroutePath
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (j m : ℕ) (hjm : j ≤ m) :
    G.graph.Path (G.src (a j)) (G.dst (a j)) :=
  ((chainWalk Qsrc j m hjm).append
    ((σ (a m)).1.append (chainWalk Qdst j m hjm).reverse)).toPath

lemma mem_pathEdgeFinset_prefixReroutePath
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (j m : ℕ) (hjm : j ≤ m) {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset (G.prefixReroutePath σ a Qsrc Qdst j m hjm)) :
    e ∈ G.pathEdgeFinset (σ (a m)) ∨
      ∃ h : ℕ, j ≤ h ∧ h < m ∧ (e ∈ (Qsrc h).edges ∨ e ∈ (Qdst h).edges) := by
  have he_edges : e ∈ (G.prefixReroutePath σ a Qsrc Qdst j m hjm).1.edges :=
    (G.mem_pathEdgeFinset _ e).mp he
  unfold prefixReroutePath at he_edges
  have hsub := Walk.edges_toPath_subset_edges
    ((chainWalk Qsrc j m hjm).append ((σ (a m)).1.append (chainWalk Qdst j m hjm).reverse))
    he_edges
  rw [Walk.edges_append, Walk.edges_append, Walk.edges_reverse,
    List.mem_append, List.mem_append, List.mem_reverse] at hsub
  rcases hsub with hsrc | (hcore | hdst)
  · rcases mem_edges_chainWalk Qsrc j m hjm hsrc with ⟨h, hjh, hhm, heQ⟩
    exact Or.inr ⟨h, hjh, hhm, Or.inl heQ⟩
  · exact Or.inl ((G.mem_pathEdgeFinset (σ (a m)) e).mpr hcore)
  · rcases mem_edges_chainWalk Qdst j m hjm hdst with ⟨h, hjh, hhm, heQ⟩
    exact Or.inr ⟨h, hjh, hhm, Or.inr heQ⟩

/-- Simultaneous prefix-rerouted strategy profile `σ^{(m)}`: players `a 0, …, a (m - 1)` switch
to `prefixReroutePath … j m`, while all other players keep their paths in `σ`. -/
noncomputable def prefixRerouteProfile
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (m : ℕ) : G.Profile :=
  fun p ↦ by
    classical
    exact if hex : ∃ j < m, a j = p then
      let j := Nat.find hex
      have hj_lt : j < m := (Nat.find_spec hex).1
      have hj_eq : a j = p := (Nat.find_spec hex).2
      hj_eq ▸ G.prefixReroutePath σ a Qsrc Qdst j m hj_lt.le
    else
      σ p

lemma prefixRerouteProfile_of_forall_ne
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (m : ℕ) {p : Player} (hne : ∀ j < m, a j ≠ p) :
    G.prefixRerouteProfile σ a Qsrc Qdst m p = σ p := by
  classical
  unfold prefixRerouteProfile
  have hnot : ¬ ∃ j < m, a j = p := by
    rintro ⟨j, hj, rfl⟩
    exact hne j hj rfl
  simp [hnot]

lemma prefixRerouteProfile_apply_lt
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (m : ℕ) (hinj : ∀ ⦃i j : ℕ⦄, i < m → j < m → a i = a j → i = j)
    {j₀ : ℕ} (hj₀ : j₀ < m) :
    G.prefixRerouteProfile σ a Qsrc Qdst m (a j₀) =
      G.prefixReroutePath σ a Qsrc Qdst j₀ m hj₀.le := by
  classical
  unfold prefixRerouteProfile
  have hex : ∃ j < m, a j = a j₀ := ⟨j₀, hj₀, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hjj₀ : Nat.find hex = j₀ := hinj (Nat.find_spec hex).1 hj₀ (Nat.find_spec hex).2
  have cast_helper : ∀ (j' : ℕ) (h1 : j' ≤ m) (h2 : a j' = a j₀), j' = j₀ →
      (h2 ▸ G.prefixReroutePath σ a Qsrc Qdst j' m h1) =
        G.prefixReroutePath σ a Qsrc Qdst j₀ m hj₀.le := by
    rintro j' h1 h2 rfl
    cases h2
    rfl
  exact cast_helper (Nat.find hex) (Nat.find_spec hex).1.le (Nat.find_spec hex).2 hjj₀

/-- Support confinement of prefix rerouting: every edge used by `prefixRerouteProfile` already
lies in `supp(σ)` or in one of the connector walks `Qsrc h`, `Qdst h` (`h < m`). -/
theorem prefixRerouteProfile_support_subset
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (m : ℕ) (p : Player) {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset (G.prefixRerouteProfile σ a Qsrc Qdst m p)) :
    (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨
      ∃ h < m, e ∈ (Qsrc h).edges ∨ e ∈ (Qdst h).edges := by
  classical
  by_cases hex : ∃ j < m, a j = p
  · unfold prefixRerouteProfile at he
    simp only [hex, ↓reduceDIte] at he
    have cast_mem : ∀ {p' : Player} (j' : ℕ) (h1 : j' ≤ m) (h2 : a j' = p'),
        e ∈ G.pathEdgeFinset (h2 ▸ G.prefixReroutePath σ a Qsrc Qdst j' m h1) →
          e ∈ G.pathEdgeFinset (G.prefixReroutePath σ a Qsrc Qdst j' m h1) := by
      rintro p' j' h1 rfl hmem
      exact hmem
    have he' := cast_mem (Nat.find hex) (Nat.find_spec hex).1.le (Nat.find_spec hex).2 he
    rcases G.mem_pathEdgeFinset_prefixReroutePath σ a Qsrc Qdst (Nat.find hex) m
        (Nat.find_spec hex).1.le he' with hcore | ⟨h, _, hhm, hQ⟩
    · exact Or.inl ⟨a m, hcore⟩
    · exact Or.inr ⟨h, hhm, hQ⟩
  · have heq : G.prefixRerouteProfile σ a Qsrc Qdst m p = σ p := by
      apply G.prefixRerouteProfile_of_forall_ne
      intro j hj h
      exact hex ⟨j, hj, h⟩
    rw [heq] at he
    exact Or.inl ⟨p, he⟩

/-! ## 3. Potential Increment Bound and Constant-`1` Telescoping Homogenization -/

private lemma walk_edges_toFinset_subset_edgeFinset [DecidableRel G.graph.Adj]
    {u v : V} (w : G.graph.Walk u v) :
    w.edges.toFinset ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)

/-- **Simultaneous Prefix-Rerouting Potential Increment Bound**:
For any `m : ℕ` and any sequence `a` injective on `{0, …, m}`, rerouting `a 0, …, a (m - 1)` onto
`σ (a m)` via connector walks `Qsrc`, `Qdst` changes Rosenthal's potential by at most
`∑_{j < m} (C_{a_m}(σ) - C_{a_j}(σ)) + ∑_{h < m} H_{h+1} (walkEdgeCost(Qsrc_h) + walkEdgeCost(Qdst_h))`. -/
theorem rosenthalPotential_prefixReroute_sub_le
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (m : ℕ) (hinj : ∀ ⦃i j : ℕ⦄, i ≤ m → j ≤ m → a i = a j → i = j) :
    G.rosenthalPotential (G.prefixRerouteProfile σ a Qsrc Qdst m) -
        G.rosenthalPotential σ ≤
      (∑ j ∈ range m, (G.playerCost σ (a m) - G.playerCost σ (a j))) +
        ∑ h ∈ range m,
          harmonicSum (h + 1) * (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  classical
  let σ' := G.prefixRerouteProfile σ a Qsrc Qdst m
  let S : Finset Player := (range m).image a
  have hinj_lt : ∀ ⦃i j : ℕ⦄, i < m → j < m → a i = a j → i = j :=
    fun _ _ hi hj ↦ hinj hi.le hj.le
  have hinj_on : Set.InjOn a ↑(range m) :=
    fun _ hi _ hj ↦ hinj_lt (mem_range.mp hi) (mem_range.mp hj)
  let b : Sym2 V → ℕ := fun e ↦
    ((univ \ S).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)).card
  let r : Sym2 V → ℕ := fun e ↦
    ((range m).filter fun j : ℕ ↦ e ∈ G.pathEdgeFinset (σ (a j))).card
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
    have hne : ∀ j < m, a j ≠ p := by
      intro j hj hjp
      exact hnotS (mem_image.mpr ⟨j, mem_range.mpr hj, hjp⟩)
    dsimp only [σ']
    rw [G.prefixRerouteProfile_of_forall_ne σ a Qsrc Qdst m hne]
  have hs_le_m : ∀ e : Sym2 V, s e ≤ m := by
    intro e
    calc s e
        ≤ S.card := card_filter_le _ _
      _ ≤ (range m).card := card_image_le
      _ = m := card_range m
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e) ≤
          ((if e ∈ G.pathEdgeFinset (σ (a m)) then (m : ℝ) else 0) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ) +
            ∑ h ∈ range m,
              harmonicSum (h + 1) *
                ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
                  (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0)) := by
    intro e _
    have hconn_nonneg :
        0 ≤ ∑ h ∈ range m,
          harmonicSum (h + 1) *
            ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
              (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0)) := by
      apply sum_nonneg
      intro h _
      apply mul_nonneg (harmonicSum_nonneg _)
      split_ifs <;> positivity
    by_cases hcore : e ∈ G.pathEdgeFinset (σ (a m))
    · have hpos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem hcore
      have hbr : 0 < b e + r e := by rwa [← hload_σ e]
      have h1 := harmonicSum_core_edge_bound hbr (hs_le_m e)
      rw [hload_σ' e, hload_σ e]
      simp only [hcore, ↓reduceIte]
      linarith
    · have h1 := harmonicSum_noncore_edge_bound (b e) (r e) (s e)
      let He : Finset ℕ :=
        (range m).filter fun h ↦ e ∈ (Qsrc h).edges.toFinset ∨ e ∈ (Qdst h).edges.toFinset
      have hmem_He :
          ∀ p ∈ S.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)),
            ∃ j < m, a j = p ∧ ∃ h ∈ He, j ≤ h := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hpS, hp_edge⟩
        rcases mem_image.mp hpS with ⟨j, hj_range, rfl⟩
        have hj : j < m := mem_range.mp hj_range
        dsimp only [σ'] at hp_edge
        rw [G.prefixRerouteProfile_apply_lt σ a Qsrc Qdst m hinj_lt hj] at hp_edge
        rcases G.mem_pathEdgeFinset_prefixReroutePath σ a Qsrc Qdst j m hj.le hp_edge with
          hcore' | ⟨h, hjh, hhm, hQ⟩
        · exact absurd hcore' hcore
        · refine ⟨j, hj, rfl, h, mem_filter.mpr ⟨mem_range.mpr hhm, ?_⟩, hjh⟩
          rcases hQ with hqs | hqd
          · exact Or.inl (List.mem_toFinset.mpr hqs)
          · exact Or.inr (List.mem_toFinset.mpr hqd)
      have hs_He : harmonicSum (s e) ≤ ∑ h ∈ He, harmonicSum (h + 1) := by
        by_cases hHe : He.Nonempty
        · let hmax := He.max' hHe
          have hsub :
              S.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆
                (range (hmax + 1)).image a := by
            intro p hp
            rcases hmem_He p hp with ⟨j, _, rfl, h, hhHe, hjh⟩
            have hh_le : h ≤ hmax := le_max' He h hhHe
            exact mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le (hjh.trans hh_le)), rfl⟩
          have hs_le_hmax : s e ≤ hmax + 1 := by
            calc s e
                ≤ ((range (hmax + 1)).image a).card := card_le_card hsub
              _ ≤ (range (hmax + 1)).card := card_image_le
              _ = hmax + 1 := card_range (hmax + 1)
          calc harmonicSum (s e)
              ≤ harmonicSum (hmax + 1) := harmonicSum_mono hs_le_hmax
            _ ≤ ∑ h ∈ He, harmonicSum (h + 1) :=
                single_le_sum (fun h _ ↦ harmonicSum_nonneg (h + 1)) (max'_mem He hHe)
        · have hempty_He : He = ∅ := not_nonempty_iff_eq_empty.mp hHe
          have hempty_S : S.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro p hp
            rcases hmem_He p hp with ⟨_, _, _, h, hhHe, _⟩
            rw [hempty_He] at hhHe
            exact notMem_empty h hhHe
          have hs0 : s e = 0 := by simp [s, hempty_S]
          simp [hs0, hempty_He, harmonicSum]
      have hHe_le_sum :
          (∑ h ∈ He, harmonicSum (h + 1)) ≤
            ∑ h ∈ range m,
              harmonicSum (h + 1) *
                ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
                  (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0)) := by
        rw [sum_filter]
        apply sum_le_sum
        intro h _
        have hH_nn := harmonicSum_nonneg (h + 1)
        by_cases h1' : e ∈ (Qsrc h).edges.toFinset <;> by_cases h2' : e ∈ (Qdst h).edges.toFinset
        · simp only [h1', h2', or_self, ↓reduceIte]
          linarith
        · simp [h1', h2']
        · simp [h1', h2']
        · simp [h1', h2']
      rw [hload_σ' e, hload_σ e]
      simp only [hcore, ↓reduceIte, zero_sub, neg_div]
      linarith
  -- Sum `G.cost e * (...)` over `e ∈ G.graph.edgeFinset`.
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
            (((if e ∈ G.pathEdgeFinset (σ (a m)) then (m : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              ∑ h ∈ range m,
                harmonicSum (h + 1) *
                  ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
                    (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0))) := by
    apply sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (hedge_bound e he) (G.cost_nonneg e)
  -- Identify the three pieces on the right-hand side.
  have hplayer_eq :
      ∀ q : Player,
        G.playerCost σ q =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ q) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro q
    unfold ShapleyNetworkGame.playerCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ q))]
  have hpart_core :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((if e ∈ G.pathEdgeFinset (σ (a m)) then (m : ℝ) else 0) /
            (G.edgeLoad σ e : ℝ))) =
        ∑ _j ∈ range m, G.playerCost σ (a m) := by
    rw [sum_const, card_range, nsmul_eq_mul, hplayer_eq (a m), mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hpart_r :
      (∑ e ∈ G.graph.edgeFinset, G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) =
        ∑ j ∈ range m, G.playerCost σ (a j) := by
    have hr_cast :
        ∀ e : Sym2 V,
          (r e : ℝ) =
            ∑ j ∈ range m, if e ∈ G.pathEdgeFinset (σ (a j)) then (1 : ℝ) else 0 := by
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
  have hwalk_eq :
      ∀ {u v : V} (w : G.graph.Walk u v),
        G.walkEdgeCost w =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ w.edges.toFinset then G.cost e else 0 := by
    intro u v w
    unfold walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_edges_toFinset_subset_edgeFinset w)]
  have hpart_conn :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ∑ h ∈ range m,
              harmonicSum (h + 1) *
                ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
                  (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range m,
          harmonicSum (h + 1) * (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [hwalk_eq (Qsrc h), hwalk_eq (Qdst h), ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases h1' : e ∈ (Qsrc h).edges.toFinset <;> by_cases h2' : e ∈ (Qdst h).edges.toFinset <;>
      simp [h1', h2'] <;> ring
  have hrhs_eq :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ G.pathEdgeFinset (σ (a m)) then (m : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              ∑ h ∈ range m,
                harmonicSum (h + 1) *
                  ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
                    (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0)))) =
        (∑ j ∈ range m, (G.playerCost σ (a m) - G.playerCost σ (a j))) +
          ∑ h ∈ range m,
            harmonicSum (h + 1) * (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
    have hsplit :
        ∀ e ∈ G.graph.edgeFinset,
          G.cost e *
              (((if e ∈ G.pathEdgeFinset (σ (a m)) then (m : ℝ) else 0) - (r e : ℝ)) /
                  (G.edgeLoad σ e : ℝ) +
                ∑ h ∈ range m,
                  harmonicSum (h + 1) *
                    ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
                      (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0))) =
            (G.cost e * ((if e ∈ G.pathEdgeFinset (σ (a m)) then (m : ℝ) else 0) /
                (G.edgeLoad σ e : ℝ)) -
              G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) +
              G.cost e *
                ∑ h ∈ range m,
                  harmonicSum (h + 1) *
                    ((if e ∈ (Qsrc h).edges.toFinset then (1 : ℝ) else 0) +
                      (if e ∈ (Qdst h).edges.toFinset then (1 : ℝ) else 0)) := by
      intro e _
      ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_sub_distrib,
      hpart_core, hpart_r, hpart_conn, ← sum_sub_distrib]
  linarith

/-- Telescoping weights `g_{r+1}^{(k)}` for `r ∈ {0, …, k - 1}` (`m = r + 1 ∈ {1, …, k}`):
`1 / ((r + 1)(r + 2))` for `r + 1 < k`, and `1 / (r + 1)` at `r + 1 = k`
(following the harmonic-prefix telescoping schedule of Bilò, Flammini, and Moscardelli,
*FOCS* 2013 / *Games Econ. Behav.* 123:359–376, 2020, and Freeman, Haney, and Panigrahi,
*WINE* 2016, Lemma 3, here applied to simultaneous loop-erased multi-source Steiner-connector
prefix reroutings to obtain sharp factor `1`). -/
noncomputable def homogWeight (k r : ℕ) : ℝ :=
  if r + 1 < k then
    1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))
  else
    1 / ((r : ℝ) + 1)

lemma homogWeight_nonneg (k r : ℕ) : 0 ≤ homogWeight k r := by
  unfold homogWeight
  split_ifs <;> positivity

/-- Exact telescoping identity for `homogWeight`:
`∑_{r < k} g_{r+1}^{(k)} (∑_{j < r + 1} (C(r + 1) - C(j)) + ∑_{h < r + 1} D(h))`
`= (C(k) - C(0)) + ∑_{h < k} D(h) / (h + 1)`. -/
lemma homogWeight_telescope_eq (C D : ℕ → ℝ) (k : ℕ) :
    (∑ r ∈ range k,
        homogWeight k r *
          ((∑ j ∈ range (r + 1), (C (r + 1) - C j)) + ∑ h ∈ range (r + 1), D h)) =
      (C k - C 0) + ∑ h ∈ range k, D h / ((h : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp [homogWeight]
    | succ n =>
      let B : ℕ → ℝ := fun m ↦ (∑ j ∈ range m, (C m - C j)) + ∑ h ∈ range m, D h
      change (∑ r ∈ range (n + 2), homogWeight (n + 2) r * B (r + 1)) =
        (C (n + 2) - C 0) + ∑ h ∈ range (n + 2), D h / ((h : ℝ) + 1)
      change (∑ r ∈ range (n + 1), homogWeight (n + 1) r * B (r + 1)) =
        (C (n + 1) - C 0) + ∑ h ∈ range (n + 1), D h / ((h : ℝ) + 1) at ih
      rw [sum_range_succ, sum_range_succ]
      rw [sum_range_succ] at ih
      have hprefix_eq :
          (∑ r ∈ range n, homogWeight (n + 2) r * B (r + 1)) =
            ∑ r ∈ range n, homogWeight (n + 1) r * B (r + 1) := by
        apply sum_congr rfl
        intro r hr
        have hrn : r < n := mem_range.mp hr
        have h1 : r + 1 < n + 1 := Nat.succ_lt_succ hrn
        have h2 : r + 1 < n + 2 := Nat.lt_succ_of_lt h1
        simp [homogWeight, h1, h2]
      rw [hprefix_eq]
      have hw_old : homogWeight (n + 1) n = 1 / ((n : ℝ) + 1) := by
        simp [homogWeight]
      have hw_mid : homogWeight (n + 2) n = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        have hlt : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
        simp [homogWeight, hlt]
      have hw_last : homogWeight (n + 2) (n + 1) = 1 / ((n : ℝ) + 2) := by
        have hnot : ¬ (n + 1 + 1 < n + 2) := by omega
        simp only [homogWeight, hnot, ↓reduceIte]
        push_cast
        ring
      have hB_diff :
          B (n + 2) - B (n + 1) =
            ((n : ℝ) + 2) * (C (n + 2) - C (n + 1)) + D (n + 1) := by
        dsimp only [B]
        have hC2 : (∑ j ∈ range (n + 2), (C (n + 2) - C j)) =
            ((n : ℝ) + 2) * C (n + 2) - (∑ j ∈ range (n + 1), C j + C (n + 1)) := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_succ]
          push_cast
          ring
        have hC1 : (∑ j ∈ range (n + 1), (C (n + 1) - C j)) =
            ((n : ℝ) + 1) * C (n + 1) - ∑ j ∈ range (n + 1), C j := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
        rw [hC2, hC1, sum_range_succ (f := D) (n + 1)]
        ring
      have hstep :
          homogWeight (n + 2) n * B (n + 1) + homogWeight (n + 2) (n + 1) * B (n + 2) -
              homogWeight (n + 1) n * B (n + 1) =
            (C (n + 2) - C (n + 1)) + D (n + 1) / ((n : ℝ) + 2) := by
        rw [hw_old, hw_mid, hw_last]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
        have hcomb :
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * B (n + 1) +
                1 / ((n : ℝ) + 2) * B (n + 2) -
                1 / ((n : ℝ) + 1) * B (n + 1) =
              (B (n + 2) - B (n + 1)) / ((n : ℝ) + 2) := by
          field_simp
          ring
        rw [hcomb, hB_diff]
        field_simp
      rw [sum_range_succ (f := fun h ↦ D h / ((h : ℝ) + 1)) (n + 1)]
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
        push_cast
        ring
      rw [hcast]
      linarith

/-- **Multi-Source Steiner-Connector Homogenization Theorem (Sharp Constant `1`)**:
For any `k : ℕ`, any player sequence `a` injective on `{0, …, k}`, and any source and destination
connector walks `Qsrc`, `Qdst` (allowing arbitrary Steiner nonterminals),
`C_{a_0}(σ) - C_{a_k}(σ) ≤ ∑_{h < k} (H_{h+1} / (h + 1)) (walkEdgeCost(Qsrc_h) + walkEdgeCost(Qdst_h))`
`  + ∑_{r < k} homogWeight k r · (Φ(σ) - Φ(σ^{(r+1)}))`. -/
theorem multiSource_homogenization_bound
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (k : ℕ) (hinj : ∀ ⦃i j : ℕ⦄, i ≤ k → j ≤ k → a i = a j → i = j) :
    G.playerCost σ (a 0) - G.playerCost σ (a k) ≤
      (∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
            (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h))) +
        ∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ -
              G.rosenthalPotential (G.prefixRerouteProfile σ a Qsrc Qdst (r + 1))) := by
  let C : ℕ → ℝ := fun idx ↦ G.playerCost σ (a idx)
  let D : ℕ → ℝ := fun h ↦
    harmonicSum (h + 1) * (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h))
  have hweighted :
      (∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential (G.prefixRerouteProfile σ a Qsrc Qdst (r + 1)) -
              G.rosenthalPotential σ)) ≤
        ∑ r ∈ range k,
          homogWeight k r *
            ((∑ j ∈ range (r + 1), (C (r + 1) - C j)) + ∑ h ∈ range (r + 1), D h) := by
    apply sum_le_sum
    intro r hr
    have hrk : r + 1 ≤ k := Nat.succ_le_of_lt (mem_range.mp hr)
    have hinj_r : ∀ ⦃i j : ℕ⦄, i ≤ r + 1 → j ≤ r + 1 → a i = a j → i = j :=
      fun _ _ hi hj ↦ hinj (hi.trans hrk) (hj.trans hrk)
    exact mul_le_mul_of_nonneg_left
      (G.rosenthalPotential_prefixReroute_sub_le σ a Qsrc Qdst (r + 1) hinj_r)
      (homogWeight_nonneg k r)
  rw [homogWeight_telescope_eq C D k] at hweighted
  have hD_rewrite :
      (∑ h ∈ range k, D h / ((h : ℝ) + 1)) =
        ∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
            (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
    apply sum_congr rfl
    intro h _
    dsimp only [D]
    ring
  have hpot_neg :
      (∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ -
              G.rosenthalPotential (G.prefixRerouteProfile σ a Qsrc Qdst (r + 1)))) =
        -(∑ r ∈ range k,
            homogWeight k r *
              (G.rosenthalPotential (G.prefixRerouteProfile σ a Qsrc Qdst (r + 1)) -
                G.rosenthalPotential σ)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro r _
    ring
  rw [hD_rewrite] at hweighted
  dsimp only [C] at hweighted
  linarith

/-- Additive `walkCost` corollary of `multiSource_homogenization_bound`. -/
theorem multiSource_homogenization_walkCost_bound
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (k : ℕ) (hinj : ∀ ⦃i j : ℕ⦄, i ≤ k → j ≤ k → a i = a j → i = j) :
    G.playerCost σ (a 0) - G.playerCost σ (a k) ≤
      (∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
            (G.walkCost (Qsrc h) + G.walkCost (Qdst h))) +
        ∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ -
              G.rosenthalPotential (G.prefixRerouteProfile σ a Qsrc Qdst (r + 1))) := by
  have hbase := G.multiSource_homogenization_bound σ a Qsrc Qdst k hinj
  have hle :
      (∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
            (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h))) ≤
        ∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
            (G.walkCost (Qsrc h) + G.walkCost (Qdst h)) := by
    apply sum_le_sum
    intro h _
    apply mul_le_mul_of_nonneg_left
      (add_le_add (G.walkEdgeCost_le_walkCost (Qsrc h)) (G.walkEdgeCost_le_walkCost (Qdst h)))
    exact div_nonneg (harmonicSum_nonneg _) (by positivity)
  linarith

/-- Trivial destination-connector walk when consecutive players in `a` share a common sink. -/
def commonSinkWalk (a : ℕ → Player) (hdst : ∀ h : ℕ, G.dst (a h) = G.dst (a (h + 1))) (h : ℕ) :
    G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))) :=
  hdst h ▸ Walk.nil

private lemma cast_walk_nil_edges {x y : V} (hxy : x = y) :
    ((hxy ▸ Walk.nil : G.graph.Walk x y)).edges = [] := by
  subst hxy
  rfl

lemma commonSinkWalk_edges_empty (a : ℕ → Player)
    (hdst : ∀ h : ℕ, G.dst (a h) = G.dst (a (h + 1))) (h : ℕ) :
    (G.commonSinkWalk a hdst h).edges = [] :=
  G.cast_walk_nil_edges (hdst h)

lemma walkEdgeCost_commonSinkWalk (a : ℕ → Player)
    (hdst : ∀ h : ℕ, G.dst (a h) = G.dst (a (h + 1))) (h : ℕ) :
    G.walkEdgeCost (G.commonSinkWalk a hdst h) = 0 := by
  unfold walkEdgeCost
  rw [G.commonSinkWalk_edges_empty a hdst h]
  simp

/-- **Multicast Steiner-Connector Homogenization Corollary (Sharp Constant `1`)**:
When `a 0, …, a k` share a common destination (`∀ h, G.dst (a h) = G.dst (a (h + 1))`),
`C_{a_0}(σ) - C_{a_k}(σ) ≤ ∑_{h < k} (H_{h+1} / (h + 1)) walkEdgeCost(Qsrc_h)`
`  + ∑_{r < k} homogWeight k r · (Φ(σ) - Φ(σ^{(r+1)}))`,
improving the factor `4` of Freeman–Haney–Panigrahi (*WINE* 2016, Lemma 3 / Theorem 2) to `1` while
allowing arbitrary Steiner vertices along `Qsrc`. -/
theorem multicast_homogenization_bound
    (σ : G.Profile) (a : ℕ → Player)
    (hdst : ∀ h : ℕ, G.dst (a h) = G.dst (a (h + 1)))
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (k : ℕ) (hinj : ∀ ⦃i j : ℕ⦄, i ≤ k → j ≤ k → a i = a j → i = j) :
    G.playerCost σ (a 0) - G.playerCost σ (a k) ≤
      (∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qsrc h)) +
        ∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ -
              G.rosenthalPotential
                (G.prefixRerouteProfile σ a Qsrc (G.commonSinkWalk a hdst) (r + 1))) := by
  have h := G.multiSource_homogenization_bound σ a Qsrc (G.commonSinkWalk a hdst) k hinj
  have hzero :
      (∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
            (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (G.commonSinkWalk a hdst h))) =
        ∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qsrc h) := by
    apply sum_congr rfl
    intro h' _
    rw [G.walkEdgeCost_commonSinkWalk a hdst h', add_zero]
  rwa [hzero] at h

/-- **Finite-Termination Existence of Support-Confined Homogenized Profiles**:
Given any initial profile `σ₀` and any edge envelope `E₀ ⊆ E(G)` containing `supp(σ₀)`, there exists
a profile `σ★` supported entirely in `E₀` with `Φ(σ★) ≤ Φ(σ₀)` that simultaneously satisfies the
exact constant-`1` homogenization inequality along *every* Steiner-connector chain `(a, Qsrc, Qdst)`
whose connector edges lie in `E₀`. -/
theorem exists_homogenized_profile_in_edgeSet
    (σ₀ : G.Profile) (E₀ : Set (Sym2 V))
    (hσ₀ : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ₀ p), e ∈ E₀) :
    ∃ σ_star : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_star p), e ∈ E₀) ∧
      G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ₀ ∧
      ∀ (a : ℕ → Player)
        (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
        (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
        (k : ℕ),
        (∀ ⦃i j : ℕ⦄, i ≤ k → j ≤ k → a i = a j → i = j) →
        (∀ h < k, (∀ e ∈ (Qsrc h).edges, e ∈ E₀) ∧ (∀ e ∈ (Qdst h).edges, e ∈ E₀)) →
        G.playerCost σ_star (a 0) - G.playerCost σ_star (a k) ≤
          ∑ h ∈ range k,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
              (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  let S_prof : Finset G.Profile :=
    univ.filter fun τ : G.Profile ↦ ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ p), e ∈ E₀
  have hσ₀_mem : σ₀ ∈ S_prof := mem_filter.mpr ⟨mem_univ σ₀, hσ₀⟩
  obtain ⟨σ_star, hstar_mem, hstar_min⟩ :=
    exists_min_image S_prof G.rosenthalPotential ⟨σ₀, hσ₀_mem⟩
  have hstar_E₀ : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_star p), e ∈ E₀ :=
    (mem_filter.mp hstar_mem).2
  refine ⟨σ_star, hstar_E₀, hstar_min σ₀ hσ₀_mem, ?_⟩
  intro a Qsrc Qdst k hinj hconn
  have hbase := G.multiSource_homogenization_bound σ_star a Qsrc Qdst k hinj
  have hpot_nonpos :
      (∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ_star -
              G.rosenthalPotential (G.prefixRerouteProfile σ_star a Qsrc Qdst (r + 1)))) ≤ 0 := by
    apply sum_nonpos
    intro r hr
    have hrk : r + 1 ≤ k := Nat.succ_le_of_lt (mem_range.mp hr)
    let τ := G.prefixRerouteProfile σ_star a Qsrc Qdst (r + 1)
    have hτ_mem : τ ∈ S_prof := by
      rw [mem_filter]
      refine ⟨mem_univ τ, fun p e he ↦ ?_⟩
      rcases G.prefixRerouteProfile_support_subset σ_star a Qsrc Qdst (r + 1) p he with
        ⟨q, hq⟩ | ⟨h, hhr, hQ⟩
      · exact hstar_E₀ q e hq
      · have hhk : h < k := Nat.lt_of_lt_of_le hhr hrk
        rcases hQ with hqs | hqd
        · exact (hconn h hhk).1 e hqs
        · exact (hconn h hhk).2 e hqd
    have hmin_τ : G.rosenthalPotential σ_star ≤ G.rosenthalPotential τ :=
      hstar_min τ hτ_mem
    exact mul_nonpos_of_nonneg_of_nonpos (homogWeight_nonneg k r) (by linarith)
  linarith

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
