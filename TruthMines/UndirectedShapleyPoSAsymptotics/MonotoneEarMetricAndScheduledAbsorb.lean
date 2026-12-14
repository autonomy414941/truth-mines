/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.MonotoneSubgraphAndTourAbsorption
import TruthMines.UndirectedShapleyPoSAsymptotics.ExternalSuperEdgeReduction

/-!
# Active-Suffix Critical-Ear Survival, Wrap-Around Ear Exclusion, and Arbitrary-`K` Full-Ball Scheduled Absorption

Builds the trajectory-level ear-cost and full-ball absorption machinery on top of
`MonotoneSubgraphAndTourAbsorption.lean` and `ExternalSuperEdgeReduction.lean`:

1. **Active-Suffix Critical-Ear Survival & Payment Upper Bound
   (`ear_edges_subset_toPath_of_inactive_internals`,
   `exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash`,
   `exists_monotoneSubgraph_equilibrium_under_wrapAround`)**:
   At any `IsEoptLocalMin E_opt σ` profile that is not yet a pure Nash equilibrium, transferring
   the post-ear suffix `P₃` onto an active user's tree suffix `(σ q).1.dropUntil w hw` ensures that
   both pre-ear and post-ear segments have exclusively `σ`-active vertices while all internal
   vertices of `E_ear` are `σ`-inactive. Degree-`2` incidence along `E_ear` then proves that
   loop erasure (`Walk.toPath`) retains **every** edge of `E_ear` with load `1`, yielding
   `walkCost E_ear < playerCost σ u`. Under full-tour wrap-around
   (`rightHarmonicEnd (2 * n) Ref cls α j = 2 * n`, `α ≥ 2`, `j < n`), monotone-subgraph descent
   from `H₀ = E_opt` reaches a pure Nash equilibrium `(H_star, σ_star)` in which **every** external
   edge `e ∈ H_star \ E_opt` satisfies `cost e < (17 / 256) * 256^α`.

2. **Frozen-Activator `E_opt`-Homogenization & Arbitrary-`K` (`K ≥ 25`) Full-Ball Scheduled
   Absorption Dichotomy (`IsFrozenEoptLocalMin`, `exists_isFrozenEoptLocalMin`,
   `isFrozenEoptLocalMin_harmonicRange_playerCost_abs_sub_le`,
   `frozenActivator_fullBall_abandon_or_absorb_potential_lt`)**:
   Keeping a load-`1` activator `i = a (j₁ % n)` frozen on a close segment `W_mid` of cost
   `≥ 256^α` while minimizing Rosenthal potential over `E_opt`-confined moves of all players `≠ i`
   homogenizes any valid harmonic ball `[j₁ + 1, j₁ + K]` (`25 ≤ K < n`) to width `≤ 256^α / 32`.
   Consequently, **either** `i` alone profitably abandons `W_mid` via `Q_step j₁` onto
   `a ((j₁ + 1) % n)` (strictly decreasing `Φ` and returning `W_mid` to load `0`), **or**
   simultaneously absorbing **all `K` players** in `[j₁ + 1, j₁ + K]` onto `(W_pre, W_mid, P_suf)`
   strictly decreases `Φ` by at least `(3287 / 6400) * K * walkEdgeCost W_mid > (1 / 2) * K * walkEdgeCost W_mid`
   (generalizing Freeman–Haney–Panigrahi 2016, Algorithm 1–2 and Lemmas 12–13 to arbitrary graphs
   and arbitrary ball sizes `25 ≤ K < n`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section ActiveSuffixEarSurvivalAndWrapExclusion

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- If vertex `b` does not lie in `W.support`, then no edge of `W` is incident to `b`. -/
private lemma not_mem_edge_of_not_mem_support {G₀ : SimpleGraph V} {x y b : V}
    (W : G₀.Walk x y) (hb : b ∉ W.support) {e : Sym2 V} (he : e ∈ W.edges) :
    b ∉ e := by
  induction W with
  | nil => simp at he
  | @cons u v z hadj rest ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hb
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hrest
    · intro hmem
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hb.1 rfl
      · exact hb.2 (Walk.start_mem_support rest)
    · exact ih hb.2 hrest

/-- Every internal vertex `b` (`b ≠ x`, `b ≠ y`) of a simple path `P : Walk x y` (`P.IsPath`)
is incident to at least two distinct edges in `P.edges`. -/
private lemma two_incident_edges_of_isPath_internal {G₀ : SimpleGraph V} {x y b : V}
    {P : G₀.Walk x y} (hP : P.IsPath) (hb : b ∈ P.support) (hbx : b ≠ x) (hby : b ≠ y) :
    ∃ e₁ ∈ P.edges, ∃ e₂ ∈ P.edges, b ∈ e₁ ∧ b ∈ e₂ ∧ e₁ ≠ e₂ := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hb
    exact False.elim (hbx hb)
  | @cons u v z hadj rest ih =>
    simp only [Walk.support_cons, List.mem_cons] at hb
    rcases hb with rfl | hb_rest
    · exact False.elim (hbx rfl)
    · by_cases hbv : b = v
      · subst hbv
        cases rest with
        | nil => exact False.elim (hby rfl)
        | @cons _ w _ hadj2 rest2 =>
          have hnd : (Walk.cons hadj (Walk.cons hadj2 rest2)).edges.Nodup := hP.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          refine ⟨s(u, b), List.mem_cons_self,
            s(b, w), List.mem_cons_of_mem _ List.mem_cons_self,
            Sym2.mem_mk_right u b, Sym2.mem_mk_left b w, hnd.1.1⟩
      · obtain ⟨e₁, he₁, e₂, he₂, hb₁, hb₂, hne⟩ := ih hP.of_cons hb_rest hbv hby
        exact ⟨e₁, List.mem_cons_of_mem _ he₁, e₂, List.mem_cons_of_mem _ he₂, hb₁, hb₂, hne⟩

/-- List propagation lemma: if `S` holds for at least one element of `L` and holds equivalently on
every adjacent pair in `L`, then `S` holds for all elements of `L`. -/
private lemma list_all_of_exists_and_adj_iff {α : Type*} {L : List α} {S : α → Prop}
    (hex : ∃ a ∈ L, S a)
    (hadj : ∀ (L₁ : List α) (x y : α) (L₂ : List α),
      L = L₁ ++ x :: y :: L₂ → (S x ↔ S y)) :
    ∀ a ∈ L, S a := by
  induction L with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    simp at hmem
  | cons x rest ih =>
    cases rest with
    | nil =>
      rcases hex with ⟨a, ha, hSa⟩
      simp only [List.mem_singleton] at ha
      subst ha
      intro b hb
      simp only [List.mem_singleton] at hb
      rwa [hb]
    | cons y tl =>
      have hxy : S x ↔ S y := hadj [] x y tl rfl
      have hex_rest : ∃ a ∈ y :: tl, S a := by
        rcases hex with ⟨a, ha, hSa⟩
        rcases List.mem_cons.mp ha with rfl | hrest
        · exact ⟨y, List.mem_cons_self, hxy.mp hSa⟩
        · exact ⟨a, hrest, hSa⟩
      have hall_rest : ∀ a ∈ y :: tl, S a :=
        ih hex_rest (fun L₁ u v L₂ heq ↦ hadj (x :: L₁) u v L₂ (by simp [heq]))
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact hxy.mpr (hall_rest y List.mem_cons_self)
      · exact hall_rest a hrest

/-- **Ear-Survival Under Loop Erasure (`Walk.toPath`)**:
If `P_pre : Walk s z` and `P_suf : Walk w t` have all edge endpoints in `A : Set V` (`s ∈ A`,
`t ∈ A`), while `E_ear : Walk z w` is a simple path (`E_ear.IsPath`) whose internal vertices all
lie outside `A`, then whenever `(P_pre.append (E_ear.append P_suf)).toPath` retains at least one
edge of `E_ear`, it retains **every** edge of `E_ear`. -/
lemma ear_edges_subset_toPath_of_inactive_internals
    {G₀ : SimpleGraph V} {A : Set V} {s t z w : V}
    (hs : s ∈ A) (ht : t ∈ A)
    (P_pre : G₀.Walk s z) (E_ear : G₀.Walk z w) (P_suf : G₀.Walk w t)
    (hpre_A : ∀ e ∈ P_pre.edges, ∀ v ∈ e, v ∈ A)
    (hsuf_A : ∀ e ∈ P_suf.edges, ∀ v ∈ e, v ∈ A)
    (hEar_path : E_ear.IsPath)
    (hEar_int : ∀ v ∈ E_ear.support, v = z ∨ v = w ∨ v ∉ A)
    (hex_surv : ∃ e₀ ∈ E_ear.edges,
      e₀ ∈ (P_pre.append (E_ear.append P_suf)).toPath.1.edges) :
    ∀ e ∈ E_ear.edges, e ∈ (P_pre.append (E_ear.append P_suf)).toPath.1.edges := by
  let p := (P_pre.append (E_ear.append P_suf)).toPath
  -- Helper splitting `E_ear` along an edge-list decomposition `E_ear.edges = L₁ ++ e₁ :: e₂ :: L₂`!
  have hsplit_walk :
      ∀ {u₁ u₂ : V} (W : G₀.Walk u₁ u₂) (L₁ : List (Sym2 V)) (e₁ e₂ : Sym2 V)
        (L₂ : List (Sym2 V)),
        W.edges = L₁ ++ e₁ :: e₂ :: L₂ →
        ∃ (x b y : V) (W₁ : G₀.Walk u₁ x) (h₁ : G₀.Adj x b) (h₂ : G₀.Adj b y)
          (W₂ : G₀.Walk y u₂),
          e₁ = s(x, b) ∧ e₂ = s(b, y) ∧
          W = W₁.append (Walk.cons h₁ (Walk.cons h₂ W₂)) := by
    intro u₁ u₂ W L₁
    induction L₁ generalizing u₁ with
    | nil =>
      intro e₁ e₂ L₂ heq
      cases W with
      | nil => simp at heq
      | @cons _ b _ h₁ rest1 =>
        cases rest1 with
        | nil => simp at heq
        | @cons _ y _ h₂ W₂ =>
          simp only [Walk.edges_cons, List.nil_append, List.cons.injEq] at heq
          exact ⟨u₁, b, y, Walk.nil, h₁, h₂, W₂, heq.1.symm, heq.2.1.symm, rfl⟩
    | cons e₀ L₁' ih =>
      intro e₁ e₂ L₂ heq
      cases W with
      | nil => simp at heq
      | @cons _ u_next _ h₀ W_rest =>
        simp only [Walk.edges_cons, List.cons_append, List.cons.injEq] at heq
        obtain ⟨x, b, y, W₁, h₁, h₂, W₂, rfl, rfl, hW_eq⟩ := ih W_rest e₁ e₂ L₂ heq.2
        exact ⟨x, b, y, Walk.cons h₀ W₁, h₁, h₂, W₂, rfl, rfl, by simp [hW_eq]⟩
  refine list_all_of_exists_and_adj_iff hex_surv fun L₁ e₁ e₂ L₂ heq ↦ ?_
  obtain ⟨x, b, y, W₁, h₁, h₂, W₂, rfl, rfl, hEar_eq⟩ := hsplit_walk E_ear L₁ e₁ e₂ L₂ heq
  have hnd_sup : E_ear.support.Nodup := hEar_path.support_nodup
  have hsup_eq : E_ear.support = W₁.support ++ (b :: W₂.support) := by
    rw [hEar_eq, Walk.support_append]
    rfl
  rw [hsup_eq] at hnd_sup
  rcases List.nodup_append.mp hnd_sup with ⟨_, hnd_r, hdisj_lr⟩
  rcases List.nodup_cons.mp hnd_r with ⟨hb_not_W₂, _⟩
  have hb_not_W₁ : b ∉ W₁.support := fun hb₁ ↦ hdisj_lr b hb₁ b List.mem_cons_self rfl
  have hbz : b ≠ z := fun h ↦ hb_not_W₁ (h ▸ Walk.start_mem_support W₁)
  have hbw : b ≠ w := fun h ↦ hb_not_W₂ (h ▸ Walk.end_mem_support W₂)
  have hb_in_Ear : b ∈ E_ear.support := by
    rw [hsup_eq, List.mem_append]
    exact Or.inr List.mem_cons_self
  have hb_notA : b ∉ A :=
    ((hEar_int b hb_in_Ear).resolve_left hbz).resolve_left hbw
  have hbs : b ≠ s := fun h ↦ hb_notA (h ▸ hs)
  have hbt : b ≠ t := fun h ↦ hb_notA (h ▸ ht)
  -- Any edge of `p.1` incident to `b` must be `s(x, b)` or `s(b, y)`!
  have hp_inc : ∀ e ∈ p.1.edges, b ∈ e → e = s(x, b) ∨ e = s(b, y) := by
    intro e hep hbe
    have hsub := Walk.edges_toPath_subset_edges (P_pre.append (E_ear.append P_suf)) hep
    rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hsub
    rcases hsub with hpre | (hear | hsuf)
    · exact False.elim (hb_notA (hpre_A e hpre b hbe))
    · rw [hEar_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_cons,
        List.mem_append, List.mem_cons, List.mem_cons] at hear
      rcases hear with hw₁ | (rfl | rfl | hw₂)
      · exact False.elim (not_mem_edge_of_not_mem_support W₁ hb_not_W₁ hw₁ hbe)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (not_mem_edge_of_not_mem_support W₂ hb_not_W₂ hw₂ hbe)
    · exact False.elim (hb_notA (hsuf_A e hsuf b hbe))
  constructor
  · intro hxb
    have hb_p : b ∈ p.1.support := by
      have h1 := Walk.snd_mem_support_of_mem_edges p.1 hxb
      exact h1
    obtain ⟨f₁, hf₁, f₂, hf₂, hbf₁, hbf₂, hf_ne⟩ :=
      two_incident_edges_of_isPath_internal p.2 hb_p hbs hbt
    rcases hp_inc f₁ hf₁ hbf₁ with rfl | rfl <;> rcases hp_inc f₂ hf₂ hbf₂ with rfl | rfl
    · exact False.elim (hf_ne rfl)
    · exact hf₂
    · exact hf₁
    · exact False.elim (hf_ne rfl)
  · intro hby
    have hb_p : b ∈ p.1.support := Walk.fst_mem_support_of_mem_edges p.1 hby
    obtain ⟨f₁, hf₁, f₂, hf₂, hbf₁, hbf₂, hf_ne⟩ :=
      two_incident_edges_of_isPath_internal p.2 hb_p hbs hbt
    rcases hp_inc f₁ hf₁ hbf₁ with rfl | rfl <;> rcases hp_inc f₂ hf₂ hbf₂ with rfl | rfl
    · exact False.elim (hf_ne rfl)
    · exact hf₁
    · exact hf₂
    · exact False.elim (hf_ne rfl)

variable [Fintype V] {Player : Type*} [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- **Active-Suffix Single Zero-Load Critical-Ear Extraction & Payment Upper Bound**:
At any `IsEoptLocalMin E_opt σ` profile of a multicast game that is not yet a pure Nash equilibrium,
there exist a player `u`, active vertices `z, w`, a simple zero-load critical ear `E_ear : Walk z w`
containing at least one edge outside `E_opt` with all internal vertices inactive in `σ`, and an
**exclusively `σ`-active** suffix `P₃ : Walk w (G.dst u)` such that `p_u' := (takeUntil z ++ E_ear ++ P₃).toPath`
retains **every** edge of `E_ear` at load `1`, strictly decreases `playerCost` and
`rosenthalPotential`, and satisfies `G.walkCost E_ear < G.playerCost σ u`. -/
theorem exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ) (hnot_nash : ¬ G.IsPureNash σ) :
    ∃ (u : Player) (z w : V) (hu : z ∈ (σ u).1.support)
      (_ : G.IsActiveVertex σ w)
      (E_ear : G.graph.Walk z w) (P₃ : G.graph.Walk w (G.dst u)),
      E_ear.IsPath ∧
      (∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0) ∧
      (∃ e ∈ E_ear.edges, e ∉ E_opt) ∧
      (∀ v ∈ E_ear.support, v = z ∨ v = w ∨ ¬ G.IsActiveVertex σ v) ∧
      (∀ e ∈ P₃.edges, ∃ p : Player, e ∈ G.pathEdgeFinset (σ p)) ∧
      let p_u' := (((σ u).1.takeUntil z hu).append (E_ear.append P₃)).toPath
      E_ear.edges.toFinset ⊆ G.pathEdgeFinset p_u' ∧
      G.walkCost E_ear < G.playerCost σ u ∧
      G.playerCost (Function.update σ u p_u') u < G.playerCost σ u ∧
      G.rosenthalPotential (Function.update σ u p_u') < G.rosenthalPotential σ := by
  have hmin_empty : G.IsEoptLocalMin (∅ : Set (Sym2 V)) σ := by
    intro τ hconf
    refine hmin τ fun p e he ↦ ?_
    rcases hconf p e he with hact | hemp
    · exact Or.inl hact
    · exact False.elim hemp
  obtain ⟨u, z, w, hu, hw_act, E_ear, P₃, hEar_path, hEar_zero, _, hEar_int,
    hP₃_empty, hpc_lt, hpot_lt⟩ :=
    G.exists_single_zeroLoad_ear_of_isEoptLocalMin_not_nash hmulticast hmin_empty hnot_nash
  have hP₃_act : ∀ e ∈ P₃.edges, ∃ p : Player, e ∈ G.pathEdgeFinset (σ p) := by
    intro e he
    rcases hP₃_empty e he with hact | hemp
    · exact hact
    · exact False.elim hemp
  let P_pre := (σ u).1.takeUntil z hu
  let p_u' := (P_pre.append (E_ear.append P₃)).toPath
  -- `p_u'` must retain at least one edge `e₀ ∈ E_ear.edges` with `e₀ ∉ E_opt`!
  have hex_not_opt_in_pu : ∃ e₀ ∈ E_ear.edges, e₀ ∉ E_opt ∧ e₀ ∈ p_u'.1.edges := by
    by_contra hno
    push Not at hno
    have hconf : G.EoptConfined E_opt σ (Function.update σ u p_u') := by
      intro p e he
      by_cases hpu : p = u
      · subst hpu
        rw [Function.update_self] at he
        have hedg := (G.mem_pathEdgeFinset p_u' e).mp he
        have hsub := Walk.edges_toPath_subset_edges (P_pre.append (E_ear.append P₃)) hedg
        rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hsub
        rcases hsub with hpre | (hear | hsuf)
        · refine Or.inl ⟨p, ?_⟩
          rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 hu, Walk.edges_append, List.mem_append]
          exact Or.inl hpre
        · by_cases hopt_e : e ∈ E_opt
          · exact Or.inr hopt_e
          · exact False.elim (hno e hear hopt_e hedg)
        · exact Or.inl (hP₃_act e hsuf)
      · rw [Function.update_of_ne hpu] at he
        exact Or.inl ⟨p, he⟩
    linarith [hmin _ hconf]
  rcases hex_not_opt_in_pu with ⟨e₀, he₀_ear, he₀_not_opt, he₀_pu⟩
  -- Helper: any edge active in `σ` has both endpoints in `A := {v | G.IsActiveVertex σ v}`!
  have hedge_act_endpts :
      ∀ {e : Sym2 V}, (∃ p : Player, e ∈ G.pathEdgeFinset (σ p)) →
        ∀ v ∈ e, G.IsActiveVertex σ v := by
    rintro e ⟨p, hep⟩ v hve
    have hedg := (G.mem_pathEdgeFinset (σ p) e).mp hep
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨p, Walk.fst_mem_support_of_mem_edges (σ p).1 hedg⟩
      · exact ⟨p, Walk.snd_mem_support_of_mem_edges (σ p).1 hedg⟩
  have hpre_A : ∀ e ∈ P_pre.edges, ∀ v ∈ e, G.IsActiveVertex σ v := by
    intro e he v hve
    refine hedge_act_endpts ⟨u, ?_⟩ v hve
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u).1 hu, Walk.edges_append, List.mem_append]
    exact Or.inl he
  have hsuf_A : ∀ e ∈ P₃.edges, ∀ v ∈ e, G.IsActiveVertex σ v :=
    fun e he v hve ↦ hedge_act_endpts (hP₃_act e he) v hve
  have hs_A : G.IsActiveVertex σ (G.src u) := ⟨u, Walk.start_mem_support (σ u).1⟩
  have ht_A : G.IsActiveVertex σ (G.dst u) := ⟨u, Walk.end_mem_support (σ u).1⟩
  have hEar_all_pu : ∀ e ∈ E_ear.edges, e ∈ p_u'.1.edges :=
    ear_edges_subset_toPath_of_inactive_internals (A := {v : V | G.IsActiveVertex σ v})
      hs_A ht_A P_pre E_ear P₃ hpre_A hsuf_A hEar_path hEar_int ⟨e₀, he₀_ear, he₀_pu⟩
  have hEar_sub_fin : E_ear.edges.toFinset ⊆ G.pathEdgeFinset p_u' := by
    intro e he
    exact (G.mem_pathEdgeFinset p_u' e).mpr (hEar_all_pu e (List.mem_toFinset.mp he))
  -- Every edge `e ∈ E_ear.edges.toFinset` has load `1` in `Function.update σ u p_u'`!
  let σ' := Function.update σ u p_u'
  have hload_one : ∀ e ∈ E_ear.edges.toFinset, G.edgeLoad σ' e = 1 := by
    intro e he
    have hz0 : G.edgeLoad σ e = 0 := hEar_zero e (List.mem_toFinset.mp he)
    have hset :
        (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) = {u} := by
      ext p
      simp only [σ', mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hpu : p = u
      · subst hpu
        simp [Function.update_self, hEar_sub_fin he]
      · simp only [hpu, iff_false]
        rw [Function.update_of_ne hpu]
        intro hep
        have hpos_l : 0 < G.edgeLoad σ e :=
          card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hep⟩⟩
        omega
    unfold ShapleyNetworkGame.edgeLoad
    rw [hset, card_singleton]
  have hwalk_le_pc : G.walkCost E_ear ≤ G.playerCost σ' u := by
    rw [← G.walkEdgeCost_eq_walkCost_of_isPath E_ear hEar_path]
    unfold ShapleyNetworkGame.walkEdgeCost ShapleyNetworkGame.playerCost
    have hsub_u : E_ear.edges.toFinset ⊆ G.pathEdgeFinset (σ' u) := by
      dsimp only [σ']; rw [Function.update_self]; exact hEar_sub_fin
    have h1 :
        (∑ e ∈ E_ear.edges.toFinset, G.cost e) =
          ∑ e ∈ E_ear.edges.toFinset, G.cost e / (G.edgeLoad σ' e : ℝ) := by
      refine sum_congr rfl fun e he ↦ ?_
      rw [hload_one e he, Nat.cast_one, div_one]
    rw [h1]
    exact sum_le_sum_of_subset_of_nonneg hsub_u fun e _ _ ↦
      div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
  exact ⟨u, z, w, hu, hw_act, E_ear, P₃, hEar_path, hEar_zero,
    ⟨e₀, he₀_ear, he₀_not_opt⟩, hEar_int, hP₃_act, hEar_sub_fin,
    lt_of_le_of_lt hwalk_le_pc hpc_lt, hpc_lt, hpot_lt⟩

/-- **Wrap-Around External-Edge Cost Cap Along Monotone-Subgraph Single-Ear Descent**:
If `rightHarmonicEnd (2 * n) Ref cls α j = 2 * n` (`α ≥ 2`, `j < n`), then monotone-subgraph
single-ear descent from any `H₀ ⊆ edgeFinset` (`E_opt ⊆ ↑H₀`) reaches a pure Nash equilibrium
`(H_star, σ_star)` with `IsEdgeSetGlobalMin H_star σ_star`, `Φ(σ_star) ≤ Φ(σ₀)`, and
**`G.cost e < (17 / 256) * 256^α` for every newly discovered external edge `e ∈ H_star \ H₀`**. -/
theorem exists_monotoneSubgraph_equilibrium_under_wrapAround
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    (H₀ : Finset (Sym2 V)) (hH₀_sub : H₀ ⊆ G.graph.edgeFinset)
    (σ₀ : G.Profile) (hσ₀ : ∀ p : Player, G.pathEdgeFinset (σ₀ p) ⊆ H₀)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_H₀ : ∀ e ∈ Q_left.edges, e ∈ H₀)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_H₀ : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ H₀)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_cost : G.walkEdgeCost Q_left ≤ c_step (2 * Fintype.card Player - 1))
    {α j : ℕ} (hα : 2 ≤ α) (hj : j < Fintype.card Player)
    (hwrap : rightHarmonicEnd (2 * Fintype.card Player)
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j = 2 * Fintype.card Player) :
    ∃ (H_star : Finset (Sym2 V)) (σ_star : G.Profile),
      H₀ ⊆ H_star ∧
      H_star ⊆ G.graph.edgeFinset ∧
      G.IsEdgeSetGlobalMin H_star σ_star ∧
      G.IsPureNash σ_star ∧
      G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ₀ ∧
      (∀ e ∈ H_star \ H₀, G.cost e < (17 / 256 : ℝ) * (256 : ℝ) ^ α) := by
  have hwalk_fin :
      ∀ {x y : V} (W : G.graph.Walk x y), W.edges.toFinset ⊆ G.graph.edgeFinset := by
    intro x y W e he
    have hmem := List.mem_toFinset.mp he
    exact G.graph.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet W hmem)
  suffices hrec :
      ∀ (fuel : ℕ) (H : Finset (Sym2 V)) (σ_init : G.Profile),
        H₀ ⊆ H →
        H ⊆ G.graph.edgeFinset →
        (∀ p : Player, G.pathEdgeFinset (σ_init p) ⊆ H) →
        (∀ e ∈ H \ H₀, G.cost e < (17 / 256 : ℝ) * (256 : ℝ) ^ α) →
        G.graph.edgeFinset.card - H.card ≤ fuel →
        ∃ (H_star : Finset (Sym2 V)) (σ_star : G.Profile),
          H ⊆ H_star ∧
          H_star ⊆ G.graph.edgeFinset ∧
          G.IsEdgeSetGlobalMin H_star σ_star ∧
          G.IsPureNash σ_star ∧
          G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ_init ∧
          (∀ e ∈ H_star \ H₀, G.cost e < (17 / 256 : ℝ) * (256 : ℝ) ^ α) by
    obtain ⟨H_star, σ_star, hsub, hfin, hglob, hnash, hpot, hcap⟩ :=
      hrec (G.graph.edgeFinset.card - H₀.card) H₀ σ₀ Subset.rfl hH₀_sub hσ₀
        (by simp) le_rfl
    exact ⟨H_star, σ_star, hsub, hfin, hglob, hnash, hpot, hcap⟩
  intro fuel
  induction fuel with
  | zero =>
    intro H σ_init _ hH_sub hσ_init hH_cap hfuel0
    have hH_eq : H = G.graph.edgeFinset :=
      eq_of_subset_of_card_le hH_sub (by omega)
    let Prof_H := univ.filter fun τ : G.Profile ↦ ∀ p : Player, G.pathEdgeFinset (τ p) ⊆ H
    obtain ⟨σ_min, hmem_min, hmin_pot⟩ :=
      exists_min_image Prof_H G.rosenthalPotential ⟨σ_init, mem_filter.mpr ⟨mem_univ _, hσ_init⟩⟩
    have hglob : G.IsEdgeSetGlobalMin H σ_min :=
      ⟨(mem_filter.mp hmem_min).2,
        fun τ hτ ↦ hmin_pot τ (mem_filter.mpr ⟨mem_univ τ, hτ⟩)⟩
    have hnash : G.IsPureNash σ_min := by
      intro i p'
      have hupd_H : ∀ p : Player, G.pathEdgeFinset (Function.update σ_min i p' p) ⊆ H := by
        intro p; rw [hH_eq]; exact G.pathEdgeFinset_subset_edgeFinset _
      linarith [hglob.2 (Function.update σ_min i p') hupd_H,
        G.rosenthalPotential_update_sub σ_min i p']
    exact ⟨H, σ_min, Subset.rfl, hH_sub, hglob, hnash, hglob.2 σ_init hσ_init, hH_cap⟩
  | succ k ih =>
    intro H σ_init hH₀_H hH_sub hσ_init hH_cap hfuel
    let Prof_H := univ.filter fun τ : G.Profile ↦ ∀ p : Player, G.pathEdgeFinset (τ p) ⊆ H
    obtain ⟨σ_min, hmem_min, hmin_pot⟩ :=
      exists_min_image Prof_H G.rosenthalPotential ⟨σ_init, mem_filter.mpr ⟨mem_univ _, hσ_init⟩⟩
    have hglob : G.IsEdgeSetGlobalMin H σ_min :=
      ⟨(mem_filter.mp hmem_min).2,
        fun τ hτ ↦ hmin_pot τ (mem_filter.mpr ⟨mem_univ τ, hτ⟩)⟩
    have hpot_init : G.rosenthalPotential σ_min ≤ G.rosenthalPotential σ_init :=
      hglob.2 σ_init hσ_init
    by_cases hnash : G.IsPureNash σ_min
    · exact ⟨H, σ_min, Subset.rfl, hH_sub, hglob, hnash, hpot_init, hH_cap⟩
    · have hmin_H : G.IsEoptLocalMin (↑H : Set (Sym2 V)) σ_min :=
        G.isEoptLocalMin_of_isEdgeSetGlobalMin Subset.rfl hglob
      have hmin_H₀ : G.IsEoptLocalMin (↑H₀ : Set (Sym2 V)) σ_min :=
        G.isEoptLocalMin_of_isEdgeSetGlobalMin (coe_subset.mpr hH₀_H) hglob
      have hpay_cap :
          ∀ p : Player, G.playerCost σ_min p ≤ (17 / 256 : ℝ) * (256 : ℝ) ^ α :=
        G.isEoptLocalMin_playerCost_le_of_rightHarmonicEnd_eq_two_mul hmulticast hcard hmin_H₀
          a hinj hsurj Q_left (fun e he ↦ Or.inr (mem_coe.mpr (hQl_H₀ e he)))
          Q_step (fun s hs e he ↦ Or.inr (mem_coe.mpr (hQ_H₀ s hs e he)))
          c_step hc_nn hc_one hQ_cost hQl_cost hα hj hwrap
      obtain ⟨u, z, w, hu, _, E_ear, P₃, hEar_path, _, ⟨e_new, he_new_ear, he_new_notH⟩, _,
        hP₃_act, _, hEar_lt_u, _, hpot_lt⟩ :=
        G.exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash
          hmulticast hmin_H hnash
      have hEar_lt_cap : G.walkCost E_ear < (17 / 256 : ℝ) * (256 : ℝ) ^ α :=
        lt_of_lt_of_le hEar_lt_u (hpay_cap u)
      let H' : Finset (Sym2 V) := H ∪ E_ear.edges.toFinset
      have hH_sub_H' : H ⊆ H' := subset_union_left
      have hH'_sub : H' ⊆ G.graph.edgeFinset := union_subset hH_sub (hwalk_fin E_ear)
      have hH_lt_H' : H.card < H'.card := by
        apply card_lt_card
        rw [ssubset_iff_subset_not_subset]
        refine ⟨hH_sub_H', fun hrev ↦ he_new_notH ?_⟩
        exact mem_coe.mpr (hrev (mem_union_right H (List.mem_toFinset.mpr he_new_ear)))
      have hcard_H'_le : H'.card ≤ G.graph.edgeFinset.card := card_le_card hH'_sub
      have hH'_cap : ∀ e ∈ H' \ H₀, G.cost e < (17 / 256 : ℝ) * (256 : ℝ) ^ α := by
        intro e he
        rcases mem_sdiff.mp he with ⟨heH', he_notH₀⟩
        rcases mem_union.mp heH' with heH | heEar
        · exact hH_cap e (mem_sdiff.mpr ⟨heH, he_notH₀⟩)
        · have hce_le : G.cost e ≤ G.walkCost E_ear := by
            rw [← G.walkEdgeCost_eq_walkCost_of_isPath E_ear hEar_path]
            exact single_le_sum (fun e' _ ↦ G.cost_nonneg e') heEar
          exact lt_of_le_of_lt hce_le hEar_lt_cap
      let p_u' := (((σ_min u).1.takeUntil z hu).append (E_ear.append P₃)).toPath
      let σ_next := Function.update σ_min u p_u'
      have hσ_next_H' : ∀ p : Player, G.pathEdgeFinset (σ_next p) ⊆ H' := by
        intro p
        by_cases hpu : p = u
        · subst hpu
          dsimp only [σ_next]; rw [Function.update_self]
          intro e he
          have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_u' e).mp he)
          rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hedg
          rcases hedg with hpre | (hear | hsuf)
          · apply mem_union_left
            apply hglob.1 p
            rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_min p).1 hu, Walk.edges_append,
              List.mem_append]
            exact Or.inl hpre
          · exact mem_union_right H (List.mem_toFinset.mpr hear)
          · rcases hP₃_act e hsuf with ⟨q', hq'⟩
            exact mem_union_left _ (hglob.1 q' hq')
        · dsimp only [σ_next]; rw [Function.update_of_ne hpu]
          exact (hglob.1 p).trans hH_sub_H'
      obtain ⟨H_star, σ_star, hH'_star, hstar_sub, hglob_star, hnash_star, hpot_star, hcap_star⟩ :=
        ih H' σ_next (hH₀_H.trans hH_sub_H') hH'_sub hσ_next_H' hH'_cap (by omega)
      exact ⟨H_star, σ_star, hH_sub_H'.trans hH'_star, hstar_sub, hglob_star, hnash_star,
        hpot_star.trans ((le_of_lt hpot_lt).trans hpot_init), hcap_star⟩

end ActiveSuffixEarSurvivalAndWrapExclusion

section FrozenActivatorFullBallAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Local minimum of `rosenthalPotential` under `E_opt`-confined moves that keep a designated
activator player `i_freeze` fixed (`τ i_freeze = σ i_freeze`). -/
def IsFrozenEoptLocalMin (E_opt : Set (Sym2 V)) (i_freeze : Player) (σ : G.Profile) : Prop :=
  ∀ τ : G.Profile, G.EoptConfined E_opt σ τ → τ i_freeze = σ i_freeze →
    G.rosenthalPotential σ ≤ G.rosenthalPotential τ

/-- Starting from any profile `σ₀`, finite potential minimization over `E_opt`-confined profiles
holding `i_freeze` fixed yields a profile `σ` with `EoptConfined E_opt σ₀ σ`,
`σ i_freeze = σ₀ i_freeze`, `Φ(σ) ≤ Φ(σ₀)`, and `IsFrozenEoptLocalMin E_opt i_freeze σ`. -/
theorem exists_isFrozenEoptLocalMin
    (E_opt : Set (Sym2 V)) (i_freeze : Player) (σ₀ : G.Profile) :
    ∃ σ : G.Profile,
      G.EoptConfined E_opt σ₀ σ ∧
      σ i_freeze = σ₀ i_freeze ∧
      G.rosenthalPotential σ ≤ G.rosenthalPotential σ₀ ∧
      G.IsFrozenEoptLocalMin E_opt i_freeze σ := by
  let S_adm : Finset G.Profile :=
    univ.filter fun τ : G.Profile ↦ G.EoptConfined E_opt σ₀ τ ∧ τ i_freeze = σ₀ i_freeze
  have hself : G.EoptConfined E_opt σ₀ σ₀ := fun p _ he ↦ Or.inl ⟨p, he⟩
  have hne : S_adm.Nonempty := ⟨σ₀, mem_filter.mpr ⟨mem_univ _, hself, rfl⟩⟩
  obtain ⟨σ, hσ_mem, hσ_min⟩ := exists_min_image S_adm G.rosenthalPotential hne
  rcases (mem_filter.mp hσ_mem).2 with ⟨hconf₀, hfreeze₀⟩
  refine ⟨σ, hconf₀, hfreeze₀, hσ_min σ₀ (mem_filter.mpr ⟨mem_univ _, hself, rfl⟩), ?_⟩
  intro τ hconf_τ hfreeze_τ
  have htrans : G.EoptConfined E_opt σ₀ τ := by
    intro p e he
    rcases hconf_τ p e he with ⟨q, hq⟩ | hopt
    · exact hconf₀ q e hq
    · exact Or.inr hopt
  exact hσ_min τ (mem_filter.mpr ⟨mem_univ _, htrans, hfreeze_τ.trans hfreeze₀⟩)

/-- Sharp constant-`1` homogenization bound along any player chain `b 0, …, b k` avoiding
`i_freeze` (`∀ t < k, b t ≠ i_freeze`) at any `IsFrozenEoptLocalMin E_opt i_freeze σ` profile. -/
lemma isFrozenEoptLocalMin_homogenization_bound
    {E_opt : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsFrozenEoptLocalMin E_opt i_freeze σ)
    (b : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (b h)) (G.src (b (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (b h)) (G.dst (b (h + 1))))
    (k : ℕ)
    (hb_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b x = b y → x = y)
    (hb_ne : ∀ t < k, b t ≠ i_freeze)
    (hQ_safe : ∀ h < k,
      (∀ e ∈ (Qsrc h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) ∧
      (∀ e ∈ (Qdst h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)) :
    G.playerCost σ (b 0) - G.playerCost σ (b k) ≤
      ∑ h ∈ range k,
        (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
          (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  have hbase := G.multiSource_homogenization_bound σ b Qsrc Qdst k hb_inj
  have hnonpos :
      (∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ -
              G.rosenthalPotential (G.prefixRerouteProfile σ b Qsrc Qdst (r + 1)))) ≤ 0 := by
    apply sum_nonpos
    intro r hr
    have hrk : r + 1 ≤ k := Nat.succ_le_of_lt (mem_range.mp hr)
    let τ_r := G.prefixRerouteProfile σ b Qsrc Qdst (r + 1)
    have hconf_r : G.EoptConfined E_opt σ τ_r := by
      intro p e he
      exact (G.prefixRerouteProfile_support_subset σ b Qsrc Qdst (r + 1) p he).elim
        Or.inl
        (fun ⟨h, hhr, hQ⟩ ↦ hQ.elim
          (fun hsrc ↦ (hQ_safe h (lt_of_lt_of_le hhr hrk)).1 e hsrc)
          (fun hdst ↦ (hQ_safe h (lt_of_lt_of_le hhr hrk)).2 e hdst))
    have hfreeze_r : τ_r i_freeze = σ i_freeze :=
      G.prefixRerouteProfile_of_forall_ne σ b Qsrc Qdst (r + 1)
        (fun j hj ↦ hb_ne j (lt_of_lt_of_le hj hrk))
    have hpot_le : G.rosenthalPotential σ - G.rosenthalPotential τ_r ≤ 0 :=
      sub_nonpos.mpr (hmin τ_r hconf_r hfreeze_r)
    exact mul_nonpos_of_nonneg_of_nonpos (homogWeight_nonneg k r) hpot_le
  linarith

/-- Two-sided payment homogenization `|C(a_mod j_L) - C(a_mod j_R)| ≤ 256^α / 32` across any valid
harmonic subrange `[j_L, j_R]` (`j_R ≤ 2 * n`, `j_R - j_L < n`) disjoint from `i_freeze`
(`∀ t ≤ j_R - j_L, a ((j_L + t) % n) ≠ i_freeze`) at any `IsFrozenEoptLocalMin` profile. -/
theorem isFrozenEoptLocalMin_harmonicRange_playerCost_abs_sub_le
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    {E_opt : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsFrozenEoptLocalMin E_opt i_freeze σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j_L j_R : ℕ} (hj_R : j_R ≤ 2 * Fintype.card Player)
    (hspan : j_R - j_L < Fintype.card Player)
    (hne_freeze : ∀ t ≤ j_R - j_L, a ((j_L + t) % Fintype.card Player) ≠ i_freeze)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j_L j_R) :
    let n := Fintype.card Player
    |G.playerCost σ (a (j_L % n)) - G.playerCost σ (a (j_R % n))| ≤
      (256 : ℝ) ^ α / 32 := by
  let n := Fintype.card Player
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hj_LR : j_L ≤ j_R := hval.1
  let k := j_R - j_L
  have hj_R_eq : j_L + k = j_R := Nat.add_sub_of_le hj_LR
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  have hinj_seg : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k →
      a ((j_L + x) % n) = a ((j_L + y) % n) → x = y := by
    intro x y hx hy heq
    have hmod_eq : (j_L + x) % n = (j_L + y) % n :=
      hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hxk : x < n := lt_of_le_of_lt hx hspan
    have hyk : y < n := lt_of_le_of_lt hy hspan
    have hdx := (Nat.div_add_mod (j_L + x) n).symm
    have hdy := (Nat.div_add_mod (j_L + y) n).symm
    rw [hmod_eq] at hdx
    rcases lt_trichotomy ((j_L + x) / n) ((j_L + y) / n) with hlt | heq_q | hgt
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm; omega
    · rw [heq_q] at hdx; omega
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm; omega
  have hone_dir :
      ∀ (b : ℕ → Player)
        (Qb : ∀ h : ℕ, G.graph.Walk (G.src (b h)) (G.src (b (h + 1))))
        (idx : ℕ → ℕ),
        (∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b x = b y → x = y) →
        (∀ t < k, b t ≠ i_freeze) →
        (∀ h < k, ∀ e ∈ (Qb h).edges,
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) →
        (∀ h < k, G.walkEdgeCost (Qb h) ≤ c_step (idx h)) →
        (∀ h < k, idx h ∈ Ico j_L j_R) →
        (∀ ⦃h₁ h₂ : ℕ⦄, h₁ < k → h₂ < k → idx h₁ = idx h₂ → h₁ = h₂) →
        G.playerCost σ (b 0) - G.playerCost σ (b k) ≤ (256 : ℝ) ^ α / 32 := by
    intro b Qb idx hb_inj hb_ne hQb_safe hQb_cost hidx_mem hidx_inj
    let Qdst_b : ∀ h : ℕ, G.graph.Walk (G.dst (b h)) (G.dst (b (h + 1))) :=
      G.commonSinkWalk b (fun h ↦ (hmulticast (b h)).trans (hmulticast (b (h + 1))).symm)
    have hhom :=
      G.isFrozenEoptLocalMin_homogenization_bound hmin b Qb Qdst_b k hb_inj hb_ne
        (fun h hh ↦ ⟨hQb_safe h hh, by simp [Qdst_b, G.commonSinkWalk_edges_empty]⟩)
    let F_act := (range k).filter fun h ↦ idx h ∈ Ref
    have hsum_filt :
        (∑ h ∈ range k,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
              (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) ≤
          ∑ h ∈ F_act,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h) := by
      have hsplit :
          (∑ h ∈ range k,
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
                (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) =
            ∑ h ∈ range k,
              if idx h ∈ Ref then
                (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qb h)
              else 0 := by
        refine sum_congr rfl fun h hh ↦ ?_
        have hlt_k : h < k := mem_range.mp hh
        rw [show G.walkEdgeCost (Qdst_b h) = 0 from G.walkEdgeCost_commonSinkWalk _ _ h, add_zero]
        by_cases href : idx h ∈ Ref
        · simp [href]
        · simp only [href, ↓reduceIte]
          have hidx_lt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt_k)).2 hj_R
          have hnot_pos : ¬ (0 < c_step (idx h)) := fun hp ↦
            href (mem_filter.mpr ⟨mem_range.mpr hidx_lt_m, hp⟩)
          have hc0 : c_step (idx h) = 0 :=
            le_antisymm (le_of_not_gt hnot_pos) (hc_nn (idx h) hidx_lt_m)
          have hwe0 : G.walkEdgeCost (Qb h) = 0 :=
            le_antisymm ((hQb_cost h hlt_k).trans_eq hc0) (G.walkEdgeCost_nonneg _)
          rw [hwe0, mul_zero]
      rw [hsplit, ← sum_filter]
      refine sum_le_sum fun h hh ↦ ?_
      have hlt_k : h < k := mem_range.mp (mem_of_mem_filter _ hh)
      exact mul_le_mul_of_nonneg_left (hQb_cost h hlt_k)
        (div_nonneg (harmonicSum_nonneg _) (by positivity))
    have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := by
      intro h hh
      rcases mem_filter.mp hh with ⟨hrk, href⟩
      have hico := hidx_mem h (mem_range.mp hrk)
      have hcls2 : cls (idx h) + 2 ≤ α := hval.2.1 (idx h) (mem_inter.mpr ⟨hico, href⟩)
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to hmaps
      (fun h ↦ (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))] at hsum_filt
    have hfib_le :
        (∑ β ∈ range (α - 1),
            ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
          ∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      refine sum_le_sum fun β _ ↦ ?_
      let F_β := F_act.filter fun x ↦ cls (idx x) = β
      have h1 :
          (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
            ∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * (256 : ℝ) ^ (β + 1) := by
        refine sum_le_sum fun h hh ↦ ?_
        rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨_, href⟩
        rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
        have hone_c : 1 ≤ c_step (idx h) := hc_one (idx h) (mem_range.mp hrm) hpos_c
        have hlt_256 := (dyadicClass256_spec hone_c).2
        change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
        rw [hcls_eq] at hlt_256
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256)
          (div_nonneg (harmonicSum_nonneg _) (by positivity))
      rw [← sum_mul] at h1
      have hrearr := weighted_harmonic_rearrangement_le F_β
      have hcard_le :
          F_β.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card := by
        have himg_sub :
            F_β.image idx ⊆ ((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β := by
          intro s hs
          obtain ⟨h, hh, rfl⟩ := mem_image.mp hs
          rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
          rcases mem_filter.mp hFact with ⟨hrk, href⟩
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem h (mem_range.mp hrk), href⟩, hcls_eq⟩
        have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := by
          intro h₁ hh₁ h₂ hh₂ heq
          have hk₁ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₁))
          have hk₂ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₂))
          exact hidx_inj hk₁ hk₂ heq
        rw [← card_image_of_injOn hinj_on]
        exact card_le_card himg_sub
      have hH_le :
          (harmonicSum F_β.card) ^ 2 ≤
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
        have hm := harmonicSum_mono hcard_le
        have hnn := harmonicSum_nonneg F_β.card
        nlinarith
      calc (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))
          ≤ (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1))) * (256 : ℝ) ^ (β + 1) := h1
        _ ≤ (harmonicSum F_β.card) ^ 2 * (256 : ℝ) ^ (β + 1) :=
            mul_le_mul_of_nonneg_right hrearr (by positivity)
        _ = (256 : ℝ) ^ (β + 1) * (harmonicSum F_β.card) ^ 2 := mul_comm _ _
        _ ≤ (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · let b_rev : ℕ → Player := fun t ↦ a ((j_L + (k - min t k)) % n)
    let idx_rev : ℕ → ℕ := fun h ↦ j_L + (k - 1 - h)
    let Qb_rev : ∀ h : ℕ, G.graph.Walk (G.src (b_rev h)) (G.src (b_rev (h + 1))) := fun h ↦
      if hh : h < k then
        have h1 : j_L + (k - min h k) = idx_rev h + 1 := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.le_of_lt hh)]; omega
        have h2 : j_L + (k - min (h + 1) k) = idx_rev h := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hh)]; omega
        G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h2.symm)
          ((G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm)
            (Q_step (idx_rev h)))).reverse
      else
        have h1 : min h k = k := Nat.min_eq_right (Nat.le_of_not_lt hh)
        have h2 : min (h + 1) k = k := Nat.min_eq_right (by omega)
        G.castDstWalk (by dsimp only [b_rev]; rw [h1, h2]) Walk.nil
    have hbrev_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_rev x = b_rev y → x = y := by
      intro x y hx hy heq
      dsimp only [b_rev] at heq
      rw [Nat.min_eq_left hx, Nat.min_eq_left hy] at heq
      have hsub_eq := hinj_seg (Nat.sub_le k x) (Nat.sub_le k y) heq
      omega
    have hbrev_ne : ∀ t < k, b_rev t ≠ i_freeze := by
      intro t ht
      dsimp only [b_rev]
      rw [Nat.min_eq_left (Nat.le_of_lt ht)]
      exact hne_freeze (k - t) (Nat.sub_le k t)
    have hQb_rev_safe : ∀ h < k, ∀ e ∈ (Qb_rev h).edges,
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt := by
      intro h hh e he
      dsimp only [Qb_rev] at he
      rw [dite_eq_left_of_eq_true (eq_true hh), G.castDstWalk_edges, Walk.edges_reverse,
        G.castDstWalk_edges, List.mem_reverse] at he
      exact hQ_safe (idx_rev h) (by dsimp only [idx_rev]; omega) e he
    have hQb_rev_cost : ∀ h < k, G.walkEdgeCost (Qb_rev h) ≤ c_step (idx_rev h) := by
      intro h hh
      have hedg : (Qb_rev h).edges.toFinset = (Q_step (idx_rev h)).edges.toFinset := by
        ext e
        simp only [List.mem_toFinset, Qb_rev, dite_eq_left_of_eq_true (eq_true hh),
          G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse]
      have heq_ec : G.walkEdgeCost (Qb_rev h) = G.walkEdgeCost (Q_step (idx_rev h)) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact hQ_cost (idx_rev h) (by dsimp only [idx_rev]; omega)
    have hrev := hone_dir b_rev Qb_rev idx_rev hbrev_inj hbrev_ne hQb_rev_safe hQb_rev_cost
      (fun h hh ↦ mem_Ico.mpr ⟨by dsimp only [idx_rev]; omega, by dsimp only [idx_rev]; omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by dsimp only [idx_rev] at heq; omega)
    have hb0 : b_rev 0 = a (j_R % n) := by
      dsimp only [b_rev]; rw [Nat.zero_min, Nat.sub_zero, hj_R_eq]
    have hbk : b_rev k = a (j_L % n) := by
      dsimp only [b_rev]; rw [Nat.min_self, Nat.sub_self, Nat.add_zero]
    rw [hb0, hbk] at hrev
    linarith
  · let b_fwd : ℕ → Player := fun t ↦ a ((j_L + min t k) % n)
    let idx_fwd : ℕ → ℕ := fun h ↦ j_L + h
    let Qb_fwd : ∀ h : ℕ, G.graph.Walk (G.src (b_fwd h)) (G.src (b_fwd (h + 1))) := fun h ↦
      if hh : h < k then
        have h1 : j_L + min h k = idx_fwd h := by
          dsimp only [idx_fwd]; rw [Nat.min_eq_left (Nat.le_of_lt hh)]
        have h2 : j_L + min (h + 1) k = idx_fwd h + 1 := by
          dsimp only [idx_fwd]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hh)]; omega
        G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h2.symm)
          ((G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm)
            (Q_step (idx_fwd h)).reverse)).reverse
      else
        have h1 : min h k = k := Nat.min_eq_right (Nat.le_of_not_lt hh)
        have h2 : min (h + 1) k = k := Nat.min_eq_right (by omega)
        G.castDstWalk (by dsimp only [b_fwd]; rw [h1, h2]) Walk.nil
    have hbfwd_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_fwd x = b_fwd y → x = y := by
      intro x y hx hy heq
      dsimp only [b_fwd] at heq
      rw [Nat.min_eq_left hx, Nat.min_eq_left hy] at heq
      exact hinj_seg hx hy heq
    have hbfwd_ne : ∀ t < k, b_fwd t ≠ i_freeze := by
      intro t ht
      dsimp only [b_fwd]
      rw [Nat.min_eq_left (Nat.le_of_lt ht)]
      exact hne_freeze t (Nat.le_of_lt ht)
    have hQb_fwd_safe : ∀ h < k, ∀ e ∈ (Qb_fwd h).edges,
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt := by
      intro h hh e he
      dsimp only [Qb_fwd] at he
      rw [dite_eq_left_of_eq_true (eq_true hh), G.castDstWalk_edges, Walk.edges_reverse,
        G.castDstWalk_edges, Walk.edges_reverse, List.reverse_reverse] at he
      exact hQ_safe (idx_fwd h) (by dsimp only [idx_fwd]; omega) e he
    have hQb_fwd_cost : ∀ h < k, G.walkEdgeCost (Qb_fwd h) ≤ c_step (idx_fwd h) := by
      intro h hh
      have hedg : (Qb_fwd h).edges.toFinset = (Q_step (idx_fwd h)).edges.toFinset := by
        ext e
        simp only [List.mem_toFinset, Qb_fwd, dite_eq_left_of_eq_true (eq_true hh),
          G.castDstWalk_edges, Walk.edges_reverse, List.reverse_reverse]
      have heq_ec : G.walkEdgeCost (Qb_fwd h) = G.walkEdgeCost (Q_step (idx_fwd h)) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact hQ_cost (idx_fwd h) (by dsimp only [idx_fwd]; omega)
    have hfwd := hone_dir b_fwd Qb_fwd idx_fwd hbfwd_inj hbfwd_ne hQb_fwd_safe hQb_fwd_cost
      (fun h hh ↦ mem_Ico.mpr ⟨by dsimp only [idx_fwd]; omega, by dsimp only [idx_fwd]; omega⟩)
      (fun h₁ h₂ _ _ heq ↦ by dsimp only [idx_fwd] at heq; omega)
    have hb0 : b_fwd 0 = a (j_L % n) := by
      dsimp only [b_fwd]; rw [Nat.zero_min, Nat.add_zero]
    have hbk : b_fwd k = a (j_R % n) := by
      dsimp only [b_fwd]; rw [Nat.min_self, hj_R_eq]
    rwa [hb0, hbk] at hfwd

/-- **Frozen-Activator Arbitrary-`K` (`25 ≤ K < n`) Full-Ball Scheduled Absorption Dichotomy**:
Suppose `i = a (j₁ % n)` is the **sole active user** (`∀ e ∈ W_mid.edges.toFinset, edgeLoad σ e = 1`)
of a close walk segment `W_mid` (`(256 : ℝ)^α ≤ walkEdgeCost W_mid`, `2 ≤ α`,
`walkEdgeCost W_pre ≤ 2 * walkEdgeCost W_mid`, `Disjoint W_mid P_suf`), `σ` satisfies
`IsFrozenEoptLocalMin E_opt i σ`, and `[j₁, j₁ + K]` (`25 ≤ K < n`, `j₁ + K ≤ 2 * n`) satisfies
`IsValidHarmonicRange Ref cls α j₁ (j₁ + K)`. Then **either**:
1. **(Solo Abandonment)**: `i` alone profitably deviates via `Q_step j₁` onto `q₀ = a ((j₁ + 1) % n)`,
   strictly decreasing `rosenthalPotential` via an `EoptConfined E_opt σ` move that deletes `W_mid`
   back to load `0`, **or**
2. **(Full-`K` Ball Absorption)**: simultaneously absorbing **all `K` players**
   `q t = a (((j₁ + t) + 1) % n)` (`0 ≤ t < K`) onto `(W_pre, W_mid, P_suf)` via an
   `EoptConfined E_opt σ` move strictly decreases `rosenthalPotential` by more than
   `(1 / 2) * (K : ℝ) * walkEdgeCost W_mid` (`3287 / 6400 > 1 / 2`). -/
theorem frozenActivator_fullBall_abandon_or_absorb_potential_lt
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ K : ℕ} (hα : 2 ≤ α) (hK25 : 25 ≤ K) (hK_lt : K < Fintype.card Player)
    (hjK : j₁ + K ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (hmin : G.IsFrozenEoptLocalMin E_opt (a (j₁ % Fintype.card Player)) σ)
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hload1 : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ e = 1)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    (∃ τ_ab : G.Profile,
      G.EoptConfined E_opt σ τ_ab ∧
      (∀ p : Player, p ≠ a (j₁ % Fintype.card Player) → τ_ab p = σ p) ∧
      (∀ e ∈ W_mid.edges.toFinset, e ∉ (Q_step j₁).edges.toFinset → G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ) ∨
    (∃ τ_abs : G.Profile,
      G.EoptConfined E_opt σ τ_abs ∧
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ <
        -(1 / 2 : ℝ) * (K : ℝ) * G.walkEdgeCost W_mid) := by
  let n := Fintype.card Player
  have hcard : 0 < n := by omega
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let i : Player := a (j₁ % n)
  let q : ℕ → Player := fun t ↦ a (((j₁ + t) + 1) % n)
  have hdst : ∀ t < K, G.dst (q t) = G.dst i :=
    fun t _ ↦ (hmulticast (q t)).trans (hmulticast i).symm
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
  have hq_inj : ∀ ⦃x y : ℕ⦄, x < K → y < K → q x = q y → x = y := by
    intro x y hx hy heq
    dsimp only [q] at heq
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    have h1 := hmod_inj (by omega : x + 1 ≤ K) (by omega : y + 1 ≤ K) heq
    omega
  have hq_ne_i : ∀ t < K, q t ≠ i := by
    intro t ht heq
    dsimp only [q, i] at heq
    rw [Nat.add_assoc, show j₁ % n = (j₁ + 0) % n by simp] at heq
    have h1 := hmod_inj (by omega : t + 1 ≤ K) (by omega : 0 ≤ K) heq
    omega
  -- Candidate 1: Solo abandonment `p_ab` of `i` via `Q_step j₁` onto `q₀ = a ((j₁ + 1) % n)`!
  let q₀ : Player := a ((j₁ + 1) % n)
  have hq0_eq : q 0 = q₀ := by
    change a (((j₁ + 0) + 1) % n) = a ((j₁ + 1) % n)
    rw [Nat.add_zero]
  have hq₀_ne_i : q₀ ≠ i := by
    rw [← hq0_eq]; exact hq_ne_i 0 (by omega)
  have hdst_q₀ : G.dst q₀ = G.dst i := (hmulticast q₀).trans (hmulticast i).symm
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    ((Q_step j₁).append (G.castDstWalk hdst_q₀ (σ q₀).1)).toPath
  let τ_ab : G.Profile := Function.update σ i p_ab
  have hconf_ab : G.EoptConfined E_opt σ τ_ab := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq₀
      · exact hQ_safe j₁ (by omega) e hQ
      · exact Or.inl ⟨q₀, (G.mem_pathEdgeFinset (σ q₀) e).mpr hq₀⟩
    · dsimp only [τ_ab] at he
      rw [Function.update_of_ne hpi] at he
      exact Or.inl ⟨p, he⟩
  -- Any `e ∈ W_mid` has load `1` in `σ` (sole user `i`), so no player `p ≠ i` uses `e` in `σ`!
  have hsole_i : ∀ e ∈ W_mid.edges.toFinset, ∀ p : Player, p ≠ i → e ∉ G.pathEdgeFinset (σ p) := by
    intro e he p hpi hep
    have hei : e ∈ G.pathEdgeFinset (σ i) := hWmid_i he
    have hsub2 : ({p, i} : Finset Player) ⊆
        univ.filter (fun p' : Player ↦ e ∈ G.pathEdgeFinset (σ p')) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxi
      · exact mem_filter.mpr ⟨mem_univ _, hep⟩
      · rw [mem_singleton.mp hxi]; exact mem_filter.mpr ⟨mem_univ _, hei⟩
    have h2 : 2 ≤ G.edgeLoad σ e := by
      unfold ShapleyNetworkGame.edgeLoad
      calc 2 = ({p, i} : Finset Player).card := (card_pair hpi).symm
        _ ≤ _ := card_le_card hsub2
    have h1 := hload1 e he
    omega
  by_cases hab_imp : G.rosenthalPotential τ_ab < G.rosenthalPotential σ
  · left
    refine ⟨τ_ab, hconf_ab, fun p hpi ↦ Function.update_of_ne hpi _ _, ?_, hab_imp⟩
    intro e he hnotQ
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at hep; rw [Function.update_self] at hep
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp hep)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq₀
      · exact hnotQ (List.mem_toFinset.mpr hQ)
      · exact hsole_i e he q₀ hq₀_ne_i ((G.mem_pathEdgeFinset (σ q₀) e).mpr hq₀)
    · dsimp only [τ_ab] at hep; rw [Function.update_of_ne hpi] at hep
      exact hsole_i e he p hpi hep
  · -- `¬ hab_imp`: `Φ(σ) ≤ Φ(τ_ab)`, so `C_i(σ) ≤ C_i(τ_ab) ≤ walkEdgeCost (Q_step j₁) + C_{q₀}(σ)`!
    right
    push Not at hab_imp
    have hpc_i_le_ab : G.playerCost σ i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ =
        G.playerCost τ_ab i - G.playerCost σ i at hex
      linarith
    -- Upper bound `G.playerCost τ_ab i ≤ G.walkEdgeCost (Q_step j₁) + G.playerCost σ q₀`!
    have hpc_ab_le :
        G.playerCost τ_ab i ≤ G.walkEdgeCost (Q_step j₁) + G.playerCost σ q₀ := by
      have hsub_ab :
          G.pathEdgeFinset (τ_ab i) ⊆
            (Q_step j₁).edges.toFinset ∪ G.pathEdgeFinset (σ q₀) := by
        dsimp only [τ_ab]; rw [Function.update_self]
        intro e he
        have hs := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hs
        rcases hs with hQ | hq₀
        · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
        · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ q₀) e).mpr hq₀)
      have hpoint_ab :
          ∀ e ∈ G.pathEdgeFinset (τ_ab i),
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
              (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ q₀) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) := by
        intro e he
        have hl_ab_pos : 1 ≤ G.edgeLoad τ_ab e :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, he⟩⟩
        by_cases heq₀ : e ∈ G.pathEdgeFinset (σ q₀)
        · -- Every player `p` using `e` in `σ` still uses `e` in `τ_ab` (`p ≠ i` unchanged, `p = i` has `he`)!
          have hl_ge : G.edgeLoad σ e ≤ G.edgeLoad τ_ab e := by
            unfold ShapleyNetworkGame.edgeLoad
            refine card_le_card fun p hp ↦ ?_
            have hep := (mem_filter.mp hp).2
            rw [mem_filter]
            refine ⟨mem_univ p, ?_⟩
            by_cases hpi : p = i
            · rwa [hpi]
            · dsimp only [τ_ab]; rwa [Function.update_of_ne hpi]
          have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
            Nat.cast_pos.mpr (card_pos.mpr ⟨q₀, mem_filter.mpr ⟨mem_univ q₀, heq₀⟩⟩)
          have hdiv_le :
              G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ e : ℝ) :=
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
                (if e ∈ G.pathEdgeFinset (σ q₀) then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ q₀) then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl])
        _ = G.walkEdgeCost (Q_step j₁) +
              ∑ e ∈ G.pathEdgeFinset (σ q₀), G.cost e / (G.edgeLoad σ e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr]
              intro e he
              exact G.graph.mem_edgeFinset.mpr
                (Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp he))
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ q₀))]
    -- Bound `G.walkEdgeCost (Q_step j₁) ≤ (1 / 256) * 256^α`!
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
    have hi_sub_q₀ : G.playerCost σ i - G.playerCost σ q₀ ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
      linarith
    -- Frozen-activator homogenization across `[j₁ + 1, (j₁ + 1) + t]` for all `t < K`!
    have hhom_qt :
        ∀ t ∈ range K,
          G.playerCost σ i - G.playerCost σ (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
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
        G.isFrozenEoptLocalMin_harmonicRange_playerCost_abs_sub_le hmulticast hcard hmin
          a hinj Q_step hQ_safe c_step hc_nn hc_one hQ_cost
          (j_L := j₁ + 1) (j_R := (j₁ + 1) + t) (by omega) (by omega) hne_fr hval_t
      have hq_t_eq : a (((j₁ + 1) + t) % n) = q t := by
        dsimp only [q]; congr 2; omega
      change |G.playerCost σ q₀ - G.playerCost σ (a (((j₁ + 1) + t) % n))| ≤
        (256 : ℝ) ^ α / 32 at habs_t
      rw [hq_t_eq] at habs_t
      have hdiff_t := (abs_le.mp habs_t).2
      linarith
    -- Candidate 2: Simultaneous full-`K` ball absorption `τ_abs`!
    let Q_conn : ∀ h : ℕ,
        G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h)
      | 0 => (Q_step j₁).reverse
      | h' + 1 => (Q_step (j₁ + (h' + 1))).reverse
    have hQ_conn_cost :
        ∀ h < K, G.walkEdgeCost (Q_conn h) = G.walkEdgeCost (Q_step (j₁ + h)) := by
      intro h _
      have hrev_ec : ∀ {x y : V} (P : G.graph.Walk x y),
          G.walkEdgeCost P.reverse = G.walkEdgeCost P := by
        intro x y P; unfold walkEdgeCost
        have hs : P.reverse.edges.toFinset = P.edges.toFinset := by
          ext e; simp [Walk.edges_reverse]
        rw [hs]
      cases h with
      | zero => exact hrev_ec (Q_step j₁)
      | succ h' => exact hrev_ec (Q_step (j₁ + (h' + 1)))
    have hQ_conn_safe :
        ∀ h < K, ∀ e ∈ (Q_conn h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt := by
      intro h hh e he
      have hrev_mem : ∀ {x y : V} (P : G.graph.Walk x y), e ∈ P.reverse.edges → e ∈ P.edges := by
        intro x y P hP; rwa [Walk.edges_reverse, List.mem_reverse] at hP
      cases h with
      | zero => exact hQ_safe j₁ (by omega) e (hrev_mem _ he)
      | succ h' => exact hQ_safe (j₁ + (h' + 1)) (by omega) e (hrev_mem _ he)
    let τ_abs := G.tourChainBridgeAbsorbProfile σ W_pre W_mid P_suf K q hdst Q_conn
    have hconf_abs : G.EoptConfined E_opt σ τ_abs :=
      G.eoptConfined_tourChainBridgeAbsorbProfile E_opt σ W_pre W_mid P_suf K q hdst Q_conn
        hWpre_i hWmid_i hPsuf_i hQ_conn_safe
    have habs :=
      G.rosenthalPotential_tourChainBridgeAbsorb_sub_le σ W_pre W_mid P_suf K q hdst Q_conn
        hq_inj hq_ne_i hWmid_i hPsuf_i
    -- Bound connector sharing term `∑ h < K, H_{K - h} * walkEdgeCost (Q_conn h) ≤ K * (256^α / 32)`!
    let F_act := (range K).filter fun h ↦ j₁ + h ∈ Ref
    have hconn_filt :
        (∑ h ∈ range K, harmonicSum (K - h) * G.walkEdgeCost (Q_conn h)) ≤
          ∑ h ∈ F_act, harmonicSum (K - h) * c_step (j₁ + h) := by
      have hsplit :
          (∑ h ∈ range K, harmonicSum (K - h) * G.walkEdgeCost (Q_conn h)) =
            ∑ h ∈ range K,
              if j₁ + h ∈ Ref then harmonicSum (K - h) * G.walkEdgeCost (Q_step (j₁ + h))
              else 0 := by
        refine sum_congr rfl fun h hh ↦ ?_
        have hlt : h < K := mem_range.mp hh
        rw [hQ_conn_cost h hlt]
        by_cases href : j₁ + h ∈ Ref
        · simp [href]
        · simp only [href, ↓reduceIte]
          have hlt_m : j₁ + h < m := by omega
          have hnot_pos : ¬ (0 < c_step (j₁ + h)) := fun hp ↦
            href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
          have hc0 : c_step (j₁ + h) = 0 :=
            le_antisymm (le_of_not_gt hnot_pos) (hc_nn (j₁ + h) hlt_m)
          have hwe0 : G.walkEdgeCost (Q_step (j₁ + h)) = 0 :=
            le_antisymm ((hQ_cost (j₁ + h) hlt_m).trans_eq hc0) (G.walkEdgeCost_nonneg _)
          rw [hwe0, mul_zero]
      rw [hsplit, ← sum_filter]
      refine sum_le_sum fun h hh ↦ ?_
      have hlt : h < K := mem_range.mp (mem_of_mem_filter _ hh)
      exact mul_le_mul_of_nonneg_left (hQ_cost (j₁ + h) (by omega)) (harmonicSum_nonneg _)
    have hmaps : ∀ h ∈ F_act, cls (j₁ + h) ∈ range (α - 1) := by
      intro h hh
      rcases mem_filter.mp hh with ⟨hrK, href⟩
      have hlt : h < K := mem_range.mp hrK
      have hico : j₁ + h ∈ Ico j₁ (j₁ + K) := mem_Ico.mpr ⟨by omega, by omega⟩
      have hcls2 : cls (j₁ + h) + 2 ≤ α := hval.2.1 (j₁ + h) (mem_inter.mpr ⟨hico, href⟩)
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to hmaps (fun h ↦ harmonicSum (K - h) * c_step (j₁ + h))]
      at hconn_filt
    have hconn_fib :
        (∑ β ∈ range (α - 1),
            ∑ h ∈ F_act.filter (fun x ↦ cls (j₁ + x) = β),
              harmonicSum (K - h) * c_step (j₁ + h)) ≤
          (K : ℝ) *
            (∑ β ∈ range (α - 1),
              (256 : ℝ) ^ (β + 1) *
                (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun β _ ↦ ?_
      let F_β := F_act.filter fun x ↦ cls (j₁ + x) = β
      have h1 :
          (∑ h ∈ F_β, harmonicSum (K - h) * c_step (j₁ + h)) ≤
            (∑ h ∈ F_β, harmonicSum (K - h)) * (256 : ℝ) ^ (β + 1) := by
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
      have h2 := sum_harmonicSum_sub_le_mul_sq K F_β hFβ_sub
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
        have hm := harmonicSum_mono hcard_le
        have hnn := harmonicSum_nonneg F_β.card
        nlinarith
      have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := by positivity
      have hKr_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have hle_prod := mul_le_mul_of_nonneg_right
        (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hKr_nn)) hpow_β
      exact h1.trans (by linarith)
    have hbud_half :
        (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
          (256 : ℝ) ^ α / 32 := by
      have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
    have hconn_total :
        (∑ h ∈ range K, harmonicSum (K - h) * G.walkEdgeCost (Q_conn h)) ≤
          (K : ℝ) * ((256 : ℝ) ^ α / 32) :=
      hconn_filt.trans (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud_half (by positivity)))
    -- Load-`1` lower bound on `C_i(σ)`: `walkEdgeCost W_mid + S_pay ≤ playerCost σ i`!
    let S_pay : ℝ := ∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)
    have hpc_i_ge : G.walkEdgeCost W_mid + S_pay ≤ G.playerCost σ i := by
      unfold ShapleyNetworkGame.playerCost
      have hunion_sub : W_mid.edges.toFinset ∪ P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i) :=
        union_subset hWmid_i hPsuf_i
      have hle :=
        sum_le_sum_of_subset_of_nonneg
          (f := fun e ↦ G.cost e / (G.edgeLoad σ e : ℝ))
          hunion_sub
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      rw [sum_union hdisj_mid_suf] at hle
      have hmid_eq :
          (∑ e ∈ W_mid.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
            G.walkEdgeCost W_mid := by
        unfold ShapleyNetworkGame.walkEdgeCost
        refine sum_congr rfl fun e he ↦ ?_
        rw [hload1 e he, Nat.cast_one, div_one]
      rwa [hmid_eq] at hle
    have hcore_le :
        (∑ t ∈ range K, (S_pay - G.playerCost σ (q t))) ≤
          (K : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      calc (∑ t ∈ range K, (S_pay - G.playerCost σ (q t)))
          ≤ ∑ _t ∈ range K, (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            refine sum_le_sum fun t ht ↦ ?_
            linarith [hhom_qt t ht, hpc_i_ge]
        _ = (K : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            rw [sum_const, card_range, nsmul_eq_mul]
    -- Combine with `arbitrary_k_ge_25_bridge_amortization` (`K ≥ 25`)!
    have hK_amort := arbitrary_k_ge_25_bridge_amortization hK25
    have hmid_pos : 0 < G.walkEdgeCost W_mid :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
    have hKr_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hHK_nn : 0 ≤ harmonicSum K := harmonicSum_nonneg K
    have hpre_term :
        harmonicSum K * G.walkEdgeCost W_pre + (harmonicSum (K + 1) - 1) * G.walkEdgeCost W_mid <
          (K : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
      have h1 : harmonicSum K * G.walkEdgeCost W_pre ≤
          2 * harmonicSum K * G.walkEdgeCost W_mid := by nlinarith
      nlinarith
    refine ⟨τ_abs, hconf_abs, ?_⟩
    -- `(K : ℝ) * (-1 + 9/256 + 1/32 + 21/50) * walkEdgeCost W_mid = -(3287 / 6400) * K * W_mid`!
    have hpow_le : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid := hmid_cls
    nlinarith

end FrozenActivatorFullBallAbsorption

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
