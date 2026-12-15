import TruthMines.ShapleyNetworkDesignPoS.GadgetCheck
import TruthMines.ShapleyNetworkDesignPoS.Properness

/-!
# Two-Terminal Cut Subgraphs, Path Extraction, and Direct-Edge Deviations

Graph-theoretic decomposition lemmas for two-terminal regions `(I, L, R)` in a finite simple graph
`G : SimpleGraph V`, where `I : Finset V` is the set of strictly interior vertices and `L ≠ R`
(`L ∉ I`, `R ∉ I`) are the two boundary terminals:

* `IsTwoTerminal.extract_crossing`: any simple path with endpoints outside `I` that uses an edge
  incident to `I` contains a simple sub-path `Q : G.Path L R` supported in `I ∪ {L, R}` whose
  every edge belongs to the original path and is incident to `I`.
* `IsTwoTerminal.extract_escape`: any simple path between two vertices of `I ∪ {L, R}` (at least
  one in `I`) that uses an edge not incident to `I` contains a simple sub-path `Q : G.Path L R`
  whose every edge belongs to the original path and is disjoint from `I`.
* `walk_closed_mem`: closed-set invariance along walks avoiding forbidden edges, used to route
  across series chains of two-terminal cells.
* `ShapleyNetworkGame.singleEdgePath` and `playerCost_update_singleEdge`: exact payment formula
  when a player deviates unilaterally to a direct edge between her terminals.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

section TwoTerminal

variable {V : Type*}

/-- Predicate that edge `e : Sym2 V` has at least one endpoint in `I : Finset V`. -/
def edgeTouches (I : Finset V) (e : Sym2 V) : Prop :=
  ∃ x ∈ I, x ∈ e

instance decidableEdgeTouches [DecidableEq V] (I : Finset V) (e : Sym2 V) :
    Decidable (edgeTouches I e) := by
  unfold edgeTouches
  infer_instance

@[simp]
lemma edgeTouches_mk (I : Finset V) (u v : V) :
    edgeTouches I s(u, v) ↔ u ∈ I ∨ v ∈ I := by
  unfold edgeTouches
  constructor
  · rintro ⟨x, hxI, hxe⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact Or.inl hxI
    · exact Or.inr hxI
  · rintro (hu | hv)
    · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩

/-- `I : Finset V` is the strict interior of a two-terminal region of `G` with distinct boundary
terminals `L, R ∉ I` if every neighbor of any `x ∈ I` lies in `I ∪ {L, R}`. -/
structure IsTwoTerminal (G : SimpleGraph V) (I : Finset V) (L R : V) : Prop where
  ne : L ≠ R
  left_notMem : L ∉ I
  right_notMem : R ∉ I
  adj_subset : ∀ ⦃x y : V⦄, x ∈ I → G.Adj x y → y ∈ I ∨ y = L ∨ y = R

/-- Closed-subset invariance along any walk whose traversed edges cannot step out of `S`. -/
lemma walk_closed_mem {G : SimpleGraph V} {S : Set V} {a b : V} (w : G.Walk a b)
    (hclosed : ∀ ⦃x y : V⦄, s(x, y) ∈ w.edges → x ∈ S → y ∈ S)
    (ha : a ∈ S) : b ∈ S := by
  induction w with
  | nil => exact ha
  | @cons _ v _ _ rest ih =>
    have hv : v ∈ S := hclosed List.mem_cons_self ha
    exact ih (fun x y hxy hx ↦ hclosed (List.mem_cons_of_mem _ hxy) hx) hv

/-- Any walk starting inside `I` and ending outside `I` splits at its first exit from `I`, which
must occur at `b = L` or `b = R`. -/
lemma prefix_exit_of_mem {G : SimpleGraph V} {I : Finset V} {L R : V}
    (hI : IsTwoTerminal G I L R) {u t : V} (w : G.Walk u t) (hu : u ∈ I) (ht : t ∉ I) :
    ∃ b : V, (b = L ∨ b = R) ∧
      ∃ (q : G.Walk u b) (w₂ : G.Walk b t),
        w = q.append w₂ ∧
        (∀ e ∈ q.edges, edgeTouches I e) ∧
        (∀ z ∈ q.support, z ∈ I ∨ z = b) := by
  induction w with
  | nil => exact absurd hu ht
  | @cons x y _ hadj rest ih =>
    rcases hI.adj_subset hu hadj with hyI | hyL | hyR
    · obtain ⟨b, hb, q₀, w₂, h_eq, hq_ed, hq_sup⟩ := ih hyI ht
      refine ⟨b, hb, Walk.cons hadj q₀, w₂, ?_, ?_, ?_⟩
      · simp [h_eq]
      · intro e he
        rcases List.mem_cons.mp he with rfl | he₀
        · exact (edgeTouches_mk I x y).mpr (Or.inl hu)
        · exact hq_ed e he₀
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz₀
        · exact Or.inl hu
        · exact hq_sup z hz₀
    · refine ⟨y, Or.inl hyL, Walk.cons hadj Walk.nil, rest, rfl, ?_, ?_⟩
      · intro e he
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he
        exact (edgeTouches_mk I x y).mpr (Or.inl hu)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz2
        · exact Or.inl hu
        · simp only [Walk.support_nil, List.mem_singleton] at hz2
          exact Or.inr hz2
    · refine ⟨y, Or.inr hyR, Walk.cons hadj Walk.nil, rest, rfl, ?_, ?_⟩
      · intro e he
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he
        exact (edgeTouches_mk I x y).mpr (Or.inl hu)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz2
        · exact Or.inl hu
        · simp only [Walk.support_nil, List.mem_singleton] at hz2
          exact Or.inr hz2

lemma isPath_of_append_left {G : SimpleGraph V} {a b c : V}
    {q₁ : G.Walk a b} {q₂ : G.Walk b c} (h : (q₁.append q₂).IsPath) :
    q₁.IsPath := by
  have hsup : (q₁.append q₂).support = q₁.support ++ q₂.support.tail := Walk.support_append q₁ q₂
  have hnodup := h.support_nodup
  rw [hsup] at hnodup
  exact Walk.IsPath.mk' hnodup.of_append_left

lemma isPath_of_append_right {G : SimpleGraph V} {a b c : V}
    {q₁ : G.Walk a b} {q₂ : G.Walk b c} (h : (q₁.append q₂).IsPath) :
    q₂.IsPath := by
  have hr : (q₂.reverse.append q₁.reverse).IsPath := by
    rw [← Walk.reverse_append]
    exact h.reverse
  rw [← Walk.reverse_reverse q₂]
  exact (isPath_of_append_left hr).reverse

private lemma orient_boundary_path {G : SimpleGraph V} {L R a b : V}
    (hab : a ≠ b) (ha : a = L ∨ a = R) (hb : b = L ∨ b = R)
    (q : G.Walk a b) (hq : q.IsPath) :
    ∃ Q : G.Path L R,
      (∀ e, e ∈ Q.1.edges ↔ e ∈ q.edges) ∧ (∀ z ∈ Q.1.support, z ∈ q.support) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨⟨q, hq⟩, fun _ ↦ Iff.rfl, fun _ h ↦ h⟩
  · refine ⟨⟨q.reverse, hq.reverse⟩, ?_, ?_⟩
    · intro e
      simp [Walk.edges_reverse]
    · intro z hz
      simpa [Walk.support_reverse] using hz
  · exact absurd rfl hab

private lemma extract_crossing_walk [DecidableEq V] {G : SimpleGraph V} {I : Finset V} {L R : V}
    (hI : IsTwoTerminal G I L R) {s t : V} (w : G.Walk s t) (hw : w.IsPath)
    (hs : s ∉ I) (ht : t ∉ I) (hex : ∃ e ∈ w.edges, edgeTouches I e) :
    ∃ Q : G.Path L R,
      (∀ e ∈ Q.1.edges, e ∈ w.edges ∧ edgeTouches I e) ∧
      (∀ z ∈ Q.1.support, z ∈ I ∨ z = L ∨ z = R) := by
  induction w with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | @cons x y _ hadj rest ih =>
    have hnodup := List.nodup_cons.mp hw.support_nodup
    have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
    by_cases hy : y ∈ I
    · have hx_bd : x = L ∨ x = R := by
        rcases hI.adj_subset hy hadj.symm with hxI | hxL | hxR
        · exact absurd hxI hs
        · exact Or.inl hxL
        · exact Or.inr hxR
      obtain ⟨b, hb_bd, q, w₂, hrest_eq, hq_ed, hq_sup⟩ := prefix_exit_of_mem hI rest hy ht
      let q' : G.Walk x b := Walk.cons hadj q
      have hw_eq : Walk.cons hadj rest = q'.append w₂ := by
        simp [q', hrest_eq]
      have hq'_path : q'.IsPath := isPath_of_append_left (hw_eq ▸ hw)
      have hxb : x ≠ b := by
        intro h_eq
        subst h_eq
        have hb_mem : x ∈ q.support := Walk.end_mem_support q
        have hq'_nodup := List.nodup_cons.mp hq'_path.support_nodup
        exact hq'_nodup.1 hb_mem
      obtain ⟨Q, hQ_ed, hQ_sup⟩ := orient_boundary_path hxb hx_bd hb_bd q' hq'_path
      refine ⟨Q, ?_, ?_⟩
      · intro e he
        have he_q' : e ∈ q'.edges := (hQ_ed e).mp he
        refine ⟨?_, ?_⟩
        · rw [hw_eq, Walk.edges_append]
          exact List.mem_append_left _ he_q'
        · rcases List.mem_cons.mp he_q' with rfl | he_q
          · exact (edgeTouches_mk I x y).mpr (Or.inr hy)
          · exact hq_ed e he_q
      · intro z hz
        rcases List.mem_cons.mp (hQ_sup z hz) with rfl | hz_q
        · rcases hx_bd with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases hq_sup z hz_q with hzI | rfl
          · exact Or.inl hzI
          · rcases hb_bd with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
    · have hex_rest : ∃ e ∈ rest.edges, edgeTouches I e := by
        rcases hex with ⟨e, he_mem, he_touch⟩
        rcases List.mem_cons.mp he_mem with rfl | he_rest
        · exfalso
          rcases (edgeTouches_mk I x y).mp he_touch with hxI | hyI
          · exact hs hxI
          · exact hy hyI
        · exact ⟨e, he_rest, he_touch⟩
      obtain ⟨Q, hQ_ed, hQ_sup⟩ := ih hrest_path hy ht hex_rest
      exact ⟨Q, fun e he ↦ ⟨List.mem_cons_of_mem _ (hQ_ed e he).1, (hQ_ed e he).2⟩, hQ_sup⟩

/-- **External Path Crossing Lemma**:
Any simple path `p : G.Path s t` with `s ∉ I` and `t ∉ I` that uses an edge incident to `I`
contains a simple sub-path `Q : G.Path L R` supported in `I ∪ {L, R}` whose edges all belong to `p`
and are all incident to `I`. -/
theorem IsTwoTerminal.extract_crossing [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {L R : V} (hI : IsTwoTerminal G I L R) {s t : V} (p : G.Path s t)
    (hs : s ∉ I) (ht : t ∉ I) (hex : ∃ e ∈ p.1.edges, edgeTouches I e) :
    ∃ Q : G.Path L R,
      (∀ e ∈ Q.1.edges, e ∈ p.1.edges ∧ edgeTouches I e) ∧
      (∀ z ∈ Q.1.support, z ∈ I ∨ z = L ∨ z = R) :=
  extract_crossing_walk hI p.1 p.2 hs ht hex

/-- Strengthened external crossing decomposition: because `L` and `R` are the only two boundary
terminals of `I` and `p` is duplicate-free, the crossing sub-path `Q : G.Path L R` captures *every*
edge of `p` incident to `I`. -/
theorem IsTwoTerminal.extract_crossing_exact [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {L R : V} (hI : IsTwoTerminal G I L R) {s t : V} (p : G.Path s t)
    (hs : s ∉ I) (ht : t ∉ I) (hex : ∃ e ∈ p.1.edges, edgeTouches I e) :
    ∃ Q : G.Path L R,
      (∀ e ∈ Q.1.edges, e ∈ p.1.edges ∧ edgeTouches I e) ∧
      (∀ e ∈ p.1.edges, edgeTouches I e → e ∈ Q.1.edges) ∧
      (∀ z ∈ Q.1.support, z ∈ I ∨ z = L ∨ z = R) := by
  rcases p with ⟨w, hw⟩
  dsimp only at hex ⊢
  induction w with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | @cons x y _ hadj rest ih =>
    have hnodup := List.nodup_cons.mp hw.support_nodup
    have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
    by_cases hy : y ∈ I
    · have hx_bd : x = L ∨ x = R := by
        rcases hI.adj_subset hy hadj.symm with hxI | hxL | hxR
        · exact absurd hxI hs
        · exact Or.inl hxL
        · exact Or.inr hxR
      obtain ⟨b, hb_bd, q, w₂, hrest_eq, hq_ed, hq_sup⟩ := prefix_exit_of_mem hI rest hy ht
      let q' : G.Walk x b := Walk.cons hadj q
      have hw_eq : Walk.cons hadj rest = q'.append w₂ := by
        simp [q', hrest_eq]
      have hq'_path : q'.IsPath := isPath_of_append_left (hw_eq ▸ hw)
      have hw₂_path : w₂.IsPath := isPath_of_append_right (hw_eq ▸ hw)
      have hxb : x ≠ b := by
        intro h_eq
        subst h_eq
        exact (List.nodup_cons.mp hq'_path.support_nodup).1 (Walk.end_mem_support q)
      have hb_notI : b ∉ I := by
        rcases hb_bd with rfl | rfl
        · exact hI.left_notMem
        · exact hI.right_notMem
      have hx_not_w₂ : x ∉ w₂.support := by
        intro hx_mem
        have hw_sup : (Walk.cons hadj rest).support = x :: (q.support ++ w₂.support.tail) := by
          rw [hw_eq, Walk.support_append]
          rfl
        have hnot_app : x ∉ q.support ++ w₂.support.tail := by
          have hn := hw.support_nodup
          rw [hw_sup] at hn
          exact (List.nodup_cons.mp hn).1
        have hw₂_sup : w₂.support = b :: w₂.support.tail := by
          cases w₂ <;> rfl
        rw [hw₂_sup] at hx_mem
        rcases List.mem_cons.mp hx_mem with rfl | hx_tail
        · exact hxb rfl
        · exact hnot_app (List.mem_append_right _ hx_tail)
      obtain ⟨Q, hQ_ed, hQ_sup⟩ := orient_boundary_path hxb hx_bd hb_bd q' hq'_path
      refine ⟨Q, ?_, ?_, ?_⟩
      · intro e he
        have he_q' : e ∈ q'.edges := (hQ_ed e).mp he
        refine ⟨?_, ?_⟩
        · rw [hw_eq, Walk.edges_append]
          exact List.mem_append_left _ he_q'
        · rcases List.mem_cons.mp he_q' with rfl | he_q
          · exact (edgeTouches_mk I x y).mpr (Or.inr hy)
          · exact hq_ed e he_q
      · intro e he_w htouch
        rw [hw_eq, Walk.edges_append] at he_w
        rcases List.mem_append.mp he_w with he_q' | he_w₂
        · exact (hQ_ed e).mpr he_q'
        · exfalso
          obtain ⟨Q₂, hQ₂_ed, _⟩ :=
            hI.extract_crossing ⟨w₂, hw₂_path⟩ hb_notI ht ⟨e, he_w₂, htouch⟩
          have hx_in_Q₂ : x ∈ Q₂.1.support := by
            rcases hx_bd with rfl | rfl
            · exact Walk.start_mem_support Q₂.1
            · exact Walk.end_mem_support Q₂.1
          have hx_in_w₂ : x ∈ w₂.support := by
            rcases Q₂ with ⟨wq, _⟩
            dsimp only at hQ₂_ed hx_in_Q₂
            cases wq with
            | nil => exact absurd rfl hI.ne
            | @cons _ v₀ _ _ rest_q =>
              have hfirst : s(L, v₀) ∈ w₂.edges := (hQ₂_ed s(L, v₀) List.mem_cons_self).1
              rcases hx_bd with rfl | rfl
              · exact Walk.fst_mem_support_of_mem_edges w₂ hfirst
              · -- `x = R` is the end vertex of `Walk.cons _ rest_q`
                have hlast_mem :
                    ∀ {a₀ b₀ : V} (wr : G.Walk a₀ b₀),
                      (∀ e' ∈ wr.edges, e' ∈ w₂.edges) → wr.edges ≠ [] → b₀ ∈ w₂.support := by
                  intro a₀ b₀ wr hsub hne
                  induction wr with
                  | nil => exact absurd rfl hne
                  | @cons x₀ y₀ _ _ tail_r ih_r =>
                    cases tail_r with
                    | nil =>
                      exact Walk.snd_mem_support_of_mem_edges w₂ (hsub _ List.mem_cons_self)
                    | cons _ _ =>
                      exact ih_r (fun e' he' ↦ hsub e' (List.mem_cons_of_mem _ he')) (by simp)
                exact hlast_mem _ (fun e' he' ↦ (hQ₂_ed e' he').1) (by simp)
          exact hx_not_w₂ hx_in_w₂
      · intro z hz
        rcases List.mem_cons.mp (hQ_sup z hz) with rfl | hz_q
        · rcases hx_bd with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases hq_sup z hz_q with hzI | rfl
          · exact Or.inl hzI
          · rcases hb_bd with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
    · have hnot_xy : ¬ edgeTouches I s(x, y) := by
        intro ht_xy
        rcases (edgeTouches_mk I x y).mp ht_xy with hxI | hyI
        · exact hs hxI
        · exact hy hyI
      have hex_rest : ∃ e ∈ rest.edges, edgeTouches I e := by
        rcases hex with ⟨e, he_mem, he_touch⟩
        rcases List.mem_cons.mp he_mem with rfl | he_rest
        · exact absurd he_touch hnot_xy
        · exact ⟨e, he_rest, he_touch⟩
      obtain ⟨Q, hQ_ed, hQ_all, hQ_sup⟩ := ih hy ht hrest_path hex_rest
      refine ⟨Q, fun e he ↦ ⟨List.mem_cons_of_mem _ (hQ_ed e he).1, (hQ_ed e he).2⟩, ?_, hQ_sup⟩
      intro e he_w htouch
      rcases List.mem_cons.mp he_w with rfl | he_rest
      · exact absurd htouch hnot_xy
      · exact hQ_all e he_rest htouch

/-- Helper for `extract_escape` when the start vertex `s` lies in `I`. -/
private lemma extract_escape_of_start_mem [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {L R : V} (hI : IsTwoTerminal G I L R) {s t : V} (w : G.Walk s t) (hw : w.IsPath)
    (hs : s ∈ I) (ht_in : t ∈ I ∨ t = L ∨ t = R)
    (h_out : ∃ e ∈ w.edges, ¬ edgeTouches I e) :
    ∃ Q : G.Path L R, ∀ e ∈ Q.1.edges, e ∈ w.edges ∧ ¬ edgeTouches I e := by
  have h_mid :
      ∃ (b₁ b₂ : V), (b₁ = L ∨ b₁ = R) ∧ (b₂ = L ∨ b₂ = R) ∧
        ∃ mid : G.Walk b₁ b₂,
          mid.IsPath ∧
          (∀ e ∈ mid.edges, e ∈ w.edges) ∧
          (∃ e₀ ∈ mid.edges, ¬ edgeTouches I e₀) := by
    rcases ht_in with htI | ht_bd
    · rcases h_out with ⟨e₀, he₀_w, he₀_not⟩
      have hv_ex : ∃ v_out ∈ w.support, v_out ∉ I := by
        induction e₀ using Sym2.ind with
        | _ u₀ v₀ =>
          have hu_mem : u₀ ∈ w.support := Walk.fst_mem_support_of_mem_edges w he₀_w
          have hnot_or := mt (edgeTouches_mk I u₀ v₀).mpr he₀_not
          exact ⟨u₀, hu_mem, fun huI ↦ hnot_or (Or.inl huI)⟩
      obtain ⟨v_out, hv_mem, hv_notI⟩ := hv_ex
      let w_pre := w.takeUntil v_out hv_mem
      let w_suf := w.dropUntil v_out hv_mem
      have hw_split : w_pre.append w_suf = w := Walk.take_spec w hv_mem
      obtain ⟨b₁, hb₁, q₁, r₁, hpre_eq, hq₁_ed, _⟩ := prefix_exit_of_mem hI w_pre hs hv_notI
      obtain ⟨b₂, hb₂, q₂, r₂, hsuf_eq, hq₂_ed, _⟩ :=
        prefix_exit_of_mem hI w_suf.reverse htI hv_notI
      have hsuf_eq' : w_suf = r₂.reverse.append q₂.reverse := by
        have := congrArg Walk.reverse hsuf_eq
        simpa [Walk.reverse_append] using this
      let mid : G.Walk b₁ b₂ := r₁.append r₂.reverse
      have hw_full : w = q₁.append (mid.append q₂.reverse) := by
        rw [← hw_split, hpre_eq, hsuf_eq']
        simp [mid, Walk.append_assoc]
      have hmid_path : mid.IsPath :=
        isPath_of_append_left (isPath_of_append_right (hw_full ▸ hw))
      have hmid_sub : ∀ e ∈ mid.edges, e ∈ w.edges := by
        intro e he
        rw [hw_full, Walk.edges_append, Walk.edges_append]
        exact List.mem_append_right _ (List.mem_append_left _ he)
      have he₀_mid : e₀ ∈ mid.edges := by
        have he₀_all : e₀ ∈ q₁.edges ++ (mid.edges ++ q₂.reverse.edges) := by
          simpa [hw_full, Walk.edges_append] using he₀_w
        rcases List.mem_append.mp he₀_all with h1 | h23
        · exact absurd (hq₁_ed e₀ h1) he₀_not
        · rcases List.mem_append.mp h23 with h2 | h3
          · exact h2
          · rw [Walk.edges_reverse, List.mem_reverse] at h3
            exact absurd (hq₂_ed e₀ h3) he₀_not
      exact ⟨b₁, b₂, hb₁, hb₂, mid, hmid_path, hmid_sub, e₀, he₀_mid, he₀_not⟩
    · have ht_notI : t ∉ I := by
        rcases ht_bd with rfl | rfl
        · exact hI.left_notMem
        · exact hI.right_notMem
      obtain ⟨b₁, hb₁, q₁, rest₁, hw_eq, hq₁_ed, _⟩ := prefix_exit_of_mem hI w hs ht_notI
      have hrest_path : rest₁.IsPath := isPath_of_append_right (hw_eq ▸ hw)
      rcases h_out with ⟨e₀, he₀_w, he₀_not⟩
      have he₀_rest : e₀ ∈ rest₁.edges := by
        rw [hw_eq, Walk.edges_append] at he₀_w
        rcases List.mem_append.mp he₀_w with h1 | h2
        · exact absurd (hq₁_ed e₀ h1) he₀_not
        · exact h2
      refine ⟨b₁, t, hb₁, ht_bd, rest₁, hrest_path, ?_, e₀, he₀_rest, he₀_not⟩
      intro e he
      rw [hw_eq, Walk.edges_append]
      exact List.mem_append_right _ he
  obtain ⟨b₁, b₂, hb₁, hb₂, mid, hmid_path, hmid_sub, e₀, he₀_mid, he₀_not⟩ := h_mid
  have hb_ne : b₁ ≠ b₂ := by
    intro h_eq
    subst h_eq
    cases mid with
    | nil => cases he₀_mid
    | cons _ tail =>
      exact (List.nodup_cons.mp hmid_path.support_nodup).1 (Walk.end_mem_support tail)
  have hmid_no_touch : ∀ e ∈ mid.edges, ¬ edgeTouches I e := by
    intro e he htouch
    have hb₁_notI : b₁ ∉ I := by
      rcases hb₁ with rfl | rfl
      · exact hI.left_notMem
      · exact hI.right_notMem
    have hb₂_notI : b₂ ∉ I := by
      rcases hb₂ with rfl | rfl
      · exact hI.left_notMem
      · exact hI.right_notMem
    cases mid with
    | nil => cases he
    | @cons _ y₁ _ hadj₁ tail₁ =>
      have hnodup₁ := List.nodup_cons.mp hmid_path.support_nodup
      have hb₁_not_tail : b₁ ∉ tail₁.support := hnodup₁.1
      have htail_path : tail₁.IsPath := Walk.IsPath.mk' hnodup₁.2
      by_cases hy₁ : y₁ ∈ I
      · obtain ⟨b_ex, hb_ex, q_ex, w_after, htail_eq, hq_ex_ed, _⟩ :=
          prefix_exit_of_mem hI tail₁ hy₁ hb₂_notI
        have hb_ex_mem : b_ex ∈ tail₁.support := by
          rw [htail_eq, Walk.support_append]
          exact List.mem_append_left _ (Walk.end_mem_support q_ex)
        have hb_ex_eq : b_ex = b₂ := by
          rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
          · exact absurd rfl hb_ne
          · rcases hb_ex with rfl | rfl
            · exact absurd hb_ex_mem hb₁_not_tail
            · rfl
          · rcases hb_ex with rfl | rfl
            · rfl
            · exact absurd hb_ex_mem hb₁_not_tail
          · exact absurd rfl hb_ne
        subst hb_ex_eq
        have hafter_path : w_after.IsPath := isPath_of_append_right (htail_eq ▸ htail_path)
        have hafter_nil : w_after = Walk.nil := by
          cases w_after with
          | nil => rfl
          | cons _ t_rem =>
            exact absurd (Walk.end_mem_support t_rem)
              (List.nodup_cons.mp hafter_path.support_nodup).1
        have he₀_cons : e₀ = s(b₁, y₁) ∨ e₀ ∈ tail₁.edges :=
          List.mem_cons.mp (by simpa only [Walk.edges_cons] using he₀_mid)
        rcases he₀_cons with h_first | h_tail
        · rw [h_first] at he₀_not
          exact he₀_not ((edgeTouches_mk I b₁ y₁).mpr (Or.inr hy₁))
        · rw [htail_eq, hafter_nil, Walk.append_nil] at h_tail
          exact he₀_not (hq_ex_ed e₀ h_tail)
      · have he_cons : e = s(b₁, y₁) ∨ e ∈ tail₁.edges :=
          List.mem_cons.mp (by simpa only [Walk.edges_cons] using he)
        have he_tail : e ∈ tail₁.edges := by
          rcases he_cons with rfl | he_t
          · exfalso
            rcases (edgeTouches_mk I b₁ y₁).mp htouch with h1 | h2
            · exact hb₁_notI h1
            · exact hy₁ h2
          · exact he_t
        obtain ⟨Q_in, hQin_ed, _⟩ :=
          hI.extract_crossing ⟨tail₁, htail_path⟩ hy₁ hb₂_notI ⟨e, he_tail, htouch⟩
        have hsup_sub :
            ∀ {a₀ b₀ : V} (wq : G.Walk a₀ b₀),
              wq.edges ≠ [] →
              (∀ e' ∈ wq.edges, e' ∈ tail₁.edges) →
              ∀ z' ∈ wq.support, z' ∈ tail₁.support := by
          intro a₀ b₀ wq hne hsub z' hz'
          induction wq with
          | nil => exact absurd rfl hne
          | @cons x₀ y₀ _ _ rest_q ih_q =>
            have he_xy : s(x₀, y₀) ∈ tail₁.edges := hsub s(x₀, y₀) List.mem_cons_self
            rcases List.mem_cons.mp hz' with rfl | hz_rest
            · exact Walk.fst_mem_support_of_mem_edges tail₁ he_xy
            · cases rest_q with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hz_rest
                subst hz_rest
                exact Walk.snd_mem_support_of_mem_edges tail₁ he_xy
              | cons _ _ =>
                exact ih_q (by simp) (fun e' he' ↦ hsub e' (List.mem_cons_of_mem _ he')) hz_rest
        have hQin_ne : Q_in.1.edges ≠ [] := by
          rcases Q_in with ⟨wq, _⟩
          dsimp only
          cases wq with
          | nil => exact absurd rfl hI.ne
          | cons _ _ => simp
        have hb₁_in_Q : b₁ ∈ Q_in.1.support := by
          rcases hb₁ with rfl | rfl
          · exact Walk.start_mem_support Q_in.1
          · exact Walk.end_mem_support Q_in.1
        exact hb₁_not_tail
          (hsup_sub Q_in.1 hQin_ne (fun e' he' ↦ (hQin_ed e' he').1) b₁ hb₁_in_Q)
  obtain ⟨Q, hQ_ed, _⟩ := orient_boundary_path hb_ne hb₁ hb₂ mid hmid_path
  exact ⟨Q, fun e he ↦ ⟨hmid_sub e ((hQ_ed e).mp he), hmid_no_touch e ((hQ_ed e).mp he)⟩⟩

/-- **Internal Path Escape Lemma**:
Any simple path `p : G.Path s t` between two vertices of `I ∪ {L, R}` with `s ∈ I ∨ t ∈ I` that
uses at least one edge not incident to `I` contains a simple sub-path `Q : G.Path L R` whose edges
all belong to `p` and are all disjoint from `I`. -/
theorem IsTwoTerminal.extract_escape [DecidableEq V] {G : SimpleGraph V} {I : Finset V} {L R : V}
    (hI : IsTwoTerminal G I L R) {s t : V} (p : G.Path s t)
    (hs_in : s ∈ I ∨ s = L ∨ s = R) (ht_in : t ∈ I ∨ t = L ∨ t = R)
    (h_one : s ∈ I ∨ t ∈ I)
    (h_out : ∃ e ∈ p.1.edges, ¬ edgeTouches I e) :
    ∃ Q : G.Path L R, ∀ e ∈ Q.1.edges, e ∈ p.1.edges ∧ ¬ edgeTouches I e := by
  rcases h_one with hsI | htI
  · exact extract_escape_of_start_mem hI p.1 p.2 hsI ht_in h_out
  · rcases h_out with ⟨e₀, he₀, hnot₀⟩
    have he₀_rev : e₀ ∈ p.1.reverse.edges := by
      simpa [Walk.edges_reverse] using he₀
    obtain ⟨Q, hQ⟩ :=
      extract_escape_of_start_mem hI p.1.reverse p.2.reverse htI hs_in ⟨e₀, he₀_rev, hnot₀⟩
    refine ⟨Q, fun e he ↦ ?_⟩
    obtain ⟨he_rev, hnot⟩ := hQ e he
    rw [Walk.edges_reverse, List.mem_reverse] at he_rev
    exact ⟨he_rev, hnot⟩

private lemma support_takeUntil_eq_takeTo [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (y : V) (hy : y ∈ w.support) :
    (w.takeUntil y hy).support = takeTo y w.support := by
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    simp [Walk.takeUntil, takeTo]
  | @cons u v _ hadj rest ih =>
    by_cases huy : u = y
    · subst huy
      simp [Walk.takeUntil, takeTo]
    · have hbeq : (u == y) = false := beq_false_of_ne huy
      have hy_rest : y ∈ rest.support := by
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact absurd rfl huy
        · exact hmem
      simp [Walk.takeUntil, huy, takeTo, hbeq, ih hy_rest]

/-- Extracting the oriented sub-path between any two vertices `x, y ∈ p.1.support` along a simple
path `p : G.Path a b` yields a simple path `Q : G.Path x y` with `Q.1.edges ⊆ p.1.edges` and
`Q.1.support = betweenList x y p.1.support`. -/
lemma subpath_of_betweenList [DecidableEq V] {G : SimpleGraph V} {a b x y : V}
    (p : G.Path a b) (hx : x ∈ p.1.support) (hy : y ∈ p.1.support) :
    ∃ Q : G.Path x y,
      (∀ e ∈ Q.1.edges, e ∈ p.1.edges) ∧
      Q.1.support = betweenList x y p.1.support := by
  rcases p with ⟨w, hw⟩
  dsimp only at hx hy ⊢
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx hy
    subst hx; subst hy
    exact ⟨⟨Walk.nil, Walk.IsPath.nil⟩, fun _ h ↦ h, by simp [betweenList, takeTo]⟩
  | @cons u v _ hadj rest ih =>
    by_cases hux : u = x
    · subst hux
      let qt := (Walk.cons hadj rest).takeUntil y hy
      have hqt_spec := Walk.take_spec (Walk.cons hadj rest) hy
      have hqt_path : qt.IsPath := isPath_of_append_left (hqt_spec ▸ hw)
      refine ⟨⟨qt, hqt_path⟩, ?_, ?_⟩
      · intro e he
        rw [← hqt_spec, Walk.edges_append]
        exact List.mem_append_left _ he
      · rw [support_takeUntil_eq_takeTo]
        simp [betweenList]
    · have hbeq_ux : (u == x) = false := beq_false_of_ne hux
      by_cases huy : u = y
      · subst huy
        let qt := (Walk.cons hadj rest).takeUntil x hx
        have hqt_spec := Walk.take_spec (Walk.cons hadj rest) hx
        have hqt_path : qt.IsPath := isPath_of_append_left (hqt_spec ▸ hw)
        refine ⟨⟨qt.reverse, hqt_path.reverse⟩, ?_, ?_⟩
        · intro e he
          rw [Walk.edges_reverse, List.mem_reverse] at he
          rw [← hqt_spec, Walk.edges_append]
          exact List.mem_append_left _ he
        · rw [Walk.support_reverse, support_takeUntil_eq_takeTo]
          simp [betweenList, hbeq_ux]
      · have hbeq_uy : (u == y) = false := beq_false_of_ne huy
        have hnodup := List.nodup_cons.mp hw.support_nodup
        have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
        have hx_rest : x ∈ rest.support := (List.mem_cons.mp hx).resolve_left (Ne.symm hux)
        have hy_rest : y ∈ rest.support := (List.mem_cons.mp hy).resolve_left (Ne.symm huy)
        obtain ⟨Q, hQ_ed, hQ_sup⟩ := ih hrest_path hx_rest hy_rest
        refine ⟨Q, fun e he ↦ List.mem_cons_of_mem _ (hQ_ed e he), ?_⟩
        simpa [betweenList, hbeq_ux, hbeq_uy] using hQ_sup

/-- If a simple path `p : G.Path a b` traverses the direct edge `s(a, b)`, then `s(a, b)` is the
only edge of `p`. -/
lemma isPath_edges_eq_singleton_of_mem {G : SimpleGraph V} {a b : V} (p : G.Path a b)
    (hmem : s(a, b) ∈ p.1.edges) :
    p.1.edges = [s(a, b)] := by
  rcases p with ⟨w, hw⟩
  dsimp only at hmem ⊢
  cases w with
  | nil => cases hmem
  | @cons _ v _ hadj rest =>
    have hnodup := List.nodup_cons.mp hw.support_nodup
    rcases List.mem_cons.mp hmem with h_eq | h_rest
    · dsimp only [Dart.edge] at h_eq
      rw [Sym2.eq_iff] at h_eq
      rcases h_eq with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · cases rest with
        | nil => rfl
        | cons _ tail =>
          exact absurd (Walk.end_mem_support tail) (List.nodup_cons.mp hnodup.2).1
      · exact absurd h1 hadj.ne
    · exact absurd (Walk.fst_mem_support_of_mem_edges rest h_rest) hnodup.1

end TwoTerminal

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- The 1-edge simple path between `u` and `v` given `hadj : G.graph.Adj u v`. -/
def singleEdgePath {u v : V} (hadj : G.graph.Adj u v) : G.graph.Path u v :=
  ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons (by simp) (by simp [hadj.ne])⟩

@[simp]
lemma pathEdgeFinset_singleEdgePath {u v : V} (hadj : G.graph.Adj u v) :
    G.pathEdgeFinset (G.singleEdgePath hadj) = {s(u, v)} := by
  simp [pathEdgeFinset, singleEdgePath]

/-- Exact payment when player `i` unilaterally deviates to a direct edge
`hadj : G.graph.Adj (src i) (dst i)`. -/
lemma playerCost_update_singleEdge (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i =
      G.cost s(G.src i, G.dst i) / ((G.edgeLoadOther σ i s(G.src i, G.dst i) : ℝ) + 1) := by
  unfold playerCost
  set p' := G.singleEdgePath hadj
  set σ' := Function.update σ i p'
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  rw [hσ'i, G.pathEdgeFinset_singleEdgePath hadj, sum_singleton]
  have hload := G.edgeLoad_eq_edgeLoadOther_add σ' i s(G.src i, G.dst i)
  rw [G.edgeLoadOther_update σ i p', hσ'i, G.pathEdgeFinset_singleEdgePath hadj] at hload
  simp only [mem_singleton, ↓reduceIte] at hload
  rw [hload]
  push_cast
  rfl

lemma playerCost_update_singleEdge_le_cost (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i ≤
      G.cost s(G.src i, G.dst i) := by
  rw [G.playerCost_update_singleEdge σ i hadj]
  exact div_le_self (G.cost_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) (G.edgeLoadOther σ i s(G.src i, G.dst i))])

lemma playerCost_update_singleEdge_of_notMem (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i))
    (hnot : s(G.src i, G.dst i) ∉ G.pathEdgeFinset (σ i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i =
      G.cost s(G.src i, G.dst i) / ((G.edgeLoad σ s(G.src i, G.dst i) : ℝ) + 1) := by
  rw [G.playerCost_update_singleEdge σ i hadj]
  have hload := G.edgeLoad_eq_edgeLoadOther_add σ i s(G.src i, G.dst i)
  simp only [hnot, ↓reduceIte, add_zero] at hload
  rw [hload]

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
