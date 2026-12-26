module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourGirth
public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourExchange

/-!
# Short cycles, successors on circuits, and marks away from attachments

* `SmallForests` records that sets of at most five vertices span forests. It excludes
  parallel edges, triangles, squares and pentagons.
* `exists_successor` turns a circulation on an even factor of a loopless graph into a
  successor map along its circuits.
* Under `SmallForests`, for an even factor with a successor map,
  `Successor.exists_avoids` and `Successor.exists_avoids_pair` choose, on a circuit of the
  factor, a vertex such that neither it nor its two neighbours on the circuit is adjacent
  to a given isolated vertex of the factor, respectively to either of two adjacent
  isolated vertices. The second statement needs the circuit to be odd.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {F : Finset E}

/-- Two vertices joined by an edge. -/
def Adj (G : OrientedGraph V E) (u v : V) : Prop := ∃ e, Joins G e u v

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Adj.symm {u v : V} (h : Adj G u v) : Adj G v u := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

/-- Every nonempty set of at most five vertices spans fewer edges than it has vertices. -/
def SmallForests (G : OrientedGraph V E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S.card ≤ 5 → (internalEdges G S).card < S.card

theorem smallForests (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (hn : 10 ≤ Fintype.card V) : SmallForests G :=
  fun _ hne hS => card_internalEdges_lt hc hcy hn hne hS

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Joins.ne_edge {e e' : E} {p q r s : V} (h : Joins G e p q) (h' : Joins G e' r s)
    (h₁ : p ≠ r ∨ q ≠ s) (h₂ : p ≠ s ∨ q ≠ r) : e ≠ e' := by
  rintro rfl
  rcases h.ends_eq h' with ⟨a, b⟩ | ⟨a, b⟩
  · rcases h₁ with h₁ | h₁
    · exact h₁ a
    · exact h₁ b
  · rcases h₂ with h₂ | h₂
    · exact h₂ a
    · exact h₂ b

omit [Fintype V] [DecidableEq E] in
lemma SmallForests.false_of (hg : SmallForests G) {S : Finset V} {T : Finset E}
    (hne : S.Nonempty) (hS : S.card ≤ 5) (hT : T ⊆ internalEdges G S) (hcard : S.card ≤ T.card) :
    False := by
  have h₁ := hg S hne hS
  have h₂ := Finset.card_le_card hT
  omega

omit [Fintype V] [DecidableEq E] in
lemma SmallForests.loopless (hg : SmallForests G) (e : E) : G.src e ≠ G.dst e := by
  intro h
  refine hg.false_of (S := {G.src e}) (T := {e}) (Finset.singleton_nonempty _) (by simp) ?_
    (by simp)
  intro g hg'
  obtain rfl := Finset.mem_singleton.mp hg'
  rw [internalEdges, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Finset.mem_singleton_self _, by
    rw [← h]; exact Finset.mem_singleton_self _⟩

omit [Fintype V] [DecidableEq E] in
lemma Adj.ne (hg : SmallForests G) {u v : V} (h : Adj G u v) : u ≠ v := by
  obtain ⟨e, he⟩ := h
  rintro rfl
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact hg.loopless e (h₁.trans h₂.symm)

omit [Fintype V] in
/-- Under `SmallForests` there are no two parallel edges. -/
lemma SmallForests.no_digon (hg : SmallForests G) {e e' : E} {a b : V} (h : Joins G e a b)
    (h' : Joins G e' a b) : e = e' := by
  by_contra hne
  refine hg.false_of (S := {a, b}) (T := {e, e'}) (Finset.insert_nonempty _ _)
    (Finset.card_le_two.trans (by norm_num)) ?_ ?_
  · intro g hg'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
    rcases hg' with rfl | rfl
    · exact h.mem_internalEdges (by simp) (by simp)
    · exact h'.mem_internalEdges (by simp) (by simp)
  · rw [Finset.card_pair hne]
    exact Finset.card_le_two

local macro "pair_ne" : tactic =>
  `(tactic| first
    | exact Or.inl (by assumption)
    | exact Or.inr (by assumption)
    | exact Or.inl (Ne.symm (by assumption))
    | exact Or.inr (Ne.symm (by assumption)))

omit [Fintype V] in
/-- Under `SmallForests` there is no triangle. -/
lemma SmallForests.no_triangle (hg : SmallForests G) {a b c : V} (hab : Adj G a b)
    (hbc : Adj G b c) (hca : Adj G c a) : False := by
  have nab := hab.ne hg
  have nbc := hbc.ne hg
  have nca := hca.ne hg
  obtain ⟨e₁, j₁⟩ := hab
  obtain ⟨e₂, j₂⟩ := hbc
  obtain ⟨e₃, j₃⟩ := hca
  have h12 : e₁ ≠ e₂ := j₁.ne_edge j₂ (by pair_ne) (by pair_ne)
  have h13 : e₁ ≠ e₃ := j₁.ne_edge j₃ (by pair_ne) (by pair_ne)
  have h23 : e₂ ≠ e₃ := j₂.ne_edge j₃ (by pair_ne) (by pair_ne)
  refine hg.false_of (S := {a, b, c}) (T := {e₁, e₂, e₃}) (Finset.insert_nonempty _ _)
    (Finset.card_le_three.trans (by norm_num)) ?_ ?_
  · intro g hg'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
    rcases hg' with rfl | rfl | rfl
    · exact j₁.mem_internalEdges (by simp) (by simp)
    · exact j₂.mem_internalEdges (by simp) (by simp)
    · exact j₃.mem_internalEdges (by simp) (by simp)
  · rw [Finset.card_eq_three.mpr ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩]
    exact Finset.card_le_three

omit [Fintype V] in
/-- Under `SmallForests` there is no cycle of length four. -/
lemma SmallForests.no_square (hg : SmallForests G) {a b c d : V} (hab : Adj G a b)
    (hbc : Adj G b c) (hcd : Adj G c d) (hda : Adj G d a) (hac : a ≠ c) (hbd : b ≠ d) :
    False := by
  have nab := hab.ne hg
  have nbc := hbc.ne hg
  have ncd := hcd.ne hg
  have nda := hda.ne hg
  obtain ⟨e₁, j₁⟩ := hab
  obtain ⟨e₂, j₂⟩ := hbc
  obtain ⟨e₃, j₃⟩ := hcd
  obtain ⟨e₄, j₄⟩ := hda
  have h12 : e₁ ≠ e₂ := j₁.ne_edge j₂ (by pair_ne) (by pair_ne)
  have h13 : e₁ ≠ e₃ := j₁.ne_edge j₃ (by pair_ne) (by pair_ne)
  have h14 : e₁ ≠ e₄ := j₁.ne_edge j₄ (by pair_ne) (by pair_ne)
  have h23 : e₂ ≠ e₃ := j₂.ne_edge j₃ (by pair_ne) (by pair_ne)
  have h24 : e₂ ≠ e₄ := j₂.ne_edge j₄ (by pair_ne) (by pair_ne)
  have h34 : e₃ ≠ e₄ := j₃.ne_edge j₄ (by pair_ne) (by pair_ne)
  have hT : ({e₁, e₂, e₃, e₄} : Finset E).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
    all_goals simp [h12, h13, h14, h23, h24]
  refine hg.false_of (S := {a, b, c, d}) (T := {e₁, e₂, e₃, e₄}) (Finset.insert_nonempty _ _)
    (Finset.card_le_four.trans (by norm_num)) ?_ ?_
  · intro g hg'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
    rcases hg' with rfl | rfl | rfl | rfl
    · exact j₁.mem_internalEdges (by simp) (by simp)
    · exact j₂.mem_internalEdges (by simp) (by simp)
    · exact j₃.mem_internalEdges (by simp) (by simp)
    · exact j₄.mem_internalEdges (by simp) (by simp)
  · rw [hT]
    exact Finset.card_le_four

omit [Fintype V] in
/-- Under `SmallForests` there is no cycle of length five. -/
lemma SmallForests.no_pentagon (hg : SmallForests G) {a b c d f : V} (hab : Adj G a b)
    (hbc : Adj G b c) (hcd : Adj G c d) (hdf : Adj G d f) (hfa : Adj G f a) (hac : a ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hbf : b ≠ f) (hcf : c ≠ f) : False := by
  have nab := hab.ne hg
  have nbc := hbc.ne hg
  have ncd := hcd.ne hg
  have ndf := hdf.ne hg
  have nfa := hfa.ne hg
  obtain ⟨e₁, j₁⟩ := hab
  obtain ⟨e₂, j₂⟩ := hbc
  obtain ⟨e₃, j₃⟩ := hcd
  obtain ⟨e₄, j₄⟩ := hdf
  obtain ⟨e₅, j₅⟩ := hfa
  have h12 : e₁ ≠ e₂ := j₁.ne_edge j₂ (by pair_ne) (by pair_ne)
  have h13 : e₁ ≠ e₃ := j₁.ne_edge j₃ (by pair_ne) (by pair_ne)
  have h14 : e₁ ≠ e₄ := j₁.ne_edge j₄ (by pair_ne) (by pair_ne)
  have h15 : e₁ ≠ e₅ := j₁.ne_edge j₅ (by pair_ne) (by pair_ne)
  have h23 : e₂ ≠ e₃ := j₂.ne_edge j₃ (by pair_ne) (by pair_ne)
  have h24 : e₂ ≠ e₄ := j₂.ne_edge j₄ (by pair_ne) (by pair_ne)
  have h25 : e₂ ≠ e₅ := j₂.ne_edge j₅ (by pair_ne) (by pair_ne)
  have h34 : e₃ ≠ e₄ := j₃.ne_edge j₄ (by pair_ne) (by pair_ne)
  have h35 : e₃ ≠ e₅ := j₃.ne_edge j₅ (by pair_ne) (by pair_ne)
  have h45 : e₄ ≠ e₅ := j₄.ne_edge j₅ (by pair_ne) (by pair_ne)
  have hT : ({e₁, e₂, e₃, e₄, e₅} : Finset E).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair h45]
    all_goals simp [h12, h13, h14, h15, h23, h24, h25, h34, h35]
  refine hg.false_of (S := {a, b, c, d, f}) (T := {e₁, e₂, e₃, e₄, e₅})
    (Finset.insert_nonempty _ _) Finset.card_le_five ?_ ?_
  · intro g hg'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
    rcases hg' with rfl | rfl | rfl | rfl | rfl
    · exact j₁.mem_internalEdges (by simp) (by simp)
    · exact j₂.mem_internalEdges (by simp) (by simp)
    · exact j₃.mem_internalEdges (by simp) (by simp)
    · exact j₄.mem_internalEdges (by simp) (by simp)
    · exact j₅.mem_internalEdges (by simp) (by simp)
  · rw [hT]
    exact Finset.card_le_five

/-! ### The successor map along the circuits of an even factor -/

omit [Fintype V] in
lemma card_inter_eq_two_of_mem (hF : IsEvenFactor G F) {e : E} {v : V} (he : e ∈ F)
    (hi : e ∈ incidentEdges G v) : (incidentEdges G v ∩ F).card = 2 := by
  rcases hF v with h | h
  · rw [Finset.card_eq_zero] at h
    exact absurd (Finset.mem_inter.mpr ⟨hi, he⟩) (by rw [h]; exact Finset.notMem_empty e)
  · exact h

omit [Fintype V] in
lemma ne_of_card {x a : V} (h0 : (incidentEdges G x ∩ F).card = 0)
    (h2 : (incidentEdges G a ∩ F).card = 2) : x ≠ a := by
  rintro rfl
  omega

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma mem_compOf_of_joins {e : E} {v w : V} (he : e ∈ F) (hj : Joins G e v w) :
    w ∈ compOf G F v :=
  (mem_compOf_iff G F v w).mpr (Relation.ReflTransGen.single ⟨e, he, hj⟩)

lemma card_two_of_mem_compOf (hF : IsEvenFactor G F) {c a : V}
    (hc2 : (incidentEdges G c ∩ F).card = 2) (ha : a ∈ compOf G F c) :
    (incidentEdges G a ∩ F).card = 2 := by
  rcases hF a with h0 | h2
  · have hc : c ∈ compOf G F a := by
      rw [compOf_eq_of_mem G F ha]
      exact mem_compOf_self G F c
    rw [eq_of_mem_compOf_of_isolated h0 hc] at hc2
    omega
  · exact h2

/-- A successor map: every vertex on a circuit of `F` is joined by an edge of `F` to its
image, the map is injective on these vertices, and every edge of `F` joins some vertex to
its image. -/
structure Successor (G : OrientedGraph V E) (F : Finset E) (σ : V → V) : Prop where
  edge : ∀ v, (incidentEdges G v ∩ F).card = 2 → ∃ e ∈ F, Joins G e v (σ v)
  inj : ∀ v v', (incidentEdges G v ∩ F).card = 2 → (incidentEdges G v' ∩ F).card = 2 →
    σ v = σ v' → v = v'
  nbr : ∀ e ∈ F, ∀ v w, Joins G e v w → w = σ v ∨ v = σ w

private def Succ (G : OrientedGraph V E) (F : Finset E) (o : E → ℤ) (v w : V) : Prop :=
  ∃ e ∈ F, Joins G e v w ∧ valueAt G o v e = 1

/-- An even factor of a loopless graph has a successor map, read off from a circulation on
its edges. -/
theorem exists_successor (hloop : ∀ e : E, G.src e ≠ G.dst e) (hF : IsEvenFactor G F) :
    ∃ σ : V → V, Successor G F σ := by
  classical
  have hpar : ∀ W : Finset V,
      Even ((∑ _v ∈ W, (0 : ℤ)) + ((cutEdges G W ∩ F).card : ℤ)) := by
    intro W
    have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hloop F W
    have heven : Even (∑ v ∈ W, (incidentEdges G v ∩ F).card) := by
      refine Finset.even_sum _ fun v _ => ?_
      rcases hF v with h | h <;> rw [h] <;> decide
    rw [hdeg, Nat.even_iff] at heven
    rw [Finset.sum_const_zero, zero_add, Int.even_iff]
    omega
  have hcut : ∀ W : Finset V, |∑ _v ∈ W, (0 : ℤ)| ≤ ((cutEdges G W ∩ F).card : ℤ) := by
    intro W
    simp
  obtain ⟨o, hu, hz, hd⟩ := exists_orientation G F (fun _ => 0) hpar hcut
  have hd' : ∀ v, divergence G o v = 0 := hd
  have hval : ∀ v, ∀ e ∈ F, valueAt G o v e = 1 ∨ valueAt G o v e = -1 := by
    intro v e he
    unfold valueAt
    rcases hu e he with h | h <;> split_ifs <;> omega
  have hsum : ∀ v, ∑ e ∈ incidentEdges G v ∩ F, valueAt G o v e = 0 := by
    intro v
    have h := divergence_eq_sum_incident hloop o v
    rw [hd' v] at h
    calc ∑ e ∈ incidentEdges G v ∩ F, valueAt G o v e
        = ∑ e ∈ incidentEdges G v, valueAt G o v e := by
          refine Finset.sum_subset Finset.inter_subset_left fun e he hne => ?_
          have heF : e ∉ F := fun hF' => hne (Finset.mem_inter.mpr ⟨he, hF'⟩)
          unfold valueAt
          rw [hz e heF]
          simp
      _ = 0 := h.symm
  have hsame : ∀ v, (incidentEdges G v ∩ F).card = 2 → ∀ e ∈ incidentEdges G v ∩ F,
      ∀ e' ∈ incidentEdges G v ∩ F, valueAt G o v e = valueAt G o v e' → e = e' := by
    intro v hv e he e' he' hval'
    by_contra hne
    have heq : ({e, e'} : Finset E) = incidentEdges G v ∩ F := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact he
        · exact he'
      · rw [hv, Finset.card_pair hne]
    have hs := hsum v
    rw [← heq, Finset.sum_pair hne, ← hval'] at hs
    rcases hval v e (Finset.mem_inter.mp he).2 with h | h <;> omega
  have hout : ∀ v, (incidentEdges G v ∩ F).card = 2 →
      ∃ e ∈ incidentEdges G v ∩ F, valueAt G o v e = 1 := by
    intro v hv
    obtain ⟨e, e', hne, heq⟩ := Finset.card_eq_two.mp hv
    have he : e ∈ incidentEdges G v ∩ F := by rw [heq]; simp
    have he' : e' ∈ incidentEdges G v ∩ F := by rw [heq]; simp
    have hs := hsum v
    rw [heq, Finset.sum_pair hne] at hs
    rcases hval v e (Finset.mem_inter.mp he).2 with h | h
    · exact ⟨e, he, h⟩
    · exact ⟨e', he', by omega⟩
  have hsucc : ∀ v, (incidentEdges G v ∩ F).card = 2 → ∃ w, Succ G F o v w := by
    intro v hv
    obtain ⟨e, he, h1⟩ := hout v hv
    obtain ⟨hi, heF⟩ := Finset.mem_inter.mp he
    obtain ⟨w, -, hj⟩ := exists_joins hloop hi
    exact ⟨w, e, heF, hj, h1⟩
  have hfun : ∀ v w w', Succ G F o v w → Succ G F o v w' → w = w' := by
    intro v w w' h h'
    obtain ⟨e, he, hj, h1⟩ := h
    obtain ⟨e', he', hj', h1'⟩ := h'
    have hv := card_inter_eq_two_of_mem hF he hj.mem_incident
    have hee := hsame v hv e (Finset.mem_inter.mpr ⟨hj.mem_incident, he⟩) e'
      (Finset.mem_inter.mpr ⟨hj'.mem_incident, he'⟩) (h1.trans h1'.symm)
    subst hee
    exact hj.eq_right hj'
  have hinj : ∀ v v' w, Succ G F o v w → Succ G F o v' w → v = v' := by
    intro v v' w h h'
    obtain ⟨e, he, hj, h1⟩ := h
    obtain ⟨e', he', hj', h1'⟩ := h'
    have hw := card_inter_eq_two_of_mem hF he hj.symm.mem_incident
    have hneg : valueAt G o w e = valueAt G o w e' := by
      rw [hj.valueAt_neg hloop o, hj'.valueAt_neg hloop o, h1, h1']
    have hee := hsame w hw e (Finset.mem_inter.mpr ⟨hj.symm.mem_incident, he⟩) e'
      (Finset.mem_inter.mpr ⟨hj'.symm.mem_incident, he'⟩) hneg
    subst hee
    exact hj.eq_left hj'
  let σ : V → V := fun v => if h : ∃ w, Succ G F o v w then h.choose else v
  have hσ : ∀ v, (incidentEdges G v ∩ F).card = 2 → Succ G F o v (σ v) := by
    intro v hv
    have h := hsucc v hv
    have hσv : σ v = h.choose := by simp only [σ, h, ↓reduceDIte]
    rw [hσv]
    exact h.choose_spec
  refine ⟨σ, ⟨?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨e, he, hj, -⟩ := hσ v hv
    exact ⟨e, he, hj⟩
  · intro v v' hv hv' heq
    have h := hσ v hv
    rw [heq] at h
    exact hinj v v' _ h (hσ v' hv')
  · intro e he v w hj
    rcases hval v e he with h | h
    · left
      exact hfun v _ _ ⟨e, he, hj, h⟩ (hσ v (card_inter_eq_two_of_mem hF he hj.mem_incident))
    · right
      have h' : valueAt G o w e = 1 := by rw [hj.valueAt_neg hloop o, h]; norm_num
      exact hfun w _ _ ⟨e, he, hj.symm, h'⟩
        (hσ w (card_inter_eq_two_of_mem hF he hj.symm.mem_incident))

variable {σ : V → V}

omit [Fintype V] in
lemma Successor.card_two (hs : Successor G F σ) (hF : IsEvenFactor G F) {v : V}
    (hv : (incidentEdges G v ∩ F).card = 2) : (incidentEdges G (σ v) ∩ F).card = 2 := by
  obtain ⟨e, he, hj⟩ := hs.edge v hv
  exact card_inter_eq_two_of_mem hF he hj.symm.mem_incident

omit [Fintype V] in
lemma Successor.adj (hs : Successor G F σ) {v : V} (hv : (incidentEdges G v ∩ F).card = 2) :
    Adj G v (σ v) := by
  obtain ⟨e, -, hj⟩ := hs.edge v hv
  exact ⟨e, hj⟩

lemma Successor.mem_compOf (hs : Successor G F σ) {c v : V}
    (hv : (incidentEdges G v ∩ F).card = 2) (hvc : v ∈ compOf G F c) : σ v ∈ compOf G F c := by
  obtain ⟨e, he, hj⟩ := hs.edge v hv
  rw [← compOf_eq_of_mem G F hvc]
  exact mem_compOf_of_joins he hj

omit [Fintype V] in
lemma Successor.sq_ne (hs : Successor G F σ) (hF : IsEvenFactor G F) (hg : SmallForests G)
    {v : V} (hv : (incidentEdges G v ∩ F).card = 2) : σ (σ v) ≠ v := by
  intro hper
  have key : ∀ e ∈ incidentEdges G v ∩ F, Joins G e v (σ v) := by
    intro e he
    obtain ⟨hi, heF⟩ := Finset.mem_inter.mp he
    obtain ⟨w, -, hj⟩ := exists_joins hg.loopless hi
    rcases hs.nbr e heF v w hj with h | h
    · rw [h] at hj
      exact hj
    · have hw := card_inter_eq_two_of_mem hF heF hj.symm.mem_incident
      have hwv : w = σ v := hs.inj w (σ v) hw (hs.card_two hF hv) (by rw [← h, hper])
      rw [hwv] at hj
      exact hj
  obtain ⟨e, e', hne, heq⟩ := Finset.card_eq_two.mp hv
  exact hne (hg.no_digon (key e (by rw [heq]; simp)) (key e' (by rw [heq]; simp)))

omit [Fintype V] in
lemma Successor.cube_ne (hs : Successor G F σ) (hF : IsEvenFactor G F) (hg : SmallForests G)
    {v : V} (hv : (incidentEdges G v ∩ F).card = 2) : σ (σ (σ v)) ≠ v := by
  intro hper
  have h1 := hs.adj hv
  have h2 := hs.adj (hs.card_two hF hv)
  have h3 := hs.adj (hs.card_two hF (hs.card_two hF hv))
  rw [hper] at h3
  exact hg.no_triangle h1 h2 h3

omit [Fintype V] in
lemma Successor.not_adj_one (hs : Successor G F σ) (hg : SmallForests G) {x a : V}
    (ha : (incidentEdges G a ∩ F).card = 2) (hxa : Adj G x a) : ¬ Adj G x (σ a) :=
  fun h => hg.no_triangle hxa (hs.adj ha) h.symm

omit [Fintype V] in
lemma Successor.not_adj_two (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {x a : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (ha : (incidentEdges G a ∩ F).card = 2) (hxa : Adj G x a) : ¬ Adj G x (σ (σ a)) := by
  intro h
  have ha1 := hs.card_two hF ha
  exact hg.no_square hxa (hs.adj ha) (hs.adj ha1) h.symm (ne_of_card hx ha1)
    (hs.sq_ne hF hg ha).symm

omit [Fintype V] in
lemma Successor.not_adj_three (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {x a : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (ha : (incidentEdges G a ∩ F).card = 2) (hxa : Adj G x a) : ¬ Adj G x (σ (σ (σ a))) := by
  intro h
  have ha1 := hs.card_two hF ha
  have ha2 := hs.card_two hF ha1
  exact hg.no_pentagon hxa (hs.adj ha) (hs.adj ha1) (hs.adj ha2) h.symm
    (ne_of_card hx ha1) (ne_of_card hx ha2) (hs.sq_ne hF hg ha).symm
    (hs.cube_ne hF hg ha).symm (hs.sq_ne hF hg ha1).symm

omit [Fintype V] in
lemma not_adj_both (hg : SmallForests G) {x y a : V} (hxy : Adj G x y) (hxa : Adj G x a) :
    ¬ Adj G y a :=
  fun h => hg.no_triangle hxy h hxa.symm

omit [Fintype V] in
lemma Successor.not_adj_pair_one (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {x y a : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (hy : (incidentEdges G y ∩ F).card = 0) (ha : (incidentEdges G a ∩ F).card = 2)
    (hxy : Adj G x y) (hxa : Adj G x a) : ¬ Adj G y (σ a) := by
  intro h
  exact hg.no_square hxa (hs.adj ha) h.symm hxy.symm (ne_of_card hx (hs.card_two hF ha))
    (ne_of_card hy ha).symm

omit [Fintype V] in
lemma Successor.not_adj_pair_two (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {x y a : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (hy : (incidentEdges G y ∩ F).card = 0) (ha : (incidentEdges G a ∩ F).card = 2)
    (hxy : Adj G x y) (hxa : Adj G x a) : ¬ Adj G y (σ (σ a)) := by
  intro h
  have ha1 := hs.card_two hF ha
  have ha2 := hs.card_two hF ha1
  exact hg.no_pentagon hxa (hs.adj ha) (hs.adj ha1) h.symm hxy.symm
    (ne_of_card hx ha1) (ne_of_card hx ha2) (hs.sq_ne hF hg ha).symm (ne_of_card hy ha).symm
    (ne_of_card hy ha1).symm

/-! ### Marks away from attachments -/

/-- Neither `z` nor a neighbour of `z` along `F` is adjacent to `x`. -/
def Avoids (G : OrientedGraph V E) (F : Finset E) (x z : V) : Prop :=
  ¬ Adj G x z ∧ ∀ t ∈ F, ∀ w, Joins G t z w → ¬ Adj G x w

omit [Fintype V] in
lemma Successor.avoids_of_adj (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {x a : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (ha : (incidentEdges G a ∩ F).card = 2) (hxa : Adj G x a) : Avoids G F x (σ (σ a)) := by
  refine ⟨hs.not_adj_two hF hg hx ha hxa, fun t ht w hj => ?_⟩
  have ha1 := hs.card_two hF ha
  rcases hs.nbr t ht _ w hj with h | h
  · rw [h]
    exact hs.not_adj_three hF hg hx ha hxa
  · have hw := card_inter_eq_two_of_mem hF ht hj.symm.mem_incident
    have hwa : w = σ a := hs.inj w (σ a) hw ha1 h.symm
    rw [hwa]
    exact hs.not_adj_one hg ha hxa

/-- **A mark away from one isolated vertex.** Under `SmallForests`, for an even factor
with a successor map and a vertex `x` isolated in the factor, every circuit of the factor
has a vertex `z` such that neither `z` nor a neighbour of `z` along the factor is adjacent
to `x`. -/
theorem Successor.exists_avoids (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {x c : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (hc2 : (incidentEdges G c ∩ F).card = 2) : ∃ z ∈ compOf G F c, Avoids G F x z := by
  by_cases h : ∃ a ∈ compOf G F c, Adj G x a
  · obtain ⟨a, haC, hxa⟩ := h
    have ha := card_two_of_mem_compOf hF hc2 haC
    exact ⟨σ (σ a), hs.mem_compOf (hs.card_two hF ha) (hs.mem_compOf ha haC),
      hs.avoids_of_adj hF hg hx ha hxa⟩
  · push Not at h
    refine ⟨c, mem_compOf_self G F c, h c (mem_compOf_self G F c), fun t ht w hj => ?_⟩
    exact h w (mem_compOf_of_joins ht hj)

/-- The vertices at distance at most one along the circuit from an attachment of `x`. -/
private def Near (G : OrientedGraph V E) (σ : V → V) (C : Finset V) (x v : V) : Prop :=
  Adj G x v ∨ Adj G x (σ v) ∨ ∃ w ∈ C, Adj G x w ∧ σ w = v

private lemma near_of_not_avoids (hs : Successor G F σ) {c x z : V} (hz : z ∈ compOf G F c)
    (h : ¬ Avoids G F x z) : Near G σ (compOf G F c) x z := by
  unfold Avoids at h
  by_cases h1 : Adj G x z
  · exact Or.inl h1
  · have h2 : ¬ ∀ t ∈ F, ∀ w, Joins G t z w → ¬ Adj G x w := fun h' => h ⟨h1, h'⟩
    push Not at h2
    obtain ⟨t, ht, w, hj, hxw⟩ := h2
    rcases hs.nbr t ht z w hj with h3 | h3
    · exact Or.inr (Or.inl (h3 ▸ hxw))
    · refine Or.inr (Or.inr ⟨w, ?_, hxw, h3.symm⟩)
      rw [← compOf_eq_of_mem G F hz]
      exact mem_compOf_of_joins ht hj

private lemma adj_cube (hs : Successor G F σ) (hF : IsEvenFactor G F) (hg : SmallForests G)
    {c x y a : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (hy : (incidentEdges G y ∩ F).card = 0) (hxy : Adj G x y)
    (hc2 : (incidentEdges G c ∩ F).card = 2)
    (hbad : ∀ z ∈ compOf G F c, ¬ (Avoids G F x z ∧ Avoids G F y z))
    (haC : a ∈ compOf G F c) (hxa : Adj G x a) : Adj G y (σ (σ (σ a))) := by
  have ha := card_two_of_mem_compOf hF hc2 haC
  have ha1 := hs.card_two hF ha
  have hzC : σ (σ a) ∈ compOf G F c := hs.mem_compOf ha1 (hs.mem_compOf ha haC)
  have hny : ¬ Avoids G F y (σ (σ a)) :=
    fun h => hbad _ hzC ⟨hs.avoids_of_adj hF hg hx ha hxa, h⟩
  rcases near_of_not_avoids hs hzC hny with h | h | ⟨w, hwC, hyw, hw⟩
  · exact absurd h (hs.not_adj_pair_two hF hg hx hy ha hxy hxa)
  · exact h
  · have hw2 := card_two_of_mem_compOf hF hc2 hwC
    have hwa : w = σ a := hs.inj w (σ a) hw2 ha1 hw
    rw [hwa] at hyw
    exact absurd hyw (hs.not_adj_pair_one hF hg hx hy ha hxy hxa)

private lemma near_cube (hs : Successor G F σ) (hF : IsEvenFactor G F) (hg : SmallForests G)
    {c x y v : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (hy : (incidentEdges G y ∩ F).card = 0) (hxy : Adj G x y)
    (hc2 : (incidentEdges G c ∩ F).card = 2)
    (hbad : ∀ z ∈ compOf G F c, ¬ (Avoids G F x z ∧ Avoids G F y z))
    (hvC : v ∈ compOf G F c) (hv : Near G σ (compOf G F c) x v) :
    Near G σ (compOf G F c) y (σ (σ (σ v))) := by
  have hv2 := card_two_of_mem_compOf hF hc2 hvC
  rcases hv with h | h | ⟨w, hwC, hxw, rfl⟩
  · exact Or.inl (adj_cube hs hF hg hx hy hxy hc2 hbad hvC h)
  · exact Or.inr (Or.inl (adj_cube hs hF hg hx hy hxy hc2 hbad (hs.mem_compOf hv2 hvC) h))
  · have hw2 := card_two_of_mem_compOf hF hc2 hwC
    have h1 := hs.card_two hF hw2
    have h2 := hs.card_two hF h1
    exact Or.inr (Or.inr ⟨σ (σ (σ w)),
      hs.mem_compOf h2 (hs.mem_compOf h1 (hs.mem_compOf hw2 hwC)),
      adj_cube hs hF hg hx hy hxy hc2 hbad hwC hxw, rfl⟩)

private lemma near_disjoint (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {c x y v : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (hy : (incidentEdges G y ∩ F).card = 0) (hxy : Adj G x y)
    (hc2 : (incidentEdges G c ∩ F).card = 2) (hvC : v ∈ compOf G F c)
    (h₁ : Near G σ (compOf G F c) x v) (h₂ : Near G σ (compOf G F c) y v) : False := by
  have hv2 := card_two_of_mem_compOf hF hc2 hvC
  rcases h₁ with h₁ | h₁ | ⟨w, hwC, hxw, hw⟩ <;>
    rcases h₂ with h₂ | h₂ | ⟨w', hwC', hyw, hw'⟩
  · exact not_adj_both hg hxy h₁ h₂
  · exact hs.not_adj_pair_one hF hg hx hy hv2 hxy h₁ h₂
  · have hw2 := card_two_of_mem_compOf hF hc2 hwC'
    rw [← hw'] at h₁
    exact hs.not_adj_pair_one hF hg hy hx hw2 hxy.symm hyw h₁
  · exact hs.not_adj_pair_one hF hg hy hx hv2 hxy.symm h₂ h₁
  · exact not_adj_both hg hxy h₁ h₂
  · have hw2 := card_two_of_mem_compOf hF hc2 hwC'
    rw [← hw'] at h₁
    exact hs.not_adj_pair_two hF hg hy hx hw2 hxy.symm hyw h₁
  · have hw2 := card_two_of_mem_compOf hF hc2 hwC
    rw [← hw] at h₂
    exact hs.not_adj_pair_one hF hg hx hy hw2 hxy hxw h₂
  · have hw2 := card_two_of_mem_compOf hF hc2 hwC
    rw [← hw] at h₂
    exact hs.not_adj_pair_two hF hg hx hy hw2 hxy hxw h₂
  · have hw2 := card_two_of_mem_compOf hF hc2 hwC
    have hw2' := card_two_of_mem_compOf hF hc2 hwC'
    have hww : w = w' := hs.inj w w' hw2 hw2' (hw.trans hw'.symm)
    rw [← hww] at hyw
    exact not_adj_both hg hxy hxw hyw

/-- **A mark away from two adjacent isolated vertices.** Under `SmallForests`, for an
even factor with a successor map and two adjacent vertices `x`, `y` isolated in the
factor, every odd circuit of the factor has a vertex `z` such that neither `z` nor a
neighbour of `z` along the factor is adjacent to `x` or to `y`. Otherwise the attachments
of the two vertices would alternate at distance three around the circuit. -/
theorem Successor.exists_avoids_pair (hs : Successor G F σ) (hF : IsEvenFactor G F)
    (hg : SmallForests G) {x y c : V} (hx : (incidentEdges G x ∩ F).card = 0)
    (hy : (incidentEdges G y ∩ F).card = 0) (hxy : Adj G x y)
    (hc2 : (incidentEdges G c ∩ F).card = 2) (hodd : Odd (compOf G F c).card) :
    ∃ z ∈ compOf G F c, Avoids G F x z ∧ Avoids G F y z := by
  classical
  by_contra hcon
  push Not at hcon
  have hbad : ∀ z ∈ compOf G F c, ¬ (Avoids G F x z ∧ Avoids G F y z) :=
    fun z hz h => hcon z hz h.1 h.2
  have hbad' : ∀ z ∈ compOf G F c, ¬ (Avoids G F y z ∧ Avoids G F x z) :=
    fun z hz h => hcon z hz h.2 h.1
  let P : V → Finset V := fun u => (compOf G F c).filter (fun v => Near G σ (compOf G F c) u v)
  have hP : ∀ u v, v ∈ P u ↔ v ∈ compOf G F c ∧ Near G σ (compOf G F c) u v := by
    intro u v
    exact Finset.mem_filter
  have hcover : compOf G F c = P x ∪ P y := by
    ext v
    rw [Finset.mem_union, hP, hP]
    constructor
    · intro hv
      by_cases h : Avoids G F x v
      · exact Or.inr ⟨hv, near_of_not_avoids hs hv (fun h' => hbad v hv ⟨h, h'⟩)⟩
      · exact Or.inl ⟨hv, near_of_not_avoids hs hv h⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (P x) (P y) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    rw [hP] at h₁ h₂
    exact near_disjoint hs hF hg hx hy hxy hc2 h₁.1 h₁.2 h₂.2
  have hcube : ∀ v ∈ compOf G F c, σ (σ (σ v)) ∈ compOf G F c := by
    intro v hv
    have h0 := card_two_of_mem_compOf hF hc2 hv
    have h1 := hs.card_two hF h0
    exact hs.mem_compOf (hs.card_two hF h1) (hs.mem_compOf h1 (hs.mem_compOf h0 hv))
  have hinj : ∀ v ∈ compOf G F c, ∀ v' ∈ compOf G F c,
      σ (σ (σ v)) = σ (σ (σ v')) → v = v' := by
    intro v hv v' hv' h
    have h0 := card_two_of_mem_compOf hF hc2 hv
    have h0' := card_two_of_mem_compOf hF hc2 hv'
    have h1 := hs.card_two hF h0
    have h1' := hs.card_two hF h0'
    exact hs.inj _ _ h0 h0' (hs.inj _ _ h1 h1'
      (hs.inj _ _ (hs.card_two hF h1) (hs.card_two hF h1') h))
  have hle : ∀ u u' : V,
      (∀ v ∈ compOf G F c, Near G σ (compOf G F c) u v →
        Near G σ (compOf G F c) u' (σ (σ (σ v)))) → (P u).card ≤ (P u').card := by
    intro u u' hmap
    refine Finset.card_le_card_of_injOn (fun v => σ (σ (σ v))) ?_ ?_
    · intro v hv
      have hv' := (hP u v).mp (Finset.mem_coe.mp hv)
      exact Finset.mem_coe.mpr ((hP u' _).mpr ⟨hcube v hv'.1, hmap v hv'.1 hv'.2⟩)
    · intro v hv v' hv' h
      exact hinj v ((hP u v).mp (Finset.mem_coe.mp hv)).1 v'
        ((hP u v').mp (Finset.mem_coe.mp hv')).1 h
  have h₁ := hle x y fun v hv h => near_cube hs hF hg hx hy hxy hc2 hbad hv h
  have h₂ := hle y x fun v hv h => near_cube hs hF hg hy hx hxy.symm hc2 hbad' hv h
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hcover] at hcard
  obtain ⟨k, hk⟩ := hodd
  omega

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
