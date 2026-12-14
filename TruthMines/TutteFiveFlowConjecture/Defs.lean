import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import TruthMines.TutteFiveFlowUnitVectors.Defs

/-!
# Cubic Graph Flows, Factors, Oddness, Weak Oddness, and Flow Resistance

Core graph-theoretic definitions and double-counting component parity infrastructure for the
`TruthMines.TutteFiveFlowConjecture` package, built directly on `OrientedGraph`, `IsCirculation`,
`HasNowhereZeroIntFlow`, `HasNowhereZeroGroupFlow`, and `IsLooplessCubic` from
`TruthMines.TutteFiveFlowUnitVectors.Defs`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Directed Cuts, Undirected Cut Boundaries, and Cut Conservation -/

/-- Outgoing cut edges leaving `S` (`src ∈ S` and `dst ∉ S`). -/
def outCutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.src e ∈ S ∧ G.dst e ∉ S)

/-- Incoming cut edges entering `S` (`src ∉ S` and `dst ∈ S`). -/
def inCutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.src e ∉ S ∧ G.dst e ∈ S)

/-- Undirected cut boundary `∂_G(S)` consisting of all edges with one endpoint in `S` and one
outside `S`. -/
def cutEdges {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  outCutEdges G S ∪ inCutEdges G S

/-- Edge `e` crosses the vertex cut `(S, V \ S)`. -/
def CrossesCut {V E : Type} [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (e : E) : Prop :=
  (G.src e ∈ S ∧ G.dst e ∉ S) ∨ (G.src e ∉ S ∧ G.dst e ∈ S)

/-- A finite oriented multigraph is **bridgeless** when no cut `(S, V \ S)` is crossed by a unique
edge. -/
def IsBridgeless {V E : Type} [DecidableEq V] (G : OrientedGraph V E) : Prop :=
  ∀ (S : Finset V) (e₀ : E), CrossesCut G S e₀ → ∃ e' : E, e' ≠ e₀ ∧ CrossesCut G S e'

lemma disjoint_outCutEdges_inCutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) :
    Disjoint (outCutEdges G S) (inCutEdges G S) := by
  rw [Finset.disjoint_left]
  intro e hout hin
  rw [outCutEdges, Finset.mem_filter] at hout
  rw [inCutEdges, Finset.mem_filter] at hin
  exact hin.2.1 hout.2.1

lemma card_cutEdges {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    (cutEdges G S).card = (outCutEdges G S).card + (inCutEdges G S).card :=
  Finset.card_union_of_disjoint (disjoint_outCutEdges_inCutEdges G S)

lemma mem_cutEdges_iff {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e : E) :
    e ∈ cutEdges G S ↔ CrossesCut G S e := by
  simp [cutEdges, outCutEdges, inCutEdges, CrossesCut]

lemma sum_endpoint_in_set_eq {V E A : Type} [Fintype E] [DecidableEq V] [AddCommGroup A]
    (S : Finset V) (ep : E → V) (f : E → A) :
    (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => ep e = v), f e) =
    ∑ e : E, (if ep e ∈ S then f e else 0) := by
  have hrew :
      ∀ v ∈ S,
        (∑ e ∈ Finset.univ.filter (fun e => ep e = v), f e) =
        ∑ e : E, (if ep e = v then f e else 0) := by
    intro v _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hmem : ep e ∈ S
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (ep e)]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot hmem)
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hne : ep e ≠ v := fun heq => hmem (heq ▸ hv)
    simp [hne]

/-- Subset net-flow identity: summing incoming minus outgoing edge values over `v ∈ S` equals total
flow on `inCutEdges G S` minus total flow on `outCutEdges G S`. -/
lemma sum_vertex_netFlow_eq_cut_diff {V E A : Type} [Fintype E] [DecidableEq V] [AddCommGroup A]
    (G : OrientedGraph V E) (S : Finset V) (f : E → A) :
    (∑ v ∈ S,
      ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e) -
       (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e))) =
    (∑ e ∈ inCutEdges G S, f e) - (∑ e ∈ outCutEdges G S, f e) := by
  rw [Finset.sum_sub_distrib, sum_endpoint_in_set_eq S G.dst f, sum_endpoint_in_set_eq S G.src f,
      ← Finset.sum_sub_distrib]
  rw [inCutEdges, outCutEdges, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;> simp [hs, hd]

/-- Kirchhoff cut conservation: every `A`-circulation balances across every vertex cut `S`. -/
lemma circulation_cut_eq {V E A : Type} [Fintype E] [DecidableEq V] [AddCommGroup A]
    {G : OrientedGraph V E} {f : E → A} (hf : IsCirculation G f) (S : Finset V) :
    ∑ e ∈ inCutEdges G S, f e = ∑ e ∈ outCutEdges G S, f e := by
  have hzero :
      (∑ v ∈ S,
        ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e) -
         (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e))) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hf v, sub_self]
  rw [sum_vertex_netFlow_eq_cut_diff] at hzero
  exact sub_eq_zero.mp hzero

/-- Every finite oriented multigraph admitting a nowhere-zero abelian group flow is bridgeless. -/
theorem isBridgeless_of_hasNowhereZeroGroupFlow
    {V E A : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup A]
    {G : OrientedGraph V E} (hflow : HasNowhereZeroGroupFlow G A) :
    IsBridgeless G := by
  rcases hflow with ⟨f, hcirc, hnz⟩
  intro S e₀ hcross₀
  by_contra hnone
  have hbal := circulation_cut_eq hcirc S
  rcases hcross₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · have hin_empty : inCutEdges G S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [inCutEdges, Finset.mem_filter] at he
      have hne : e ≠ e₀ := fun h => he.2.1 (h ▸ hs)
      exact hnone ⟨e, hne, Or.inr he.2⟩
    have hout_single : outCutEdges G S = {e₀} := by
      ext e
      simp only [outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        by_contra hne
        exact hnone ⟨e, hne, Or.inl h⟩
      · rintro rfl; exact ⟨hs, hd⟩
    rw [hin_empty, hout_single, Finset.sum_empty, Finset.sum_singleton] at hbal
    exact hnz e₀ hbal.symm
  · have hout_empty : outCutEdges G S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [outCutEdges, Finset.mem_filter] at he
      have hne : e ≠ e₀ := fun h => hs (h ▸ he.2.1)
      exact hnone ⟨e, hne, Or.inl he.2⟩
    have hin_single : inCutEdges G S = {e₀} := by
      ext e
      simp only [inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        by_contra hne
        exact hnone ⟨e, hne, Or.inr h⟩
      · rintro rfl; exact ⟨hs, hd⟩
    rw [hin_single, hout_empty, Finset.sum_singleton, Finset.sum_empty] at hbal
    exact hnz e₀ hbal

/-! ### Incident Edges, Factors, Components, and Double-Counting Parity -/

/-- Set of edges incident to vertex `v` in `G`. -/
def incidentEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (v : V) : Finset E :=
  Finset.univ.filter (fun e => G.dst e = v ∨ G.src e = v)

lemma card_incidentEdges_of_isLooplessCubic {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (v : V) :
    (incidentEdges G v).card = 3 := by
  rcases hcubic.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
  change (Finset.univ.filter (fun e => G.dst e = v ∨ G.src e = v)).card = 3
  rw [hinc]
  have h1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  have h2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

/-- `F ⊆ E` is an **even factor** of `G`: every vertex has degree `0` or `2` in `F`. -/
def IsEvenFactor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) : Prop :=
  ∀ v : V, (incidentEdges G v ∩ F).card = 0 ∨ (incidentEdges G v ∩ F).card = 2

/-- `F ⊆ E` is a **2-factor** of `G`: every vertex has degree `2` in `F`. -/
def IsTwoFactor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) : Prop :=
  ∀ v : V, (incidentEdges G v ∩ F).card = 2

/-- `M ⊆ E` is a **1-factor** (perfect matching) of `G`: every vertex has degree `1` in `M`. -/
def IsOneFactor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M : Finset E) : Prop :=
  ∀ v : V, (incidentEdges G v ∩ M).card = 1

lemma isEvenFactor_of_isTwoFactor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {F : Finset E} (hF : IsTwoFactor G F) :
    IsEvenFactor G F :=
  fun v => Or.inr (hF v)

lemma isTwoFactor_compl_of_isOneFactor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) {M : Finset E} (hM : IsOneFactor G M) :
    IsTwoFactor G (Finset.univ \ M) := by
  intro v
  have hpart :
      (incidentEdges G v ∩ M) ∪ (incidentEdges G v ∩ (Finset.univ \ M)) = incidentEdges G v := by
    ext e
    by_cases he : e ∈ M <;> simp [he]
  have hdisj : Disjoint (incidentEdges G v ∩ M) (incidentEdges G v ∩ (Finset.univ \ M)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1.2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hpart, card_incidentEdges_of_isLooplessCubic hcubic v, hM v] at hcard
  omega

/-- Undirected adjacency along an edge subset `F ⊆ E`. -/
def AdjIn {V E : Type} (G : OrientedGraph V E) (F : Finset E) (u v : V) : Prop :=
  ∃ e ∈ F, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

lemma adjIn_symm {V E : Type} (G : OrientedGraph V E) (F : Finset E) {u v : V}
    (h : AdjIn G F u v) : AdjIn G F v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma reflTransGen_adjIn_symm {V E : Type} (G : OrientedGraph V E) (F : Finset E) {u v : V}
    (h : Relation.ReflTransGen (AdjIn G F) u v) :
    Relation.ReflTransGen (AdjIn G F) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact (Relation.ReflTransGen.single (adjIn_symm G F hab)).trans ih

/-- Connected component of vertex `v` in the spanning subgraph `(V, F)`. -/
noncomputable def compOf {V E : Type} [Fintype V]
    (G : OrientedGraph V E) (F : Finset E) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => Relation.ReflTransGen (AdjIn G F) v w)

lemma mem_compOf_iff {V E : Type} [Fintype V]
    (G : OrientedGraph V E) (F : Finset E) (v w : V) :
    w ∈ compOf G F v ↔ Relation.ReflTransGen (AdjIn G F) v w := by
  classical
  simp [compOf]

lemma mem_compOf_self {V E : Type} [Fintype V]
    (G : OrientedGraph V E) (F : Finset E) (v : V) :
    v ∈ compOf G F v :=
  (mem_compOf_iff G F v v).mpr Relation.ReflTransGen.refl

lemma compOf_eq_of_mem {V E : Type} [Fintype V]
    (G : OrientedGraph V E) (F : Finset E) {v w : V} (hw : w ∈ compOf G F v) :
    compOf G F w = compOf G F v := by
  rw [mem_compOf_iff] at hw
  ext u
  simp only [mem_compOf_iff]
  constructor
  · intro hwu; exact hw.trans hwu
  · intro hvu; exact (reflTransGen_adjIn_symm G F hw).trans hvu

lemma disjoint_compOf_of_ne {V E : Type} [Fintype V] [DecidableEq V]
    (G : OrientedGraph V E) (F : Finset E) {v₁ v₂ : V}
    (hne : compOf G F v₁ ≠ compOf G F v₂) :
    Disjoint (compOf G F v₁) (compOf G F v₂) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  apply hne
  rw [← compOf_eq_of_mem G F hu1, ← compOf_eq_of_mem G F hu2]

/-- Set of all connected components (as vertex subsets) of `(V, F)`. -/
noncomputable def factorComponents {V E : Type} [Fintype V] [DecidableEq V]
    (G : OrientedGraph V E) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (compOf G F)

/-- Number of connected components of `(V, F)` having odd vertex cardinality. -/
noncomputable def oddComponentCount {V E : Type} [Fintype V] [DecidableEq V]
    (G : OrientedGraph V E) (F : Finset E) : ℕ :=
  ((factorComponents G F).filter (fun C => Odd C.card)).card

/-- Hitting-set upper bound: if `D ⊆ V` meets every odd connected component of `(V, F)`, then
`oddComponentCount G F ≤ D.card`. -/
lemma oddComponentCount_le_card_of_hitting {V E : Type} [Fintype V] [DecidableEq V]
    (G : OrientedGraph V E) (F : Finset E) (D : Finset V)
    (hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ D).Nonempty) :
    oddComponentCount G F ≤ D.card := by
  classical
  let OddComps := (factorComponents G F).filter (fun C => Odd C.card)
  have hchoose : ∀ C ∈ OddComps, ∃ d ∈ D, d ∈ C := by
    intro C hC
    rw [Finset.mem_filter] at hC
    rcases hhit C hC.1 hC.2 with ⟨d, hd⟩
    rw [Finset.mem_inter] at hd
    exact ⟨d, hd.2, hd.1⟩
  by_cases hempty : OddComps = ∅
  · change OddComps.card ≤ D.card
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨C₀, hC₀⟩
    rcases hchoose C₀ hC₀ with ⟨d₀, _, _⟩
    let f : Finset V → V := fun C =>
      if h : C ∈ OddComps then Classical.choose (hchoose C h) else d₀
    refine Finset.card_le_card_of_injOn f (fun C hC => ?_) (fun C₁ hC₁ C₂ hC₂ hfeq => ?_)
    · have hC' : C ∈ OddComps := Finset.mem_coe.mp hC
      simp only [f, hC', ↓reduceDIte, Finset.mem_coe]
      exact (Classical.choose_spec (hchoose C hC')).1
    · have hC₁' : C₁ ∈ OddComps := Finset.mem_coe.mp hC₁
      have hC₂' : C₂ ∈ OddComps := Finset.mem_coe.mp hC₂
      have hm1 : f C₁ ∈ C₁ := by
        simp only [f, hC₁', ↓reduceDIte]; exact (Classical.choose_spec (hchoose C₁ hC₁')).2
      have hm2 : f C₂ ∈ C₂ := by
        simp only [f, hC₂', ↓reduceDIte]; exact (Classical.choose_spec (hchoose C₂ hC₂')).2
      rw [hfeq] at hm1
      have hfc1 : C₁ ∈ factorComponents G F := (Finset.mem_filter.mp hC₁').1
      have hfc2 : C₂ ∈ factorComponents G F := (Finset.mem_filter.mp hC₂').1
      rw [factorComponents, Finset.mem_image] at hfc1 hfc2
      rcases hfc1 with ⟨v₁, _, rfl⟩
      rcases hfc2 with ⟨v₂, _, rfl⟩
      exact (compOf_eq_of_mem G F hm1).symm.trans (compOf_eq_of_mem G F hm2)

/-- Disjoint-witness lower bound: if `ι` indexes vertices lying in pairwise distinct odd components
of `(V, F)`, then `Fintype.card ι ≤ oddComponentCount G F`. -/
lemma card_le_oddComponentCount_of_inj {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : OrientedGraph V E) (F : Finset E) (w : ι → V)
    (hodd : ∀ i : ι, Odd (compOf G F (w i)).card)
    (hinj : ∀ i j : ι, compOf G F (w i) = compOf G F (w j) → i = j) :
    Fintype.card ι ≤ oddComponentCount G F := by
  change Finset.univ.card ≤ ((factorComponents G F).filter (fun C => Odd C.card)).card
  refine Finset.card_le_card_of_injOn (fun i => compOf G F (w i))
    (fun i _ => ?_) (fun i _ j _ h => hinj i j h)
  rw [Finset.mem_coe, Finset.mem_filter]
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hodd i⟩

/-- **Double-Counting Component Parity Lemma**: if `F` is loopless on `G`, `C` is a connected
component of `(V, F)`, and `F₁ ⊆ F` covers every vertex of `C` with degree `1`, then `C.card` is
even (`¬ Odd C.card`). -/
lemma not_odd_card_compOf_of_unit_submatching {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (F F₁ : Finset E)
    (hloop : ∀ e ∈ F₁, G.src e ≠ G.dst e)
    (hsub : F₁ ⊆ F) {v₀ : V}
    (hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1) :
    ¬ Odd (compOf G F v₀).card := by
  let C := compOf G F v₀
  have hsum_left : (∑ w ∈ C, (incidentEdges G w ∩ F₁).card) = C.card := by
    rw [Finset.sum_congr rfl (fun w hw => hdeg1 w hw), Finset.sum_const, smul_eq_mul, mul_one]
  have hrew :
      ∀ w ∈ C,
        (incidentEdges G w ∩ F₁).card =
        ∑ e ∈ F₁, (if G.dst e = w ∨ G.src e = w then 1 else 0) := by
    intro w _
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp [incidentEdges, and_comm]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm] at hsum_left
  have hedge_two :
      ∀ e ∈ F₁,
        (∑ w ∈ C, (if G.dst e = w ∨ G.src e = w then 1 else 0)) =
        2 * (if G.src e ∈ C then 1 else 0) := by
    intro e he₁
    have heF : e ∈ F := hsub he₁
    have hadj : AdjIn G F (G.src e) (G.dst e) := ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
    have hiff : G.src e ∈ C ↔ G.dst e ∈ C := by
      simp only [C, mem_compOf_iff]
      constructor
      · intro hs; exact hs.tail hadj
      · intro hd; exact hd.tail (adjIn_symm G F hadj)
    rw [← Finset.card_filter]
    by_cases hs : G.src e ∈ C
    · have hd : G.dst e ∈ C := hiff.mp hs
      simp only [hs, ↓reduceIte, mul_one]
      have hpair : C.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e, G.dst e} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact ⟨hs, Or.inr rfl⟩
          · exact ⟨hd, Or.inl rfl⟩
      rw [hpair, Finset.card_pair (hloop e he₁)]
    · have hd : G.dst e ∉ C := fun h => hs (hiff.mpr h)
      simp only [hs, ↓reduceIte, mul_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw hds
      rcases hds with rfl | rfl
      · exact hd hw
      · exact hs hw
  rw [Finset.sum_congr rfl hedge_two, ← Finset.mul_sum] at hsum_left
  have heven : Even C.card := ⟨∑ e ∈ F₁, if G.src e ∈ C then 1 else 0, by omega⟩
  exact Nat.not_odd_iff_even.mpr heven

/-! ### Flow Resistance, Resistance, Weak Oddness, and Oddness -/

/-- `f : E → ℤ` is a (not necessarily nowhere-zero) **integer 4-flow** on `G`: a `ℤ`-circulation
satisfying `|f e| < 4` on every edge. -/
def IsIntFourFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (f : E → ℤ) : Prop :=
  IsCirculation G f ∧ ∀ e : E, |f e| < 4

/-- Zero-edge set `{e ∈ E : f e = 0}` of an edge valuation `f`. -/
def zeroEdges {E α : Type} [Fintype E] [Zero α] [DecidableEq α] (f : E → α) : Finset E :=
  Finset.univ.filter (fun e => f e = 0)

/-- `G` has **flow resistance at most `k`** (`r_f(G) ≤ k`, Fiol–Mazzuoccolo–Steffen 2018): `G`
admits an integer `4`-flow with at most `k` zero edges. -/
def HasFlowResistanceLe {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ f : E → ℤ, IsIntFourFlow G f ∧ (zeroEdges f).card ≤ k

lemma exists_hasFlowResistanceLe {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) : ∃ k : ℕ, HasFlowResistanceLe G k := by
  refine ⟨Fintype.card E, 0, ⟨fun v => by simp, fun e => by norm_num⟩, ?_⟩
  exact Finset.card_le_univ _

/-- Exact **flow resistance** `r_f(G)` of a finite oriented multigraph `G`: the minimum number of
zero-valued edges across all integer `4`-flows on `G`. -/
noncomputable def flowResistance {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) : ℕ := by
  classical
  exact Nat.find (exists_hasFlowResistanceLe G)

lemma hasFlowResistanceLe_flowResistance {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) : HasFlowResistanceLe G (flowResistance G) := by
  classical
  exact Nat.find_spec (exists_hasFlowResistanceLe G)

lemma flowResistance_le_iff {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (k : ℕ) :
    flowResistance G ≤ k ↔ HasFlowResistanceLe G k := by
  classical
  constructor
  · intro hle
    rcases hasFlowResistanceLe_flowResistance G with ⟨f, hf, hcard⟩
    exact ⟨f, hf, hcard.trans hle⟩
  · intro hk
    exact Nat.find_min' (exists_hasFlowResistanceLe G) hk

/-- `G` has **weak oddness at most `k`** (`ω'(G) ≤ k`, Huck–Kochol 1995): `G` admits an even factor
with at most `k` odd connected components. -/
def HasWeakOddnessLe {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ F : Finset E, IsEvenFactor G F ∧ oddComponentCount G F ≤ k

lemma exists_hasWeakOddnessLe {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ∃ k : ℕ, HasWeakOddnessLe G k := by
  refine ⟨(factorComponents G ∅).card, ∅, fun v => Or.inl (by simp), ?_⟩
  exact Finset.card_filter_le _ _

/-- Exact **weak oddness** `ω'(G)` of `G`. -/
noncomputable def weakOddness {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ℕ := by
  classical
  exact Nat.find (exists_hasWeakOddnessLe G)

lemma weakOddness_le_of_hasWeakOddnessLe {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {k : ℕ} (hk : HasWeakOddnessLe G k) :
    weakOddness G ≤ k := by
  classical
  exact Nat.find_min' (exists_hasWeakOddnessLe G) hk

/-- `G` has **oddness at most `k`** (`ω(G) ≤ k`, Huck–Kochol 1995): `G` admits a `2`-factor with at
most `k` odd connected components. -/
def HasOddnessLe {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ F : Finset E, IsTwoFactor G F ∧ oddComponentCount G F ≤ k

/-- Exact **oddness** `ω(G)` of a graph `G` (equals `0` when `G` admits a `2`-factor with zero odd
components; defined via `Nat.find` whenever `G` admits at least one `2`-factor, and `0` otherwise). -/
noncomputable def oddness {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, HasOddnessLe G k then Nat.find h else 0

lemma oddness_le_of_hasOddnessLe {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {k : ℕ} (hk : HasOddnessLe G k) :
    oddness G ≤ k := by
  classical
  have hex : ∃ m : ℕ, HasOddnessLe G m := ⟨k, hk⟩
  simp only [oddness, hex, ↓reduceDIte]
  exact Nat.find_min' hex hk

lemma le_oddness_of_forall_isTwoFactor {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hex : ∃ F : Finset E, IsTwoFactor G F) {b : ℕ}
    (hge : ∀ F : Finset E, IsTwoFactor G F → b ≤ oddComponentCount G F) :
    b ≤ oddness G := by
  classical
  rcases hex with ⟨F₀, hF₀⟩
  have hexk : ∃ k : ℕ, HasOddnessLe G k := ⟨oddComponentCount G F₀, F₀, hF₀, le_rfl⟩
  simp only [oddness, hexk, ↓reduceDIte]
  rcases Nat.find_spec hexk with ⟨F, hF, hle⟩
  exact (hge F hF).trans hle

/-- `G` has **edge-colouring resistance at most `k`** (`r(G) ≤ k`, Steffen 1998): removing at most
`k` edges renders `G` properly `3`-edge-colourable. -/
def HasResistanceLe {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ R : Finset E, R.card ≤ k ∧
    ∃ c : E → Fin 3, ∀ v : V,
      ∀ e₁ ∈ incidentEdges G v \ R, ∀ e₂ ∈ incidentEdges G v \ R, e₁ ≠ e₂ → c e₁ ≠ c e₂

lemma exists_hasResistanceLe {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ∃ k : ℕ, HasResistanceLe G k := by
  refine ⟨Fintype.card E, Finset.univ, le_rfl, fun _ => 0, ?_⟩
  intro v e₁ he₁
  simp at he₁

/-- Exact **resistance** `r(G)` of `G`. -/
noncomputable def resistance {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ℕ := by
  classical
  exact Nat.find (exists_hasResistanceLe G)

end TruthMines.TutteFiveFlowConjecture
