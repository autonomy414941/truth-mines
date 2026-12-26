module

public import TruthMines.Results.TutteFiveFlowConjecture.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import TruthMines.Results.TutteFiveFlowUnitVectors.Defs

/-!
# Cubic Graph Flows, Factors, Oddness, Weak Oddness, and Flow Resistance

Core graph-theoretic definitions and double-counting component parity infrastructure for the
`TruthMines.Results.TutteFiveFlowConjecture` package, built directly on `OrientedGraph`, `IsCirculation`,
`HasNowhereZeroIntFlow`, `HasNowhereZeroGroupFlow`, and `IsLooplessCubic` from
`TruthMines.Results.TutteFiveFlowUnitVectors.Defs`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Directed Cuts, Undirected Cut Boundaries, and Cut Conservation -/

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

/-! ### Incident Edges, Factors, Components, and Double-Counting Parity -/

lemma card_incidentEdges_of_isLooplessCubic {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (v : V) :
    (incidentEdges G v).card = 3 := by
  rcases hcubic.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
  change (Finset.univ.filter (fun e => G.dst e = v ∨ G.src e = v)).card = 3
  rw [hinc]
  have h1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  have h2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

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

/-! ### Flow Resistance, Weak Oddness, and Oddness -/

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

lemma weakOddness_le_of_hasWeakOddnessLe {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {k : ℕ} (hk : HasWeakOddnessLe G k) :
    weakOddness G ≤ k := by
  classical
  exact Nat.find_min' (exists_hasWeakOddnessLe G) hk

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

end TruthMines.Results.TutteFiveFlowConjecture
