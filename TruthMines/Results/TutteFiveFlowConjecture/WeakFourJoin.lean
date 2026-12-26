module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourMarks

/-!
# The partial matching of an even factor with marked odd components

`exists_join` is the parity subgraph theorem on an edge subset `A` of a loopless graph: a
vertex function whose sum is even on every vertex set closed under `A` is the degree parity
of a subset of `A`. The proof is by induction on `A` and uncrossing of two closed sets.

`FactorMarks G F Z` says that `Z` contains exactly one vertex of every odd component of the
even factor `F` and no vertex of an even component. In a loopless cubic graph,
`FactorMarks.exists_matching` then gives a set `N ⊆ F` meeting every unmarked vertex once
and no mark, so that the complement of `F` together with `N` has the local shape of
`MarkData`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {A F : Finset E} {Z : Finset V}

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Closed.union {W W' : Finset V} (h : Closed G A W) (h' : Closed G A W') :
    Closed G A (W ∪ W') := by
  intro e he
  have h₁ := h e he
  have h₂ := h' e he
  simp only [Finset.mem_union]
  tauto

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Closed.sdiff {W W' : Finset V} (h : Closed G A W) (h' : Closed G A W') :
    Closed G A (W \ W') := by
  intro e he
  have h₁ := h e he
  have h₂ := h' e he
  simp only [Finset.mem_sdiff]
  tauto

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma Closed.insert {e : E} {W : Finset V} (h : Closed G A W)
    (he : G.src e ∈ W ↔ G.dst e ∈ W) : Closed G (insert e A) W := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact he
  · exact h g hg

omit [Fintype V] [Fintype E] in
/-- Two closed sets crossed by the new edge have sums of the same parity. -/
private lemma parity_cross {e : E} {t : V → ℕ}
    (hT : ∀ W : Finset V, Closed G (insert e A) W → Even (∑ v ∈ W, t v))
    {W₁ W₂ : Finset V} (h₁ : Closed G A W₁) (h₂ : Closed G A W₂)
    (c₁ : ¬ (G.src e ∈ W₁ ↔ G.dst e ∈ W₁)) (c₂ : ¬ (G.src e ∈ W₂ ↔ G.dst e ∈ W₂)) :
    Even ((∑ v ∈ W₁, t v) + ∑ v ∈ W₂, t v) := by
  by_cases hx : (G.src e ∈ W₁ ↔ G.src e ∈ W₂)
  · have e₁ := hT (W₁ \ W₂) ((h₁.sdiff h₂).insert (by
      simp only [Finset.mem_sdiff]
      tauto))
    have e₂ := hT (W₂ \ W₁) ((h₂.sdiff h₁).insert (by
      simp only [Finset.mem_sdiff]
      tauto))
    have s₁ := Finset.sum_inter_add_sum_sdiff W₁ W₂ t
    have s₂ := Finset.sum_inter_add_sum_sdiff W₂ W₁ t
    rw [Finset.inter_comm] at s₂
    rw [Nat.even_iff] at e₁ e₂ ⊢
    omega
  · have e₁ := hT (W₁ ∪ W₂) ((h₁.union h₂).insert (by
      simp only [Finset.mem_union]
      tauto))
    have e₂ := hT (W₁ ∩ W₂) ((h₁.inter h₂).insert (by
      simp only [Finset.mem_inter]
      tauto))
    have s := Finset.sum_union_inter (s₁ := W₁) (s₂ := W₂) (f := t)
    rw [Nat.even_iff] at e₁ e₂ ⊢
    omega

omit [Fintype V] in
/-- **Parity subgraphs on an edge subset.** In a loopless graph, if the sum of `t` is even
on every vertex set closed under `A`, some subset of `A` has degree parity `t` at every
vertex. -/
theorem exists_join (hloop : ∀ e : E, G.src e ≠ G.dst e) (A : Finset E) :
    ∀ t : V → ℕ, (∀ W : Finset V, Closed G A W → Even (∑ v ∈ W, t v)) →
      ∃ J, J ⊆ A ∧ ∀ v, Even ((incidentEdges G v ∩ J).card + t v) := by
  induction A using Finset.induction_on with
  | empty =>
    intro t hT
    refine ⟨∅, Finset.Subset.refl _, fun v => ?_⟩
    have h := hT {v} (fun e he => absurd he (Finset.notMem_empty e))
    rw [Finset.sum_singleton] at h
    simpa using h
  | @insert e A he ih =>
    intro t hT
    by_cases hall : ∀ W : Finset V, Closed G A W → Even (∑ v ∈ W, t v)
    · obtain ⟨J, hJ, hpar⟩ := ih t hall
      exact ⟨J, hJ.trans (Finset.subset_insert e A), hpar⟩
    · push Not at hall
      obtain ⟨W₁, hW₁, hodd₁⟩ := hall
      have hc₁ : ¬ (G.src e ∈ W₁ ↔ G.dst e ∈ W₁) := fun h => hodd₁ (hT W₁ (hW₁.insert h))
      let t' : V → ℕ := fun v =>
        t v + ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0))
      have hsum : ∀ W : Finset V, ∑ v ∈ W, t' v = (∑ v ∈ W, t v) +
          ((if G.src e ∈ W then 1 else 0) + (if G.dst e ∈ W then 1 else 0)) := by
        intro W
        simp only [t']
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.sum_ite_eq]
      have hall' : ∀ W : Finset V, Closed G A W → Even (∑ v ∈ W, t' v) := by
        intro W hW
        rw [hsum]
        by_cases hc : (G.src e ∈ W ↔ G.dst e ∈ W)
        · have h0 := hT W (hW.insert hc)
          rw [Nat.even_iff] at h0 ⊢
          by_cases hs : G.src e ∈ W
          · have hd := hc.mp hs
            simp only [hs, hd, ↓reduceIte]
            omega
          · have hd : G.dst e ∉ W := fun h => hs (hc.mpr h)
            simp only [hs, hd, ↓reduceIte]
            omega
        · have h2 := parity_cross hT hW₁ hW hc₁ hc
          rw [Nat.even_iff] at h2 hodd₁ ⊢
          by_cases hs : G.src e ∈ W
          · have hd : G.dst e ∉ W := fun h => hc ⟨fun _ => h, fun _ => hs⟩
            simp only [hs, hd, ↓reduceIte]
            omega
          · have hd : G.dst e ∈ W := by
              by_contra h
              exact hc ⟨fun h' => absurd h' hs, fun h' => absurd h' h⟩
            simp only [hs, hd, ↓reduceIte]
            omega
      obtain ⟨J, hJ, hpar⟩ := ih t' hall'
      have heJ : e ∉ J := fun h => he (hJ h)
      refine ⟨insert e J, Finset.insert_subset_insert e hJ, fun v => ?_⟩
      have hp := hpar v
      simp only [t'] at hp
      have hcard : (incidentEdges G v ∩ insert e J).card = (incidentEdges G v ∩ J).card +
          ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)) := by
        have hl := hloop e
        by_cases hin : e ∈ incidentEdges G v
        · rw [Finset.inter_insert_of_mem hin,
            Finset.card_insert_of_notMem (fun h => heJ (Finset.mem_inter.mp h).2)]
          rw [incidentEdges, Finset.mem_filter] at hin
          rcases hin.2 with hd | hs
          · have hs' : G.src e ≠ v := fun h => hl (h.trans hd.symm)
            simp [hs', hd]
          · have hd' : G.dst e ≠ v := fun h => hl (hs.trans h.symm)
            simp [hs, hd']
        · rw [Finset.inter_insert_of_notMem hin]
          rw [incidentEdges, Finset.mem_filter] at hin
          have hs' : G.src e ≠ v := fun h => hin ⟨Finset.mem_univ e, Or.inr h⟩
          have hd' : G.dst e ≠ v := fun h => hin ⟨Finset.mem_univ e, Or.inl h⟩
          simp [hs', hd']
      rw [hcard]
      rw [Nat.even_iff] at hp ⊢
      omega

/-! ### Components of the factor -/

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A component of `F` is closed under `F`. -/
lemma closed_compOf (G : OrientedGraph V E) (F : Finset E) (v : V) :
    Closed G F (compOf G F v) := by
  intro e he
  rw [mem_compOf_iff, mem_compOf_iff]
  constructor
  · intro h
    exact h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  · intro h
    exact h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A set closed under `F` contains the component of each of its vertices. -/
lemma Closed.compOf_subset {W : Finset V} (h : Closed G F W) {v : V} (hv : v ∈ W) :
    compOf G F v ⊆ W := by
  intro w hw
  rw [mem_compOf_iff] at hw
  induction hw with
  | refl => exact hv
  | tail _ hab ih =>
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
    · exact (h e he).mp ih
    · exact (h e he).mpr ih

/-- The marks: one vertex in every odd component of the even factor `F`, none in an even
component. -/
structure FactorMarks (G : OrientedGraph V E) (F : Finset E) (Z : Finset V) : Prop where
  even : IsEvenFactor G F
  odd : ∀ z ∈ Z, Odd (compOf G F z).card
  inj : ∀ z ∈ Z, ∀ z' ∈ Z, z' ∈ compOf G F z → z' = z
  hit : ∀ v, Odd (compOf G F v).card → ∃ z ∈ Z, z ∈ compOf G F v

omit [Fintype E] [DecidableEq E] in
private lemma even_comp (hodd : ∀ z ∈ Z, Odd (compOf G F z).card)
    (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, z' ∈ compOf G F z → z' = z)
    (hhit : ∀ v, Odd (compOf G F v).card → ∃ z ∈ Z, z ∈ compOf G F v) (v : V) :
    Even (compOf G F v \ Z).card := by
  have h := Finset.card_sdiff_add_card_inter (compOf G F v) Z
  by_cases hv : Odd (compOf G F v).card
  · obtain ⟨z, hz, hzv⟩ := hhit v hv
    have hK : compOf G F z = compOf G F v := compOf_eq_of_mem G F hzv
    have hinter : compOf G F v ∩ Z = {z} := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwZ⟩
        exact hinj z hz w hwZ (hK.symm ▸ hw)
      · rintro rfl
        exact ⟨hzv, hz⟩
    rw [hinter, Finset.card_singleton] at h
    obtain ⟨k, hk⟩ := hv
    exact ⟨k, by omega⟩
  · have hinter : compOf G F v ∩ Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hw, hwZ⟩ := Finset.mem_inter.mp hw
      exact hv (compOf_eq_of_mem G F hw ▸ hodd w hwZ)
    rw [hinter, Finset.card_empty] at h
    rw [Nat.not_odd_iff_even] at hv
    obtain ⟨k, hk⟩ := hv
    exact ⟨k, by omega⟩

omit [Fintype E] [DecidableEq E] in
private lemma even_closed_aux (hodd : ∀ z ∈ Z, Odd (compOf G F z).card)
    (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, z' ∈ compOf G F z → z' = z)
    (hhit : ∀ v, Odd (compOf G F v).card → ∃ z ∈ Z, z ∈ compOf G F v) :
    ∀ (n : ℕ) (W : Finset V), W.card = n → Closed G F W → Even (W \ Z).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hn hW
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · have hsub := hW.compOf_subset hv
      have hW' : Closed G F (W \ compOf G F v) := hW.sdiff (closed_compOf G F v)
      have hlt : (W \ compOf G F v).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hsub ⟨v, mem_compOf_self G F v⟩)
      have h1 := ih _ hlt (W \ compOf G F v) rfl hW'
      have h2 := even_comp hodd hinj hhit v
      have hsplit : W \ Z = (W \ compOf G F v) \ Z ∪ (compOf G F v \ Z) := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hw, hwZ⟩
          by_cases hwK : w ∈ compOf G F v
          · exact Or.inr ⟨hwK, hwZ⟩
          · exact Or.inl ⟨⟨hw, hwK⟩, hwZ⟩
        · rintro (⟨⟨hw, -⟩, hwZ⟩ | ⟨hwK, hwZ⟩)
          · exact ⟨hw, hwZ⟩
          · exact ⟨hsub hwK, hwZ⟩
      have hdisj : Disjoint ((W \ compOf G F v) \ Z) (compOf G F v \ Z) := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 (Finset.mem_sdiff.mp hw').1
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      exact h1.add h2

/-- With marks as in `FactorMarks`, a set closed under the factor has an even number of
unmarked vertices. -/
theorem FactorMarks.even_closed (fm : FactorMarks G F Z) {W : Finset V} (hW : Closed G F W) :
    Even (W \ Z).card :=
  even_closed_aux fm.odd fm.inj fm.hit W.card W rfl hW

omit [Fintype V] in
/-- At a vertex of a loopless cubic graph the edges outside and inside `F` number three. -/
lemma card_compl_add (hc : IsLooplessCubic G) (F : Finset E) (v : V) :
    (incidentEdges G v ∩ (Finset.univ \ F)).card + (incidentEdges G v ∩ F).card = 3 := by
  have h3 := card_incidentEdges_of_isLooplessCubic hc v
  have h := Finset.card_sdiff_add_card_inter (incidentEdges G v) F
  have heq : incidentEdges G v ∩ (Finset.univ \ F) = incidentEdges G v \ F := by
    ext e
    simp
  rw [heq]
  omega

/-- **The partial matching.** In a loopless cubic graph with marks as in `FactorMarks`,
some `N ⊆ F` meets every unmarked vertex once and no mark. The complement of `F` and `N`
have the local shape of `MarkData`, and no edge of `F` outside `N` joins two marks. -/
theorem FactorMarks.exists_matching (fm : FactorMarks G F Z) (hc : IsLooplessCubic G) :
    ∃ N, N ⊆ F ∧ MarkData G (Finset.univ \ F) N Z ∧
      ∀ e, e ∉ (Finset.univ \ F) ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z) := by
  classical
  have hloop := hc.1
  obtain ⟨J, hJF, hJ⟩ := exists_join hloop F (fun v => if v ∉ Z then 1 else 0) (by
    intro W hW
    have h := fm.even_closed hW
    rwa [Finset.sdiff_eq_filter, Finset.card_filter] at h)
  have hdegJF : ∀ v, (incidentEdges G v ∩ J).card ≤ (incidentEdges G v ∩ F).card :=
    fun v => Finset.card_le_card (Finset.inter_subset_inter_left hJF)
  let U : Finset V := Finset.univ.filter
    (fun v => ∃ z, (z ∈ Z ∧ (incidentEdges G z ∩ J).card = 2) ∧ v ∈ compOf G F z)
  have hmemU : ∀ v, v ∈ U ↔
      ∃ z, (z ∈ Z ∧ (incidentEdges G z ∩ J).card = 2) ∧ v ∈ compOf G F z := by
    intro v
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  have hU : Closed G F U := by
    intro e he
    rw [hmemU, hmemU]
    constructor
    · rintro ⟨z, hz, hs⟩
      exact ⟨z, hz, (closed_compOf G F z e he).mp hs⟩
    · rintro ⟨z, hz, hd⟩
      exact ⟨z, hz, (closed_compOf G F z e he).mpr hd⟩
  have key : ∀ (v : V) (e : E), e ∈ incidentEdges G v → e ∈ F → (G.src e ∈ U ↔ v ∈ U) := by
    intro v e hev heF
    rw [incidentEdges, Finset.mem_filter] at hev
    rcases hev.2 with h | h
    · rw [← h]
      exact hU e heF
    · rw [← h]
  let S : Finset E := Finset.univ.filter (fun e => G.src e ∈ U)
  let N : Finset E := (J \ S) ∪ ((F \ J) ∩ S)
  have hNF : N ⊆ F := by
    intro e he
    simp only [N, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at he
    rcases he with ⟨heJ, -⟩ | ⟨⟨heF, -⟩, -⟩
    · exact hJF heJ
    · exact heF
  have hinU : ∀ v ∈ U, incidentEdges G v ∩ N = (incidentEdges G v ∩ F) \ J := by
    intro v hv
    ext e
    simp only [N, S, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hev, ⟨heJ, hnS⟩ | ⟨⟨heF, heJ⟩, -⟩⟩
      · exact absurd ((key v e hev (hJF heJ)).mpr hv) hnS
      · exact ⟨⟨hev, heF⟩, heJ⟩
    · rintro ⟨⟨hev, heF⟩, heJ⟩
      exact ⟨hev, Or.inr ⟨⟨heF, heJ⟩, (key v e hev heF).mpr hv⟩⟩
  have houtU : ∀ v, v ∉ U → incidentEdges G v ∩ N = incidentEdges G v ∩ J := by
    intro v hv
    ext e
    simp only [N, S, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hev, ⟨heJ, -⟩ | ⟨⟨heF, -⟩, hS⟩⟩
      · exact ⟨hev, heJ⟩
      · exact absurd ((key v e hev heF).mp hS) hv
    · rintro ⟨hev, heJ⟩
      exact ⟨hev, Or.inl ⟨heJ, fun hS => hv ((key v e hev (hJF heJ)).mp hS)⟩⟩
  have cardN_in : ∀ v ∈ U, (incidentEdges G v ∩ N).card + (incidentEdges G v ∩ J).card =
      (incidentEdges G v ∩ F).card := by
    intro v hv
    rw [hinU v hv]
    have h := Finset.card_sdiff_add_card_inter (incidentEdges G v ∩ F) J
    rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr hJF] at h
  have hsum := card_compl_add hc F
  refine ⟨N, hNF, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro e he heN
    exact (Finset.mem_sdiff.mp he).2 (hNF heN)
  · intro v hvZ
    have hF := fm.even v
    have hle := hdegJF v
    have hpar := hJ v
    have hs := hsum v
    simp only [hvZ, not_true_eq_false, ↓reduceIte, add_zero] at hpar
    rw [Nat.even_iff] at hpar
    have hN0 : (incidentEdges G v ∩ N).card = 0 := by
      by_cases hvU : v ∈ U
      · obtain ⟨z, ⟨hzZ, hz2⟩, hvz⟩ := (hmemU v).mp hvU
        have hvz' : v = z := fm.inj z hzZ v hvZ hvz
        subst hvz'
        have := cardN_in v hvU
        omega
      · rw [houtU v hvU]
        have hne : (incidentEdges G v ∩ J).card ≠ 2 := fun h2 =>
          hvU ((hmemU v).mpr ⟨v, ⟨hvZ, h2⟩, mem_compOf_self G F v⟩)
        omega
    refine ⟨Finset.card_eq_zero.mp hN0, ?_⟩
    rw [Nat.odd_iff]
    omega
  · intro v hvZ
    have hF := fm.even v
    have hle := hdegJF v
    have hpar := hJ v
    have hs := hsum v
    simp only [hvZ, not_false_eq_true, ↓reduceIte] at hpar
    rw [Nat.even_iff] at hpar
    have hN1 : (incidentEdges G v ∩ N).card = 1 := by
      by_cases hvU : v ∈ U
      · have := cardN_in v hvU
        omega
      · rw [houtU v hvU]
        omega
    exact ⟨by omega, hN1⟩
  · rintro e he ⟨hs, hd⟩
    have heF : e ∈ F := by
      by_contra h
      exact he (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩))
    have hmem : G.dst e ∈ compOf G F (G.src e) :=
      (mem_compOf_iff G F _ _).mpr (Relation.ReflTransGen.single ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩)
    exact hloop e (fm.inj _ hs _ hd hmem).symm

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
