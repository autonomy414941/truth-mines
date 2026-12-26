module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourPairs

/-!
# An isolated vertex adjacent to the three other isolated marks

`Base.hasMarkChoices_of_star`: let `F` be an even factor as in `Base`, in a loopless cubic
graph whose sets of at most five vertices span forests, with four marks as in
`FactorMarks` that are all isolated vertices of `F`, one of them adjacent to the other
three. Then the mark choices of `HasMarkChoices` exist.

The assignment is supported on the factor together with the three star edges. The centre
and one leaf have the same sign and the other two leaves the opposite sign. Take a further
neighbour of the first leaf. If it has the sign of that leaf, the assignment is replaced
by the one reversed on the factor, in which every unmarked vertex changes sign. Then no
four vertices of equal sign have exactly six boundary edges, and the centre has two
spokes to marks of the opposite sign.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {F N M : Finset E} {Z B Q : Finset V} {f : E → ℤ}

/-- If no mark meets an edge of `F` and every edge outside `F` at an unmarked vertex
carries zero, reversing the assignment on `F` and the signs of the unmarked vertices gives
a marked signed assignment. -/
private lemma MarkedAssignment.flip_factor (h : MarkedAssignment G B Z f)
    (hiso : ∀ v ∈ Z, ∀ e ∈ incidentEdges G v, e ∉ F)
    (hzero : ∀ v, v ∉ Z → ∀ e ∈ incidentEdges G v, e ∉ F → f e = 0) :
    MarkedAssignment G (Finset.univ.filter (fun v => (v ∈ Z ↔ v ∈ B))) Z
      (fun e => if e ∈ F then -f e else f e) where
  positive := by
    have heq : Z ∩ Finset.univ.filter (fun v => (v ∈ Z ↔ v ∈ B)) = Z ∩ B := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [heq, h.positive]
  negative := by
    have heq : Z \ Finset.univ.filter (fun v => (v ∈ Z ↔ v ∈ B)) = Z \ B := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [heq, h.negative]
  unit := by
    intro e
    split_ifs
    · rw [abs_neg]
      exact h.unit e
    · exact h.unit e
  div := by
    intro v
    have hsrc : ∀ e ∈ Finset.univ.filter (fun e => G.src e = v), e ∈ incidentEdges G v := by
      intro e he
      rw [incidentEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ e, Or.inr (Finset.mem_filter.mp he).2⟩
    have hdst : ∀ e ∈ Finset.univ.filter (fun e => G.dst e = v), e ∈ incidentEdges G v := by
      intro e he
      rw [incidentEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ e, Or.inl (Finset.mem_filter.mp he).2⟩
    have hdiv := h.div v
    by_cases hv : v ∈ Z
    · have h₁ : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (if e ∈ F then -f e else f e) =
          ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e :=
        Finset.sum_congr rfl fun e he => by simp only [hiso v hv e (hsrc e he), ↓reduceIte]
      have h₂ : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (if e ∈ F then -f e else f e) =
          ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e :=
        Finset.sum_congr rfl fun e he => by simp only [hiso v hv e (hdst e he), ↓reduceIte]
      rw [h₁, h₂, hdiv]
      by_cases hb : v ∈ B <;> simp [hv, hb]
    · have hneg : ∀ e ∈ incidentEdges G v, (if e ∈ F then -f e else f e) = -f e := by
        intro e he
        by_cases heF : e ∈ F
        · simp only [heF, ↓reduceIte]
        · simp only [heF, ↓reduceIte, hzero v hv e he heF, neg_zero]
      have h₁ : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (if e ∈ F then -f e else f e) =
          -∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e he => hneg e (hsrc e he)
      have h₂ : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (if e ∈ F then -f e else f e) =
          -∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e he => hneg e (hdst e he)
      rw [h₁, h₂]
      by_cases hb : v ∈ B
      · simp only [hv, hb, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true] at hdiv ⊢
        linarith
      · simp only [hv, hb, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_self] at hdiv ⊢
        linarith

omit [Fintype V] [Fintype E] in
private lemma card_inter_triple {A : Finset E} {s₁ s₂ s₃ : E} (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃)
    (h23 : s₂ ≠ s₃) : (A ∩ {s₁, s₂, s₃}).card =
      (if s₁ ∈ A then 1 else 0) + (if s₂ ∈ A then 1 else 0) + (if s₃ ∈ A then 1 else 0) := by
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, add_assoc]

omit [Fintype V] in
/-- In the star case the factor without the matching together with the three star edges,
and the matching, have the local shape of `MarkData`. -/
private lemma star_markData (hc : IsLooplessCubic G) (hN : N ⊆ F)
    (md₀ : MarkData G (Finset.univ \ F) N Z) {x y₁ y₂ y₃ : V} {s₁ s₂ s₃ : E}
    (hs : Split Z x y₁ y₂ y₃) (hiso : ∀ v ∈ Z, (incidentEdges G v ∩ F).card = 0)
    (j₁ : Joins G s₁ x y₁) (j₂ : Joins G s₂ x y₂) (j₃ : Joins G s₃ x y₃) :
    MarkData G ((F \ N) ∪ {s₁, s₂, s₃}) N Z := by
  obtain ⟨hxZ, h1Z, h2Z, h3Z⟩ := hs.mem
  have h12 : s₁ ≠ s₂ := j₁.ne_edge j₂ (Or.inr hs.a'b) (Or.inl hs.ab)
  have h13 : s₁ ≠ s₃ := j₁.ne_edge j₃ (Or.inr hs.a'b') (Or.inl hs.ab')
  have h23 : s₂ ≠ s₃ := j₂.ne_edge j₃ (Or.inr hs.bb') (Or.inl hs.ab')
  have hSF : ∀ e ∈ ({s₁, s₂, s₃} : Finset E), e ∉ F := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact notMem_of_isolated (hiso x hxZ) j₁.mem_incident
    · exact notMem_of_isolated (hiso x hxZ) j₂.mem_incident
    · exact notMem_of_isolated (hiso x hxZ) j₃.mem_incident
  have nin : ∀ {s : E} {p q v : V}, Joins G s p q → v ≠ p → v ≠ q → s ∉ incidentEdges G v :=
    fun j h1 h2 hi => (j.eq_or_eq hi).elim h1 h2
  have hsplit : ∀ v, (incidentEdges G v ∩ ((F \ N) ∪ {s₁, s₂, s₃})).card =
      (incidentEdges G v ∩ (F \ N)).card + (incidentEdges G v ∩ {s₁, s₂, s₃}).card := by
    intro v
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro e he he'
    exact hSF e (Finset.mem_inter.mp he').2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e he heN
    rcases Finset.mem_union.mp he with h | h
    · exact (Finset.mem_sdiff.mp h).2 heN
    · exact hSF e h (hN heN)
  · intro v hv
    refine ⟨(md₀.mark v hv).1, ?_⟩
    have hJ : (incidentEdges G v ∩ (F \ N)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact notMem_of_isolated (hiso v hv) (Finset.mem_inter.mp he).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1
    rw [hsplit, hJ, card_inter_triple h12 h13 h23, zero_add]
    rw [hs.eq] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [j₁.mem_incident, j₂.mem_incident, j₃.mem_incident, ↓reduceIte]
      decide
    · simp only [j₁.symm.mem_incident, nin j₂ hs.aa'.symm hs.a'b,
        nin j₃ hs.aa'.symm hs.a'b', ↓reduceIte]
      decide
    · simp only [j₂.symm.mem_incident, nin j₁ hs.ab.symm hs.a'b.symm,
        nin j₃ hs.ab.symm hs.bb', ↓reduceIte]
      decide
    · simp only [j₃.symm.mem_incident, nin j₁ hs.ab'.symm hs.a'b'.symm,
        nin j₂ hs.ab'.symm hs.bb'.symm, ↓reduceIte]
      decide
  · intro v hv
    obtain ⟨hM, hN1⟩ := md₀.unmarked v hv
    refine ⟨?_, hN1⟩
    have hdeg := card_compl_add hc F v
    have hFN := Finset.card_sdiff_add_card_inter (incidentEdges G v ∩ F) N
    rw [Finset.inter_sdiff_assoc, Finset.inter_assoc, Finset.inter_eq_right.mpr hN] at hFN
    have hv1 : v ≠ x := fun h => hv (h ▸ hxZ)
    have hv2 : v ≠ y₁ := fun h => hv (h ▸ h1Z)
    have hv3 : v ≠ y₂ := fun h => hv (h ▸ h2Z)
    have hv4 : v ≠ y₃ := fun h => hv (h ▸ h3Z)
    rw [hsplit, card_inter_triple h12 h13 h23]
    simp only [nin j₁ hv1 hv2, nin j₂ hv1 hv3, nin j₃ hv1 hv4, ↓reduceIte]
    omega

/-- An assignment on the factor and the star with the centre and the first leaf of equal
sign. -/
private lemma star_assignment (hloop : ∀ e : E, G.src e ≠ G.dst e) (md : MarkData G M N Z)
    {x y₁ y₂ y₃ : V} {s₁ s₂ s₃ : E} (hs : Split Z x y₁ y₂ y₃) (j₁ : Joins G s₁ x y₁)
    (j₂ : Joins G s₂ x y₂) (j₃ : Joins G s₃ x y₃) (hs₁ : s₁ ∈ M) (hs₂ : s₂ ∈ M)
    (hs₃ : s₃ ∈ M) :
    ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
      (x ∈ B ↔ y₁ ∈ B) ∧ (y₂ ∈ B ↔ y₃ ∈ B) ∧ (x ∈ B ↔ y₂ ∉ B) := by
  have hconn : ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v := by
    intro u hu v hv W hW
    have hx : ∀ m ∈ Z, (x ∈ W ↔ m ∈ W) := by
      intro m hm
      rw [hs.eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · rw [h]
      · rw [h]
        exact (j₁.cross_iff W).mp (hW s₁ (Finset.mem_union_left _ hs₁))
      · rw [h]
        exact (j₂.cross_iff W).mp (hW s₂ (Finset.mem_union_left _ hs₂))
      · rw [h]
        exact (j₃.cross_iff W).mp (hW s₃ (Finset.mem_union_left _ hs₃))
    exact (hx u hu).symm.trans (hx v hv)
  obtain ⟨B, f, h, hsupp, e1, e2, e3, -, -⟩ := md.exists_assignment hloop hs hconn
    Requirement.none Requirement.none trivial trivial (fun h => h.1)
  exact ⟨B, f, h, hsupp, e1, e2, e3⟩

omit [Fintype V] in
/-- No positive four-vertex shore in the star case. -/
private lemma star_no_shore (hc : IsLooplessCubic G) (hg : SmallForests G)
    (h : MarkedAssignment G B Z f) {x y₁ y₂ y₃ n₁ : V} {s₁ s₂ s₃ g₁ : E}
    (hs : Split Z x y₁ y₂ y₃) (j₁ : Joins G s₁ x y₁) (j₂ : Joins G s₂ x y₂)
    (j₃ : Joins G s₃ x y₃)
    (hzero : ∀ v ∈ Z, v ≠ x → ∀ e ∈ incidentEdges G v, e ∉ ({s₁, s₂, s₃} : Finset E) → f e = 0)
    (e1 : x ∈ B ↔ y₁ ∈ B) (e2 : y₂ ∈ B ↔ y₃ ∈ B) (e3 : x ∈ B ↔ y₂ ∉ B)
    (jg : Joins G g₁ y₁ n₁) (hg₁ : g₁ ∉ ({s₁, s₂, s₃} : Finset E)) (hn : n₁ ∈ B ↔ y₁ ∉ B)
    (hQ4 : Q.card = 4) (hQ6 : (cutEdges G Q).card = 6) (hbal : balance B Q = 4) : False := by
  have hb := h.badShore hbal hQ6
  have hQB : Q ⊆ B := by
    have h₁ := balance_eq B Q
    have h₂ := Finset.card_inter_add_card_sdiff Q B
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
  obtain ⟨hxZ, h1Z, h2Z, h3Z⟩ := hs.mem
  have hmemQ : ∀ m ∈ Z, m ∈ B → m ∈ Q := by
    intro m hm hmB
    have hmem : m ∈ Z ∩ B := Finset.mem_inter.mpr ⟨hm, hmB⟩
    rw [← hb.marks] at hmem
    exact (Finset.mem_inter.mp hmem).1
  by_cases hxB : x ∈ B
  · have hy₁B : y₁ ∈ B := e1.mp hxB
    have hn₁Q : n₁ ∈ Q := hb.mem_of_value jg (hmemQ y₁ h1Z hy₁B)
      (valueAt_ne_one_of_zero y₁ (hzero y₁ h1Z hs.aa'.symm g₁ jg.mem_incident hg₁))
    exact hn.mp (hQB hn₁Q) hy₁B
  · have hy₂B : y₂ ∈ B := by
      by_contra h2
      exact hxB (e3.mpr h2)
    have hy₃B : y₃ ∈ B := e2.mp hy₂B
    have hy₂Q := hmemQ y₂ h2Z hy₂B
    have hy₃Q := hmemQ y₃ h3Z hy₃B
    have hint : ∀ v ∈ Z, v ≠ x → v ∈ Q → ∀ e ∈ incidentEdges G v,
        e ∉ ({s₁, s₂, s₃} : Finset E) → e ∈ internalEdges G Q := by
      intro v hvZ hvx hvQ e he heS
      obtain ⟨q, -, hj⟩ := exists_joins hc.1 he
      exact hj.mem_internalEdges hvQ (hb.mem_of_value hj hvQ
        (valueAt_ne_one_of_zero v (hzero v hvZ hvx e he heS)))
    have nin : ∀ {s : E} {p q v : V}, Joins G s p q → v ≠ p → v ≠ q →
        s ∉ incidentEdges G v := fun j h1 h2 hi => (j.eq_or_eq hi).elim h1 h2
    have hT₂ : (incidentEdges G y₂).erase s₂ ⊆ internalEdges G Q := by
      intro e he
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp he
      refine hint y₂ h2Z hs.ab.symm hy₂Q e hi ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, hne, ?_⟩
      · rintro rfl
        exact nin j₁ hs.ab.symm hs.a'b.symm hi
      · rintro rfl
        exact nin j₃ hs.ab.symm hs.bb' hi
    have hT₃ : (incidentEdges G y₃).erase s₃ ⊆ internalEdges G Q := by
      intro e he
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp he
      refine hint y₃ h3Z hs.ab'.symm hy₃Q e hi ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, hne⟩
      · rintro rfl
        exact nin j₁ hs.ab'.symm hs.a'b'.symm hi
      · rintro rfl
        exact nin j₂ hs.ab'.symm hs.bb'.symm hi
    have hdisj : Disjoint ((incidentEdges G y₂).erase s₂) ((incidentEdges G y₃).erase s₃) := by
      rw [Finset.disjoint_left]
      intro e he he'
      have hi := (Finset.mem_erase.mp he).2
      have hi' := (Finset.mem_erase.mp he').2
      obtain ⟨q, hq, hj⟩ := exists_joins hc.1 hi
      rcases hj.eq_or_eq hi' with h | h
      · exact hs.bb' h.symm
      · rw [← h] at hj
        exact hg.no_triangle ⟨s₂, j₂⟩ ⟨e, hj⟩ ⟨s₃, j₃.symm⟩
    have hcard := Finset.card_le_card (Finset.union_subset hT₂ hT₃)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem j₂.symm.mem_incident,
      Finset.card_erase_of_mem j₃.symm.mem_incident, card_incidentEdges_of_isLooplessCubic hc,
      card_incidentEdges_of_isLooplessCubic hc] at hcard
    have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hc Q
    omega

/-- **The star case.** For an even factor as in `Base` with four marks as in `FactorMarks`
that are all isolated vertices of the factor, one of them adjacent to the other three,
the mark choices exist. -/
theorem Base.hasMarkChoices_of_star (hb : Base G F) (fm : FactorMarks G F Z)
    {x y₁ y₂ y₃ : V} (hs : Split Z x y₁ y₂ y₃)
    (hiso : ∀ v ∈ Z, (incidentEdges G v ∩ F).card = 0) (a₁ : Adj G x y₁) (a₂ : Adj G x y₂)
    (a₃ : Adj G x y₃) : HasMarkChoices G := by
  have hc := hb.cubic
  have hg := hb.forests
  obtain ⟨hxZ, h1Z, h2Z, h3Z⟩ := hs.mem
  obtain ⟨N, hNF, md₀, -⟩ := fm.exists_matching hc
  obtain ⟨s₁, j₁⟩ := a₁
  obtain ⟨s₂, j₂⟩ := a₂
  obtain ⟨s₃, j₃⟩ := a₃
  have h23 : s₂ ≠ s₃ := j₂.ne_edge j₃ (Or.inr hs.bb') (Or.inl hs.ab')
  have md := star_markData hc hNF md₀ hs hiso j₁ j₂ j₃
  obtain ⟨B, f, h, hsupp, e1, e2, e3⟩ := star_assignment hc.1 md hs j₁ j₂ j₃ (by simp) (by simp)
    (by simp)
  obtain ⟨g₁, hg₁i, hg₁s⟩ := Finset.exists_mem_ne
    (by rw [card_incidentEdges_of_isLooplessCubic hc y₁]; norm_num :
      1 < (incidentEdges G y₁).card) s₁
  obtain ⟨n₁, -, jg⟩ := exists_joins hc.1 hg₁i
  have hg₁S : g₁ ∉ ({s₁, s₂, s₃} : Finset E) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hg₁s, ?_, ?_⟩
    · intro h
      rw [h] at hg₁i
      rcases j₂.eq_or_eq hg₁i with h' | h'
      · exact hs.aa' h'.symm
      · exact hs.a'b h'
    · intro h
      rw [h] at hg₁i
      rcases j₃.eq_or_eq hg₁i with h' | h'
      · exact hs.aa' h'.symm
      · exact hs.a'b' h'
  have hn₁Z : n₁ ∉ Z := by
    intro hn
    rw [hs.eq] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h
    · rw [h] at jg
      exact hg₁s (hg.no_digon jg.symm j₁)
    · rw [h] at jg
      exact (Adj.ne hg ⟨g₁, jg⟩) rfl
    · rw [h] at jg
      exact hg.no_triangle ⟨s₁, j₁⟩ ⟨g₁, jg⟩ ⟨s₂, j₂.symm⟩
    · rw [h] at jg
      exact hg.no_triangle ⟨s₁, j₁⟩ ⟨g₁, jg⟩ ⟨s₃, j₃.symm⟩
  have hSZ : ∀ e ∈ ({s₁, s₂, s₃} : Finset E), ∀ v, e ∈ incidentEdges G v → v ∈ Z := by
    intro e he v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rcases j₁.eq_or_eq hv with h' | h' <;> rw [h'] <;> assumption
    · rcases j₂.eq_or_eq hv with h' | h' <;> rw [h'] <;> assumption
    · rcases j₃.eq_or_eq hv with h' | h' <;> rw [h'] <;> assumption
  have hzero_all : ∀ e, e ∉ F → e ∉ ({s₁, s₂, s₃} : Finset E) → f e = 0 := by
    intro e heF heS
    refine (hsupp e).mpr ?_
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
    exact ⟨⟨fun h' => heF h'.1, heS⟩, fun h' => heF (hNF h')⟩
  have hisoE : ∀ v ∈ Z, ∀ e ∈ incidentEdges G v, e ∉ F :=
    fun v hv e he => notMem_of_isolated (hiso v hv) he
  have finish : ∀ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f →
      (∀ v ∈ Z, v ≠ x → ∀ e ∈ incidentEdges G v, e ∉ ({s₁, s₂, s₃} : Finset E) → f e = 0) →
      (x ∈ B ↔ y₁ ∈ B) → (y₂ ∈ B ↔ y₃ ∈ B) → (x ∈ B ↔ y₂ ∉ B) → (n₁ ∈ B ↔ y₁ ∉ B) →
      HasMarkChoices G := by
    intro B f h hzero e1 e2 e3 hn
    have hcompl : ∀ v, v ∈ Finset.univ \ B ↔ v ∉ B := fun v => by simp
    have hy₂ : x ∉ B → y₂ ∈ B := fun hxB => by
      by_contra h2
      exact hxB (e3.mpr h2)
    refine ⟨B, Z, f, h, Or.inr ⟨?_, Or.inl ⟨x, hxZ, ?_⟩⟩⟩
    · intro Q hQ4 hQ6 habs
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 4)).mp habs with hpos | hneg
      · exact star_no_shore hc hg h hs j₁ j₂ j₃ hzero e1 e2 e3 jg hg₁S hn hQ4 hQ6 hpos
      · refine star_no_shore hc hg h.flip hs j₁ j₂ j₃ ?_ ?_ ?_ ?_ jg hg₁S ?_ hQ4 hQ6
          (by rw [balance_flip, hneg]; norm_num)
        · intro v hv hvx e he heS
          simp only [hzero v hv hvx e he heS, neg_zero]
        · rw [hcompl, hcompl]
          exact not_congr e1
        · rw [hcompl, hcompl]
          exact not_congr e2
        · rw [hcompl, hcompl]
          exact not_congr e3
        · rw [hcompl, hcompl]
          exact not_congr hn
    · have hsub : ({s₂, s₃} : Finset E) ⊆
          incidentEdges G x ∩ (internalEdges G Z ∩ cutEdges G (Z ∩ B)) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · refine Finset.mem_inter.mpr ⟨j₂.mem_incident,
            Finset.mem_inter.mpr ⟨j₂.mem_internalEdges hxZ h2Z, ?_⟩⟩
          by_cases hxB : x ∈ B
          · exact j₂.mem_cut (Finset.mem_inter.mpr ⟨hxZ, hxB⟩)
              (fun h' => e3.mp hxB (Finset.mem_inter.mp h').2)
          · exact j₂.symm.mem_cut (Finset.mem_inter.mpr ⟨h2Z, hy₂ hxB⟩)
              (fun h' => hxB (Finset.mem_inter.mp h').2)
        · refine Finset.mem_inter.mpr ⟨j₃.mem_incident,
            Finset.mem_inter.mpr ⟨j₃.mem_internalEdges hxZ h3Z, ?_⟩⟩
          by_cases hxB : x ∈ B
          · exact j₃.mem_cut (Finset.mem_inter.mpr ⟨hxZ, hxB⟩)
              (fun h' => e3.mp hxB (e2.mpr (Finset.mem_inter.mp h').2))
          · exact j₃.symm.mem_cut (Finset.mem_inter.mpr ⟨h3Z, e2.mp (hy₂ hxB)⟩)
              (fun h' => hxB (Finset.mem_inter.mp h').2)
      calc 2 = ({s₂, s₃} : Finset E).card := (Finset.card_pair h23).symm
        _ ≤ _ := Finset.card_le_card hsub
  by_cases hn : (n₁ ∈ B ↔ y₁ ∉ B)
  · exact finish B f h (fun v hv _ e he heS => hzero_all e (hisoE v hv e he) heS) e1 e2 e3 hn
  · have h' := h.flip_factor hisoE (fun v hv e he heF =>
      hzero_all e heF (fun heS => hv (hSZ e heS v he)))
    have hmark : ∀ m ∈ Z, (m ∈ Finset.univ.filter (fun v => (v ∈ Z ↔ v ∈ B)) ↔ m ∈ B) := by
      intro m hm
      simp [hm]
    have hn' : n₁ ∈ Finset.univ.filter (fun v => (v ∈ Z ↔ v ∈ B)) ↔ n₁ ∉ B := by
      simp [hn₁Z]
    refine finish _ _ h' ?_ ?_ ?_ ?_ ?_
    · intro v hv _ e he heS
      simp only [hisoE v hv e he, ↓reduceIte]
      exact hzero_all e (hisoE v hv e he) heS
    · rw [hmark x hxZ, hmark y₁ h1Z]
      exact e1
    · rw [hmark y₂ h2Z, hmark y₃ h3Z]
      exact e2
    · rw [hmark x hxZ, hmark y₂ h2Z]
      exact e3
    · rw [hn', hmark y₁ h1Z]
      constructor
      · intro h1 h2
        exact hn ⟨fun h3 => absurd h3 h1, fun h3 => absurd h2 h3⟩
      · intro h1 h2
        exact hn ⟨fun _ => h1, fun _ => h2⟩

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
