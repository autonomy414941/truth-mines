module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourJoin
public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourShores

/-!
# Two exchanges on a marked even factor

Let `Z` mark the odd components of an even factor `F` of a loopless cubic graph as in
`FactorMarks`.

* `FactorMarks.exchange`: two different isolated vertices of `F` joined by two paths of
  length three whose middle edges are different edges of `F`, and whose end edges differ
  at both isolated vertices, give an even factor with fewer isolated vertices and at most
  `Z.card` odd components.
* `FactorMarks.hasOddnessLe_of_two_edges`: if `Z` consists of four marks that two edges
  outside `F` match in pairs, the graph has a 2-factor with at most four odd components.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {F : Finset E} {Z : Finset V}

omit [Fintype V] [DecidableEq E] in
lemma Joins.eq_or_eq {e : E} {p q v : V} (h : Joins G e p q) (hv : e ∈ incidentEdges G v) :
    v = p ∨ v = q := by
  rw [incidentEdges, Finset.mem_filter] at hv
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv.2 with h | h
  · exact Or.inr h.symm
  · exact Or.inl h.symm
  · exact Or.inl h.symm
  · exact Or.inr h.symm

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Joins.ends_eq {e : E} {p q r s : V} (h : Joins G e p q) (h' : Joins G e r s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Or.inl ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩
  · exact Or.inl ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩

omit [Fintype V] in
private lemma Joins.indicator (hloop : ∀ e : E, G.src e ≠ G.dst e) {g : E} {p q : V}
    (hj : Joins G g p q) (v : V) :
    (if g ∈ incidentEdges G v then (1 : ℕ) else 0) =
      (if p = v then 1 else 0) + (if q = v then 1 else 0) := by
  have hl := hloop g
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hs : G.src g = v
    · have hd : G.dst g ≠ v := fun h => hl (hs.trans h.symm)
      simp [incidentEdges, hs, hd]
    · by_cases hd : G.dst g = v
      · simp [incidentEdges, hs, hd]
      · simp [incidentEdges, hs, hd]
  · by_cases hs : G.src g = v
    · have hd : G.dst g ≠ v := fun h => hl (hs.trans h.symm)
      simp [incidentEdges, hs, hd]
    · by_cases hd : G.dst g = v
      · simp [incidentEdges, hs, hd]
      · simp [incidentEdges, hs, hd]

omit [Fintype V] in
private lemma card_inter_eq_sum (v : V) (S : Finset E) :
    (incidentEdges G v ∩ S).card = ∑ g ∈ S, if g ∈ incidentEdges G v then 1 else 0 := by
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]

/-- A vertex meeting no edge of `F` is alone in its component. -/
lemma eq_of_mem_compOf_of_isolated {v w : V}
    (h0 : (incidentEdges G v ∩ F).card = 0) (hw : w ∈ compOf G F v) : w = v := by
  rw [mem_compOf_iff] at hw
  induction hw with
  | refl => rfl
  | tail _ hab ih =>
    rw [ih] at hab
    obtain ⟨e, he, hends⟩ := hab
    exfalso
    have hmem : e ∈ incidentEdges G v ∩ F := by
      refine Finset.mem_inter.mpr ⟨?_, he⟩
      rw [incidentEdges, Finset.mem_filter]
      rcases hends with ⟨h, -⟩ | ⟨-, h⟩
      · exact ⟨Finset.mem_univ e, Or.inr h⟩
      · exact ⟨Finset.mem_univ e, Or.inl h⟩
    rw [Finset.card_eq_zero.mp h0] at hmem
    exact Finset.notMem_empty e hmem

/-- With marks as in `FactorMarks`, a vertex meeting no edge of the factor is a mark. -/
lemma FactorMarks.mem_of_isolated (fm : FactorMarks G F Z) {v : V}
    (h0 : (incidentEdges G v ∩ F).card = 0) : v ∈ Z := by
  have hK : compOf G F v = {v} := by
    ext w
    rw [Finset.mem_singleton]
    exact ⟨eq_of_mem_compOf_of_isolated h0, fun h => h ▸ mem_compOf_self G F v⟩
  obtain ⟨z, hz, hzv⟩ := fm.hit v (by rw [hK, Finset.card_singleton]; exact odd_one)
  rw [hK, Finset.mem_singleton] at hzv
  exact hzv ▸ hz

omit [Fintype V] in
/-- Degrees after replacing two middle edges by the four end edges of two paths. -/
private lemma degree_exchange (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {x y u₁ v₁ u₂ v₂ : V} {e₁ e₁' e₂ e₂' t₁ t₂ : E}
    (j₁ : Joins G e₁ x u₁) (j₁' : Joins G e₁' y v₁) (jt₁ : Joins G t₁ u₁ v₁) (ht₁ : t₁ ∈ F)
    (j₂ : Joins G e₂ x u₂) (j₂' : Joins G e₂' y v₂) (jt₂ : Joins G t₂ u₂ v₂) (ht₂ : t₂ ∈ F)
    (ht : t₁ ≠ t₂) (hA : e₁ ∉ F ∧ e₁' ∉ F ∧ e₂ ∉ F ∧ e₂' ∉ F)
    (hd : e₁ ≠ e₁' ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₂' ∧ e₁' ≠ e₂ ∧ e₁' ≠ e₂' ∧ e₂ ≠ e₂') (v : V) :
    (incidentEdges G v ∩ ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'})).card =
      (incidentEdges G v ∩ F).card + 2 * (if x = v then 1 else 0) +
        2 * (if y = v then 1 else 0) := by
  obtain ⟨a₁, a₁', a₂, a₂'⟩ := hA
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := hd
  have hRF : ({t₁, t₂} : Finset E) ⊆ F := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ht₁
    · exact ht₂
  have hR : (incidentEdges G v ∩ (F \ {t₁, t₂})).card + (incidentEdges G v ∩ {t₁, t₂}).card =
      (incidentEdges G v ∩ F).card := by
    have h := Finset.card_sdiff_add_card_inter (incidentEdges G v ∩ F) {t₁, t₂}
    rwa [Finset.inter_sdiff_assoc, Finset.inter_assoc, Finset.inter_eq_right.mpr hRF] at h
  have hU : (incidentEdges G v ∩ ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'})).card =
      (incidentEdges G v ∩ (F \ {t₁, t₂})).card +
        (incidentEdges G v ∩ {e₁, e₁', e₂, e₂'}).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro g hg hg'
    have hgF : g ∈ F := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hg).2).1
    have hgA := (Finset.mem_inter.mp hg').2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgA
    rcases hgA with rfl | rfl | rfl | rfl
    · exact a₁ hgF
    · exact a₁' hgF
    · exact a₂ hgF
    · exact a₂' hgF
  have s₁ : (incidentEdges G v ∩ {t₁, t₂}).card =
      ((if u₁ = v then 1 else 0) + (if v₁ = v then 1 else 0)) +
        ((if u₂ = v then 1 else 0) + (if v₂ = v then 1 else 0)) := by
    rw [card_inter_eq_sum, Finset.sum_pair ht, jt₁.indicator hloop v, jt₂.indicator hloop v]
  have s₂ : (incidentEdges G v ∩ {e₁, e₁', e₂, e₂'}).card =
      ((if x = v then 1 else 0) + (if u₁ = v then 1 else 0)) +
        (((if y = v then 1 else 0) + (if v₁ = v then 1 else 0)) +
          (((if x = v then 1 else 0) + (if u₂ = v then 1 else 0)) +
            ((if y = v then 1 else 0) + (if v₂ = v then 1 else 0)))) := by
    rw [card_inter_eq_sum, Finset.sum_insert (by simp [d₁, d₂, d₃]),
      Finset.sum_insert (by simp [d₄, d₅]), Finset.sum_pair d₆, j₁.indicator hloop v,
      j₁'.indicator hloop v, j₂.indicator hloop v, j₂'.indicator hloop v]
  omega

/-- **Exchange.** In a loopless cubic graph with marks as in `FactorMarks`, let two
different isolated vertices of the factor be joined by two paths of length three whose
middle edges are different edges of the factor and whose end edges differ at both isolated
vertices. Replacing the two middle edges by the four end edges gives an even factor with
fewer isolated vertices and no more odd components than marks. -/
theorem FactorMarks.exchange (fm : FactorMarks G F Z) (hc : IsLooplessCubic G)
    {x y u₁ v₁ u₂ v₂ : V} {e₁ e₁' e₂ e₂' t₁ t₂ : E}
    (hx : (incidentEdges G x ∩ F).card = 0) (hy : (incidentEdges G y ∩ F).card = 0)
    (hxy : x ≠ y)
    (j₁ : Joins G e₁ x u₁) (j₁' : Joins G e₁' y v₁) (jt₁ : Joins G t₁ u₁ v₁) (ht₁ : t₁ ∈ F)
    (j₂ : Joins G e₂ x u₂) (j₂' : Joins G e₂' y v₂) (jt₂ : Joins G t₂ u₂ v₂) (ht₂ : t₂ ∈ F)
    (ht : t₁ ≠ t₂) (he : e₁ ≠ e₂) (he' : e₁' ≠ e₂') :
    ∃ F', IsEvenFactor G F' ∧ oddComponentCount G F' ≤ Z.card ∧
      (Finset.univ.filter (fun v => (incidentEdges G v ∩ F').card = 0)).card <
        (Finset.univ.filter (fun v => (incidentEdges G v ∩ F).card = 0)).card := by
  have hloop := hc.1
  have hxF : ∀ g, g ∈ incidentEdges G x → g ∉ F := fun g hg hF => by
    have hmem : g ∈ incidentEdges G x ∩ F := Finset.mem_inter.mpr ⟨hg, hF⟩
    rw [Finset.card_eq_zero.mp hx] at hmem
    exact Finset.notMem_empty g hmem
  have hyF : ∀ g, g ∈ incidentEdges G y → g ∉ F := fun g hg hF => by
    have hmem : g ∈ incidentEdges G y ∩ F := Finset.mem_inter.mpr ⟨hg, hF⟩
    rw [Finset.card_eq_zero.mp hy] at hmem
    exact Finset.notMem_empty g hmem
  have a₁ : e₁ ∉ F := hxF e₁ j₁.mem_incident
  have a₁' : e₁' ∉ F := hyF e₁' j₁'.mem_incident
  have a₂ : e₂ ∉ F := hxF e₂ j₂.mem_incident
  have a₂' : e₂' ∉ F := hyF e₂' j₂'.mem_incident
  have hu₁y : u₁ ≠ y := fun h => hyF t₁ (h ▸ jt₁.mem_incident) ht₁
  have hu₂y : u₂ ≠ y := fun h => hyF t₂ (h ▸ jt₂.mem_incident) ht₂
  have d₁ : e₁ ≠ e₁' := by
    rintro rfl
    rcases j₁.ends_eq j₁' with ⟨h, -⟩ | ⟨-, h⟩
    · exact hxy h
    · exact hu₁y h
  have d₃ : e₁ ≠ e₂' := by
    rintro rfl
    rcases j₁.ends_eq j₂' with ⟨h, -⟩ | ⟨-, h⟩
    · exact hxy h
    · exact hu₁y h
  have d₄ : e₁' ≠ e₂ := by
    rintro rfl
    rcases j₁'.ends_eq j₂ with ⟨h, -⟩ | ⟨h, -⟩
    · exact hxy h.symm
    · exact hu₂y h.symm
  have d₆ : e₂ ≠ e₂' := by
    rintro rfl
    rcases j₂.ends_eq j₂' with ⟨h, -⟩ | ⟨-, h⟩
    · exact hxy h
    · exact hu₂y h
  have hdeg := degree_exchange hloop j₁ j₁' jt₁ ht₁ j₂ j₂' jt₂ ht₂ ht ⟨a₁, a₁', a₂, a₂'⟩
    ⟨d₁, he, d₃, d₄, he', d₆⟩
  refine ⟨(F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}, ?_, ?_, ?_⟩
  · intro v
    rw [hdeg v]
    by_cases hxv : x = v
    · have h0 : (incidentEdges G v ∩ F).card = 0 := hxv ▸ hx
      have hyv : y ≠ v := fun h => hxy (hxv.trans h.symm)
      simp [hxv, hyv, h0]
    · by_cases hyv : y = v
      · have h0 : (incidentEdges G v ∩ F).card = 0 := hyv ▸ hy
        simp [hxv, hyv, h0]
      · simpa [hxv, hyv] using fm.even v
  · -- every odd component of the new factor contains a mark
    refine oddComponentCount_le_card_of_hitting G _ Z fun C hC hodd => ?_
    rw [factorComponents, Finset.mem_image] at hC
    obtain ⟨w, -, rfl⟩ := hC
    have hK := closed_compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w
    by_cases hxK : x ∈ compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w
    · exact ⟨x, Finset.mem_inter.mpr ⟨hxK, fm.mem_of_isolated hx⟩⟩
    by_cases hyK : y ∈ compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w
    · exact ⟨y, Finset.mem_inter.mpr ⟨hyK, fm.mem_of_isolated hy⟩⟩
    have hmemA : ∀ g ∈ ({e₁, e₁', e₂, e₂'} : Finset E),
        g ∈ (F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'} := fun g hg => Finset.mem_union_right _ hg
    have hu₁ : u₁ ∉ compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w := fun h =>
      hxK (((j₁.cross_iff _).mp (hK e₁ (hmemA e₁ (by simp)))).mpr h)
    have hv₁ : v₁ ∉ compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w := fun h =>
      hyK (((j₁'.cross_iff _).mp (hK e₁' (hmemA e₁' (by simp)))).mpr h)
    have hu₂ : u₂ ∉ compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w := fun h =>
      hxK (((j₂.cross_iff _).mp (hK e₂ (hmemA e₂ (by simp)))).mpr h)
    have hv₂ : v₂ ∉ compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w := fun h =>
      hyK (((j₂'.cross_iff _).mp (hK e₂' (hmemA e₂' (by simp)))).mpr h)
    have hKF : Closed G F (compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w) := by
      intro g hg
      by_cases hg₁ : g = t₁
      · subst hg₁
        exact (jt₁.cross_iff _).mpr ⟨fun h => absurd h hu₁, fun h => absurd h hv₁⟩
      by_cases hg₂ : g = t₂
      · subst hg₂
        exact (jt₂.cross_iff _).mpr ⟨fun h => absurd h hu₂, fun h => absurd h hv₂⟩
      exact hK g (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg, by simp [hg₁, hg₂]⟩))
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h := Finset.card_sdiff_add_card_inter
      (compOf G ((F \ {t₁, t₂}) ∪ {e₁, e₁', e₂, e₂'}) w) Z
    rw [hne, Finset.card_empty] at h
    obtain ⟨k, hk⟩ := fm.even_closed hKF
    obtain ⟨m, hm⟩ := hodd
    omega
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩)
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      have h := hv.2
      rw [hdeg v] at h
      exact ⟨Finset.mem_univ v, by omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    · intro hmem
      have h := (Finset.mem_filter.mp hmem).2
      rw [hdeg x] at h
      simp at h

/-- **Two matched pairs of marks.** In a loopless cubic graph with four marks as in
`FactorMarks`, suppose two edges outside the factor match the marks in pairs. Then the
graph has a 2-factor with at most four odd components. The partial matching together with
the two edges is a perfect matching, and every odd component of its complement contains a
mark. -/
theorem FactorMarks.hasOddnessLe_of_two_edges (fm : FactorMarks G F Z)
    (hc : IsLooplessCubic G) {x₁ w₁ x₂ w₂ : V} {d₁ d₂ : E} (hs : Split Z x₁ w₁ x₂ w₂)
    (j₁ : Joins G d₁ x₁ w₁) (j₂ : Joins G d₂ x₂ w₂) (h₁ : d₁ ∉ F) (h₂ : d₂ ∉ F) :
    HasOddnessLe G 4 := by
  have hloop := hc.1
  obtain ⟨N, hNF, md, -⟩ := fm.exists_matching hc
  obtain ⟨hx₁, hw₁, hx₂, hw₂⟩ := hs.mem
  have hd : d₁ ≠ d₂ := by
    rintro rfl
    rcases j₁.ends_eq j₂ with ⟨h, -⟩ | ⟨h, -⟩
    · exact hs.ab h
    · exact hs.ab' h
  have hpair : ∀ v, (incidentEdges G v ∩ {d₁, d₂}).card =
      ((if x₁ = v then 1 else 0) + (if w₁ = v then 1 else 0)) +
        ((if x₂ = v then 1 else 0) + (if w₂ = v then 1 else 0)) := by
    intro v
    rw [card_inter_eq_sum, Finset.sum_pair hd, j₁.indicator hloop v, j₂.indicator hloop v]
  have hsplit : ∀ v, (incidentEdges G v ∩ (N ∪ {d₁, d₂})).card =
      (incidentEdges G v ∩ N).card + (incidentEdges G v ∩ {d₁, d₂}).card := by
    intro v
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro g hg hg'
    have hgF : g ∈ F := hNF (Finset.mem_inter.mp hg).2
    have hgA := (Finset.mem_inter.mp hg').2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgA
    rcases hgA with rfl | rfl
    · exact h₁ hgF
    · exact h₂ hgF
  have hP : IsOneFactor G (N ∪ {d₁, d₂}) := by
    intro v
    rw [hsplit v, hpair v]
    by_cases hv : v ∈ Z
    · rw [(md.mark v hv).1, Finset.card_empty]
      have hind := hs.indicator v
      rw [hs.eq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp [hs.aa'.symm, hs.ab.symm, hs.ab'.symm]
      · simp [hs.aa', hs.a'b.symm, hs.a'b'.symm]
      · simp [hs.ab, hs.a'b, hs.bb'.symm]
      · simp [hs.ab', hs.a'b', hs.bb']
    · rw [(md.unmarked v hv).2]
      have n₁ : x₁ ≠ v := fun h => hv (h ▸ hx₁)
      have n₂ : w₁ ≠ v := fun h => hv (h ▸ hw₁)
      have n₃ : x₂ ≠ v := fun h => hv (h ▸ hx₂)
      have n₄ : w₂ ≠ v := fun h => hv (h ▸ hw₂)
      simp [n₁, n₂, n₃, n₄]
  refine ⟨Finset.univ \ (N ∪ {d₁, d₂}), isTwoFactor_compl_of_isOneFactor hc hP, ?_⟩
  rw [← hs.card]
  refine oddComponentCount_le_card_of_hitting G _ Z fun C hC hodd => ?_
  rw [factorComponents, Finset.mem_image] at hC
  obtain ⟨w, -, rfl⟩ := hC
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  refine not_odd_card_compOf_of_unit_submatching G (Finset.univ \ (N ∪ {d₁, d₂}))
    ((Finset.univ \ F) \ {d₁, d₂}) (fun e _ => hloop e) ?_ ?_ hodd
  · intro g hg
    obtain ⟨hgF, hgd⟩ := Finset.mem_sdiff.mp hg
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, fun hgP => ?_⟩
    rcases Finset.mem_union.mp hgP with h | h
    · exact (Finset.mem_sdiff.mp hgF).2 (hNF h)
    · exact hgd h
  · intro v hv
    have hvZ : v ∉ Z := fun h =>
      Finset.notMem_empty v (hne ▸ Finset.mem_inter.mpr ⟨hv, h⟩)
    have heq : incidentEdges G v ∩ ((Finset.univ \ F) \ {d₁, d₂}) =
        incidentEdges G v ∩ (Finset.univ \ F) := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hgF, -⟩
        exact ⟨hg, hgF⟩
      · rintro ⟨hg, hgF⟩
        refine ⟨hg, hgF, ?_⟩
        rintro (rfl | rfl)
        · rcases j₁.eq_or_eq hg with rfl | rfl
          · exact hvZ hx₁
          · exact hvZ hw₁
        · rcases j₂.eq_or_eq hg with rfl | rfl
          · exact hvZ hx₂
          · exact hvZ hw₂
    rw [heq]
    exact (md.unmarked v hvZ).1

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
