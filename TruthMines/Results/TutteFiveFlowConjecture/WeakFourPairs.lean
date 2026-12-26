module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourChoices
public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourBlocked
public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourCycle

/-!
# Requirements for pairs of marks of a minimal even factor

The statements about a `Setting G F N Z` fix a loopless cubic graph whose sets of at most
five vertices span forests, an even factor `F` with no more isolated vertices than any
even factor having at most four odd components, four marks, one on each odd component of
`F`, and a partial matching `N` as in `FactorMarks.exists_matching`.

* `Setting.exists_requirement` produces a requirement that is valid and covers a pair of
  marks, under two hypotheses on the pair: no edge joins the two marks when one of them is
  an isolated vertex of the factor, and no single demanded incidence at an attachment of
  the pair fails alone. Uniqueness of the path between two isolated marks comes from the
  exchange of two paths, and uniqueness of an attachment from the absence of short cycles.
  `Setting.exists_requirement_good` shows that a pair that is `Apart` meets both
  hypotheses and needs no single demanded incidence.
* `Setting.hasMarkChoices_of_apart`, `Setting.hasMarkChoices_of_cherry` and
  `Setting.hasMarkChoices_of_single_circuit` are the three ways in which the mark choices
  arise: from two splits into pairs that are apart, from one such split in which a mark is
  joined to both marks of the opposite pair, and from the configuration in which no
  isolated mark is adjacent to the component of a mark other than one mark on a circuit.
* `FactorMarks.remark` moves the marks inside their components.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {F N : Finset E} {Z : Finset V}

/-- Number of vertices meeting no edge of `F`. -/
def isolatedCount (G : OrientedGraph V E) (F : Finset E) : ℕ :=
  (Finset.univ.filter (fun v => (incidentEdges G v ∩ F).card = 0)).card

/-- An even factor of a loopless cubic graph whose sets of at most five vertices span
forests, with no more isolated vertices than any even factor having at most four odd
components. -/
structure Base (G : OrientedGraph V E) (F : Finset E) : Prop where
  cubic : IsLooplessCubic G
  forests : SmallForests G
  even : IsEvenFactor G F
  minimal : ∀ F', IsEvenFactor G F' → oddComponentCount G F' ≤ 4 →
    isolatedCount G F ≤ isolatedCount G F'

/-- A minimal even factor as in `Base` with four marks as in `FactorMarks` and a partial
matching `N`: the complement of the factor and `N` have the local shape of `MarkData`,
and no edge of the factor outside `N` joins two marks. -/
structure Setting (G : OrientedGraph V E) (F N : Finset E) (Z : Finset V) : Prop where
  base : Base G F
  marks : FactorMarks G F Z
  card : Z.card = 4
  data : MarkData G (Finset.univ \ F) N Z
  noTT : ∀ e, e ∉ (Finset.univ \ F) ∪ N → ¬ (G.src e ∈ Z ∧ G.dst e ∈ Z)

theorem Base.exists_setting (hb : Base G F) (fm : FactorMarks G F Z) (hZ : Z.card = 4) :
    ∃ N, Setting G F N Z := by
  obtain ⟨N, -, md, hTT⟩ := fm.exists_matching hb.cubic
  exact ⟨N, hb, fm, hZ, md, hTT⟩

omit [Fintype V] in
lemma notMem_of_isolated {x : V} {e : E} (h0 : (incidentEdges G x ∩ F).card = 0)
    (he : e ∈ incidentEdges G x) : e ∉ F := by
  intro hF
  rw [Finset.card_eq_zero] at h0
  exact Finset.notMem_empty e (h0 ▸ Finset.mem_inter.mpr ⟨he, hF⟩)

omit [Fintype V] in
lemma mem_compl_of_isolated {x : V} {e : E} (h0 : (incidentEdges G x ∩ F).card = 0)
    (he : e ∈ incidentEdges G x) : e ∈ Finset.univ \ F :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, notMem_of_isolated h0 he⟩

lemma mem_of_notMem_union {t : E} (ht : t ∉ (Finset.univ \ F) ∪ N) : t ∈ F := by
  by_contra hn
  exact ht (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hn⟩))

omit [Fintype V] in
/-- When small vertex sets span forests, a vertex has at most one edge to the neighbours
of another vertex. -/
lemma SmallForests.attach_unique (hg : SmallForests G) {x z w w₂ : V} {e e₂ t t₂ : E}
    (hxz : x ≠ z) (j : Joins G e x w) (jt : Joins G t z w) (j₂ : Joins G e₂ x w₂)
    (jt₂ : Joins G t₂ z w₂) : e₂ = e := by
  by_cases hw : w₂ = w
  · subst hw
    exact hg.no_digon j₂ j
  · exact (hg.no_square ⟨e, j⟩ ⟨t, jt.symm⟩ ⟨t₂, jt₂⟩ ⟨e₂, j₂.symm⟩ hxz (Ne.symm hw)).elim

/-- **Uniqueness of the path between two isolated marks.** In a `Setting`, let two
different isolated vertices of the factor be joined by two paths of length three whose
middle edges lie in the factor outside the partial matching, the inner vertices of the
first path being unmarked. Then the two paths have the same end edges. Otherwise an
exchange would lower the number of isolated vertices. -/
theorem Setting.path_unique (S : Setting G F N Z) {x y u v u₂ v₂ : V}
    {e e' t e₂ e₂' t₂ : E} (hx : (incidentEdges G x ∩ F).card = 0)
    (hy : (incidentEdges G y ∩ F).card = 0) (hxy : x ≠ y) (hu : u ∉ Z) (hv : v ∉ Z)
    (j : Joins G e x u) (j' : Joins G e' y v) (ht : t ∉ (Finset.univ \ F) ∪ N)
    (jt : Joins G t u v) (j₂ : Joins G e₂ x u₂) (j₂' : Joins G e₂' y v₂)
    (ht₂ : t₂ ∉ (Finset.univ \ F) ∪ N) (jt₂ : Joins G t₂ u₂ v₂) : e₂ = e ∧ e₂' = e' := by
  have hc := S.base.cubic
  have md := S.data
  have heM : e ∈ Finset.univ \ F := mem_compl_of_isolated hx j.mem_incident
  have heM₂ : e₂ ∈ Finset.univ \ F := mem_compl_of_isolated hx j₂.mem_incident
  have heM' : e' ∈ Finset.univ \ F := mem_compl_of_isolated hy j'.mem_incident
  have heM₂' : e₂' ∈ Finset.univ \ F := mem_compl_of_isolated hy j₂'.mem_incident
  have hα : e₂ = e → e₂ = e ∧ e₂' = e' := by
    intro h
    subst h
    obtain rfl := j₂.eq_right j
    obtain rfl := md.zero_unique hc hu jt₂.mem_incident ht₂ jt.mem_incident ht
    obtain rfl := jt₂.eq_right jt
    exact ⟨rfl, md.matching_unique hv j₂'.symm.mem_incident heM₂' j'.symm.mem_incident heM'⟩
  have hβ : e₂' = e' → e₂ = e ∧ e₂' = e' := by
    intro h
    subst h
    obtain rfl := j₂'.eq_right j'
    obtain rfl := md.zero_unique hc hv jt₂.symm.mem_incident ht₂ jt.symm.mem_incident ht
    obtain rfl := jt₂.eq_left jt
    exact ⟨md.matching_unique hu j₂.symm.mem_incident heM₂ j.symm.mem_incident heM, rfl⟩
  have hγ : t₂ = t → e₂ = e ∧ e₂' = e' := by
    intro h
    subst h
    rcases jt₂.ends_eq jt with ⟨h1, -⟩ | ⟨-, h2⟩
    · subst h1
      exact hα (md.matching_unique hu j₂.symm.mem_incident heM₂ j.symm.mem_incident heM)
    · subst h2
      have hee : e = e₂' :=
        md.matching_unique hu j.symm.mem_incident heM j₂'.symm.mem_incident heM₂'
      subst hee
      exact absurd (j.eq_left j₂') hxy
  by_cases h1 : e₂ = e
  · exact hα h1
  by_cases h2 : e₂' = e'
  · exact hβ h2
  by_cases h3 : t₂ = t
  · exact hγ h3
  exfalso
  obtain ⟨F', hF', hodd, hlt⟩ := S.marks.exchange hc hx hy hxy j j' jt (mem_of_notMem_union ht)
    j₂ j₂' jt₂ (mem_of_notMem_union ht₂) (Ne.symm h3) (Ne.symm h1) (Ne.symm h2)
  have hmin := S.base.minimal F' hF' (by rw [← S.card]; exact hodd)
  unfold isolatedCount at hmin
  omega

/-- **A requirement for a pair of marks.** In a `Setting`, let `a ≠ a'` be marks such
that no edge joins them when one of them is isolated in the factor, and such that the
single demand at every attachment of the pair does not fail alone. Here an attachment is
an edge at an isolated mark of the pair leading to a vertex that an edge of the factor
joins to the other mark, which lies on a circuit. Then some requirement is valid for the
pair and covers it, and if it is a single demanded incidence the pair has an
attachment. -/
theorem Setting.exists_requirement (S : Setting G F N Z) {a a' b b' : V} (ha : a ∈ Z)
    (ha' : a' ∈ Z) (hne : a ≠ a')
    (hadj : ∀ e, Joins G e a a' →
      (incidentEdges G a ∩ F).card ≠ 0 ∧ (incidentEdges G a' ∩ F).card ≠ 0)
    (hatt : ∀ x z w e t, (x = a ∧ z = a') ∨ (x = a' ∧ z = a) →
      (incidentEdges G x ∩ F).card = 0 → (incidentEdges G z ∩ F).card = 2 → Joins G e x w →
      t ∈ F → Joins G t z w → ¬ Fail1 G ((Finset.univ \ F) ∪ N) e w x z b b') :
    ∃ ρ : Requirement V E, ρ.Valid G ((Finset.univ \ F) ∪ N) Z a a' b b' ∧
      ρ.Covers G (Finset.univ \ F) N Z a a' ∧
      (ρ.IsOne → ∃ x z w e t, ((x = a ∧ z = a') ∨ (x = a' ∧ z = a)) ∧
        (incidentEdges G x ∩ F).card = 0 ∧ (incidentEdges G z ∩ F).card = 2 ∧ Joins G e x w ∧
        t ∈ F ∧ Joins G t z w) := by
  have hc := S.base.cubic
  have hg := S.base.forests
  have hM := card_compl_add hc F
  have cov1 : ∀ e, Joins G e a a' → (incidentEdges G a ∩ (Finset.univ \ F)).card ≠ 3 ∧
      (incidentEdges G a' ∩ (Finset.univ \ F)).card ≠ 3 := by
    intro e he
    have h := hadj e he
    have h₁ := hM a
    have h₂ := hM a'
    constructor <;> omega
  have hwZ : ∀ {z w : V} {t : E}, z ∈ Z → t ∈ F → Joins G t z w → w ∉ Z := by
    intro z w t hz ht hj hw
    have h := S.marks.inj z hz w hw (mem_compOf_of_joins ht hj)
    exact (Adj.ne hg ⟨t, hj⟩) h.symm
  rcases S.base.even a with h0 | h2 <;> rcases S.base.even a' with h0' | h2'
  · -- two isolated marks
    have cov3 : ∀ x z : V, (x = a ∧ z = a') ∨ (x = a' ∧ z = a) →
        (incidentEdges G x ∩ (Finset.univ \ F)).card = 3 →
        (incidentEdges G z ∩ (Finset.univ \ F)).card = 1 → False := by
      intro x z hxz hx3 hz1
      rcases hxz with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have := hM z
        omega
      · have := hM z
        omega
    by_cases hp : ∃ u v e e' t, u ∉ Z ∧ v ∉ Z ∧ Joins G e a u ∧ Joins G e' a' v ∧
        t ∉ (Finset.univ \ F) ∪ N ∧ Joins G t u v
    · obtain ⟨u, v, e, e', t, hu, hv, j, j', ht, jt⟩ := hp
      refine ⟨.two e u e' v, ⟨?_, ?_, j, j', hu, hv⟩, ⟨cov1, ?_, ?_⟩, fun h => False.elim h⟩
      · exact Finset.mem_union_left _ (mem_compl_of_isolated h0 j.mem_incident)
      · exact Finset.mem_union_left _ (mem_compl_of_isolated h0' j'.mem_incident)
      · intro u₂ v₂ e₂ e₂' t₂ _ _ _ _ j₂ j₂' ht₂ jt₂
        obtain ⟨rfl, rfl⟩ := S.path_unique h0 h0' hne hu hv j j' ht jt j₂ j₂' ht₂ jt₂
        exact ⟨u, v, rfl⟩
      · intro x z w e₂ t₂ hxz hx3 hz1 _ _ _ _
        exact (cov3 x z hxz hx3 hz1).elim
    · refine ⟨.none, trivial, ⟨cov1, ?_, ?_⟩, fun h => False.elim h⟩
      · intro u v e e' t _ _ hu hv j j' ht jt
        exact (hp ⟨u, v, e, e', t, hu, hv, j, j', ht, jt⟩).elim
      · intro x z w e₂ t₂ hxz hx3 hz1 _ _ _ _
        exact (cov3 x z hxz hx3 hz1).elim
  · -- `a` isolated, `a'` on a circuit
    have cov2 : (incidentEdges G a' ∩ (Finset.univ \ F)).card = 3 → False := by
      intro h
      have := hM a'
      omega
    by_cases hp : ∃ w e t, Joins G e a w ∧ t ∈ F ∧ Joins G t a' w
    · obtain ⟨w, e, t, j, ht, jt⟩ := hp
      refine ⟨.one a e w, ⟨Finset.mem_union_left _ (mem_compl_of_isolated h0 j.mem_incident), j,
        hwZ ha' ht jt, Or.inl ⟨rfl, hatt a a' w e t (Or.inl ⟨rfl, rfl⟩) h0 h2' j ht jt⟩⟩,
        ⟨cov1, ?_, ?_⟩, fun _ => ⟨a, a', w, e, t, Or.inl ⟨rfl, rfl⟩, h0, h2', j, ht, jt⟩⟩
      · intro u v e₂ e₂' t₂ _ h3 _ _ _ _ _ _
        exact (cov2 h3).elim
      · intro x z w₂ e₂ t₂ hxz hx3 _ _ j₂ ht₂ jt₂
        rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨w, by rw [hg.attach_unique hne j jt j₂ jt₂]⟩
        · exact (cov2 hx3).elim
    · refine ⟨.none, trivial, ⟨cov1, ?_, ?_⟩, fun h => False.elim h⟩
      · intro u v e₂ e₂' t₂ _ h3 _ _ _ _ _ _
        exact (cov2 h3).elim
      · intro x z w₂ e₂ t₂ hxz hx3 _ _ j₂ ht₂ jt₂
        rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hp ⟨w₂, e₂, t₂, j₂, mem_of_notMem_union ht₂, jt₂⟩).elim
        · exact (cov2 hx3).elim
  · -- `a'` isolated, `a` on a circuit
    have cov2 : (incidentEdges G a ∩ (Finset.univ \ F)).card = 3 → False := by
      intro h
      have := hM a
      omega
    by_cases hp : ∃ w e t, Joins G e a' w ∧ t ∈ F ∧ Joins G t a w
    · obtain ⟨w, e, t, j, ht, jt⟩ := hp
      refine ⟨.one a' e w, ⟨Finset.mem_union_left _ (mem_compl_of_isolated h0' j.mem_incident),
        j, hwZ ha ht jt, Or.inr ⟨rfl, hatt a' a w e t (Or.inr ⟨rfl, rfl⟩) h0' h2 j ht jt⟩⟩,
        ⟨cov1, ?_, ?_⟩, fun _ => ⟨a', a, w, e, t, Or.inr ⟨rfl, rfl⟩, h0', h2, j, ht, jt⟩⟩
      · intro u v e₂ e₂' t₂ h3 _ _ _ _ _ _ _
        exact (cov2 h3).elim
      · intro x z w₂ e₂ t₂ hxz hx3 _ _ j₂ ht₂ jt₂
        rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (cov2 hx3).elim
        · exact ⟨w, by rw [hg.attach_unique hne.symm j jt j₂ jt₂]⟩
    · refine ⟨.none, trivial, ⟨cov1, ?_, ?_⟩, fun h => False.elim h⟩
      · intro u v e₂ e₂' t₂ h3 _ _ _ _ _ _ _
        exact (cov2 h3).elim
      · intro x z w₂ e₂ t₂ hxz hx3 _ _ j₂ ht₂ jt₂
        rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (cov2 hx3).elim
        · exact (hp ⟨w₂, e₂, t₂, j₂, mem_of_notMem_union ht₂, jt₂⟩).elim
  · -- two marks on circuits
    refine ⟨.none, trivial, ⟨cov1, ?_, ?_⟩, fun h => False.elim h⟩
    · intro u v e₂ e₂' t₂ h3 _ _ _ _ _ _ _
      have := hM a
      omega
    · intro x z w₂ e₂ t₂ hxz hx3 _ _ _ _ _
      rcases hxz with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have := hM x
        omega
      · have := hM x
        omega

/-- A pair of marks with no adjacency at an isolated vertex and no attachment: if both
are isolated in the factor they are not adjacent, and if one is isolated and the other
meets two edges of the factor, the isolated one is adjacent neither to the other mark nor
to a neighbour of the other mark along the factor. -/
structure Apart (G : OrientedGraph V E) (F : Finset E) (a a' : V) : Prop where
  iso : (incidentEdges G a ∩ F).card = 0 → (incidentEdges G a' ∩ F).card = 0 → ¬ Adj G a a'
  left : (incidentEdges G a ∩ F).card = 0 → (incidentEdges G a' ∩ F).card = 2 →
    Avoids G F a a'
  right : (incidentEdges G a ∩ F).card = 2 → (incidentEdges G a' ∩ F).card = 0 →
    Avoids G F a' a

omit [Fintype V] in
lemma Apart.symm {a a' : V} (h : Apart G F a a') : Apart G F a' a :=
  ⟨fun h0 h0' hadj => h.iso h0' h0 hadj.symm, fun h0 h2 => h.right h2 h0,
    fun h2 h0 => h.left h0 h2⟩

/-- In a `Setting`, a pair of different marks that is `Apart` has a valid requirement
that covers it and is not a single demanded incidence. -/
theorem Setting.exists_requirement_good (S : Setting G F N Z) {a a' b b' : V} (ha : a ∈ Z)
    (ha' : a' ∈ Z) (hne : a ≠ a') (hap : Apart G F a a') :
    ∃ ρ : Requirement V E, ρ.Valid G ((Finset.univ \ F) ∪ N) Z a a' b b' ∧
      ρ.Covers G (Finset.univ \ F) N Z a a' ∧ ¬ ρ.IsOne := by
  have hbad : ∀ x z w e t, (x = a ∧ z = a') ∨ (x = a' ∧ z = a) →
      (incidentEdges G x ∩ F).card = 0 → (incidentEdges G z ∩ F).card = 2 → Joins G e x w →
      t ∈ F → Joins G t z w → False := by
    intro x z w e t hxz hx0 hz2 hj ht hjt
    rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hap.left hx0 hz2).2 t ht w hjt ⟨e, hj⟩
    · exact (hap.right hz2 hx0).2 t ht w hjt ⟨e, hj⟩
  have hadj : ∀ e, Joins G e a a' →
      (incidentEdges G a ∩ F).card ≠ 0 ∧ (incidentEdges G a' ∩ F).card ≠ 0 := by
    intro e he
    rcases S.base.even a with h0 | h2 <;> rcases S.base.even a' with h0' | h2'
    · exact (hap.iso h0 h0' ⟨e, he⟩).elim
    · exact ((hap.left h0 h2').1 ⟨e, he⟩).elim
    · exact ((hap.right h2 h0').1 ⟨e, he.symm⟩).elim
    · exact ⟨by omega, by omega⟩
  obtain ⟨ρ, hv, hcov, hone⟩ := S.exists_requirement (b := b) (b' := b') ha ha' hne hadj
    (fun x z w e t hxz hx0 hz2 hj ht hjt _ => hbad x z w e t hxz hx0 hz2 hj ht hjt)
  refine ⟨ρ, hv, hcov, fun h => ?_⟩
  obtain ⟨x, z, w, e, t, hxz, hx0, hz2, hj, ht, hjt⟩ := hone h
  exact hbad x z w e t hxz hx0 hz2 hj ht hjt

/-- **Two splits.** In a `Setting`, if the pairs `a, a'` and `b, b'` of one split and the
pairs `a, b` and `a', b'` of another are all apart, the mark choices exist. -/
theorem Setting.hasMarkChoices_of_apart (S : Setting G F N Z) {a a' b b' : V}
    (hs : Split Z a a' b b') (h₁ : Apart G F a a') (h₂ : Apart G F b b') (h₃ : Apart G F a b)
    (h₄ : Apart G F a' b') : HasMarkChoices G := by
  obtain ⟨hA, hA', hB, hB'⟩ := hs.mem
  obtain ⟨ρ₁, v₁, c₁, -⟩ := S.exists_requirement_good (b := b) (b' := b') hA hA' hs.aa' h₁
  obtain ⟨ρ₂, v₂, c₂, n₂⟩ := S.exists_requirement_good (b := a) (b' := a') hB hB' hs.bb' h₂
  obtain ⟨σ₁, k₁, d₁, -⟩ := S.exists_requirement_good (b := a') (b' := b') hA hB hs.ab h₃
  obtain ⟨σ₂, k₂, d₂, m₂⟩ := S.exists_requirement_good (b := a) (b' := b) hA' hB' hs.a'b' h₄
  exact S.data.hasMarkChoices_of_two_splits S.base.cubic S.noTT hs v₁ v₂ (fun h => n₂ h.2) c₁ c₂
    k₁ k₂ (fun h => m₂ h.2) d₁ d₂

/-- **One split with two spokes.** In a `Setting`, if the pairs `a, a'` and `b, b'` of a
split are apart and the mark `a` is adjacent to both `b` and `b'`, the mark choices
exist. -/
theorem Setting.hasMarkChoices_of_cherry (S : Setting G F N Z) {a a' b b' : V}
    (hs : Split Z a a' b b') (h₁ : Apart G F a a') (h₂ : Apart G F b b') (hab : Adj G a b)
    (hab' : Adj G a b') : HasMarkChoices G := by
  obtain ⟨hA, hA', hB, hB'⟩ := hs.mem
  obtain ⟨ρ₁, v₁, c₁, -⟩ := S.exists_requirement_good (b := b) (b' := b') hA hA' hs.aa' h₁
  obtain ⟨ρ₂, v₂, c₂, n₂⟩ := S.exists_requirement_good (b := a) (b' := a') hB hB' hs.bb' h₂
  obtain ⟨e₁, j₁⟩ := hab
  obtain ⟨e₂, j₂⟩ := hab'
  exact S.data.hasMarkChoices_of_spokes S.base.cubic S.noTT hs v₁ v₂ (fun h => n₂ h.2) c₁ c₂
    (j₁.ne_edge j₂ (Or.inr hs.bb') (Or.inl hs.ab')) j₁ j₂

/-! ### All attachments at one circuit -/

/-- The mark `m` has an edge whose far end lies with `z` in a set that is closed away from
that edge and contains no other mark. -/
private def Blocked (G : OrientedGraph V E) (H : Finset E) (Z : Finset V) (z m : V) : Prop :=
  ∃ e w W, e ∈ H ∧ Joins G e m w ∧ Closed G (H.erase e) W ∧ w ∈ W ∧ z ∈ W ∧
    ∀ m' ∈ Z, m' ∈ W → m' = z

private lemma Setting.requirement_of_not_blocked (S : Setting G F N Z) {z m n n' : V}
    (hs : Split Z z m n n') (hz : (incidentEdges G z ∩ F).card = 2)
    (hnb : ¬ Blocked G ((Finset.univ \ F) ∪ N) Z z m) :
    ∃ ρ : Requirement V E, ρ.Valid G ((Finset.univ \ F) ∪ N) Z z m n n' ∧
      ρ.Covers G (Finset.univ \ F) N Z z m := by
  obtain ⟨hzZ, hmZ, -, -⟩ := hs.mem
  have hM := card_compl_add S.base.cubic F z
  have hadj : ∀ e, Joins G e z m →
      (incidentEdges G z ∩ F).card ≠ 0 ∧ (incidentEdges G m ∩ F).card ≠ 0 := by
    intro e he
    refine ⟨by omega, fun hm0 => hnb ?_⟩
    have heM : e ∈ Finset.univ \ F := mem_compl_of_isolated hm0 he.symm.mem_incident
    refine ⟨e, z, {z}, Finset.mem_union_left _ heM, he.symm, ?_, Finset.mem_singleton_self z,
      Finset.mem_singleton_self z, fun m' _ hm' => Finset.mem_singleton.mp hm'⟩
    intro g hg
    obtain ⟨hge, hgH⟩ := Finset.mem_erase.mp hg
    simp only [Finset.mem_singleton]
    by_contra hcon
    have hgi : g ∈ incidentEdges G z := by
      rw [incidentEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ g, ?_⟩
      by_contra h
      push Not at h
      exact hcon ⟨fun h' => absurd h' h.2, fun h' => absurd h' h.1⟩
    have hgN : g ∉ N := by
      intro hN
      have hempty := (S.data.mark z hzZ).1
      exact Finset.notMem_empty g (hempty ▸ Finset.mem_inter.mpr ⟨hgi, hN⟩)
    have hgM : g ∈ Finset.univ \ F := by
      rcases Finset.mem_union.mp hgH with h | h
      · exact h
      · exact absurd h hgN
    have hone : (incidentEdges G z ∩ (Finset.univ \ F)).card ≤ 1 := by omega
    exact hge (Finset.card_le_one.mp hone g (Finset.mem_inter.mpr ⟨hgi, hgM⟩) e
      (Finset.mem_inter.mpr ⟨he.mem_incident, heM⟩))
  have hatt : ∀ x z' w e t, (x = z ∧ z' = m) ∨ (x = m ∧ z' = z) →
      (incidentEdges G x ∩ F).card = 0 → (incidentEdges G z' ∩ F).card = 2 → Joins G e x w →
      t ∈ F → Joins G t z' w → ¬ Fail1 G ((Finset.univ \ F) ∪ N) e w x z' n n' := by
    intro x z' w e t hxz hx0 hz2 hj ht hjt hfail
    rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · obtain ⟨W, hW, hwW, hzW, hmW, hnW, hn'W⟩ := hfail
      refine hnb ⟨e, w, W, Finset.mem_union_left _ (mem_compl_of_isolated hx0 hj.mem_incident),
        hj, hW, hwW, hzW, ?_⟩
      intro m' hm' hm'W
      rw [hs.eq] at hm'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with h | h | h | h
      · exact h
      · exact absurd (h ▸ hm'W) hmW
      · exact absurd (h ▸ hm'W) hnW
      · exact absurd (h ▸ hm'W) hn'W
  obtain ⟨ρ, hv, hcov, -⟩ := S.exists_requirement (b := n) (b' := n') hzZ hmZ hs.aa' hadj hatt
  exact ⟨ρ, hv, hcov⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.swap_right {a a' b b' : V} (hs : Split Z a a' b b') : Split Z a a' b' b :=
  hs.swap.swap_left.swap

/-- **All attachments at one circuit.** In a `Setting`, let the mark `z` meet two edges of
the factor, and suppose no isolated mark is adjacent to a vertex of the component of a
mark other than `z`. Then the mark choices exist. At most one mark is blocked for `z`,
and the two splits pairing `z` with two marks that are not blocked are used. -/
theorem Setting.hasMarkChoices_of_single_circuit (S : Setting G F N Z) {z a b c : V}
    (hs : Split Z z a b c) (hz : (incidentEdges G z ∩ F).card = 2)
    (hfar : ∀ m ∈ Z, m ≠ z → ∀ x ∈ Z, (incidentEdges G x ∩ F).card = 0 →
      ∀ v ∈ compOf G F m, ¬ Adj G x v) : HasMarkChoices G := by
  have apart : ∀ u v, u ∈ Z → v ∈ Z → u ≠ z → v ≠ z → Apart G F u v := by
    intro u v hu hv huz hvz
    refine ⟨fun hu0 _ => hfar v hv hvz u hu hu0 v (mem_compOf_self G F v), fun hu0 _ => ?_,
      fun _ hv0 => ?_⟩
    · exact ⟨hfar v hv hvz u hu hu0 v (mem_compOf_self G F v),
        fun t ht w hj => hfar v hv hvz u hu hu0 w (mem_compOf_of_joins ht hj)⟩
    · exact ⟨hfar u hu huz v hv hv0 u (mem_compOf_self G F u),
        fun t ht w hj => hfar u hu huz v hv hv0 w (mem_compOf_of_joins ht hj)⟩
  have key : ∀ {a b c : V}, Split Z z a b c →
      ¬ Blocked G ((Finset.univ \ F) ∪ N) Z z a → ¬ Blocked G ((Finset.univ \ F) ∪ N) Z z b →
      HasMarkChoices G := by
    intro a b c hs hna hnb
    obtain ⟨-, haZ, hbZ, hcZ⟩ := hs.mem
    obtain ⟨ρ₁, v₁, c₁⟩ := S.requirement_of_not_blocked hs hz hna
    obtain ⟨σ₁, k₁, d₁⟩ := S.requirement_of_not_blocked hs.cross hz hnb
    obtain ⟨ρ₂, v₂, c₂, n₂⟩ := S.exists_requirement_good (b := z) (b' := a) hbZ hcZ hs.bb'
      (apart b c hbZ hcZ hs.ab.symm hs.ab'.symm)
    obtain ⟨σ₂, k₂, d₂, m₂⟩ := S.exists_requirement_good (b := z) (b' := b) haZ hcZ hs.a'b'
      (apart a c haZ hcZ hs.aa'.symm hs.ab'.symm)
    exact S.data.hasMarkChoices_of_two_splits S.base.cubic S.noTT hs v₁ v₂ (fun h => n₂ h.2)
      c₁ c₂ k₁ k₂ (fun h => m₂ h.2) d₁ d₂
  obtain ⟨hzZ, haZ, hbZ, hcZ⟩ := hs.mem
  have hbl : ∀ m₁ m₂, m₁ ∈ Z → m₂ ∈ Z → m₁ ≠ m₂ → m₁ ≠ z → m₂ ≠ z →
      Blocked G ((Finset.univ \ F) ∪ N) Z z m₁ → Blocked G ((Finset.univ \ F) ∪ N) Z z m₂ →
      False := by
    intro m₁ m₂ h₁ h₂ hne hz1 hz2 hb₁ hb₂
    obtain ⟨e₁, w₁, W₁, he₁, j₁, c₁, hw₁, hz₁, hm₁⟩ := hb₁
    obtain ⟨e₂, w₂, W₂, he₂, j₂, c₂, hw₂, hz₂, hm₂⟩ := hb₂
    exact S.data.blocked_unique S.base.cubic.1 hzZ h₁ h₂ hne hz1 hz2 he₁ he₂ j₁ j₂ c₁ c₂ hw₁ hw₂
      hz₁ hz₂ hm₁ hm₂
  by_cases ha : Blocked G ((Finset.univ \ F) ∪ N) Z z a
  · exact key hs.cross.swap_right
      (fun h => hbl a b haZ hbZ hs.a'b hs.aa'.symm hs.ab.symm ha h)
      (fun h => hbl a c haZ hcZ hs.a'b' hs.aa'.symm hs.ab'.symm ha h)
  · by_cases hb : Blocked G ((Finset.univ \ F) ∪ N) Z z b
    · exact key hs.swap_right ha
        (fun h => hbl b c hbZ hcZ hs.bb' hs.ab.symm hs.ab'.symm hb h)
    · exact key hs ha hb

/-! ### Moving the marks -/

/-- Four marks as in `FactorMarks` may be replaced by other vertices of their
components. -/
theorem FactorMarks.remark (fm : FactorMarks G F Z) {a a' b b' v₁ v₂ v₃ v₄ : V}
    (hs : Split Z a a' b b') (h₁ : v₁ ∈ compOf G F a) (h₂ : v₂ ∈ compOf G F a')
    (h₃ : v₃ ∈ compOf G F b) (h₄ : v₄ ∈ compOf G F b') :
    FactorMarks G F {v₁, v₂, v₃, v₄} ∧ Split {v₁, v₂, v₃, v₄} v₁ v₂ v₃ v₄ := by
  obtain ⟨hA, hA', hB, hB'⟩ := hs.mem
  have hne : ∀ {m m' v v' : V}, m ∈ Z → m' ∈ Z → m ≠ m' → v ∈ compOf G F m →
      v' ∈ compOf G F m' → v' ∉ compOf G F v := by
    intro m m' v v' hm hm' hmm hv hv' hvv
    have h1 : compOf G F m' = compOf G F m :=
      ((compOf_eq_of_mem G F hv').symm.trans (compOf_eq_of_mem G F hvv)).trans
        (compOf_eq_of_mem G F hv)
    have h2 : m' ∈ compOf G F m := h1 ▸ mem_compOf_self G F m'
    exact hmm (fm.inj m hm m' hm' h2).symm
  have hne' : ∀ {m m' v v' : V}, m ∈ Z → m' ∈ Z → m ≠ m' → v ∈ compOf G F m →
      v' ∈ compOf G F m' → v ≠ v' := by
    intro m m' v v' hm hm' hmm hv hv' hvv
    exact hne hm hm' hmm hv hv' (hvv ▸ mem_compOf_self G F v)
  refine ⟨⟨fm.even, ?_, ?_, ?_⟩, ⟨rfl, hne' hA hA' hs.aa' h₁ h₂, hne' hA hB hs.ab h₁ h₃,
    hne' hA hB' hs.ab' h₁ h₄, hne' hA' hB hs.a'b h₂ h₃, hne' hA' hB' hs.a'b' h₂ h₄,
    hne' hB hB' hs.bb' h₃ h₄⟩⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [compOf_eq_of_mem G F h₁]; exact fm.odd a hA
    · rw [compOf_eq_of_mem G F h₂]; exact fm.odd a' hA'
    · rw [compOf_eq_of_mem G F h₃]; exact fm.odd b hB
    · rw [compOf_eq_of_mem G F h₄]; exact fm.odd b' hB'
  · intro z hz z' hz' hcomp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hcomp (hne hA hA' hs.aa' h₁ h₂)
      | exact absurd hcomp (hne hA hB hs.ab h₁ h₃)
      | exact absurd hcomp (hne hA hB' hs.ab' h₁ h₄)
      | exact absurd hcomp (hne hA' hA hs.aa'.symm h₂ h₁)
      | exact absurd hcomp (hne hA' hB hs.a'b h₂ h₃)
      | exact absurd hcomp (hne hA' hB' hs.a'b' h₂ h₄)
      | exact absurd hcomp (hne hB hA hs.ab.symm h₃ h₁)
      | exact absurd hcomp (hne hB hA' hs.a'b.symm h₃ h₂)
      | exact absurd hcomp (hne hB hB' hs.bb' h₃ h₄)
      | exact absurd hcomp (hne hB' hA hs.ab'.symm h₄ h₁)
      | exact absurd hcomp (hne hB' hA' hs.a'b'.symm h₄ h₂)
      | exact absurd hcomp (hne hB' hB hs.bb'.symm h₄ h₃)
  · intro w hodd
    obtain ⟨m, hm, hmw⟩ := fm.hit w hodd
    have hcomp := compOf_eq_of_mem G F hmw
    rw [hs.eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨v₁, by simp, hcomp ▸ h₁⟩
    · exact ⟨v₂, by simp, hcomp ▸ h₂⟩
    · exact ⟨v₃, by simp, hcomp ▸ h₃⟩
    · exact ⟨v₄, by simp, hcomp ▸ h₄⟩

/-- In a loopless cubic graph with four marks as in `FactorMarks`, two edges outside the
factor that join the four marked components in pairs give a 2-factor with at most four
odd components. -/
theorem FactorMarks.hasOddnessLe_of_two_joins (fm : FactorMarks G F Z)
    (hc : IsLooplessCubic G) {a a' b b' v₁ v₂ v₃ v₄ : V} {d₁ d₂ : E} (hs : Split Z a a' b b')
    (h₁ : v₁ ∈ compOf G F a) (h₂ : v₂ ∈ compOf G F a') (h₃ : v₃ ∈ compOf G F b)
    (h₄ : v₄ ∈ compOf G F b') (j₁ : Joins G d₁ v₁ v₂) (j₂ : Joins G d₂ v₃ v₄) (hd₁ : d₁ ∉ F)
    (hd₂ : d₂ ∉ F) : HasOddnessLe G 4 := by
  obtain ⟨fm', hs'⟩ := fm.remark hs h₁ h₂ h₃ h₄
  exact fm'.hasOddnessLe_of_two_edges hc hs' j₁ j₂ hd₁ hd₂

/-- An even factor with exactly four odd components has four marks as in `FactorMarks`,
one on each odd component. -/
theorem exists_factorMarks (hF : IsEvenFactor G F) (h4 : oddComponentCount G F = 4) :
    ∃ Z, FactorMarks G F Z ∧ Z.card = 4 := by
  classical
  set O := (factorComponents G F).filter (fun C => Odd C.card) with hO
  have hne : ∀ C ∈ O, ∃ v, v ∈ C := by
    intro C hC
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hC
    exact Finset.card_pos.mp (by omega)
  choose rep hrep using hne
  have hcomp : ∀ C (hC : C ∈ O), compOf G F (rep C hC) = C := by
    intro C hC
    have hC' := (Finset.mem_filter.mp hC).1
    rw [factorComponents, Finset.mem_image] at hC'
    obtain ⟨u, -, rfl⟩ := hC'
    exact compOf_eq_of_mem G F (hrep _ hC)
  refine ⟨O.attach.image (fun C => rep C.1 C.2), ⟨hF, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hz
    rw [hcomp C.1 C.2]
    exact (Finset.mem_filter.mp C.2).2
  · intro z hz z' hz' hzz
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨C', -, rfl⟩ := Finset.mem_image.mp hz'
    have h := compOf_eq_of_mem G F hzz
    rw [hcomp C.1 C.2, hcomp C'.1 C'.2] at h
    have hCC : C' = C := Subtype.ext h
    rw [hCC]
  · intro v hodd
    have hC : compOf G F v ∈ O := by
      rw [hO, Finset.mem_filter, factorComponents, Finset.mem_image]
      exact ⟨⟨v, Finset.mem_univ v, rfl⟩, hodd⟩
    exact ⟨rep _ hC, Finset.mem_image.mpr ⟨⟨_, hC⟩, Finset.mem_attach _ _, rfl⟩, hrep _ hC⟩
  · rw [Finset.card_image_of_injective, Finset.card_attach]
    · exact h4
    · intro C C' h
      have h' : compOf G F (rep C.1 C.2) = compOf G F (rep C'.1 C'.2) := congrArg _ h
      rw [hcomp C.1 C.2, hcomp C'.1 C'.2] at h'
      exact Subtype.ext h'

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
