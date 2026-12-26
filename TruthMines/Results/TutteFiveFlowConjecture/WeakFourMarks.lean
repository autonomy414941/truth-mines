module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourAssignment
public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourDemand

/-!
# Marked signed assignments from orientations of the marked subgraph

`MarkData G M N Z` records the local shape of the subgraph `M ∪ N` used for weak oddness
four: an unmarked vertex meets one edge of `M` and one of `N`, and a mark meets no edge
of `N` and an odd number of edges of `M`. An orientation of `M ∪ N` whose divergence is
`±1` on the marks and zero elsewhere becomes, after reversing `N`, a marked signed
assignment in the sense of `MarkedAssignment`.

Both theorems below are for a loopless graph with `MarkData`.
`MarkData.exists_assignment` realises a given split of the four marks into two pairs
together with one requirement on each pair, when the marks are linked in `M ∪ N`, each
requirement is `Valid`, so that a single demanded incidence does not fail alone, and the
two requirements are not both single demanded incidences. Without the last condition the
statement is false. `MarkData.exists_separated` treats four marks that are not all
linked: it gives a marked signed assignment and a vertex set, containing exactly one
mark of each sign, whose boundary edges all carry zero.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {M N : Finset E} {Z : Finset V} {a a' b b' : V}

/-- Local shape of the marked subgraph `M ∪ N`: the edge sets `M` and `N` are disjoint, a
mark meets no edge of `N` and an odd number of edges of `M`, and every other vertex meets
exactly one edge of `M` and exactly one edge of `N`. -/
structure MarkData (G : OrientedGraph V E) (M N : Finset E) (Z : Finset V) : Prop where
  disjoint : Disjoint M N
  mark : ∀ v ∈ Z, incidentEdges G v ∩ N = ∅ ∧ Odd (incidentEdges G v ∩ M).card
  unmarked : ∀ v, v ∉ Z → (incidentEdges G v ∩ M).card = 1 ∧ (incidentEdges G v ∩ N).card = 1

/-- The four marks, listed as a positive pair followed by a negative pair. -/
structure Split (Z : Finset V) (a a' b b' : V) : Prop where
  eq : Z = {a, a', b, b'}
  aa' : a ≠ a'
  ab : a ≠ b
  ab' : a ≠ b'
  a'b : a' ≠ b
  a'b' : a' ≠ b'
  bb' : b ≠ b'

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.swap_left (hs : Split Z a a' b b') : Split Z a' a b b' where
  eq := by
    rw [hs.eq]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  aa' := hs.aa'.symm
  ab := hs.a'b
  ab' := hs.a'b'
  a'b := hs.ab
  a'b' := hs.ab'
  bb' := hs.bb'

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.swap (hs : Split Z a a' b b') : Split Z b b' a a' where
  eq := by
    rw [hs.eq]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  aa' := hs.bb'
  ab := hs.ab.symm
  ab' := hs.a'b.symm
  a'b := hs.ab'.symm
  a'b' := hs.a'b'.symm
  bb' := hs.aa'

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.mem (hs : Split Z a a' b b') : a ∈ Z ∧ a' ∈ Z ∧ b ∈ Z ∧ b' ∈ Z := by
  rw [hs.eq]
  simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.card (hs : Split Z a a' b b') : Z.card = 4 := by
  rw [hs.eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hs.bb']
  all_goals simp [hs.aa', hs.ab, hs.ab', hs.a'b, hs.a'b']

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.indicator (hs : Split Z a a' b b') (v : V) :
    (if v ∈ Z then (1 : ℤ) else 0) = (if a = v then 1 else 0) + (if a' = v then 1 else 0) +
      (if b = v then 1 else 0) + (if b' = v then 1 else 0) := by
  by_cases h₁ : a = v
  · subst h₁
    simp [hs.eq, hs.aa'.symm, hs.ab.symm, hs.ab'.symm]
  by_cases h₂ : a' = v
  · subst h₂
    simp [hs.eq, hs.aa', hs.a'b.symm, hs.a'b'.symm]
  by_cases h₃ : b = v
  · subst h₃
    simp [hs.eq, hs.ab, hs.a'b, hs.bb'.symm]
  by_cases h₄ : b' = v
  · subst h₄
    simp [hs.eq, hs.ab', hs.a'b', hs.bb']
  have hv : v ∉ Z := by
    rw [hs.eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    · exact h₁ h.symm
    · exact h₂ h.symm
    · exact h₃ h.symm
    · exact h₄ h.symm
  simp [hv, h₁, h₂, h₃, h₄]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.target_values (hs : Split Z a a' b b') :
    target a a' b b' a = 1 ∧ target a a' b b' a' = 1 ∧ target a a' b b' b = -1 ∧
      target a a' b b' b' = -1 := by
  unfold target
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hs.aa'.symm, hs.ab.symm, hs.ab'.symm]
  · simp [hs.aa', hs.a'b.symm, hs.a'b'.symm]
  · simp [hs.ab, hs.a'b, hs.bb'.symm]
  · simp [hs.ab', hs.a'b', hs.bb']

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.target_zero (hs : Split Z a a' b b') {v : V} (hv : v ∉ Z) :
    target a a' b b' v = 0 := by
  have h := hs.indicator v
  simp only [hv, ↓reduceIte] at h
  unfold target
  split_ifs at h ⊢ <;> omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Split.card_inter (hs : Split Z a a' b b') (W : Finset V) :
    ((W ∩ Z).card : ℤ) = (if a ∈ W then 1 else 0) + (if a' ∈ W then 1 else 0) +
      (if b ∈ W then 1 else 0) + (if b' ∈ W then 1 else 0) := by
  have h : ((W ∩ Z).card : ℤ) = ∑ v ∈ W, if v ∈ Z then (1 : ℤ) else 0 := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    push_cast
    rfl
  rw [h, Finset.sum_congr rfl fun v _ => hs.indicator v, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq W a (fun _ => (1 : ℤ)),
    Finset.sum_ite_eq W a' (fun _ => (1 : ℤ)), Finset.sum_ite_eq W b (fun _ => (1 : ℤ)),
    Finset.sum_ite_eq W b' (fun _ => (1 : ℤ))]

omit [Fintype V] in
/-- In a loopless graph with `MarkData`, the marks are the vertices of odd degree in
`M ∪ N`: the number of edges of `M ∪ N` leaving a vertex set has the parity of the number
of marks inside. -/
lemma MarkData.parity (md : MarkData G M N Z) (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (W : Finset V) : Even ((cutEdges G W ∩ (M ∪ N)).card + (W ∩ Z).card) := by
  have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hloop (M ∪ N) W
  have hsplit : ∀ v, (incidentEdges G v ∩ (M ∪ N)).card =
      (incidentEdges G v ∩ M).card + (incidentEdges G v ∩ N).card := by
    intro v
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right md.disjoint)
  have hZ : (W ∩ Z).card = ∑ v ∈ W, if v ∈ Z then 1 else 0 := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  have heven : Even (∑ v ∈ W, ((incidentEdges G v ∩ (M ∪ N)).card + if v ∈ Z then 1 else 0)) := by
    refine Finset.even_sum _ fun v _ => ?_
    rw [hsplit]
    by_cases hv : v ∈ Z
    · obtain ⟨hN, k, hk⟩ := md.mark v hv
      simp only [hN, Finset.card_empty, hv, ↓reduceIte, hk]
      exact ⟨k + 1, by omega⟩
    · obtain ⟨hM, hN⟩ := md.unmarked v hv
      simp only [hM, hN, hv, ↓reduceIte]
      decide
  rw [Finset.sum_add_distrib, hdeg, ← hZ] at heven
  rw [Nat.even_iff] at heven ⊢
  omega

omit [Fintype V] in
lemma MarkData.parity_target (md : MarkData G M N Z) (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (hs : Split Z a a' b b') (W : Finset V) :
    Even ((∑ v ∈ W, target a a' b b' v) + ((cutEdges G W ∩ (M ∪ N)).card : ℤ)) := by
  have hp := md.parity hloop W
  have hZ := hs.card_inter W
  rw [sum_target]
  rw [Nat.even_iff] at hp
  rw [Int.even_iff]
  omega

omit [Fintype V] in
lemma MarkData.notMem_of_joins (md : MarkData G M N Z) {m w : V} {e : E} (hm : m ∈ Z)
    (hj : Joins G e m w) : e ∉ N := by
  intro he
  have hi : e ∈ incidentEdges G m := by
    rw [incidentEdges, Finset.mem_filter]
    rcases hj with ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨Finset.mem_univ e, Or.inr h⟩
    · exact ⟨Finset.mem_univ e, Or.inl h⟩
  have h := (md.mark m hm).1
  exact Finset.notMem_empty e (h ▸ Finset.mem_inter.mpr ⟨hi, he⟩)

omit [Fintype V] in
/-- For a loopless graph the divergence is the sum of the outward values on the incident
edges. -/
lemma divergence_eq_sum_incident (hloop : ∀ e : E, G.src e ≠ G.dst e) (o : E → ℤ) (v : V) :
    divergence G o v = ∑ e ∈ incidentEdges G v, valueAt G o v e := by
  have hunion : incidentEdges G v =
      Finset.univ.filter (fun e => G.src e = v) ∪ Finset.univ.filter (fun e => G.dst e = v) := by
    ext e
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hdisj : Disjoint (Finset.univ.filter (fun e => G.src e = v))
      (Finset.univ.filter (fun e => G.dst e = v)) := by
    rw [Finset.disjoint_filter]
    intro e _ hs hd
    exact hloop e (hs.trans hd.symm)
  rw [hunion, Finset.sum_union hdisj, divergence, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e he => ?_
    have hs : G.src e = v := (Finset.mem_filter.mp he).2
    simp [valueAt, hs]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hd := (Finset.mem_filter.mp he).2
    have hs : G.src e ≠ v := fun h => hloop e (h.trans hd.symm)
    simp [valueAt, hs]

/-- In a loopless graph with `MarkData` whose four marks are split into `a, a'` and
`b, b'`, let `o` be a signed unit function supported on `M ∪ N` whose divergence is one at
`a` and `a'`, minus one at `b` and `b'`, and zero elsewhere. Reversing `o` on `N` gives a
marked signed assignment supported exactly on `M ∪ N` in which `a, a'` are positive and
`b, b'` negative. -/
theorem MarkData.exists_assignment_of_orientation (md : MarkData G M N Z)
    (hloop : ∀ e : E, G.src e ≠ G.dst e) (hs : Split Z a a' b b') {o : E → ℤ}
    (hu : ∀ e ∈ M ∪ N, o e = 1 ∨ o e = -1) (hz : ∀ e, e ∉ M ∪ N → o e = 0)
    (hd : ∀ v, divergence G o v = target a a' b b' v) :
    ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
      (∀ e, e ∉ N → f e = o e) ∧ a ∈ B ∧ a' ∈ B ∧ b ∉ B ∧ b' ∉ B := by
  classical
  let f : E → ℤ := fun e => if e ∈ N then -o e else o e
  have hfN : ∀ e, e ∉ N → f e = o e := fun e he => by simp only [f, he, ↓reduceIte]
  have hfz : ∀ e, e ∉ M ∪ N → f e = 0 := by
    intro e he
    have h0 := hz e he
    simp only [f]
    split_ifs <;> omega
  have hmark : ∀ v ∈ Z, divergence G f v = target a a' b b' v := by
    intro v hv
    rw [← hd v, divergence_eq_sum_incident hloop, divergence_eq_sum_incident hloop]
    refine Finset.sum_congr rfl fun e he => ?_
    have heN : e ∉ N := fun h =>
      Finset.notMem_empty e ((md.mark v hv).1 ▸ Finset.mem_inter.mpr ⟨he, h⟩)
    rw [valueAt, valueAt, hfN e heN]
  have hun : ∀ v, v ∉ Z → divergence G f v = 2 ∨ divergence G f v = -2 := by
    intro v hv
    obtain ⟨hM, hN⟩ := md.unmarked v hv
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hM
    obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hN
    have hmM : m ∈ M := (Finset.mem_inter.mp (hm ▸ Finset.mem_singleton_self m)).2
    have hnN : n ∈ N := (Finset.mem_inter.mp (hn ▸ Finset.mem_singleton_self n)).2
    have hmN : m ∉ N := fun h => Finset.disjoint_left.mp md.disjoint hmM h
    have key : ∀ g : E → ℤ, (∀ e, e ∉ M ∪ N → g e = 0) →
        divergence G g v = valueAt G g v m + valueAt G g v n := by
      intro g hg
      rw [divergence_eq_sum_incident hloop]
      have hsub : (incidentEdges G v ∩ M) ∪ (incidentEdges G v ∩ N) ⊆ incidentEdges G v :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hdisj : Disjoint (incidentEdges G v ∩ M) (incidentEdges G v ∩ N) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right md.disjoint)
      rw [← Finset.sum_subset hsub, Finset.sum_union hdisj, hm, hn, Finset.sum_singleton,
        Finset.sum_singleton]
      intro e he hne
      have heH : e ∉ M ∪ N := by
        intro h
        apply hne
        rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, h⟩)
      rw [valueAt, hg e heH]
      simp
    have h0 := key o hz
    rw [hd v, hs.target_zero hv] at h0
    have hf := key f hfz
    have hvm : valueAt G f v m = valueAt G o v m := by rw [valueAt, valueAt, hfN m hmN]
    have hvn : valueAt G f v n = -valueAt G o v n := by
      have hfn : f n = -o n := by simp only [f, hnN, ↓reduceIte]
      rw [valueAt, valueAt, hfn]
      split_ifs <;> ring
    have hom : valueAt G o v m = 1 ∨ valueAt G o v m = -1 := by
      rw [valueAt]
      rcases hu m (Finset.mem_union_left _ hmM) with h | h <;> split_ifs <;> omega
    rw [hf, hvm, hvn]
    omega
  obtain ⟨ta, ta', tb, tb'⟩ := hs.target_values
  obtain ⟨hA, hA', hB, hB'⟩ := hs.mem
  let B : Finset V := Finset.univ.filter (fun v => 0 < divergence G f v)
  have hBmem : ∀ v, v ∈ B ↔ 0 < divergence G f v := fun v => by simp [B]
  have haB : a ∈ B := by rw [hBmem, hmark a hA, ta]; decide
  have haB' : a' ∈ B := by rw [hBmem, hmark a' hA', ta']; decide
  have hbB : b ∉ B := by rw [hBmem, hmark b hB, tb]; decide
  have hbB' : b' ∉ B := by rw [hBmem, hmark b' hB', tb']; decide
  refine ⟨B, f, ⟨?_, ?_, ?_, ?_⟩, ?_, hfN, haB, haB', hbB, hbB'⟩
  · have h : Z ∩ B = {a, a'} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvZ, hvB⟩
        rw [hs.eq] at hvZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvZ
        rcases hvZ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hvB hbB
        · exact absurd hvB hbB'
      · rintro (rfl | rfl)
        · exact ⟨hA, haB⟩
        · exact ⟨hA', haB'⟩
    rw [h, Finset.card_pair hs.aa']
  · have h : Z \ B = {b, b'} := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvZ, hvB⟩
        rw [hs.eq] at hvZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvZ
        rcases hvZ with rfl | rfl | rfl | rfl
        · exact absurd haB hvB
        · exact absurd haB' hvB
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hB, hbB⟩
        · exact ⟨hB', hbB'⟩
    rw [h, Finset.card_pair hs.bb']
  · intro e
    by_cases he : e ∈ M ∪ N
    · have h := hu e he
      simp only [f]
      split_ifs <;> rcases h with h | h <;> rw [h] <;> decide
    · rw [hfz e he]
      decide
  · intro v
    change divergence G f v = _
    by_cases hv : v ∈ Z
    · have hm := hmark v hv
      have hvZ := hv
      rw [hs.eq] at hvZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvZ
      rcases hvZ with rfl | rfl | rfl | rfl
      · rw [hm, ta]; simp [hv, haB]
      · rw [hm, ta']; simp [hv, haB']
      · rw [hm, tb]; simp [hv, hbB]
      · rw [hm, tb']; simp [hv, hbB']
    · simp only [hv, ↓reduceIte]
      rcases hun v hv with h | h
      · have hvB : v ∈ B := by rw [hBmem, h]; decide
        rw [h]; simp [hvB]
      · have hvB : v ∉ B := by rw [hBmem, h]; decide
        rw [h]; simp [hvB]
  · intro e
    constructor
    · intro h he
      have hue := hu e he
      simp only [f] at h
      split_ifs at h <;> omega
    · exact hfz e

/-- A demanded incidence agrees with the sign of its mark. -/
def Agrees (G : OrientedGraph V E) (B : Finset V) (f : E → ℤ) (m : V) (e : E) : Prop :=
  valueAt G f m e = if m ∈ B then 1 else -1

/-- A requirement on a pair of marks of equal sign: nothing, one demanded incidence, or
one incidence at each mark of which at least one has to agree. -/
inductive Requirement (V E : Type)
  | none : Requirement V E
  | one (m : V) (e : E) (w : V) : Requirement V E
  | two (e : E) (w : V) (e' : E) (w' : V) : Requirement V E

/-- The requirement is a single demanded incidence. -/
def Requirement.IsOne : Requirement V E → Prop
  | .one _ _ _ => True
  | _ => False

/-- Side conditions for a requirement on the pair `a, a'` with opposite pair `b, b'`.
Every named edge lies in `H` and joins its mark to an unmarked vertex. A single demanded
incidence is at `a` or at `a'` and does not fail alone in the sense of `Fail1`. -/
def Requirement.Valid (G : OrientedGraph V E) (H : Finset E) (Z : Finset V) (a a' b b' : V) :
    Requirement V E → Prop
  | .none => True
  | .one m e w => e ∈ H ∧ Joins G e m w ∧ w ∉ Z ∧
      ((m = a ∧ ¬ Fail1 G H e w a a' b b') ∨ (m = a' ∧ ¬ Fail1 G H e w a' a b b'))
  | .two e w e' w' => e ∈ H ∧ e' ∈ H ∧ Joins G e a w ∧ Joins G e' a' w' ∧ w ∉ Z ∧ w' ∉ Z

/-- The requirement holds for a signed assignment. -/
def Requirement.Sat (G : OrientedGraph V E) (B : Finset V) (f : E → ℤ) (a a' : V) :
    Requirement V E → Prop
  | .none => True
  | .one m e _ => Agrees G B f m e
  | .two e _ e' _ => Agrees G B f a e ∨ Agrees G B f a' e'

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private lemma joins_ne {e f : E} {m w n x : V} (hj : Joins G e m w) (hj' : Joins G f n x)
    (hmn : m ≠ n) (hmx : m ≠ x) : e ≠ f := by
  rintro rfl
  rcases hj with ⟨h₁, -⟩ | ⟨-, h₁⟩ <;> rcases hj' with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
  · exact hmn (h₁.symm.trans h₂)
  · exact hmx (h₁.symm.trans h₂)
  · exact hmx (h₁.symm.trans h₃)
  · exact hmn (h₁.symm.trans h₃)

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma agrees_pos {B : Finset V} {f o : E → ℤ} {m : V} {e : E} (hm : m ∈ B)
    (hf : f e = o e) (hv : valueAt G o m e = 1) : Agrees G B f m e := by
  rw [Agrees]
  simp only [hm, ↓reduceIte]
  rw [← hv, valueAt, valueAt, hf]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma agrees_neg {B : Finset V} {f o : E → ℤ} {m : V} {e : E} (hm : m ∉ B)
    (hf : f e = o e) (hv : valueAt G o m e = -1) : Agrees G B f m e := by
  rw [Agrees]
  simp only [hm, ↓reduceIte]
  rw [← hv, valueAt, valueAt, hf]

/-- The case of `MarkData.exists_assignment` with a requirement on the positive pair
only. -/
private theorem MarkData.exists_assignment_left (md : MarkData G M N Z)
    (hloop : ∀ e : E, G.src e ≠ G.dst e) (hs : Split Z a a' b b')
    (hconn : ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v) (ρ : Requirement V E)
    (hρ : ρ.Valid G (M ∪ N) Z a a' b b') :
    ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
      a ∈ B ∧ a' ∈ B ∧ b ∉ B ∧ b' ∉ B ∧ ρ.Sat G B f a a' := by
  obtain ⟨hA, hA', hB, hB'⟩ := hs.mem
  have hpar := md.parity_target hloop hs
  cases ρ with
  | none =>
    obtain ⟨o, hu, hz, hd⟩ := exists_target_orientation G (M ∪ N) a a' b b' hpar
      (fun W hW ha _ => Or.inl ((hconn a hA b hB W hW).mp ha))
    obtain ⟨B, f, hm, hsupp, -, h₁, h₂, h₃, h₄⟩ :=
      md.exists_assignment_of_orientation hloop hs hu hz hd
    exact ⟨B, f, hm, hsupp, h₁, h₂, h₃, h₄, trivial⟩
  | one m e w =>
    obtain ⟨he, hj, hw, ⟨rfl, hfail⟩ | ⟨rfl, hfail⟩⟩ := hρ
    · have hmw : m ≠ w := fun h => hw (h ▸ hA)
      obtain ⟨o, hu, hz, hd, hv⟩ :=
        exists_orientation_demand m a' b b' he hj hmw hpar (hconn m hA b hB) hfail
      obtain ⟨B, f, hm, hsupp, hfo, h₁, h₂, h₃, h₄⟩ :=
        md.exists_assignment_of_orientation hloop hs hu hz hd
      exact ⟨B, f, hm, hsupp, h₁, h₂, h₃, h₄,
        agrees_pos h₁ (hfo e (md.notMem_of_joins hA hj)) hv⟩
    · have hmw : m ≠ w := fun h => hw (h ▸ hA')
      have hpar' : ∀ W : Finset V,
          Even ((∑ v ∈ W, target m a b b' v) + ((cutEdges G W ∩ (M ∪ N)).card : ℤ)) := by
        intro W
        rw [target_swap_pos]
        exact hpar W
      obtain ⟨o, hu, hz, hd, hv⟩ :=
        exists_orientation_demand m a b b' he hj hmw hpar' (hconn m hA' b hB) hfail
      obtain ⟨B, f, hm, hsupp, hfo, h₁, h₂, h₃, h₄⟩ :=
        md.exists_assignment_of_orientation hloop hs hu hz
          (fun v => by rw [hd v, target_swap_pos])
      exact ⟨B, f, hm, hsupp, h₁, h₂, h₃, h₄,
        agrees_pos h₂ (hfo e (md.notMem_of_joins hA' hj)) hv⟩
  | two e w e' w' =>
    obtain ⟨he, he', hj, hj', hw, hw'⟩ := hρ
    have haw : a ≠ w := fun h => hw (h ▸ hA)
    have haw' : a' ≠ w' := fun h => hw' (h ▸ hA')
    obtain ⟨o, hu, hz, hd, hv⟩ :=
      exists_orientation_pair a a' b b' he he' hj hj' haw haw' hpar (hconn a hA b hB)
        (hconn a' hA' b hB)
    obtain ⟨B, f, hm, hsupp, hfo, h₁, h₂, h₃, h₄⟩ :=
      md.exists_assignment_of_orientation hloop hs hu hz hd
    refine ⟨B, f, hm, hsupp, h₁, h₂, h₃, h₄, ?_⟩
    rcases hv with hv | hv
    · exact Or.inl (agrees_pos h₁ (hfo e (md.notMem_of_joins hA hj)) hv)
    · exact Or.inr (agrees_pos h₂ (hfo e' (md.notMem_of_joins hA' hj')) hv)

/-- The case of `MarkData.exists_assignment` with a requirement other than `none` on the
positive pair and a requirement on two incidences on the negative pair. -/
private theorem MarkData.exists_assignment_both (md : MarkData G M N Z)
    (hloop : ∀ e : E, G.src e ≠ G.dst e) (hs : Split Z a a' b b')
    (hconn : ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v) (ρ : Requirement V E)
    (hρ : ρ.Valid G (M ∪ N) Z a a' b b') (hne : ρ ≠ Requirement.none) {f₁ f₂ : E} {x x' : V}
    (hρ' : (Requirement.two f₁ x f₂ x').Valid G (M ∪ N) Z b b' a a') :
    ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
      a ∈ B ∧ a' ∈ B ∧ b ∉ B ∧ b' ∉ B ∧ ρ.Sat G B f a a' ∧
      (Requirement.two f₁ x f₂ x').Sat G B f b b' := by
  obtain ⟨hA, hA', hB, hB'⟩ := hs.mem
  have hpar := md.parity_target hloop hs
  obtain ⟨hf₁, hf₂, hjf₁, hjf₂, hx, hx'⟩ := hρ'
  have hbx : b ≠ x := fun h => hx (h ▸ hB)
  have hbx' : b' ≠ x' := fun h => hx' (h ▸ hB')
  cases ρ with
  | none => exact absurd rfl hne
  | one m e w =>
    obtain ⟨he, hj, hw, ⟨rfl, hfail⟩ | ⟨rfl, hfail⟩⟩ := hρ
    · have hmw : m ≠ w := fun h => hw (h ▸ hA)
      have hef : e ≠ f₁ := joins_ne hj hjf₁ hs.ab (fun h => hx (h ▸ hA))
      have hef' : e ≠ f₂ := joins_ne hj hjf₂ hs.ab' (fun h => hx' (h ▸ hA))
      obtain ⟨o, hu, hz, hd, hv, hv'⟩ :=
        exists_orientation_demand_pair m a' b b' he hf₁ hf₂ hj hjf₁ hjf₂ hmw hbx hbx' hef hef'
          hpar (hconn m hA b hB) (hconn m hA b' hB') hfail
      obtain ⟨B, f, hm, hsupp, hfo, h₁, h₂, h₃, h₄⟩ :=
        md.exists_assignment_of_orientation hloop hs hu hz hd
      refine ⟨B, f, hm, hsupp, h₁, h₂, h₃, h₄,
        agrees_pos h₁ (hfo e (md.notMem_of_joins hA hj)) hv, ?_⟩
      rcases hv' with hv' | hv'
      · exact Or.inl (agrees_neg h₃ (hfo f₁ (md.notMem_of_joins hB hjf₁)) hv')
      · exact Or.inr (agrees_neg h₄ (hfo f₂ (md.notMem_of_joins hB' hjf₂)) hv')
    · have hmw : m ≠ w := fun h => hw (h ▸ hA')
      have hef : e ≠ f₁ := joins_ne hj hjf₁ hs.a'b (fun h => hx (h ▸ hA'))
      have hef' : e ≠ f₂ := joins_ne hj hjf₂ hs.a'b' (fun h => hx' (h ▸ hA'))
      have hpar' : ∀ W : Finset V,
          Even ((∑ v ∈ W, target m a b b' v) + ((cutEdges G W ∩ (M ∪ N)).card : ℤ)) := by
        intro W
        rw [target_swap_pos]
        exact hpar W
      obtain ⟨o, hu, hz, hd, hv, hv'⟩ :=
        exists_orientation_demand_pair m a b b' he hf₁ hf₂ hj hjf₁ hjf₂ hmw hbx hbx' hef hef'
          hpar' (hconn m hA' b hB) (hconn m hA' b' hB') hfail
      obtain ⟨B, f, hm, hsupp, hfo, h₁, h₂, h₃, h₄⟩ :=
        md.exists_assignment_of_orientation hloop hs hu hz
          (fun v => by rw [hd v, target_swap_pos])
      refine ⟨B, f, hm, hsupp, h₁, h₂, h₃, h₄,
        agrees_pos h₂ (hfo e (md.notMem_of_joins hA' hj)) hv, ?_⟩
      rcases hv' with hv' | hv'
      · exact Or.inl (agrees_neg h₃ (hfo f₁ (md.notMem_of_joins hB hjf₁)) hv')
      · exact Or.inr (agrees_neg h₄ (hfo f₂ (md.notMem_of_joins hB' hjf₂)) hv')
  | two e w e' w' =>
    obtain ⟨he, he', hj, hj', hw, hw'⟩ := hρ
    have haw : a ≠ w := fun h => hw (h ▸ hA)
    have haw' : a' ≠ w' := fun h => hw' (h ▸ hA')
    have hef : e ≠ f₁ := joins_ne hj hjf₁ hs.ab (fun h => hx (h ▸ hA))
    have hef' : e ≠ f₂ := joins_ne hj hjf₂ hs.ab' (fun h => hx' (h ▸ hA))
    have he'f : e' ≠ f₁ := joins_ne hj' hjf₁ hs.a'b (fun h => hx (h ▸ hA'))
    have he'f' : e' ≠ f₂ := joins_ne hj' hjf₂ hs.a'b' (fun h => hx' (h ▸ hA'))
    obtain ⟨o, hu, hz, hd, hv, hv'⟩ :=
      exists_orientation_pairs a a' b b' he he' hf₁ hf₂ hj hj' hjf₁ hjf₂ haw haw' hbx hbx' hef
        hef' he'f he'f' hpar (hconn a hA b hB) (hconn a hA b' hB') (hconn a' hA' b hB)
        (hconn a' hA' b' hB')
    obtain ⟨B, f, hm, hsupp, hfo, h₁, h₂, h₃, h₄⟩ :=
      md.exists_assignment_of_orientation hloop hs hu hz hd
    refine ⟨B, f, hm, hsupp, h₁, h₂, h₃, h₄, ?_, ?_⟩
    · rcases hv with hv | hv
      · exact Or.inl (agrees_pos h₁ (hfo e (md.notMem_of_joins hA hj)) hv)
      · exact Or.inr (agrees_pos h₂ (hfo e' (md.notMem_of_joins hA' hj')) hv)
    · rcases hv' with hv' | hv'
      · exact Or.inl (agrees_neg h₃ (hfo f₁ (md.notMem_of_joins hB hjf₁)) hv')
      · exact Or.inr (agrees_neg h₄ (hfo f₂ (md.notMem_of_joins hB' hjf₂)) hv')

/-- **Realising a split with requirements.** In a loopless graph with `MarkData`, if the
four marks are linked in `M ∪ N`, any split into two pairs is the sign pattern of a marked
signed assignment supported exactly on `M ∪ N` which satisfies one valid requirement on
each pair, provided the two requirements are not both single demanded incidences. -/
theorem MarkData.exists_assignment (md : MarkData G M N Z)
    (hloop : ∀ e : E, G.src e ≠ G.dst e) (hs : Split Z a a' b b')
    (hconn : ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v) (ρ₁ ρ₂ : Requirement V E)
    (h₁ : ρ₁.Valid G (M ∪ N) Z a a' b b') (h₂ : ρ₂.Valid G (M ∪ N) Z b b' a a')
    (hnot : ¬ (ρ₁.IsOne ∧ ρ₂.IsOne)) :
    ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
      (a ∈ B ↔ a' ∈ B) ∧ (b ∈ B ↔ b' ∈ B) ∧ (a ∈ B ↔ b ∉ B) ∧ ρ₁.Sat G B f a a' ∧
      ρ₂.Sat G B f b b' := by
  have left : ∀ {ρ₂ : Requirement V E}, ρ₂ = Requirement.none →
      ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
        (a ∈ B ↔ a' ∈ B) ∧ (b ∈ B ↔ b' ∈ B) ∧ (a ∈ B ↔ b ∉ B) ∧ ρ₁.Sat G B f a a' ∧
        ρ₂.Sat G B f b b' := by
    rintro ρ₂ rfl
    obtain ⟨B, f, hm, hsupp, k₁, k₂, k₃, k₄, hsat⟩ :=
      md.exists_assignment_left hloop hs hconn ρ₁ h₁
    exact ⟨B, f, hm, hsupp, by tauto, by tauto, by tauto, hsat, trivial⟩
  have right : ∀ {ρ₁ : Requirement V E}, ρ₁ = Requirement.none →
      ρ₂.Valid G (M ∪ N) Z b b' a a' →
      ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ (∀ e, f e = 0 ↔ e ∉ M ∪ N) ∧
        (a ∈ B ↔ a' ∈ B) ∧ (b ∈ B ↔ b' ∈ B) ∧ (a ∈ B ↔ b ∉ B) ∧ ρ₁.Sat G B f a a' ∧
        ρ₂.Sat G B f b b' := by
    rintro ρ₁ rfl h₂
    obtain ⟨B, f, hm, hsupp, k₁, k₂, k₃, k₄, hsat⟩ :=
      md.exists_assignment_left hloop hs.swap hconn ρ₂ h₂
    exact ⟨B, f, hm, hsupp, by tauto, by tauto, by tauto, trivial, hsat⟩
  cases ρ₂ with
  | none => exact left rfl
  | one m e w =>
    cases ρ₁ with
    | none => exact right rfl h₂
    | one m' e' w' => exact absurd ⟨trivial, trivial⟩ hnot
    | two e₁ w₁ e₂ w₂ =>
      obtain ⟨B, f, hm, hsupp, k₁, k₂, k₃, k₄, hsat, hsat'⟩ :=
        md.exists_assignment_both hloop hs.swap hconn (Requirement.one m e w) h₂
          (by simp) h₁
      exact ⟨B, f, hm, hsupp, by tauto, by tauto, by tauto, hsat', hsat⟩
  | two f₁ x f₂ x' =>
    cases ρ₁ with
    | none => exact right rfl h₂
    | one m e w =>
      obtain ⟨B, f, hm, hsupp, k₁, k₂, k₃, k₄, hsat, hsat'⟩ :=
        md.exists_assignment_both hloop hs hconn (Requirement.one m e w) h₁ (by simp) h₂
      exact ⟨B, f, hm, hsupp, by tauto, by tauto, by tauto, hsat, hsat'⟩
    | two e₁ w₁ e₂ w₂ =>
      obtain ⟨B, f, hm, hsupp, k₁, k₂, k₃, k₄, hsat, hsat'⟩ :=
        md.exists_assignment_both hloop hs hconn (Requirement.two e₁ w₁ e₂ w₂) h₁ (by simp) h₂
      exact ⟨B, f, hm, hsupp, by tauto, by tauto, by tauto, hsat, hsat'⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma Closed.inter {H : Finset E} {W W' : Finset V} (h : Closed G H W) (h' : Closed G H W') :
    Closed G H (W ∩ W') := by
  intro e he
  have h₁ := h e he
  have h₂ := h' e he
  simp only [Finset.mem_inter]
  tauto

/-- **Marks that are not linked.** In a loopless graph with `MarkData` and exactly four
marks, if some closed set of `M ∪ N` separates two marks, there is a marked signed
assignment and a vertex set containing exactly one mark of each sign whose boundary
carries only zeros. -/
theorem MarkData.exists_separated (md : MarkData G M N Z)
    (hloop : ∀ e : E, G.src e ≠ G.dst e) (hZ : Z.card = 4)
    (hnot : ¬ ∀ u ∈ Z, ∀ v ∈ Z, Linked G (M ∪ N) u v) :
    ∃ (B : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧ ∃ U : Finset V,
      (Z ∩ B ∩ U).card = 1 ∧ ((Z \ B) ∩ U).card = 1 ∧ ∀ e ∈ cutEdges G U, f e = 0 := by
  classical
  simp only [Linked] at hnot
  push Not at hnot
  obtain ⟨u, hu, v, hv, W₀, hW₀, hsep⟩ := hnot
  -- a closed set containing some marks and missing others
  obtain ⟨W, hW, p₀, hp₀Z, hp₀W, q₀, hq₀Z, hq₀W⟩ :
      ∃ W : Finset V, Closed G (M ∪ N) W ∧ ∃ p ∈ Z, p ∈ W ∧ ∃ q ∈ Z, q ∉ W := by
    rcases hsep with ⟨huW, hvW⟩ | ⟨huW, hvW⟩
    · exact ⟨W₀, hW₀, u, hu, huW, v, hv, hvW⟩
    · exact ⟨W₀, hW₀, v, hv, hvW, u, hu, huW⟩
  have hpar := md.parity hloop W
  rw [hW.card_eq_zero, zero_add] at hpar
  have hsub : W ∩ Z ⊆ Z := Finset.inter_subset_right
  have hpos : 0 < (W ∩ Z).card := Finset.card_pos.mpr ⟨p₀, Finset.mem_inter.mpr ⟨hp₀W, hp₀Z⟩⟩
  have hlt : (W ∩ Z).card < Z.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hq₀W (Finset.mem_inter.mp (h ▸ hq₀Z)).1⟩)
  have hcard2 : (W ∩ Z).card = 2 := by
    obtain ⟨k, hk⟩ := hpar
    omega
  have hcard2' : (Z \ W).card = 2 := by
    have h := Finset.card_sdiff_add_card_inter Z W
    rw [Finset.inter_comm] at h
    omega
  obtain ⟨p, p', hpp', hpe⟩ := Finset.card_eq_two.mp hcard2
  obtain ⟨q, q', hqq', hqe⟩ := Finset.card_eq_two.mp hcard2'
  have hp : p ∈ W ∧ p ∈ Z := Finset.mem_inter.mp (hpe ▸ Finset.mem_insert_self p _)
  have hp' : p' ∈ W ∧ p' ∈ Z :=
    Finset.mem_inter.mp (hpe ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p'))
  have hq : q ∈ Z ∧ q ∉ W := Finset.mem_sdiff.mp (hqe ▸ Finset.mem_insert_self q _)
  have hq' : q' ∈ Z ∧ q' ∉ W :=
    Finset.mem_sdiff.mp (hqe ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q'))
  have hmemW : ∀ z, z ∈ W → z ∈ Z → z = p ∨ z = p' := by
    intro z hzW hzZ
    have h : z ∈ W ∩ Z := Finset.mem_inter.mpr ⟨hzW, hzZ⟩
    rw [hpe] at h
    simpa using h
  have hmemW' : ∀ z, z ∈ Z → z ∉ W → z = q ∨ z = q' := by
    intro z hzZ hzW
    have h : z ∈ Z \ W := Finset.mem_sdiff.mpr ⟨hzZ, hzW⟩
    rw [hqe] at h
    simpa using h
  have hs : Split Z p q p' q' :=
    { eq := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzW : z ∈ W
          · rcases hmemW z hzW hz with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
          · rcases hmemW' z hz hzW with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
        · rintro (rfl | rfl | rfl | rfl)
          · exact hp.2
          · exact hq.1
          · exact hp'.2
          · exact hq'.1
      aa' := fun h => hq.2 (h ▸ hp.1)
      ab := hpp'
      ab' := fun h => hq'.2 (h ▸ hp.1)
      a'b := fun h => hq.2 (h ▸ hp'.1)
      a'b' := hqq'
      bb' := fun h => hq'.2 (h ▸ hp'.1) }
  have hsepW : ∀ W' : Finset V, Closed G (M ∪ N) W' → p ∈ W' → q ∈ W' → p' ∈ W' ∨ q' ∈ W' := by
    intro W' hW' hpW' _
    by_contra hcon
    push Not at hcon
    have hX := md.parity hloop (W ∩ W')
    rw [(hW.inter hW').card_eq_zero, zero_add] at hX
    have hone : W ∩ W' ∩ Z = {p} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzW, hzW'⟩, hzZ⟩
        rcases hmemW z hzW hzZ with h | h
        · exact h
        · exact absurd (h ▸ hzW') hcon.1
      · rintro rfl
        exact ⟨⟨hp.1, hpW'⟩, hp.2⟩
    rw [hone, Finset.card_singleton] at hX
    exact absurd hX (by decide)
  obtain ⟨o, hu', hz, hd⟩ := exists_target_orientation G (M ∪ N) p q p' q'
    (md.parity_target hloop hs) hsepW
  obtain ⟨B, f, hm, hsupp, -, h₁, h₂, h₃, h₄⟩ :=
    md.exists_assignment_of_orientation hloop hs hu' hz hd
  refine ⟨B, f, hm, W, ?_, ?_, ?_⟩
  · have h : Z ∩ B ∩ W = {p} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzZ, hzB⟩, hzW⟩
        rcases hmemW z hzW hzZ with h | h
        · exact h
        · exact absurd (h ▸ hzB) h₃
      · rintro rfl
        exact ⟨⟨hp.2, h₁⟩, hp.1⟩
    rw [h, Finset.card_singleton]
  · have h : (Z \ B) ∩ W = {p'} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzZ, hzB⟩, hzW⟩
        rcases hmemW z hzW hzZ with h | h
        · exact absurd (h ▸ h₁) hzB
        · exact h
      · rintro rfl
        exact ⟨⟨hp'.2, h₃⟩, hp'.1⟩
    rw [h, Finset.card_singleton]
  · intro e he
    rw [hsupp]
    intro heH
    have hcl := hW e heH
    rw [mem_cutEdges_iff, CrossesCut] at he
    tauto

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
